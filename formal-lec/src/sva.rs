//! A bounded subset of SystemVerilog concurrent assertions: a reader
//! ([`parse`]) and an evaluator that judges a property on one finite trace
//! ([`Property::evaluate`]). No solver and no netlist is involved here: this
//! is the meaning that [`bounded`], which compiles the properties onto the
//! bounded check of a netlist, is tested against.
//!
//! Written from IEEE Std 1800-2017. The clause numbers below say where each
//! rule comes from.
//!
//! # Accepted source
//!
//! A list of items, with `//` and `/* */` comments (16.14.1, 16.14.2):
//!
//! ```text
//! item     = [ label ":" ] ("assert" | "assume" | "cover") "property"
//!            "(" "@" "(" ("posedge" | "negedge") clock ")"
//!            [ "disable" "iff" "(" boolean ")" ] body ")" ";"
//! body        = property
//! property    = "if" "(" boolean ")" property [ "else" property ]
//!             | implication [ ("|->" | "|=>" | "#-#" | "#=#") property ]
//! implication = equivalence [ "implies" implication ]
//! equivalence = disjunction [ "iff" equivalence ]
//! disjunction = conjunction { "or" conjunction }
//! conjunction = negation { "and" negation }
//! negation    = "not" negation | intersection
//! intersection = containment { "intersect" containment }
//! containment = throughout { "within" throughout }
//! throughout  = chain [ "throughout" throughout ]
//! chain       = [ delay ] term { delay term }
//! term        = ( boolean | instance ) [ repetition ] | "(" property ")" [ repetition ]
//!             | "first_match" "(" property ")"
//! delay      = "##" N | "##" "[" N ":" upper "]" | "##" "[*]" | "##" "[+]"
//! repetition = ( "[*" | "[->" | "[=" ) N [ ":" upper ] "]" | "[*]" | "[+]"
//! upper      = N | "$"
//! ```
//!
//! That is one grammar for sequences and properties, with these limits:
//!
//! - an antecedent, the left side of a followed-by, an operand of `##`,
//!   `intersect`, `within` or `first_match` and the right operand of
//!   `throughout` are sequences: they hold no property operator;
//! - the left operand of `throughout` and the condition of `if` are Boolean
//!   expressions, not sequences or names of them;
//! - the consequent of `|->`, `|=>`, `#-#` or `#=#` may be any property.
//!   These operators group to the right (Table 16-3), so `a |-> b #=# c`
//!   means `a |-> (b #=# c)`.
//! - `if` as an operand of `not`, `and` or `or` is written in parentheses;
//! - `first_match` takes no match items;
//! - a parenthesized sequence, or a named one that is more than one Boolean,
//!   takes a consecutive repetition only (below), and a property none;
//! - a `(` that holds only a Boolean expression is part of that expression,
//!   so `(a) && b` and `(a || b) ##1 c` read as before. One that holds `##`,
//!   a repetition, a sequence or property operator or a
//!   declared name opens a sequence or a property, which is no operand of a
//!   Boolean operator.
//!
//! The clocking event of an `item` may be left out when the property it names
//! has one, or under a default clock. Between the items may stand one
//! `default clocking` and one `default disable iff` (14.12, 16.15), and
//! declarations of named sequences and properties (16.8, 16.12):
//!
//! ```text
//! sequence   = "sequence" name [ formals ] ";" sequence [ ";" ]
//!              "endsequence" [ ":" name ]
//! property   = "property" name [ formals ] ";"
//!              [ "@" "(" ("posedge" | "negedge") clock ")" ]
//!              [ "disable" "iff" "(" boolean ")" ] body [ ";" ]
//!              "endproperty" [ ":" name ]
//! formals    = "(" [ [ "untyped" ] formal { "," [ "untyped" ] formal } ] ")"
//! instance   = name [ "(" [ actual { "," actual } ] ")" ]
//! actual     = value | "." formal "(" value ")"
//! value      = net [ select ] | sized-constant
//! default    = "default" "clocking" [ name ]
//!              "@" "(" ("posedge" | "negedge") clock ")" ";"
//!              "endclocking" [ ":" name ]
//!            | "default" "disable" "iff" boolean ";"
//! ```
//!
//! # Defaults
//!
//! A default holds for every statement of its scope, wherever it stands in
//! it. A statement with no clocking event, written or that of the property it
//! names, takes the default clock; without one it is an error. A statement
//! with no `disable iff` takes the default condition, which needs no
//! parentheses. What is written wins over either. A declaration is read
//! without the defaults, which apply to the statement that uses it. A clocking
//! block with signal items and `default clocking name;` are not accepted.
//!
//! A `boolean` is built from net names, constant bit and part selects
//! (`a[3]`, `a[7:4]`; 11.5.1), sized binary, octal, decimal and hexadecimal
//! constants (5.7.1), `!`, `~`, `<`, `<=`, `>`, `>=`, `==`, `!=`, `&`, `^`,
//! `|`, `&&`, `||`, parentheses, the sampled value functions `$past(e)`, `$past(e, n)`,
//! `$rose(e)`, `$fell(e)`, `$stable(e)` and `$changed(e)` (16.9.3), and the
//! bit vector functions `$onehot(e)`, `$onehot0(e)` and `$countones(e)`
//! (20.7). The last five take one argument: a further argument of any of
//! them, a gate or a clocking event, is not accepted. The binary operators
//! bind in the order written here, the four relational operators tightest,
//! then `==` and `!=`, and each level associates to the left (11.3.2, Table
//! 11-2). So `a == b < c` is `a == (b < c)`. `N` and
//! `n` are unsigned decimal numbers below 2^32; the ticks of `$past(e, n)`
//! are at least 1 (16.9.3). A range `##[m:n]` and a repetition of any of
//! the three kinds have `m <= n`. A consecutive repetition may have
//! `m = 0` ([`Repetition`], 16.9.2). `[->0]`, `[->0:n]`, `[=0]` and
//! `[=0:n]`, `n` or `$`, are not accepted: **that is a choice of this
//! subset**, not a rule of the standard. `$` is no upper bound, `##[*]` is
//! `##[0:$]` and `[*]` is `[*0:$]`, and `##[+]` is `##[1:$]` and `[+]` is
//! `[*1:$]` (16.7, 16.9.2).
//!
//! Everything else is an [`SvaError`] at its line, and nothing is returned:
//! a goto or non-consecutive repetition with a zero lower bound,
//! a repetition inside an expression, a goto or non-consecutive repetition of
//! more than one Boolean, an
//! empty match where none is allowed (below), `disable iff` anywhere but
//! right after the clock of
//! a statement or property, local variables,
//! `cover sequence`, `restrict`, strong and liveness operators, `case`,
//! match items, action blocks and every other system function. Labels must be distinct.
//!
//! # Where the items come from
//!
//! [`parse`] reads a properties file. The same statements may be written in
//! the body of a module of the netlist, where the Verilog reader keeps each
//! as text ([`crate::frontend::verilog::Module::assertions`]), and
//! [`inline::read`] reads them over this same subset, with the lines of the
//! netlist: a statement outside it is an error at its line, as it would be
//! in a properties file. The declarations and defaults above may stand in a
//! module body too, where they are scoped to that module ([`inline`]). Such an item carries an [`Inline`], the path of the
//! instance whose module holds it and its line. The names it reads are nets
//! of that module, and [`bounded`] binds them as the logic of the instance
//! binds its bits: through what the instance joins the ports to, and to the
//! nets of the instance under its path. An item of a properties file, or of
//! the top module, names the nets of the top module.
//!
//! A checker module attached by a file-scope `bind` contributes the same
//! inline items as an explicit child. [`parse_file_with_binds`] reads a
//! properties file that also supplies bind directives to the design.
//!
//! # Named sequences and properties
//!
//! [`parse`] expands every name, so an [`Item`] holds the property written
//! out, and everything below applies to that. [`Item::property_name`] keeps
//! the name of the property a statement uses. Expansion works on the syntax
//! tree, so nothing regroups as it would in pasted text.
//!
//! - A name may be used before or after its declaration. Sequences and
//!   properties share one set of names, apart from labels and nets. A bare
//!   identifier that names no declaration is a net.
//! - Formal arguments are untyped, without defaults, and every one is given
//!   an actual: by position, then by name (16.8.1). A formal hides a
//!   declaration of its name. An actual for a clock is a net name without a
//!   select. A select is applied to a net actual that has none, or to a
//!   constant actual, inside its range `[size-1:0]`.
//! - A sequence stands where a term does, never inside a Boolean expression.
//!   The delay written before it adds to the one it starts with: `a ##2 s`,
//!   where `s` is `##1 b`, is `a ##3 b` (16.7). A repetition is accepted only
//!   of a sequence that is more than one Boolean is consecutive (below).
//! - A named sequence is one operand, and it is written out term by term.
//!   Where the terms it starts with can match no tick (below), the two differ:
//!   `a ##0 s`, with `s` the sequence `b[*0] ##1 c`, is `a ##0 c`, while
//!   `a ##0 b[*0] ##1 c` never matches. Such a use is refused: one where the
//!   delay written before `s`, after a term, or the delay after those empty
//!   terms, under a `##`, can be 0. So is `r ##0 s` where `r` can match no
//!   tick and `s` starts with a delay that can be above 0: `a[*0] ##0 s`,
//!   with `s` the sequence `##1 b`, never matches, while the two delays
//!   written out as one would.
//! - A property stands as the whole body of a statement or declaration, as
//!   the consequent of an implication or followed-by, or as an operand of
//!   a property operator. Only a property used as the whole body may
//!   supply its own `disable iff` (16.12). A clocking event on a nested
//!   property must agree with the surrounding clock.
//! - A named sequence, and a named property that is a sequence, can be an
//!   operand of the sequence operators.
//! - Recursion, direct or mutual, is not supported.
//! - Every declaration is checked, whether or not it is used.
//!
//! Left out, as errors of the kind [`ErrorKind::Unsupported`]: typed and
//! local variable formals, default arguments, other actuals (a sequence, a
//! property or an expression), local variables, a clocking event or `disable
//! iff` in a sequence declaration.
//! A use that SystemVerilog or this reader does not allow is an
//! [`ErrorKind::BadReference`].
//!
//! ```
//! use formal_lec::sva::parse;
//!
//! let items = parse(
//!     "sequence s(x); ##1 x; endsequence
//!      property p; @(posedge clk) req ##2 s(ack); endproperty
//!      assert property (p);",
//! )
//! .unwrap();
//! assert_eq!(items[0].to_string(), "assert property (@(posedge clk) req ##3 ack);");
//! assert_eq!(items[0].property_name.as_deref(), Some("p"));
//! ```
//!
//! # Booleans and widths
//!
//! - A net of a trace is two-valued. `~`, `&`, `^` and `|` work bit by bit
//!   (11.4.8); `!`, `&&`, `||`, `<`, `<=`, `>`, `>=`, `==` and `!=` give one
//!   bit (11.4.4, 11.4.5, 11.4.7).
//! - A multi-bit value used as a Boolean, by `!`, `&&`, `||` or as a term of
//!   a sequence, is true when any of its bits is 1 (11.4.7, 16.6, 12.4).
//! - The operands of the relational operators, `==`, `!=`, `&`, `^` and `|`
//!   may have different widths. The shorter is zero extended, and the width
//!   is context-determined (11.6.1, Table 11-21; 11.8.2): that of a
//!   comparison, the wider of its two sides, reaches down through `~`, `&`,
//!   `^` and `|` to their operands, which are extended *before* the operators
//!   apply. For a one-bit `a`, `~a == 4'd0` is false for both values of `a`,
//!   as `~a` is read in four bits there. The width does not reach into a
//!   self-determined operand: the result of `!`, `&&`, `||`, an equality or a
//!   relational operator, or a sampled value or bit vector function, and the
//!   argument of such a function. Those are evaluated at their own width and
//!   then extended, so `~(!a) == 4'd0` is false (the `~` is applied to four
//!   bits) and `$past(~a) == 4'd0` is true where `a` was 1 (`~a` is one bit).
//!   A term, a `disable iff` condition and an operand of `!`, `&&` or `||`
//!   are self-determined too: `~a` alone is one bit.
//! - A comparison is signed when both operands are signed, and unsigned
//!   otherwise (11.8.1). The only signed values are those of `$countones`,
//!   alone or through `$past`, `~`, `&`, `^` and `|` of signed operands. So
//!   `~$countones(a) < $countones(b)` is true, its left side being negative.
//! - A constant with an `x` or `z` digit, one without a size and a signed one
//!   are errors: `$countones(v) <= 2` is written `$countones(v) <= 32'd2`, or
//!   with a narrower unsigned constant such as `4'd2`.
//! - `$rose`, `$fell`, `$stable`, `$changed`, `$onehot` and `$onehot0` give
//!   one bit, which is never `x`. `$countones` gives the 32 bits of the `int`
//!   it returns (20.7): `~$countones(v)` is a 32-bit value, and `4'hf` compared
//!   with it is extended with zeros.
//!
//! # Time
//!
//! A trace is a sequence of clock ticks numbered from 0, the cycle numbers of
//! [`crate::seq`]. Entry `t` holds the sampled value (16.5.1) of every net at
//! tick `t`. The clock and its edge are kept in the syntax tree and do not
//! change the evaluation: the trace already has one entry per tick.
//!
//! - `$past(e, n)` is `e` as it was `n` ticks earlier, and `$past(e)` is
//!   `$past(e, 1)` (16.9.3).
//! - `$rose(e)` is true when the least significant bit of `e` is 1 and was not
//!   1 one tick earlier; `$fell(e)` when it is 0 and was not 0 (16.9.3).
//! - `$stable(e)` is true when the whole value of `e` is what it was one tick
//!   earlier, each bit equal to the bit it was, an `x` equal to an `x`; and
//!   `$changed(e)` when it is not (16.9.3).
//! - `$countones(e)` is the number of bits of `e` that are 1: a bit that is
//!   `x` is not counted. `$onehot(e)` is true when exactly one bit is 1, and
//!   `$onehot0(e)` when at most one is (20.7).
//!
//! # Before the first tick
//!
//! A tick earlier than tick 0 reads the default sampled value (16.5.1,
//! 16.9.3): the expression evaluated with every net at its default, which for
//! a `logic` net is `x`. Traces are two-valued, but the evaluator carries this
//! `x` through the operators by their four-state tables (11.4.5, 11.4.7,
//! 11.4.8), and a term that is `x` is false, as in an `if` (16.6, 12.4). So
//! there is no departure from the standard here, and:
//!
//! - at tick 0 neither `$past(a)` nor `!$past(a)` is true;
//! - `$past(e)` of an `e` that does not depend on a net, such as a constant or
//!   `a & 1'b0`, has that value at tick 0;
//! - at tick 0, `$rose(a)` is true exactly when `a` is 1 (`x` to 1 is a rise),
//!   and `$fell(a)` exactly when `a` is 0 (`x` to 0 is a fall);
//! - at tick 0, `$stable(a)` is false and `$changed(a)` true, since `a` is
//!   known where `$past(a)` is `x`; `$stable(1'b1)` is true there, and so is
//!   `$stable($past(a))`, whose two sides are both `x`;
//! - at tick 0, `$countones($past(a))` is 0, so `$onehot($past(a))` is false
//!   and `$onehot0($past(a))` true;
//! - before tick 0 nothing has a value but its default, so nothing changes
//!   there: a `$rose`, `$fell` or `$changed` before tick 0 is false and a
//!   `$stable` is true. So `$past($rose(a))` is false at tick 0 and
//!   `$past($stable(a))` is true.
//!
//! An `x` can arise in no other way. `4'b0` compared by `==` with a value
//! holding an `x` is false as soon as one known bit differs (11.4.5), a bit
//! that the extension of an operand adds included. A relational operator is
//! `x` when any bit of either extended operand is `x` (11.4.4).
//!
//! # Sequences and implication
//!
//! - `r ##N s`: `s` is read `N` ticks after the tick at which `r` ended, so
//!   `##0` reads both at one tick (16.7, 16.9.2). A leading `##N b` reads `b`
//!   `N` ticks after the tick at which the sequence starts.
//! - `##[m:n]` is the same with every delay from `m` to `n` (16.9.2): the
//!   attempt has one alternative per choice of a delay for each range of
//!   the sequence, and `##[m:m]` is `##m`.
//! - `b[*n]` reads `b` at `n` ticks in a row, and is `b ##1 b ##1 ... b`
//!   with `n` terms (16.9.2). `b[*m:n]` is the same with every count from
//!   `m` to `n`: one more alternative per count, as a range has one per
//!   delay, and `[*n:n]` is `[*n]`. The repetition follows the whole
//!   Boolean term before it: `a && b[*2]` reads `a && b` twice, and `!a[*2]`
//!   reads `!a` twice.
//! - An attempt of a sequence holds as soon as one alternative has matched
//!   every term, and fails only when no alternative can match any more: at
//!   the tick at which its last alternative reads a false term (16.12.2). So
//!   `a ##[1:3] b`, with `b` false at the first two ticks and true at the
//!   third, holds, and fails at the third tick when `b` is false there too.
//!   So `b[*2:3]` holds where `b` is true at two ticks in a row, however
//!   `b` reads at the third, and fails at the first false tick of `b`.
//!   An alternative that would read past the end of the trace keeps the
//!   attempt pending, unless another has matched.
//! - `r |-> s` starts `s` at the tick at which the match of `r` ends;
//!   `r |=> s` starts it at the next tick (16.12.7). So `a |=> b` and
//!   `a |-> ##1 b` mean the same.
//! - Every match of `r` starts its own attempt of `s`, and each must hold
//!   (16.12.7): the attempt of the property fails at the earliest tick at
//!   which one of them fails, is pending while one of them is, and holds
//!   when all of them do and no further match can come. An alternative
//!   that can still match past the end of the trace keeps an otherwise
//!   successful attempt pending. A range repetition `b[*2:3]` matches at
//!   the second and again at the third of three ticks of `b`, and each
//!   match is an obligation of its own.
//!
//! # Ranges without an upper bound
//!
//! `##[m:$]` is every delay of at least `m`, and `b[*m:$]`, `b[->m:$]` and
//! `b[=m:$]` every count of at least `m`, by the rules above. On a finite
//! trace:
//!
//! - an attempt that waits for something that has not arrived is pending:
//!   `req |-> ##[1:$] ack` with no `ack` yet. It never fails for the wait;
//! - a consecutive repetition still fails once no match can come: with `b`
//!   true at tick 0 and false at tick 1, `a |-> b[*2:$]` fails at tick 1;
//! - an antecedent that can always match again, such as `a[->1:$]`, keeps
//!   its attempt pending unless a consequent fails, which it does at its own
//!   first failing tick. So such an implication never holds by a finite
//!   trace, and a cover of it is never reached.
//!
//! Strong sequences and liveness are not part of this subset: nothing
//! demands that a pending attempt is ever decided.
//!
//! # Goto and non-consecutive repetition
//!
//! - `b[->m:n]` is `(!b[*0:$] ##1 b)[*m:n]` (16.9.2): from the first tick it
//!   reads, it waits for ticks at which `b` is true, any number of other
//!   ticks between them, and ends at each of the `m`th to the `n`th. So
//!   `req |-> ack[->1]` obliges nothing but to see `ack` eventually, and
//!   `a ##1 b[->2] ##1 c` reads `c` right after the second `b`.
//! - `b[=m:n]` is `b[->m:n] ##1 !b[*0:$]` (16.9.2): it ends at *every* tick
//!   by which `b` has been true `m` to `n` times, those after the last
//!   counted `b` at which `b` is false included.
//! - The waits have no bound, even with constant counts. A goto repetition
//!   of a `b` that is never `x` never fails: an attempt that waits for it is
//!   pending. A non-consecutive one fails at the tick at which `b` is true
//!   for the `n + 1`th time.
//! - A wait is a tick at which `!b` is true. At a tick at which `b` is `x`
//!   (below) neither `b` nor `!b` is, so every alternative that reads it ends
//!   there, and `$past(a)[->1]` fails at tick 0.
//! - In an antecedent every end is an obligation, each trailing tick of a
//!   `[=…]` included, and the antecedent is undecided, so the attempt is
//!   pending, while another end can still come.
//!
//! # Repeated sequences
//!
//! `r[*n]`, with `r` a parenthesized sequence or the name of one, is
//! `r ##1 r ##1 ... ##1 r` with `n` copies (16.9.2): each copy starts one tick
//! after the match of the one before it ended. `r[*m:n]` is every count from
//! `m` to `n`, `r[*m:$]` every count of at least `m`, `[*]` is `[*0:$]` and
//! `[+]` is `[*1:$]`. Every end of every choice is kept, so from tick 0
//! `(a ##[1:2] b)[*2]` can end at ticks 3, 4 and 5, each an obligation of an
//! antecedent. `r[*0]` matches no tick, and empty matches, of `r` or of the
//! whole, fuse as below. A group that is one Boolean is a repeated term.
//!
//! - `[->…]` and `[=…]` apply to one Boolean alone.
//! - A repetition without an upper bound of an `r` that can match empty is
//!   refused: its copies could follow each other without reading a tick.
//! - The copies of a sequence, multiplied through nested repetitions, are at
//!   most [`MAX_EXPANSION`]: the largest count, or the smallest where there is
//!   no largest. Its alternatives count too ("Limits").
//! - Under `intersect`, and as the outer sequence of `within`, match lengths
//!   have to agree. There a repetition without an upper bound needs an `r`
//!   whose non-zero match lengths are one run of numbers, either starting at 1
//!   or of at least two, so that the lengths of enough copies leave no gap:
//!   `(a ##[1:2] b)[+]` is accepted and `(a ##1 b)[+]`, of even lengths only,
//!   is not. **This is a limit of this subset**, not a rule of the standard.
//!
//! # Composed sequences
//!
//! From the tightest binding: `##`, `throughout`, `within`, `intersect`,
//! `not`, `and`, `or`, `iff`, `implies`, and then the implications and
//! followed-by; an `if` takes all that follows it (16.9.1, 16.12.1, Table
//! 16-3). `throughout`, `iff`, `implies` and the arrows group to the right.
//! All start their operands at the tick they start at themselves, except as
//! `within` says.
//!
//! - `r and s` matches when both do, and ends at the later of the two ends
//!   (16.9.5): every pair of a match of each is a match.
//! - `r intersect s` matches when both do with the same end (16.9.6).
//! - `r or s` matches when either does (16.9.7).
//! - `b throughout s` is `b[*0:$] intersect s` (16.9.9): a match of `s`
//!   during which `b` is true at every tick. It fails at the first tick at
//!   which `b` is not true, when no match of `s` has ended before.
//! - `r within s` is `(1[*0:$] ##1 r ##1 1[*0:$]) intersect s` (16.9.10): a
//!   match of `s` with a match of `r` that starts no earlier and ends no
//!   later. It ends where `s` does.
//! - `first_match(r)` keeps, of the matches of `r` from one start, those with
//!   the earliest end (16.9.8). Once that end is read, no later one is an
//!   obligation of an antecedent or a way to go on. So
//!   `first_match(req ##[1:2] ack) |-> ok` asks for `ok` at one tick only.
//! - As properties, antecedents and consequents they follow the rules above:
//!   every end of an antecedent is an obligation (16.12.7), and a sequence
//!   used as a property holds at its first match and fails when no match can
//!   come any more (16.12.2). "Can come" is judged with every expression not
//!   yet read free to be true or false. So matches of `intersect` whose
//!   lengths can no longer agree keep nothing alive: with `a` and `c` true at
//!   tick 0 and `d` false at tick 1, `(a ##1 b) intersect (c ##[1:2] d)`
//!   can still end at tick 2 on the right only, and fails at tick 1.
//! - A parenthesized sequence is one operand. Where writing it out means the
//!   same, the reader does so, and `(a ##1 b) ##1 c` is `a ##1 b ##1 c`.
//!
//! # Property operators
//!
//! An attempt of a property is true, false or pending, and is decided at one
//! tick (16.12).
//!
//! - `not p` is false when `p` is true and true when `p` is false, at the
//!   same tick, and pending while `p` is. So `not (err ##1 ack)` fails at the
//!   tick of `ack`, and holds as soon as `err ##1 ack` has failed. A
//!   [`Verdict::Holds`] carries no tick.
//! - `p and q` is false once either is, at the earlier such tick, and true
//!   once both are, at the later.
//! - `p or q` is true once either is, and false once both are, at the later.
//! - Vacuity passes through them (16.14.8). The evaluation of a sequence is
//!   always nonvacuous. An implication is nonvacuous when some match of
//!   its antecedent starts a nonvacuous evaluation of its consequent
//!   (16.14.8(d)). For example, `req |=> gnt |=> done` is vacuous if
//!   `req` matches but `gnt` is false on the next tick. If both match,
//!   `done` is required one tick after `gnt`.
//!   An evaluation of `not`, `and` or `or` is nonvacuous when an operand
//!   is. A true attempt is [`Verdict::Holds`] when nonvacuous and
//!   [`Verdict::Vacuous`] otherwise, and a false one is [`Verdict::Fails`]
//!   either way. So with `a` false, `not (a |-> b)` fails, `not not (a |->
//!   b)` is vacuous, `(a |-> b) and c` holds where `c` does, and so does
//!   `(a |-> b) or (c |-> c)` where `c` is true.
//! - `if (b) p else q` is `p` where `b` is true at the tick the attempt
//!   starts at, and `q` otherwise, an `x` included (16.12.6). Without an
//!   `else` it is true there when `b` is not. An `else` belongs to the
//!   nearest `if`.
//! - `p implies q` is `(not p) or q`, and `p iff q` is true when `p` and `q`
//!   are both true or both false (16.12.8). `p iff q` is decided once both
//!   are, at the later tick.
//! - `r #-# p` is `not (r |-> not p)` and `r #=# p` is `not (r |=> not p)`
//!   (16.12.9): some match of `r` is followed by a true `p`, at its last tick
//!   or the next. It is true once one such `p` is, and false once no further
//!   match can come and every `p` it started is false. So without any match
//!   it fails, where an implication is vacuously true.
//! - Vacuity of these (16.14.8): `if` is nonvacuous when the branch taken is
//!   there and nonvacuous; `p implies q` when `p` is true and both are
//!   nonvacuous; `iff` when an operand is; a followed-by as the implication
//!   it negates, which is when a match starts a nonvacuous consequent.
//! - A pending attempt is neither a failure nor a success, also at the bound
//!   of a check: each operator above is weak, as its sequences are.
//! - `disable iff` applies to the whole property: the rules below judge the
//!   attempt of the composed body as one.
//!
//! # Empty matches
//!
//! `b[*0]` matches no tick, and `b[*0:n]` is one alternative per count from
//! 0 to `n`. An empty match fuses with its neighbours as 16.9.2.1 says:
//! `empty ##0 s` and `s ##0 empty` do not match, and for `d >= 1`,
//! `empty ##d s` is `##(d-1) s` and `s ##d empty` is `s ##(d-1) 1'b1`. A
//! leading `##d` is a delay after an empty prefix of one tick more, so
//! `##0 b[*0]` is empty and `##d b[*0]` reads `d` ticks of `1'b1`.
//!
//! Where a whole sequence may match no tick is restricted by its position
//! (16.12.22, 16.9.2.1), and each breach is an error, judged from the delays
//! and repetitions alone, whatever the expressions read:
//!
//! - a sequence used as a property, the body of an item or a consequent,
//!   admits no empty match and at least one non-empty one;
//! - the antecedent of `|->` admits a non-empty match, and an empty match
//!   of it starts nothing;
//! - the antecedent of `|=>` admits some match. An empty one starts the
//!   consequent at the attempt's own tick, since `r |=> s` is
//!   `r ##1 1'b1 |-> s`.
//!
//! So `b[*0:2] ##1 c` is accepted, and `assert property (… b[*0:2]);` is not.
//! The same holds of composed sequences as a whole, whose lengths follow from
//! their operands: `b[*0:2] or c` can match no tick, so it is refused as a
//! consequent or a property, also under `not`, `and` and `or`; so is a
//! sequence with no length of match, such as `(a ##1 b) intersect (c ##2 d)`.
//!
//! # Disable condition
//!
//! `disable iff (d)` stands right after the clock, on `assert`, `assume` and
//! `cover` alike (16.12.12). One attempt of the body starts at every tick as
//! before; the condition decides whether its verdict counts:
//!
//! - `d` true at the tick an attempt starts at: the attempt is disabled,
//!   and vacuous.
//! - `d` true at a later tick while the attempt is still pending: the
//!   attempt is aborted, and vacuous, whether it would have held or failed
//!   from there on. This includes the tick at which a term would have
//!   failed: the condition is judged first, and nothing is reported.
//! - `d` true only once the attempt is decided, or never: the verdict
//!   stands. An attempt that has failed stays failed.
//!
//! So every attempt of a property can be disabled, and the property is then
//! vacuous; [`bounded`] reports that. A disabled attempt of an `assume`
//! property removes no trace.
//!
//! The condition is read like every other expression: a trace has one value
//! per tick, the sampled value, and `d` reads it at the tick. **This departs
//! from the standard**, which gives `d` its current value, the one after
//! the edge of the tick (16.12.12): for a net that changes at that edge, the
//! standard sees the new value one tick before this evaluator does. A trace
//! cannot show such a change. A sampled-value function in `d` reads as it
//! does in the body, so `disable iff ($past(r))` sees `r` as it was one tick
//! before. An `x` is not true, so it does not disable (16.6, 12.4).
//!
//! # Verdicts
//!
//! One attempt starts at every tick (16.14). Its [`Verdict`] is:
//!
//! - [`Verdict::Holds`] means the attempt is true and nonvacuous.
//! - [`Verdict::Vacuous`] means the attempt is disabled or true only
//!   vacuously. An implication can be vacuous because its antecedent
//!   never matches or because every consequent it starts is vacuous.
//! - [`Verdict::Fails`]: a term of the sequence, or of the consequent after a
//!   match of the antecedent, is false at that tick and no alternative is
//!   left;
//! - [`Verdict::Pending`]: the trace ended before a term that was needed,
//!   with no alternative matched and none with a false term in each. This
//!   includes an antecedent not yet decided, which is therefore not
//!   vacuous. A pending attempt is neither a failure nor a pass: a sequence
//!   used as a property of `assert` or `assume` is weak (16.12.2).
//!
//! `assert`, `assume` and `cover` items are judged alike. What an assumption
//! restricts, and what reaches a cover (an attempt that is
//! [`Verdict::Holds`], never a vacuous or a pending one), is for [`bounded`],
//! which chooses the traces.
//!
//! # Limits
//!
//! Source of more than [`MAX_TOKENS`] tokens, constants of more than
//! [`MAX_CONSTANT_BITS`] bits together, parentheses, unary operators, calls
//! or an expression tree nested more than [`MAX_DEPTH`] deep, and delay
//! ranges and repetitions with more than [`MAX_EXPANSION`] alternatives in
//! one property (the product of the widths of every `##[m:n]`, `[*m:n]`,
//! `[->m:n]` and `[=m:n]` over its antecedent and consequent, a range up to
//! `$` counting 1) are errors of the kind
//! [`ErrorKind::Limit`]. A repeated sequence of more than one Boolean counts
//! the alternatives of one copy to the power of each count, added over the
//! counts, and to the power of `m` for `[*m:$]`: `(a ##[1:2] b)[*10]` has
//! 1024, and `[*11]` is too many. Its copies are limited as above. The evaluator takes time polynomial in the ticks of
//! its trace for a range up to `$` and sets no further limit; [`bounded`]
//! does, by [`bounded::MAX_OPEN_RANGE_STEPS`].
//!
//! In a composed property the alternatives are counted over its structure:
//! multiplied along `##`, `and`, `intersect`, `within`, an implication and a
//! followed-by, and added over the operands of a sequence `or` and of a
//! property `and`, `or`, `implies`, `iff` or `if`. A
//! sequence or a property with no range counts as 1, so `or` alone allows
//! [`MAX_EXPANSION`] operands. It also holds at most [`MAX_COMPOSED_TERMS`]
//! terms. Both the height of the syntax tree and the nesting of the
//! expanded text, including required parentheses, are at most
//! [`MAX_COMPOSITION_DEPTH`].
//! The bounded checker computes sequence derivatives with a heap worklist,
//! keeping call-stack depth independent of the number of terms in a chain.
//! A property built in Rust is held to the same limits when it is evaluated
//! or checked.
//!
//! Each expanded statement, including its label, clock and disable condition,
//! must also fit in [`MAX_TOKENS`] tokens so it can be read back. The constants
//! of the expanded items together stay within [`MAX_CONSTANT_BITS`]. A chain of
//! declarations each using the next is at most [`MAX_DEPTH`] references long,
//! and what the uses of names copy is bounded by [`MAX_EXPANDED_SIZE`].
//!
//! ```
//! use formal_lec::sva::{parse, Trace, Verdict};
//!
//! let items = parse("p: assert property (@(posedge clk) req |=> ack);").unwrap();
//! let mut trace = Trace::new(3);
//! trace.add_bit("req", &[true, false, true]).unwrap();
//! trace.add_bit("ack", &[false, true, false]).unwrap();
//! assert_eq!(
//!     items[0].property.evaluate(&trace).unwrap(),
//!     [Verdict::Holds, Verdict::Vacuous, Verdict::Pending],
//! );
//! ```
//!
//! A range and a disable condition:
//!
//! ```
//! use formal_lec::sva::{parse, Trace, Verdict};
//!
//! // `ack` within two ticks of `req`, while `rst` is not set.
//! let items = parse("assert property (@(posedge clk) disable iff (rst) req |-> ##[1:2] ack);").unwrap();
//! let mut trace = Trace::new(4);
//! trace.add_bit("rst", &[false, false, false, true]).unwrap();
//! trace.add_bit("req", &[true, false, false, true]).unwrap();
//! trace.add_bit("ack", &[false, false, true, false]).unwrap();
//! // Tick 2 acknowledges the request at tick 0. Reset disables the request at tick 3.
//! assert_eq!(
//!     items[0].property.evaluate(&trace).unwrap(),
//!     [Verdict::Holds, Verdict::Vacuous, Verdict::Vacuous, Verdict::Vacuous],
//! );
//! ```
//!
//! A repetition:
//!
//! ```
//! use formal_lec::sva::{parse, Trace, Verdict};
//!
//! // `ack` at the third tick in a row of `req`.
//! let items = parse("assert property (@(posedge clk) req[*3] |-> ack);").unwrap();
//! let mut trace = Trace::new(4);
//! trace.add_bit("req", &[true, true, true, false]).unwrap();
//! trace.add_bit("ack", &[false, false, false, true]).unwrap();
//! // The request is held from tick 0, and no acknowledgement comes at tick 2.
//! // Every later attempt reads `req` false, and is vacuous.
//! assert_eq!(
//!     items[0].property.evaluate(&trace).unwrap(),
//!     [Verdict::Fails { tick: 2 }, Verdict::Vacuous, Verdict::Vacuous, Verdict::Vacuous],
//! );
//! ```

pub mod bounded;
mod composed;
mod ends;
mod eval;
mod expand;
pub mod inline;
mod parse;

use std::fmt;
use std::sync::Arc;

use serde::{Deserialize, Serialize};

use crate::frontend::verilog::Expansion;

pub use composed::{PropertyExpr, SequenceExpr, MAX_COMPOSED_TERMS, MAX_COMPOSITION_DEPTH};
pub use eval::{Trace, TraceError, Verdict};
pub use expand::MAX_EXPANDED_SIZE;
pub use inline::Error as InlineError;
pub use parse::{
    parse, parse_file, parse_file_with_binds, PropertiesFile, MAX_CONSTANT_BITS, MAX_DEPTH,
    MAX_EXPANSION, MAX_TOKENS,
};

/// An item read from the body of a module of the netlist rather than from a
/// properties file: where the statement stands, and how its names find the
/// bits of the flattened netlist. In JSON it is `instance` and `line`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Inline {
    /// The path of the instance whose module holds the statement, joined
    /// with dots as the flattened netlist names what lies below the top
    /// module; empty in the top module.
    pub instance: String,
    /// The line of the netlist the statement starts on, which is the `line`
    /// of the item.
    pub line: usize,
}

/// Whether an item states a property to check, one to take as given, or one
/// to reach.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Directive {
    Assert,
    Assume,
    Cover,
}

/// The clock edge a property names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Edge {
    Posedge,
    Negedge,
}

/// One `assert property`, `assume property` or `cover property` statement.
///
/// Two items are equal when they say the same thing; neither where they
/// were read nor the named properties they were written with are compared. An
/// item prints with every name expanded, and reading that again gives an equal
/// one.
#[derive(Clone, Debug)]
pub struct Item {
    /// The one-based line the item starts on: of the properties file, or
    /// of the netlist for an inline item.
    pub line: usize,
    pub label: Option<String>,
    pub directive: Directive,
    /// The name used for the whole body or its outermost consequent, if
    /// either is a named property. `property` holds the expanded body.
    pub property_name: Option<String>,
    pub property: Property,
    /// Where the item was read from the body of a module of the netlist;
    /// `None` for an item of a properties file.
    pub inline: Option<Inline>,
    /// How the names of an inline statement find their bits when it stands
    /// below the top module: the nets of its module and the signal the
    /// flattened netlist holds for each of their bits. `None` in the top
    /// module, whose nets the flattened netlist keeps, and for an item of a
    /// properties file.
    pub expansion: Option<Arc<Expansion>>,
}

impl PartialEq for Item {
    fn eq(&self, other: &Self) -> bool {
        (&self.label, self.directive, &self.property)
            == (&other.label, other.directive, &other.property)
    }
}

impl Eq for Item {}

impl Item {
    /// The result label. A bound checker is identified by its instance path.
    pub fn report_label(&self) -> Option<String> {
        self.label.as_ref().map(|label| {
            if self.expansion().is_some_and(|scope| scope.bound_checker) {
                self.name()
            } else {
                label.clone()
            }
        })
    }

    /// How a diagnostic names the item: its label, or `line N` at its
    /// line, under the path of its instance when it stands below the top
    /// module, as `u0.p` and `u0.line 12`.
    pub fn name(&self) -> String {
        let name = self
            .label
            .clone()
            .unwrap_or_else(|| format!("line {}", self.line));
        match &self.inline {
            Some(inline) if !inline.instance.is_empty() => format!("{}.{}", inline.instance, name),
            _ => name,
        }
    }

    /// The expansion the names of the item bind through, for an item below
    /// the top module; `None` for an item of the top module or of a
    /// properties file.
    pub fn expansion(&self) -> Option<&Expansion> {
        self.expansion.as_deref()
    }
}

/// A clocked property.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Property {
    pub edge: Edge,
    /// The name of the clock net.
    pub clock: String,
    /// The condition of `disable iff`, when one is written.
    pub disable: Option<Expr>,
    pub body: Body,
}

/// What a property states of the ticks from the one an attempt starts at.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Body {
    Sequence(Sequence),
    Implication {
        antecedent: Sequence,
        /// `true` for `|->`, `false` for `|=>`.
        overlapping: bool,
        consequent: Sequence,
    },
    /// Anything that needs parentheses or a sequence or property operator
    /// to say.
    Composed(PropertyExpr),
}

impl Body {
    /// Whether a delay or a repetition of the body has no upper bound.
    pub(crate) fn has_open_range(&self) -> bool {
        match self {
            Self::Composed(property) => property.has_open_range(),
            Self::Sequence(sequence) => sequence.has_open_range(),
            Self::Implication {
                antecedent,
                consequent,
                ..
            } => antecedent.has_open_range() || consequent.has_open_range(),
        }
    }

    /// Checks where a sequence may match no tick (IEEE Std 1800-2017,
    /// 16.12.22, 16.9.2.1), with the line of its first term. A sequence
    /// built in Rust with no term is left as [`Sequence`] describes it.
    fn validate_matches(&self) -> Result<(), SvaError> {
        let refuse = |sequence: &Sequence, message: &str| {
            let line = sequence.terms.first().map_or(1, |term| term.expr.line());
            Err(error(line, ErrorKind::Syntax, message))
        };
        let property = match self {
            Self::Composed(property) => return property.validate_matches(),
            Self::Sequence(sequence) => sequence,
            Self::Implication {
                antecedent,
                overlapping,
                consequent,
            } => {
                if !antecedent.terms.is_empty() {
                    let matches = antecedent.matches();
                    if *overlapping && !matches.nonempty {
                        return refuse(
                            antecedent,
                            "the antecedent of `|->` has no match of one or more ticks",
                        );
                    }
                    if !matches.empty && !matches.nonempty {
                        return refuse(antecedent, "the antecedent of `|=>` has no match");
                    }
                }
                consequent
            }
        };
        if !property.terms.is_empty() {
            let matches = property.matches();
            if matches.empty {
                return refuse(
                    property,
                    "a sequence used as a property must not admit an empty match",
                );
            }
            if !matches.nonempty {
                return refuse(property, "the sequence has no match");
            }
        }
        Ok(())
    }

    /// Checks the delay ranges and repetitions against the limit shared by
    /// both sequences, with the line of each term's expression, and then the
    /// empty matches.
    fn validate_terms(&self) -> Result<(), SvaError> {
        self.validate_expansion()?;
        self.validate_matches()
    }

    /// The first part of [`Self::validate_terms`], which alone holds for a
    /// named sequence: where it may match no tick depends on where it is used.
    fn validate_expansion(&self) -> Result<(), SvaError> {
        let (antecedent, consequent) = match self {
            Self::Composed(property) => return property.validate_expansion(),
            Self::Sequence(sequence) => (None, sequence),
            Self::Implication {
                antecedent,
                consequent,
                ..
            } => (Some(antecedent), consequent),
        };
        let mut expansion = 1;
        for sequence in antecedent.into_iter().chain([consequent]) {
            for term in &sequence.terms {
                let line = term.expr.line();
                term.delay.include_in(&mut expansion, line)?;
                term.repetition.include_in(&mut expansion, line)?;
            }
        }
        Ok(())
    }
}

/// Boolean terms joined by constant delays or ranges. A parsed sequence has
/// at least one term. An empty sequence built in Rust matches immediately
/// without reading a sample. As a consequent it imposes no further obligation,
/// including after a non-overlapping implication.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sequence {
    pub terms: Vec<Term>,
}

/// Which lengths of match a sequence admits for some trace.
#[derive(Clone, Copy)]
struct Matches {
    empty: bool,
    nonempty: bool,
}

impl Sequence {
    fn has_open_range(&self) -> bool {
        self.terms
            .iter()
            .any(|term| term.delay.max.is_none() || term.repetition.max.is_none())
    }

    /// The matches its delays and repetitions allow, taking every expression
    /// to be free to read either way, by the fusion rules of 16.9.2.1.
    fn matches(&self) -> Matches {
        // The empty prefix, one tick before the first: see the delay below.
        let mut prefix = Matches {
            empty: true,
            nonempty: false,
        };
        for (position, term) in self.terms.iter().enumerate() {
            // A leading `##d` is `##(d+1)` after the empty prefix.
            let lead = u64::from(position == 0);
            let (min, max) = (
                u64::from(term.delay.min) + lead,
                term.delay.most().saturating_add(lead),
            );
            let none = term.repetition.min == 0;
            let some = term.repetition.max != Some(0);
            prefix = Matches {
                empty: prefix.empty && none && min <= 1 && max >= 1,
                nonempty: prefix.nonempty && (some || none && max >= 1)
                    || prefix.empty && (some && max >= 1 || none && max >= 2),
            };
        }
        prefix
    }
}

/// One term of a sequence.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Term {
    /// The delay before the term: ticks after the term before it, or after
    /// the start of the sequence for the first term, where it is 0 when
    /// nothing is written.
    pub delay: Delay,
    /// How often the expression is read: once without a repetition.
    pub repetition: Repetition,
    pub expr: Expr,
}

/// The ticks before a term: `##N`, or every number of ticks from `min` to
/// `max` for `##[min:max]`. A parsed delay has `min <= max`, and `##[N:N]`
/// is `##N`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Delay {
    /// The fewest ticks.
    pub min: u32,
    /// The most ticks, and `None` for `$`: a range without an upper bound.
    pub max: Option<u32>,
}

/// Which of the three repetitions of 16.9.2 a term carries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RepetitionKind {
    /// `[*m:n]`: true at each of `m` to `n` ticks in a row.
    Consecutive,
    /// `[->m:n]`: ends at the `m`th to the `n`th tick at which the
    /// expression is true, any other ticks before each.
    Goto,
    /// `[=m:n]`: as [`Self::Goto`], and then at each following tick at which
    /// the expression stays false.
    NonConsecutive,
}

impl RepetitionKind {
    fn marker(self) -> &'static str {
        match self {
            Self::Consecutive => "*",
            Self::Goto => "->",
            Self::NonConsecutive => "=",
        }
    }
}

/// How often a term is read (IEEE Std 1800-2017, 16.9.2): `[*N]`, or every
/// count from `min` to `max` for `[*min:max]`, where the attempt has one
/// alternative per count, and the same with `->` and `=`. A parsed
/// repetition has `min <= max`, and `min >= 1` unless it is consecutive.
/// `[*N:N]` is `[*N]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Repetition {
    pub kind: RepetitionKind,
    /// The smallest count.
    pub min: u32,
    /// The largest count, and `None` for `$`: no upper bound.
    pub max: Option<u32>,
}

impl Delay {
    /// The delay of exactly `ticks` ticks.
    pub fn fixed(ticks: u32) -> Self {
        Self {
            min: ticks,
            max: Some(ticks),
        }
    }

    /// `##[min:$]`: `min` ticks or any number more.
    pub fn at_least(min: u32) -> Self {
        Self { min, max: None }
    }

    /// The most ticks, `u64::MAX` when there is no upper bound.
    fn most(self) -> u64 {
        self.max.map_or(u64::MAX, u64::from)
    }

    /// How many delays the range counts from `min` to `max`, zero for an
    /// empty range and `u64::MAX` for one without an upper bound.
    pub fn width(self) -> u64 {
        width(self.min, self.max)
    }

    /// Count this range against the limit shared by both sequences.
    fn include_in(self, expansion: &mut u64, line: usize) -> Result<(), SvaError> {
        if self.width() == 0 {
            return Err(error(
                line,
                ErrorKind::Syntax,
                format!("the delay range {self} is empty: the first bound exceeds the second"),
            ));
        }
        count_alternatives(self.ways(), expansion, line)
    }

    /// The alternatives the range adds to [`MAX_EXPANSION`]. A range without
    /// an upper bound counts one: what it costs grows with the trace, and
    /// [`bounded::MAX_OPEN_RANGE_STEPS`] bounds that.
    fn ways(self) -> u64 {
        if self.max.is_none() {
            1
        } else {
            self.width()
        }
    }
}

impl Repetition {
    /// One read: the term of a sequence written without a repetition.
    pub const ONCE: Self = Self {
        kind: RepetitionKind::Consecutive,
        min: 1,
        max: Some(1),
    };

    /// Whether this is a consecutive repetition that reads at least once.
    fn is_plain(self) -> bool {
        self.kind == RepetitionKind::Consecutive && self.min > 0 && self.max.is_some()
    }

    /// The largest count, `u64::MAX` when there is no upper bound.
    fn most(self) -> u64 {
        self.max.map_or(u64::MAX, u64::from)
    }

    /// As [`Delay::ways`].
    fn ways(self) -> u64 {
        if self.max.is_none() {
            1
        } else {
            self.width()
        }
    }

    /// How many counts the range takes from `min` to `max`, zero for an
    /// empty range and `u64::MAX` for one without an upper bound.
    pub fn width(self) -> u64 {
        width(self.min, self.max)
    }

    /// Count this range against the limit shared by both sequences.
    fn include_in(self, expansion: &mut u64, line: usize) -> Result<(), SvaError> {
        if self.min == 0 && self.kind != RepetitionKind::Consecutive {
            return Err(error(
                line,
                ErrorKind::Unsupported(Construct::Repetition),
                format!(
                    "a goto or non-consecutive repetition with a zero lower bound is not supported: found {self}"
                ),
            ));
        }
        if self.width() == 0 {
            return Err(error(
                line,
                ErrorKind::Syntax,
                format!("the repetition {self} is empty: the first bound exceeds the second"),
            ));
        }
        count_alternatives(self.ways(), expansion, line)
    }
}

/// How many numbers a range counts from `min` to `max`, or zero for an
/// empty range.
fn width(min: u32, max: Option<u32>) -> u64 {
    let Some(max) = max else {
        return u64::MAX;
    };
    max.checked_sub(min).map_or(0, |span| u64::from(span) + 1)
}

/// Multiply the `width` ways of a delay range or a repetition into the
/// alternatives of the property so far, and refuse more than
/// [`MAX_EXPANSION`].
fn count_alternatives(width: u64, expansion: &mut u64, line: usize) -> Result<(), SvaError> {
    *expansion = expansion.saturating_mul(width);
    if *expansion > MAX_EXPANSION as u64 {
        return Err(error(
            line,
            ErrorKind::Limit,
            format!(
                "the delay ranges and repetitions of the property have more than {MAX_EXPANSION} alternatives"
            ),
        ));
    }
    Ok(())
}

/// A Boolean expression. Lines are not compared.
#[derive(Clone, Debug)]
pub struct Expr {
    kind: ExprKind,
    line: usize,
    height: usize,
    /// The value of every bit above the width of the expression when its
    /// context is wider (11.6, 11.8.2): see [`ExprKind::extension`].
    extension: bool,
    /// Whether the expression is signed (11.8.1): see [`ExprKind::signed`].
    signed: bool,
}

impl ExprKind {
    /// The bit that stands above the width of an expression with this root
    /// in a wider context. The standard extends the operands before it
    /// applies the operators (11.8.2). `~`, `&`, `^` and `|` work bit by
    /// bit, so they give one constant at every bit above their operands:
    /// 0 for an operand that is zero extended, inverted by each `~`. Every
    /// other expression is self-determined (11.6.1): it is evaluated at its
    /// own width and zero extended.
    fn extension(&self) -> bool {
        match self {
            Self::BitNot(a) => !a.extension,
            Self::Binary(BinaryOp::And, a, b) => a.extension & b.extension,
            Self::Binary(BinaryOp::Xor, a, b) => a.extension ^ b.extension,
            Self::Binary(BinaryOp::Or, a, b) => a.extension | b.extension,
            _ => false,
        }
    }

    /// Only `$countones` gives a signed value, an `int` (20.7). `$past`
    /// and `~` keep the sign of their operand, and `&`, `^` and `|` give a
    /// signed value when both operands are signed (11.8.1). A net, a select,
    /// an accepted constant and every one-bit result are unsigned.
    /// Every signed value is `INT_BITS` wide, so a signed comparison needs
    /// no extension. A wider unsigned context zero-extends `$countones`
    /// before applying any surrounding bitwise operators.
    fn signed(&self) -> bool {
        match self {
            Self::CountOnes(_) => true,
            Self::BitNot(a) | Self::Past(a, _) => a.signed,
            Self::Binary(BinaryOp::And | BinaryOp::Xor | BinaryOp::Or, a, b) => {
                a.signed && b.signed
            }
            _ => false,
        }
    }
}

impl Expr {
    fn new(kind: ExprKind, line: usize, height: usize) -> Self {
        Self {
            extension: kind.extension(),
            signed: kind.signed(),
            kind,
            line,
            height,
        }
    }

    pub fn kind(&self) -> &ExprKind {
        &self.kind
    }

    /// The one-based line of the operator or operand at the root.
    pub fn line(&self) -> usize {
        self.line
    }
}

impl PartialEq for Expr {
    fn eq(&self, other: &Self) -> bool {
        self.kind == other.kind
    }
}

impl Eq for Expr {}

/// The declared indices a select takes from a net.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Select {
    Bit(u32),
    Part(u32, u32),
}

/// A binary operator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryOp {
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    Equal,
    NotEqual,
    And,
    Xor,
    Or,
    LogicalAnd,
    LogicalOr,
}

impl BinaryOp {
    const ALL: [BinaryOp; 11] = [
        BinaryOp::Less,
        BinaryOp::LessEqual,
        BinaryOp::Greater,
        BinaryOp::GreaterEqual,
        BinaryOp::Equal,
        BinaryOp::NotEqual,
        BinaryOp::And,
        BinaryOp::Xor,
        BinaryOp::Or,
        BinaryOp::LogicalAnd,
        BinaryOp::LogicalOr,
    ];

    /// The operator as written.
    pub fn symbol(self) -> &'static str {
        match self {
            BinaryOp::Less => "<",
            BinaryOp::LessEqual => "<=",
            BinaryOp::Greater => ">",
            BinaryOp::GreaterEqual => ">=",
            BinaryOp::Equal => "==",
            BinaryOp::NotEqual => "!=",
            BinaryOp::And => "&",
            BinaryOp::Xor => "^",
            BinaryOp::Or => "|",
            BinaryOp::LogicalAnd => "&&",
            BinaryOp::LogicalOr => "||",
        }
    }

    /// Higher binds tighter (IEEE 1800-2017, 11.3.2, Table 11-2).
    fn precedence(self) -> u8 {
        match self {
            BinaryOp::Less | BinaryOp::LessEqual | BinaryOp::Greater | BinaryOp::GreaterEqual => 7,
            BinaryOp::Equal | BinaryOp::NotEqual => 6,
            BinaryOp::And => 5,
            BinaryOp::Xor => 4,
            BinaryOp::Or => 3,
            BinaryOp::LogicalAnd => 2,
            BinaryOp::LogicalOr => 1,
        }
    }
}

/// The root of an expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExprKind {
    Net {
        name: String,
        select: Option<Select>,
    },
    /// The bits of a sized constant, from the most significant end.
    Const(Vec<bool>),
    /// `!`
    LogicalNot(Box<Expr>),
    /// `~`
    BitNot(Box<Expr>),
    Binary(BinaryOp, Box<Expr>, Box<Expr>),
    /// `$past`, with the number of ticks when one is written.
    Past(Box<Expr>, Option<u32>),
    Rose(Box<Expr>),
    Fell(Box<Expr>),
    /// `$stable`: the value is what it was one tick earlier.
    Stable(Box<Expr>),
    /// `$changed`: the value is not what it was one tick earlier.
    Changed(Box<Expr>),
    /// `$onehot`: exactly one bit is 1.
    OneHot(Box<Expr>),
    /// `$onehot0`: at most one bit is 1.
    OneHot0(Box<Expr>),
    /// `$countones`: the number of bits that are 1, in the 32 bits of an
    /// `int`.
    CountOnes(Box<Expr>),
}

/// The width of the `int` that `$countones` returns (IEEE Std 1800-2017,
/// 20.7).
const INT_BITS: usize = 32;

/// What is wrong with a property.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorKind {
    /// Text that is not SystemVerilog this reader can make sense of.
    Syntax,
    /// SystemVerilog outside the accepted subset.
    Unsupported(Construct),
    /// A constant that has no size, a sign, an `x` or `z` digit, or a value
    /// that does not fit.
    BadConstant,
    /// A limit of the reader is exceeded.
    Limit,
    /// A declaration or a use of a name that SystemVerilog, or this reader,
    /// does not allow: an unknown or a repeated name, recursion, wrong
    /// arguments, or a name where it cannot stand.
    BadReference,
    /// A name that is no net of the trace.
    UnknownNet,
    /// A select on a scalar, outside a range or against its direction.
    BadSelect,
}

/// A construct that is recognized and not accepted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Construct {
    /// A delay range outside the subset. No form of delay gives it now that
    /// a range may be without an upper bound.
    DelayRange,
    /// A goto or non-consecutive repetition with a zero lower bound
    /// (`[->0]`, `[=0]`) or of more than one Boolean, a repetition inside an
    /// expression, or one without an upper bound whose match lengths cannot
    /// be told where they have to agree.
    Repetition,
    /// `disable iff` anywhere but right after the clocking event.
    DisableIff,
    LocalVariable,
    /// A form of named sequence or property outside the subset: a typed or
    /// defaulted formal argument, an actual argument that is neither a net
    /// name nor a sized constant, or a use whose expansion is not accepted.
    NamedSequence,
    Cover,
    Liveness,
    /// Any other operator, function or statement form.
    Other,
}

/// An error at one line of the property source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SvaError {
    /// The one-based source line.
    pub line: usize,
    pub kind: ErrorKind,
    pub message: String,
}

impl fmt::Display for SvaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "property line {}: {}", self.line, self.message)
    }
}

impl std::error::Error for SvaError {}

fn error(line: usize, kind: ErrorKind, message: impl Into<String>) -> SvaError {
    SvaError {
        line,
        kind,
        message: message.into(),
    }
}

impl fmt::Display for Item {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(label) = &self.label {
            write!(f, "{label}: ")?;
        }
        let directive = match self.directive {
            Directive::Assert => "assert",
            Directive::Assume => "assume",
            Directive::Cover => "cover",
        };
        write!(f, "{directive} property ({});", self.property)
    }
}

impl fmt::Display for Property {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let edge = match self.edge {
            Edge::Posedge => "posedge",
            Edge::Negedge => "negedge",
        };
        write!(f, "@({edge} {}) ", self.clock)?;
        if let Some(disable) = &self.disable {
            write!(f, "disable iff ({disable}) ")?;
        }
        match &self.body {
            Body::Sequence(sequence) => write!(f, "{sequence}"),
            Body::Implication {
                antecedent,
                overlapping,
                consequent,
            } => {
                let arrow = if *overlapping { "|->" } else { "|=>" };
                write!(f, "{antecedent} {arrow} {consequent}")
            }
            Body::Composed(property) => write!(f, "{property}"),
        }
    }
}

impl fmt::Display for Sequence {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (position, term) in self.terms.iter().enumerate() {
            if position > 0 {
                write!(f, " {} ", term.delay)?;
            } else if term.delay.max != Some(0) {
                write!(f, "{} ", term.delay)?;
            }
            write!(f, "{}", term.expr)?;
            if term.repetition != Repetition::ONCE {
                write!(f, "{}", term.repetition)?;
            }
        }
        Ok(())
    }
}

impl fmt::Display for Delay {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.max {
            Some(max) if max == self.min => write!(f, "##{max}"),
            Some(max) => write!(f, "##[{}:{max}]", self.min),
            None => write!(f, "##[{}:$]", self.min),
        }
    }
}

impl fmt::Display for Repetition {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let marker = self.kind.marker();
        match self.max {
            Some(max) if max == self.min => write!(f, "[{marker}{max}]"),
            Some(max) => write!(f, "[{marker}{}:{max}]", self.min),
            None => write!(f, "[{marker}{}:$]", self.min),
        }
    }
}

impl Expr {
    /// Writes the expression with the parentheses it needs where an operator
    /// of at least `precedence` is expected, and no others, so that what is
    /// printed nests no deeper than what was read.
    fn write(&self, f: &mut fmt::Formatter<'_>, precedence: u8) -> fmt::Result {
        const UNARY: u8 = 8;
        match &self.kind {
            ExprKind::Net { name, select } => match select {
                None => write!(f, "{name}"),
                Some(Select::Bit(index)) => write!(f, "{name}[{index}]"),
                Some(Select::Part(left, right)) => write!(f, "{name}[{left}:{right}]"),
            },
            ExprKind::Const(bits) => {
                // Hexadecimal without leading zeros: never much longer than
                // any other spelling of a wide constant.
                let digits: String = bits
                    .rchunks(4)
                    .rev()
                    .map(|chunk| {
                        let value = chunk.iter().fold(0, |v, &bit| v * 2 + u32::from(bit));
                        char::from_digit(value, 16).unwrap_or('0')
                    })
                    .collect();
                let digits = digits.trim_start_matches('0');
                let digits = if digits.is_empty() { "0" } else { digits };
                write!(f, "{}'h{digits}", bits.len())
            }
            ExprKind::LogicalNot(operand) => {
                write!(f, "!")?;
                operand.write(f, UNARY)
            }
            ExprKind::BitNot(operand) => {
                write!(f, "~")?;
                operand.write(f, UNARY)
            }
            ExprKind::Binary(op, left, right) => {
                let own = op.precedence();
                if own < precedence {
                    write!(f, "(")?;
                }
                left.write(f, own)?;
                write!(f, " {} ", op.symbol())?;
                // Operators associate to the left.
                right.write(f, own + 1)?;
                if own < precedence {
                    write!(f, ")")?;
                }
                Ok(())
            }
            ExprKind::Past(operand, ticks) => {
                write!(f, "$past(")?;
                operand.write(f, 0)?;
                if let Some(ticks) = ticks {
                    write!(f, ", {ticks}")?;
                }
                write!(f, ")")
            }
            ExprKind::Rose(operand) => call(f, "$rose", operand),
            ExprKind::Fell(operand) => call(f, "$fell", operand),
            ExprKind::Stable(operand) => call(f, "$stable", operand),
            ExprKind::Changed(operand) => call(f, "$changed", operand),
            ExprKind::OneHot(operand) => call(f, "$onehot", operand),
            ExprKind::OneHot0(operand) => call(f, "$onehot0", operand),
            ExprKind::CountOnes(operand) => call(f, "$countones", operand),
        }
    }
}

/// A system function with one argument, without a second one.
fn call(f: &mut fmt::Formatter<'_>, name: &str, operand: &Expr) -> fmt::Result {
    write!(f, "{name}(")?;
    operand.write(f, 0)?;
    write!(f, ")")
}

impl fmt::Display for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write(f, 0)
    }
}
