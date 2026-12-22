// Every built-in gate primitive of the structural grammar over scalar
// nets, with and without instance names.
module gate_kinds (
    input  wire a,
    input  wire b,
    input  wire c,
    output wire y_and,
    output wire y_or,
    output wire y_nand,
    output wire y_nor,
    output wire y_xor,
    output wire y_xnor,
    output wire y_not,
    output wire y_buf
);
    wire n_b;

    not        (n_b, b);
    and        (y_and, a, n_b, c);
    or   g_or  (y_or, a, b);
    nand       (y_nand, a, b);
    nor  g_nor (y_nor, a, b, c);
    xor        (y_xor, a, b);
    xnor       (y_xnor, a, b);
    not        (y_not, c);
    buf  g_buf (y_buf, n_b);
endmodule
