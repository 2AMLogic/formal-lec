// Named pin connections to library cells, with a plain port list whose
// directions follow in the body: single nets, bit and slice selects, and
// concatenations.
module mapped_full_adder (a, b, cin, sum, cout);
    input  [3:0] a;
    input  [3:0] b;
    input        cin;
    output [3:0] sum;
    output       cout;

    wire [3:0] p;
    wire [4:0] c;
    wire       cin_n;
    wire [1:0] carry_lo;
    wire       carry_hi;

    XOR2 x0 (.A(a[0]), .B(b[0]), .Y(p[0]));
    XOR2 x1 (.A(a[1]), .B(b[1]), .Y(p[1]));
    XOR2 x2 (.A(a[2]), .B(b[2]), .Y(p[2]));
    XOR2 x3 (.A(a[3]), .B(b[3]), .Y(p[3]));

    INV u_cin (.A(cin), .Y(cin_n));
    BUFX u_buf (.A(cin), .Y(c[0]));

    AND2 g0 (.A(a[0]), .B(b[0]), .Y(carry_lo[1]));
    OR2  o0 (.A(a[0]), .B(b[0]), .Y(carry_lo[0]));
    AOI21 a0 (.A0(p[1]), .A1(c[1]), .B0(carry_lo[1]), .Y(c[2]));
    AOI21 a1 (.A0(p[2]), .A1(c[2]), .B0(carry_hi), .Y(c[3]));
    AOI21 a2 (.A0(p[3]), .A1(c[3]), .B0(a[3]), .Y(c[4]));

    XOR3 s0 (.A(p[0]), .B(b[0]), .C(cin), .Y(sum[0]));
    XOR3 s1 (.A(p[1]), .B(a[1]), .C(c[1]), .Y(sum[1]));
    BUFX  s2 (.A(p[2]), .Y(sum[2]));
    BUFX  s3 (.A(p[3]), .Y(sum[3]));

    assign c[1]   = carry_lo[0];
    assign carry_hi = a[2];
    assign cout   = c[4];
endmodule

module bus_pins (
    input  wire [7:0] d,
    input  wire [1:0] s,
    output wire [7:0] q,
    output wire [3:0] t
);
    wire [3:0] sel;

    INV u_sel (.A({s, s}), .Y(sel));
    BUFX u_lo (.A(d[3:0]), .Y(q[3:0]));
    BUFX u_hi (.A(d[7:4]), .Y({q[4], q[5], q[6], q[7]}));
    NAND4 u_t  (.A({d[0], d[2]}), .B(sel[3:2]), .Y({t[1], t[0]}), .C(sel[1:0]), .D({d[1], d[3]}));
    assign t[3:2] = sel[3:2];
endmodule
