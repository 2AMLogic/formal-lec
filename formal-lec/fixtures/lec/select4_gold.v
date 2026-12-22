// A 4-bit selector with a parity and an activity flag, in cells of the gold
// library.
module select4 (
    input  wire [3:0] a,
    input  wire [3:0] b,
    input  wire       s,
    output wire [3:0] y,
    output wire       par,
    output wire       any
);
    wire [1:0] t;
    wire [1:0] o;

    MUX2 u_m0 (.A(a[0]), .B(b[0]), .S(s), .Y(y[0]));
    MUX2 u_m1 (.A(a[1]), .B(b[1]), .S(s), .Y(y[1]));
    MUX2 u_m2 (.A(a[2]), .B(b[2]), .S(s), .Y(y[2]));
    MUX2 u_m3 (.A(a[3]), .B(b[3]), .S(s), .Y(y[3]));

    XOR2 u_x0 (.A(y[0]), .B(y[1]), .Y(t[0]));
    XOR2 u_x1 (.A(y[2]), .B(y[3]), .Y(t[1]));
    XOR2 u_x2 (.A(t[0]), .B(t[1]), .Y(par));

    OR2 u_o0 (.A(y[0]), .B(y[1]), .Y(o[0]));
    OR2 u_o1 (.A(y[2]), .B(y[3]), .Y(o[1]));
    OR2 u_o2 (.A(o[0]), .B(o[1]), .Y(any));
endmodule
