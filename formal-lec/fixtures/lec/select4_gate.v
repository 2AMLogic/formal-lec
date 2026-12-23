// The 4-bit selector in cells of the gate library: each multiplexer is three
// NANDs, the parity runs through XNORs, and the activity flag is a NAND of
// NORs.
module select4 (
    input  wire [3:0] a,
    input  wire [3:0] b,
    input  wire       s,
    output wire [3:0] y,
    output wire       par,
    output wire       any
);
    wire       sn;
    wire [3:0] na;
    wire [3:0] nb;
    wire [1:0] n;
    wire [1:0] q;

    inv1 u_sn (.I(s), .ZN(sn));
    nd2 u_ma0 (.A1(a[0]), .A2(sn), .ZN(na[0]));
    nd2 u_mb0 (.A1(b[0]), .A2(s), .ZN(nb[0]));
    nd2 u_y0 (.A1(na[0]), .A2(nb[0]), .ZN(y[0]));
    nd2 u_ma1 (.A1(a[1]), .A2(sn), .ZN(na[1]));
    nd2 u_mb1 (.A1(b[1]), .A2(s), .ZN(nb[1]));
    nd2 u_y1 (.A1(na[1]), .A2(nb[1]), .ZN(y[1]));
    nd2 u_ma2 (.A1(a[2]), .A2(sn), .ZN(na[2]));
    nd2 u_mb2 (.A1(b[2]), .A2(s), .ZN(nb[2]));
    nd2 u_y2 (.A1(na[2]), .A2(nb[2]), .ZN(y[2]));
    nd2 u_ma3 (.A1(a[3]), .A2(sn), .ZN(na[3]));
    nd2 u_mb3 (.A1(b[3]), .A2(s), .ZN(nb[3]));
    nd2 u_y3 (.A1(na[3]), .A2(nb[3]), .ZN(y[3]));

    xn2 u_x0 (.A1(y[0]), .A2(y[1]), .ZN(n[0]));
    xn2 u_x1 (.A1(y[2]), .A2(y[3]), .ZN(n[1]));
    xr2 u_x2 (.A1(n[0]), .A2(n[1]), .Z(par));

    nr2 u_o0 (.A1(y[0]), .A2(y[1]), .ZN(q[0]));
    nr2 u_o1 (.A1(y[2]), .A2(y[3]), .ZN(q[1]));
    nd2 u_o2 (.A1(q[0]), .A2(q[1]), .ZN(any));
endmodule
