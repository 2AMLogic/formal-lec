// The 8-bit adder mapped to the gate library: propagate by XOR, and the
// carry as a NAND of NANDs.
(* top = 1 *) (* src = "adder8.v:3" *) module adder8 (
    (* bus *) input  wire [7:0] a,
    input  wire [7:0] b,
    input  wire       cin,
    output wire [7:0] sum,
    output wire       cout
);
    (* keep *) wire [7:0] p;
    wire [7:0] gn;
    wire [7:0] tn;
    wire [8:0] c;

    (* stage = (1 - 1) *) assign c[0] = cin;

    (* keep = 1'b1 *) xr2 u_p0 ((* lane = 0 *) .A1(a[0]), .A2(b[0]), .Z(p[0]));
    nd2 u_g0 (.A1(a[0]), .A2(b[0]), .ZN(gn[0]));
    nd2 u_t0 (.A1(p[0]), .A2(c[0]), .ZN(tn[0]));
    nd2 u_c0 (.A1(gn[0]), .A2(tn[0]), .ZN(c[1]));
    xr2 u_s0 (.A1(p[0]), .A2(c[0]), .Z(sum[0]));

    xr2 u_p1 (.A1(a[1]), .A2(b[1]), .Z(p[1]));
    nd2 u_g1 (.A1(a[1]), .A2(b[1]), .ZN(gn[1]));
    nd2 u_t1 (.A1(p[1]), .A2(c[1]), .ZN(tn[1]));
    nd2 u_c1 (.A1(gn[1]), .A2(tn[1]), .ZN(c[2]));
    xr2 u_s1 (.A1(p[1]), .A2(c[1]), .Z(sum[1]));

    xr2 u_p2 (.A1(a[2]), .A2(b[2]), .Z(p[2]));
    nd2 u_g2 (.A1(a[2]), .A2(b[2]), .ZN(gn[2]));
    nd2 u_t2 (.A1(p[2]), .A2(c[2]), .ZN(tn[2]));
    nd2 u_c2 (.A1(gn[2]), .A2(tn[2]), .ZN(c[3]));
    xr2 u_s2 (.A1(p[2]), .A2(c[2]), .Z(sum[2]));

    xr2 u_p3 (.A1(a[3]), .A2(b[3]), .Z(p[3]));
    nd2 u_g3 (.A1(a[3]), .A2(b[3]), .ZN(gn[3]));
    nd2 u_t3 (.A1(p[3]), .A2(c[3]), .ZN(tn[3]));
    nd2 u_c3 (.A1(gn[3]), .A2(tn[3]), .ZN(c[4]));
    xr2 u_s3 (.A1(p[3]), .A2(c[3]), .Z(sum[3]));

    xr2 u_p4 (.A1(a[4]), .A2(b[4]), .Z(p[4]));
    nd2 u_g4 (.A1(a[4]), .A2(b[4]), .ZN(gn[4]));
    nd2 u_t4 (.A1(p[4]), .A2(c[4]), .ZN(tn[4]));
    nd2 u_c4 (.A1(gn[4]), .A2(tn[4]), .ZN(c[5]));
    xr2 u_s4 (.A1(p[4]), .A2(c[4]), .Z(sum[4]));

    xr2 u_p5 (.A1(a[5]), .A2(b[5]), .Z(p[5]));
    nd2 u_g5 (.A1(a[5]), .A2(b[5]), .ZN(gn[5]));
    nd2 u_t5 (.A1(p[5]), .A2(c[5]), .ZN(tn[5]));
    nd2 u_c5 (.A1(gn[5]), .A2(tn[5]), .ZN(c[6]));
    xr2 u_s5 (.A1(p[5]), .A2(c[5]), .Z(sum[5]));

    xr2 u_p6 (.A1(a[6]), .A2(b[6]), .Z(p[6]));
    nd2 u_g6 (.A1(a[6]), .A2(b[6]), .ZN(gn[6]));
    nd2 u_t6 (.A1(p[6]), .A2(c[6]), .ZN(tn[6]));
    nd2 u_c6 (.A1(gn[6]), .A2(tn[6]), .ZN(c[7]));
    xr2 u_s6 (.A1(p[6]), .A2(c[6]), .Z(sum[6]));

    xr2 u_p7 (.A1(a[7]), .A2(b[7]), .Z(p[7]));
    nd2 u_g7 (.A1(a[7]), .A2(b[7]), .ZN(gn[7]));
    nd2 u_t7 (.A1(p[7]), .A2(c[7]), .ZN(tn[7]));
    nd2 u_c7 (.A1(gn[7]), .A2(tn[7]), .ZN(c[8]));
    xr2 u_s7 (.A1(p[7]), .A2(c[7]), .Z(sum[7]));
    assign cout = c[8];
endmodule
