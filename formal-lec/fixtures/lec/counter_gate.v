// The counter in cells of the gate library. The toggle chain alternates
// NANDs with NORs over the complemented state outputs, and the next state
// of each bit is a multiplexer or an XNOR.
module counter (
    input  wire       clk,
    input  wire       rst_n,
    input  wire       en,
    output wire [3:0] count,
    output wire       wrap
);
    wire       c1n;
    wire       t2;
    wire       c3n;
    wire [3:0] qn;
    wire [3:0] nxt;

    nd2 u_c1 (.A1(en), .A2(count[0]), .ZN(c1n));
    nr2 u_c2 (.A1(c1n), .A2(qn[1]), .ZN(t2));
    nd2 u_c3 (.A1(t2), .A2(count[2]), .ZN(c3n));
    nr2 u_wrap (.A1(c3n), .A2(qn[3]), .ZN(wrap));

    mx2 u_n0 (.I0(count[0]), .I1(qn[0]), .S(en), .Z(nxt[0]));
    xn2 u_n1 (.A1(count[1]), .A2(c1n), .ZN(nxt[1]));
    mx2 u_n2 (.I0(count[2]), .I1(qn[2]), .S(t2), .Z(nxt[2]));
    xn2 u_n3 (.A1(count[3]), .A2(c3n), .ZN(nxt[3]));

    dfqr count_reg_0 (.D(nxt[0]), .CP(clk), .CDN(rst_n), .Q(count[0]), .QN(qn[0]));
    dfqr count_reg_1 (.D(nxt[1]), .CP(clk), .CDN(rst_n), .Q(count[1]), .QN(qn[1]));
    dfqr count_reg_2 (.D(nxt[2]), .CP(clk), .CDN(rst_n), .Q(count[2]), .QN(qn[2]));
    dfqr count_reg_3 (.D(nxt[3]), .CP(clk), .CDN(rst_n), .Q(count[3]), .QN(qn[3]));
endmodule
