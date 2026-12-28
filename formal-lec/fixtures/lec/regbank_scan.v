// The register bank after scan insertion, in cells of the gate library. The
// registers keep their names, and a multiplexer before each of them selects
// its functional next value or the scan chain: `scan_in` feeds the first
// register, and each register feeds the next. The chain is selected when
// `scan_en` is high; the last register drives `scan_out`.
module regbank (
    input  wire       clk,
    input  wire       rst_n,
    input  wire       en,
    input  wire [3:0] d,
    input  wire       scan_en,
    input  wire       scan_in,
    output wire [3:0] q,
    output wire       scan_out
);
    wire [3:0] nxt;
    wire [3:0] scan_d;

    mx2 u_n0 (.I0(q[0]), .I1(d[0]), .S(en), .Z(nxt[0]));
    mx2 u_n1 (.I0(q[1]), .I1(d[1]), .S(en), .Z(nxt[1]));
    mx2 u_n2 (.I0(q[2]), .I1(d[2]), .S(en), .Z(nxt[2]));
    mx2 u_n3 (.I0(q[3]), .I1(d[3]), .S(en), .Z(nxt[3]));

    mx2 u_s0 (.I0(nxt[0]), .I1(scan_in), .S(scan_en), .Z(scan_d[0]));
    mx2 u_s1 (.I0(nxt[1]), .I1(q[0]), .S(scan_en), .Z(scan_d[1]));
    mx2 u_s2 (.I0(nxt[2]), .I1(q[1]), .S(scan_en), .Z(scan_d[2]));
    mx2 u_s3 (.I0(nxt[3]), .I1(q[2]), .S(scan_en), .Z(scan_d[3]));

    dfqr r0 (.D(scan_d[0]), .CP(clk), .CDN(rst_n), .Q(q[0]));
    dfqr r1 (.D(scan_d[1]), .CP(clk), .CDN(rst_n), .Q(q[1]));
    dfqr r2 (.D(scan_d[2]), .CP(clk), .CDN(rst_n), .Q(q[2]));
    dfqr r3 (.D(scan_d[3]), .CP(clk), .CDN(rst_n), .Q(q[3]));
    assign scan_out = q[3];
endmodule
