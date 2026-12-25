// The toggle of `toggle_gold.v` held complemented: the reset sets it, and
// `tick` reads its complement. A toggle flips the same way whichever value
// it holds, so its next value is the same function of `en`. The state in
// which the two toggles of the pair hold the same value is on no trace from
// reset. From it, with `en` low, the outputs agree for as long as the
// free-running counters are left to run, so plain induction cannot rule it
// out at any small depth. The cell DFFS is in the library of the tests,
// beside the cells of `gold_cells.lib`.
module toggle (
    input  wire       clk,
    input  wire       rst_n,
    input  wire       en,
    output wire       tick,
    output wire [3:0] phase
);
    wire       tb;
    wire       nt;
    wire       flip;
    wire [3:0] nxt;
    wire [1:0] carry;

    XOR2 u_flip (.A(tb), .B(en), .Y(flip));
    DFFS toggle_reg (.D(flip), .CK(clk), .SN(rst_n), .Q(tb));
    INV  u_nt (.A(tb), .Y(nt));
    AND2 u_tick (.A(en), .B(nt), .Y(tick));

    NAND2 u_n0 (.A(phase[0]), .B(phase[0]), .Y(nxt[0]));
    AND2  u_c0 (.A(phase[1]), .B(phase[0]), .Y(carry[0]));
    XOR2  u_n1 (.A(phase[1]), .B(phase[0]), .Y(nxt[1]));
    XOR2  u_n2 (.A(phase[2]), .B(carry[0]), .Y(nxt[2]));
    AND2  u_c1 (.A(phase[2]), .B(carry[0]), .Y(carry[1]));
    XOR2  u_n3 (.A(phase[3]), .B(carry[1]), .Y(nxt[3]));

    DFFR phase_reg_0 (.D(nxt[0]), .CK(clk), .RN(rst_n), .Q(phase[0]));
    DFFR phase_reg_1 (.D(nxt[1]), .CK(clk), .RN(rst_n), .Q(phase[1]));
    DFFR phase_reg_2 (.D(nxt[2]), .CK(clk), .RN(rst_n), .Q(phase[2]));
    DFFR phase_reg_3 (.D(nxt[3]), .CK(clk), .RN(rst_n), .Q(phase[3]));
endmodule
