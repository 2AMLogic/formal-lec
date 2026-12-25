// A toggle that flips while `en` is high and is cleared by the reset, and a
// free-running counter that drives nothing but its own output. `tick` is
// high when the toggle is high and `en` is.
module toggle (
    input  wire       clk,
    input  wire       rst_n,
    input  wire       en,
    output wire       tick,
    output wire [3:0] phase
);
    wire       t;
    wire       flip;
    wire [3:0] nxt;
    wire [1:0] carry;

    XOR2 u_flip (.A(t), .B(en), .Y(flip));
    DFFR toggle_reg (.D(flip), .CK(clk), .RN(rst_n), .Q(t));
    AND2 u_tick (.A(en), .B(t), .Y(tick));

    INV  u_n0 (.A(phase[0]), .Y(nxt[0]));
    AND2 u_c0 (.A(phase[1]), .B(phase[0]), .Y(carry[0]));
    XOR2 u_n1 (.A(phase[1]), .B(phase[0]), .Y(nxt[1]));
    XOR2 u_n2 (.A(phase[2]), .B(carry[0]), .Y(nxt[2]));
    AND2 u_c1 (.A(phase[2]), .B(carry[0]), .Y(carry[1]));
    XOR2 u_n3 (.A(phase[3]), .B(carry[1]), .Y(nxt[3]));

    DFFR phase_reg_0 (.D(nxt[0]), .CK(clk), .RN(rst_n), .Q(phase[0]));
    DFFR phase_reg_1 (.D(nxt[1]), .CK(clk), .RN(rst_n), .Q(phase[1]));
    DFFR phase_reg_2 (.D(nxt[2]), .CK(clk), .RN(rst_n), .Q(phase[2]));
    DFFR phase_reg_3 (.D(nxt[3]), .CK(clk), .RN(rst_n), .Q(phase[3]));
endmodule
