// A two-bit counter and a register on the falling edge of `clk`, each held
// while its enable is low: the counter loads while `en` is high, and the
// register while `en` and the low bit of the counter are high. The reset
// clears both. The enable multiplexers are the reference for the clock-gated
// `enable_fall_gate.v` and `enable_fall_icg.v`. The flip-flops are the
// falling-edge cells `dfqn` of `clock_gate_cells.lib`.
module enable_fall (
    input  wire       clk,
    input  wire       rst_n,
    input  wire       en,
    input  wire       d,
    output wire [1:0] count,
    output wire       held
);
    wire load, up0, up1, next0, next1, next_held;

    AND2 u_load (.A(en), .B(count[0]), .Y(load));
    INV u_up0 (.A(count[0]), .Y(up0));
    XOR2 u_up1 (.A(count[1]), .B(count[0]), .Y(up1));
    MUX2 u_n0 (.A(count[0]), .B(up0), .S(en), .Y(next0));
    MUX2 u_n1 (.A(count[1]), .B(up1), .S(en), .Y(next1));
    MUX2 u_nh (.A(held), .B(d), .S(load), .Y(next_held));

    dfqn r0 (.D(next0), .CP(clk), .CDN(rst_n), .Q(count[0]));
    dfqn r1 (.D(next1), .CP(clk), .CDN(rst_n), .Q(count[1]));
    dfqn h (.D(next_held), .CP(clk), .CDN(rst_n), .Q(held));
endmodule
