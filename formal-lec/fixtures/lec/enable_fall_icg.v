// The netlist of `enable_fall_gate.v` with each clock gate as one library
// cell, `icgn` of `clock_gate_cells.lib`, which holds the latch group
// transparent while the clock is high and ORs the clock with the complement
// of its output, as the separate cells do.
module enable_fall (
    input  wire       clk,
    input  wire       rst_n,
    input  wire       en,
    input  wire       d,
    output wire [1:0] count,
    output wire       held
);
    wire load, count_clk, held_clk;
    wire up0, up1;

    an2 u_load (.A1(en), .A2(count[0]), .Z(load));
    icgn u_count_gate (.E(en), .CLK(clk), .GCK(count_clk));
    icgn u_held_gate (.E(load), .CLK(clk), .GCK(held_clk));

    INV u_up0 (.A(count[0]), .Y(up0));
    XOR2 u_up1 (.A(count[1]), .B(count[0]), .Y(up1));

    dfqn r0 (.D(up0), .CP(count_clk), .CDN(rst_n), .Q(count[0]));
    dfqn r1 (.D(up1), .CP(count_clk), .CDN(rst_n), .Q(count[1]));
    dfqn h (.D(d), .CP(held_clk), .CDN(rst_n), .Q(held));
endmodule
