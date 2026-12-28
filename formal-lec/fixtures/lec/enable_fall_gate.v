// The netlist of `enable_fall_gold.v` with its enable multiplexers replaced
// by clock gates for the falling edge, the mirror of the rising-edge gates
// of `enable_gate.v`: each enable is held in a latch transparent while the
// clock is high, and the flip-flops are clocked by the clock OR the
// complement of the latch output. The gates are made of separate cells of
// `gate_cells.lib` and `gold_cells.lib`, and the flip-flops are falling-edge
// cells, as in the reference.
module enable_fall (
    input  wire       clk,
    input  wire       rst_n,
    input  wire       en,
    input  wire       d,
    output wire [1:0] count,
    output wire       held
);
    wire load, en_q, load_q, n_en_q, n_load_q, n_count_clk, n_held_clk;
    wire count_clk, held_clk;
    wire up0, up1;

    an2 u_load (.A1(en), .A2(count[0]), .Z(load));

    latq u_en (.D(en), .E(clk), .Q(en_q));
    inv1 u_nen (.I(en_q), .ZN(n_en_q));
    nr2 u_ncount (.A1(clk), .A2(n_en_q), .ZN(n_count_clk));
    inv1 u_count (.I(n_count_clk), .ZN(count_clk));
    latq u_hold (.D(load), .E(clk), .Q(load_q));
    inv1 u_nload (.I(load_q), .ZN(n_load_q));
    nr2 u_nheld (.A1(clk), .A2(n_load_q), .ZN(n_held_clk));
    inv1 u_held (.I(n_held_clk), .ZN(held_clk));

    INV u_up0 (.A(count[0]), .Y(up0));
    XOR2 u_up1 (.A(count[1]), .B(count[0]), .Y(up1));

    dfqn r0 (.D(up0), .CP(count_clk), .CDN(rst_n), .Q(count[0]));
    dfqn r1 (.D(up1), .CP(count_clk), .CDN(rst_n), .Q(count[1]));
    dfqn h (.D(d), .CP(held_clk), .CDN(rst_n), .Q(held));
endmodule
