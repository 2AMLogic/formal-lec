// The netlist of `enable_gold.v` with its enable multiplexers replaced by
// clock gates. Each enable is held in a latch transparent while the clock
// is low, and the clock is ANDed with the latch output, so a register takes
// an edge in a cycle exactly when its enable was true. One gate serves the
// counter and another the register, whose enable `load` depends on a
// register value. The gates are made of separate cells: a latch and an AND.
// The cells are those of `gate_cells.lib`, `gold_cells.lib` and
// `clock_gate_cells.lib`.
module enable (
    input  wire       clk,
    input  wire       rst_n,
    input  wire       en,
    input  wire [1:0] d,
    output wire [3:0] count,
    output wire [1:0] held,
    output wire       odd
);
    wire       nclk, load, en_q, load_q, count_clk, held_clk;
    wire [3:0] up;
    wire [2:0] carry;

    INV u_nclk (.A(clk), .Y(nclk));
    an2 u_load (.A1(en), .A2(count[0]), .Z(load));
    assign odd = count[3] ^ held[1];

    latq u_en (.D(en), .E(nclk), .Q(en_q));
    an2 u_count_gate (.A1(clk), .A2(en_q), .Z(count_clk));
    latq u_hold (.D(load), .E(nclk), .Q(load_q));
    an2 u_held_gate (.A1(clk), .A2(load_q), .Z(held_clk));

    XOR2 u_up0 (.A(count[0]), .B(1'b1), .Y(up[0]));
    AND2 u_c0 (.A(count[0]), .B(1'b1), .Y(carry[0]));
    XOR2 u_up1 (.A(count[1]), .B(carry[0]), .Y(up[1]));
    AND2 u_c1 (.A(count[1]), .B(carry[0]), .Y(carry[1]));
    XOR2 u_up2 (.A(count[2]), .B(carry[1]), .Y(up[2]));
    AND2 u_c2 (.A(count[2]), .B(carry[1]), .Y(carry[2]));
    XOR2 u_up3 (.A(count[3]), .B(carry[2]), .Y(up[3]));

    dfqr r0 (.D(up[0]), .CP(count_clk), .CDN(rst_n), .Q(count[0]));
    dfqr r1 (.D(up[1]), .CP(count_clk), .CDN(rst_n), .Q(count[1]));
    dfqr r2 (.D(up[2]), .CP(count_clk), .CDN(rst_n), .Q(count[2]));
    dfqr r3 (.D(up[3]), .CP(count_clk), .CDN(rst_n), .Q(count[3]));
    dfqr h0 (.D(d[0]), .CP(held_clk), .CDN(rst_n), .Q(held[0]));
    dfqr h1 (.D(d[1]), .CP(held_clk), .CDN(rst_n), .Q(held[1]));
endmodule
