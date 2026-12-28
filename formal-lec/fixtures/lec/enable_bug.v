// The netlist of `enable_gate.v` with a wrong enable term: the gate of the
// register `held` holds `en`, where the reference loads the register only
// while `en` and the low bit of the counter are high. With `en` high and the
// counter even, the register loads here and holds there. The two part in the
// second cycle after the reset, when the enable is high in the first.
module enable (
    input  wire       clk,
    input  wire       rst_n,
    input  wire       en,
    input  wire [1:0] d,
    output wire [3:0] count,
    output wire [1:0] held,
    output wire       odd
);
    wire       nclk, en_q, load_q, count_clk, held_clk;
    wire [3:0] up;
    wire [2:0] carry;

    INV u_nclk (.A(clk), .Y(nclk));
    assign odd = count[3] ^ held[1];

    latq u_en (.D(en), .E(nclk), .Q(en_q));
    an2 u_count_gate (.A1(clk), .A2(en_q), .Z(count_clk));
    latq u_hold (.D(en), .E(nclk), .Q(load_q));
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
