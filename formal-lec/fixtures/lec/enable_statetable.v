// The netlist of `enable_icg.v` with the clock gates of
// `clock_gate_statetable.lib`, which are described by a `statetable`. The
// test enable of the second gate is tied low.
module enable (
    input  wire       clk,
    input  wire       rst_n,
    input  wire       en,
    input  wire [1:0] d,
    output wire [3:0] count,
    output wire [1:0] held,
    output wire       odd
);
    wire       load, count_clk, held_clk;
    wire [3:0] up;
    wire [2:0] carry;

    an2 u_load (.A1(en), .A2(count[0]), .Z(load));
    assign odd = count[3] ^ held[1];

    cg_plain u_count_gate (.EN(en), .CK(clk), .GCK(count_clk));
    cg_test u_held_gate (.EN(load), .TE(1'b0), .CK(clk), .GCK(held_clk));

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
