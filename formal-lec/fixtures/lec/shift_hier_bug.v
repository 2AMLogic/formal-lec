// `shift_hier.v` with a fault two levels down: in `bit_cell`, the register
// takes its data whatever the enable, so the shift register loads on every
// cycle. A checker that reads only the top module sees nothing of it.
module shift (
    input  wire       clk,
    input  wire       rst_n,
    input  wire       en,
    input  wire       d,
    output wire [1:0] q,
    output wire       both
);
    wire [1:0] s;

    stage u0 (.clk(clk), .rst_n(rst_n), .en(en), .d(d), .q(s[0]), .nq());
    stage u1 (clk, rst_n, en, s[0], s[1], );

    assign q[0] = s[0];
    assign q[1] = s[1];
    AND2 u_both (.A(s[0]), .B(s[1]), .Y(both));
endmodule

module stage (
    input  wire clk,
    input  wire rst_n,
    input  wire en,
    input  wire d,
    output wire q,
    output wire nq
);
    wire nq_i;

    bit_cell c (clk, rst_n, en, d, q);
    INV i (.A(q), .Y(nq_i));
    assign nq = nq_i;
endmodule

module bit_cell (
    input  wire clk,
    input  wire rst_n,
    input  wire en,
    input  wire d,
    output wire q
);
    wire nq;

    DFFR r (.D(d), .CK(clk), .RN(rst_n), .Q(q), .QN(nq));
endmodule
