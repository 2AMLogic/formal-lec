// A two-bit enabled shift register with an asynchronous clear, kept as a
// hierarchy of three modules: `shift` holds two instances of `stage`, and
// each of those holds a `bit_cell`, in cells of the gold library. The clock
// and the reset reach the flip-flop through two levels of ports.
//
// `u0` is connected by name and leaves `nq` unconnected, written with empty
// brackets; `u1` is connected by position, in the order of the port list of
// `stage`, with an empty term for `nq`.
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

// One stage: the register of `bit_cell`, clocked and reset from above.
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

// One bit: the register holds its value unless the enable is set.
module bit_cell (
    input  wire clk,
    input  wire rst_n,
    input  wire en,
    input  wire d,
    output wire q
);
    wire nq, nxt;

    MUX2 m (.A(q), .B(d), .S(en), .Y(nxt));
    DFFR r (.D(nxt), .CK(clk), .RN(rst_n), .Q(q), .QN(nq));
endmodule
