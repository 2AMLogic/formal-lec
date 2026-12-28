// A four-bit counter and a two-bit register, each held while its enable is
// low: the counter loads while `en` is high, and the register while `en` and
// the low bit of the counter are high. The reset clears both. The enable
// multiplexers here are the reference for the clock-gated netlists
// `enable_gate.v`, `enable_icg.v` and `enable_bug.v`, which hold the same
// registers behind gated clocks.
module enable (
    input  wire       clk,
    input  wire       rst_n,
    input  wire       en,
    input  wire [1:0] d,
    output wire [3:0] count,
    output wire [1:0] held,
    output wire       odd
);
    wire       load;
    wire [3:0] up;
    wire [3:0] next_count;
    wire [2:0] carry;
    wire [1:0] next_held;

    AND2 u_load (.A(en), .B(count[0]), .Y(load));
    assign odd = count[3] ^ held[1];

    XOR2 u_up0 (.A(count[0]), .B(1'b1), .Y(up[0]));
    AND2 u_c0 (.A(count[0]), .B(1'b1), .Y(carry[0]));
    XOR2 u_up1 (.A(count[1]), .B(carry[0]), .Y(up[1]));
    AND2 u_c1 (.A(count[1]), .B(carry[0]), .Y(carry[1]));
    XOR2 u_up2 (.A(count[2]), .B(carry[1]), .Y(up[2]));
    AND2 u_c2 (.A(count[2]), .B(carry[1]), .Y(carry[2]));
    XOR2 u_up3 (.A(count[3]), .B(carry[2]), .Y(up[3]));

    MUX2 u_n0 (.A(count[0]), .B(up[0]), .S(en), .Y(next_count[0]));
    MUX2 u_n1 (.A(count[1]), .B(up[1]), .S(en), .Y(next_count[1]));
    MUX2 u_n2 (.A(count[2]), .B(up[2]), .S(en), .Y(next_count[2]));
    MUX2 u_n3 (.A(count[3]), .B(up[3]), .S(en), .Y(next_count[3]));
    MUX2 u_h0 (.A(held[0]), .B(d[0]), .S(load), .Y(next_held[0]));
    MUX2 u_h1 (.A(held[1]), .B(d[1]), .S(load), .Y(next_held[1]));

    DFFR r0 (.D(next_count[0]), .CK(clk), .RN(rst_n), .Q(count[0]));
    DFFR r1 (.D(next_count[1]), .CK(clk), .RN(rst_n), .Q(count[1]));
    DFFR r2 (.D(next_count[2]), .CK(clk), .RN(rst_n), .Q(count[2]));
    DFFR r3 (.D(next_count[3]), .CK(clk), .RN(rst_n), .Q(count[3]));
    DFFR h0 (.D(next_held[0]), .CK(clk), .RN(rst_n), .Q(held[0]));
    DFFR h1 (.D(next_held[1]), .CK(clk), .RN(rst_n), .Q(held[1]));
endmodule
