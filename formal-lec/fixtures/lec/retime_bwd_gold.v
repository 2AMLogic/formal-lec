// The reference of a backward-retimed pair: a two-stage pipeline. The
// register `s1` holds `x` while `en` is high, and the register `s2` holds
// `s1 & y`: the AND is before `s2` here and after registers in
// `retime_bwd_gate.v`. The output register `o` toggles when `go` and `s2`
// are high. A free-running counter is the second output, so that no state
// the step starts from repeats too soon. In cells of the gold library.
module retime_bwd (
    input  wire       clk,
    input  wire       rst_n,
    input  wire       en,
    input  wire       go,
    input  wire       x,
    input  wire       y,
    output wire       o,
    output wire [4:0] count
);
    wire       s1, next_s1, prod, s2, next_s2, load, next_o;
    wire [2:0] carry;
    wire [4:0] nxt;

    MUX2 u_s1 (.A(s1), .B(x), .S(en), .Y(next_s1));
    DFFR s1_reg (.D(next_s1), .CK(clk), .RN(rst_n), .Q(s1));
    AND2 u_prod (.A(s1), .B(y), .Y(prod));
    MUX2 u_s2 (.A(s2), .B(prod), .S(en), .Y(next_s2));
    DFFR s2_reg (.D(next_s2), .CK(clk), .RN(rst_n), .Q(s2));

    AND2 u_load (.A(go), .B(s2), .Y(load));
    XOR2 u_o (.A(o), .B(load), .Y(next_o));
    DFFR o_reg (.D(next_o), .CK(clk), .RN(rst_n), .Q(o));

    INV  u_n0 (.A(count[0]), .Y(nxt[0]));
    AND2 u_c0 (.A(count[1]), .B(count[0]), .Y(carry[0]));
    XOR2 u_n1 (.A(count[1]), .B(count[0]), .Y(nxt[1]));
    XOR2 u_n2 (.A(count[2]), .B(carry[0]), .Y(nxt[2]));
    AND2 u_c1 (.A(count[2]), .B(carry[0]), .Y(carry[1]));
    XOR2 u_n3 (.A(count[3]), .B(carry[1]), .Y(nxt[3]));
    AND2 u_c2 (.A(count[3]), .B(carry[1]), .Y(carry[2]));
    XOR2 u_n4 (.A(count[4]), .B(carry[2]), .Y(nxt[4]));

    DFFR count_reg_0 (.D(nxt[0]), .CK(clk), .RN(rst_n), .Q(count[0]));
    DFFR count_reg_1 (.D(nxt[1]), .CK(clk), .RN(rst_n), .Q(count[1]));
    DFFR count_reg_2 (.D(nxt[2]), .CK(clk), .RN(rst_n), .Q(count[2]));
    DFFR count_reg_3 (.D(nxt[3]), .CK(clk), .RN(rst_n), .Q(count[3]));
    DFFR count_reg_4 (.D(nxt[4]), .CK(clk), .RN(rst_n), .Q(count[4]));
endmodule
