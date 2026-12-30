// The netlist of `retime_bwd_gold.v` with its second register moved
// backward across the AND: a register before a gate of two inputs becomes
// one before each of them, after Leiserson and Saxe, *Retiming Synchronous
// Circuitry* (Journal of Algorithms, 1991). The register `t1` holds `s1` and
// the register `ty` holds `y`, each while `en` is high, and `both` is their
// AND. The pair is equivalent, and no register of one side holds what a
// register of the other does: the equality the proof needs is between the
// register `s2` of the reference and the net `both` here. In cells of the
// gold library.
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
    wire       s1, next_s1, t1, next_t1, ty, next_ty, both, load, next_o;
    wire [2:0] carry;
    wire [4:0] nxt;

    MUX2 u_s1 (.A(s1), .B(x), .S(en), .Y(next_s1));
    DFFR s1_reg (.D(next_s1), .CK(clk), .RN(rst_n), .Q(s1));
    MUX2 u_t1 (.A(t1), .B(s1), .S(en), .Y(next_t1));
    DFFR t1_reg (.D(next_t1), .CK(clk), .RN(rst_n), .Q(t1));
    MUX2 u_ty (.A(ty), .B(y), .S(en), .Y(next_ty));
    DFFR ty_reg (.D(next_ty), .CK(clk), .RN(rst_n), .Q(ty));

    AND2 u_both (.A(t1), .B(ty), .Y(both));
    AND2 u_load (.A(go), .B(both), .Y(load));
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
