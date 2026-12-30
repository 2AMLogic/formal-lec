// The netlist of `retime_fwd_gold.v` with its two registers moved forward
// across the AND: one enabled register holds `x & y`, and the toggle reads
// it. Forward retiming merges the two registers into one and leaves the AND
// before it, after Leiserson and Saxe, *Retiming Synchronous Circuitry*
// (Journal of Algorithms, 1991). The pair is equivalent, and no register of
// one side holds what a register of the other does: the equality the proof
// needs is between the net `both` of the reference, `ra & rb`, and the
// register `rp` here. In cells of the gold library.
module retime_fwd (
    input  wire       clk,
    input  wire       rst_n,
    input  wire       en,
    input  wire       go,
    input  wire       x,
    input  wire       y,
    output wire       o,
    output wire [4:0] count
);
    wire       both, rp, next_p, load, next_o;
    wire [2:0] carry;
    wire [4:0] nxt;

    AND2 u_both (.A(x), .B(y), .Y(both));
    MUX2 u_p (.A(rp), .B(both), .S(en), .Y(next_p));
    DFFR rp_reg (.D(next_p), .CK(clk), .RN(rst_n), .Q(rp));

    AND2 u_load (.A(go), .B(rp), .Y(load));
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
