// The counter of `mark_gold.v`, with its flag set by the other level of
// `en`: it stays set once the count has been 15 while `en` was low. The two
// flags agree from reset up to cycle 16 on every trace, and no whole trace
// that holds `en` high after the reset makes them agree throughout. The
// flag drives no output, so the pair is equivalent.
module mark (
    input  wire       clk,
    input  wire       rst_n,
    input  wire       en,
    output wire [3:0] count
);
    wire [3:0] nxt;
    wire [2:0] carry;
    wire       nen, low, high, all, set;
    wire       flag, fnext, marked;

    XOR2 u_n0 (.A(count[0]), .B(en), .Y(nxt[0]));
    AND2 u_c0 (.A(count[0]), .B(en), .Y(carry[0]));
    XOR2 u_n1 (.A(count[1]), .B(carry[0]), .Y(nxt[1]));
    AND2 u_c1 (.A(count[1]), .B(carry[0]), .Y(carry[1]));
    XOR2 u_n2 (.A(count[2]), .B(carry[1]), .Y(nxt[2]));
    AND2 u_c2 (.A(count[2]), .B(carry[1]), .Y(carry[2]));
    XOR2 u_n3 (.A(count[3]), .B(carry[2]), .Y(nxt[3]));

    AND2 u_low (.A(count[0]), .B(count[1]), .Y(low));
    AND2 u_high (.A(count[2]), .B(count[3]), .Y(high));
    AND2 u_all (.A(low), .B(high), .Y(all));
    INV  u_nen (.A(en), .Y(nen));
    AND2 u_set (.A(all), .B(nen), .Y(set));
    OR2  u_fnext (.A(flag), .B(set), .Y(fnext));

    DFFR count_reg_0 (.D(nxt[0]), .CK(clk), .RN(rst_n), .Q(count[0]));
    DFFR count_reg_1 (.D(nxt[1]), .CK(clk), .RN(rst_n), .Q(count[1]));
    DFFR count_reg_2 (.D(nxt[2]), .CK(clk), .RN(rst_n), .Q(count[2]));
    DFFR count_reg_3 (.D(nxt[3]), .CK(clk), .RN(rst_n), .Q(count[3]));
    DFFR flag_reg (.D(fnext), .CK(clk), .RN(rst_n), .Q(flag));

    BUF u_marked (.A(flag), .Y(marked));
endmodule
