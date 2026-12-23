// A 4-bit counter with an enable and an asynchronous clear, in cells of the
// gold library. Each bit toggles when the enable and every lower bit are set.
module counter (
    input  wire       clk,
    input  wire       rst_n,
    input  wire       en,
    output wire [3:0] count,
    output wire       wrap
);
    wire [3:1] t;
    wire [3:0] nxt;

    AND2 u_t1 (.A(en), .B(count[0]), .Y(t[1]));
    AND2 u_t2 (.A(t[1]), .B(count[1]), .Y(t[2]));
    AND2 u_t3 (.A(t[2]), .B(count[2]), .Y(t[3]));
    AND2 u_wrap (.A(t[3]), .B(count[3]), .Y(wrap));

    XOR2 u_n0 (.A(count[0]), .B(en), .Y(nxt[0]));
    XOR2 u_n1 (.A(count[1]), .B(t[1]), .Y(nxt[1]));
    XOR2 u_n2 (.A(count[2]), .B(t[2]), .Y(nxt[2]));
    XOR2 u_n3 (.A(count[3]), .B(t[3]), .Y(nxt[3]));

    DFFR count_reg_0 (.D(nxt[0]), .CK(clk), .RN(rst_n), .Q(count[0]));
    DFFR count_reg_1 (.D(nxt[1]), .CK(clk), .RN(rst_n), .Q(count[1]));
    DFFR count_reg_2 (.D(nxt[2]), .CK(clk), .RN(rst_n), .Q(count[2]));
    DFFR count_reg_3 (.D(nxt[3]), .CK(clk), .RN(rst_n), .Q(count[3]));
endmodule
