// A register bank of four bits with an enable and an asynchronous clear, in
// cells of the gold library. Each register keeps its value when the enable is
// low, and loads its bit of `d` when the enable is high.
module regbank (
    input  wire       clk,
    input  wire       rst_n,
    input  wire       en,
    input  wire [3:0] d,
    output wire [3:0] q
);
    wire [3:0] nxt;

    MUX2 u_n0 (.A(q[0]), .B(d[0]), .S(en), .Y(nxt[0]));
    MUX2 u_n1 (.A(q[1]), .B(d[1]), .S(en), .Y(nxt[1]));
    MUX2 u_n2 (.A(q[2]), .B(d[2]), .S(en), .Y(nxt[2]));
    MUX2 u_n3 (.A(q[3]), .B(d[3]), .S(en), .Y(nxt[3]));

    DFFR r0 (.D(nxt[0]), .CK(clk), .RN(rst_n), .Q(q[0]));
    DFFR r1 (.D(nxt[1]), .CK(clk), .RN(rst_n), .Q(q[1]));
    DFFR r2 (.D(nxt[2]), .CK(clk), .RN(rst_n), .Q(q[2]));
    DFFR r3 (.D(nxt[3]), .CK(clk), .RN(rst_n), .Q(q[3]));
endmodule
