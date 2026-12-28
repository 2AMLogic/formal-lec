// A two-bit counter that the reset clears and that counts to 1 and holds
// there: 0 -> 1 -> 1. Its next state is {count[1], 1'b1}, so the two states
// no trace from reset reaches also move on, 2 -> 3 -> 3, and 3 has no
// predecessor but 2 and itself.
module hold (
    input  wire       clk,
    input  wire       rst_n,
    output wire [1:0] count
);
    wire [1:0] nxt;

    assign nxt[1] = count[1];
    assign nxt[0] = 1'b1;

    dfqr low (.D(nxt[0]), .CP(clk), .CDN(rst_n), .Q(count[0]));
    dfqr high (.D(nxt[1]), .CP(clk), .CDN(rst_n), .Q(count[1]));
endmodule
