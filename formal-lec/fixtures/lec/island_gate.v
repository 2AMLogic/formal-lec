// A two-bit register that the reset clears and that holds 0. The states 1
// and 2 form an island no trace from reset reaches: 1 goes to 2 when `go`
// is high and to 3 otherwise, and 2 goes back to 1. Both 0 and 3 hold.
module island (
    input  wire       clk,
    input  wire       rst_n,
    input  wire       go,
    output wire [1:0] count
);
    wire [1:0] nxt;
    wire       stop;
    wire       stay;
    wire       away;
    wire       leave;

    inv1 u_go (.I(go), .ZN(stop));
    an2 u_stay (.A1(count[0]), .A2(stop), .Z(stay));
    nr2 u_low (.A1(count[1]), .A2(stay), .ZN(away));
    inv1 u_leave (.I(away), .ZN(nxt[0]));

    dfqr low (.D(nxt[0]), .CP(clk), .CDN(rst_n), .Q(count[0]));
    dfqr high (.D(count[0]), .CP(clk), .CDN(rst_n), .Q(count[1]));
endmodule
