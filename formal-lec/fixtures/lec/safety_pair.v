// A two-bit counter with an enable and no reset, so both registers start
// free. The nets `full` and `step` feed no output and no flip-flop.
module pair (
    input  wire       clk,
    input  wire       en,
    input  wire       keep,
    output wire [1:0] count
);
    wire n0;
    wire c1;
    wire n1;
    wire full;
    wire step;

    xr2 u_n0 (.A1(count[0]), .A2(en), .Z(n0));
    an2 u_c1 (.A1(count[0]), .A2(en), .Z(c1));
    xr2 u_n1 (.A1(count[1]), .A2(c1), .Z(n1));
    dfq low (.D(n0), .CP(clk), .Q(count[0]));
    dfq high (.D(n1), .CP(clk), .Q(count[1]));

    an2 u_full (.A1(count[1]), .A2(count[0]), .Z(full));
    an2 u_step (.A1(full), .A2(keep), .Z(step));
endmodule
