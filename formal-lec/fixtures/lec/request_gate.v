// A constant register and a request input that drives nothing: the state
// is the same in every cycle of every trace, so only the input and the
// cycles tell two attempts of a property apart.
module request (
    input  wire clk,
    input  wire req,
    output wire c
);
    dfq constant (.D(1'b0), .CP(clk), .Q(c));
endmodule
