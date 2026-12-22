// An 8-bit ripple-carry adder as continuous assignments over whole buses.
module adder8 (
    input  wire [7:0] a,
    input  wire [7:0] b,
    input  wire       cin,
    output wire [7:0] sum,
    output wire       cout
);
    wire [8:0] c;

    assign c[0]   = cin;
    assign sum    = a ^ b ^ c[7:0];
    assign c[8:1] = (a & b) | (a & c[7:0]) | (b & c[7:0]);
    assign cout   = c[8];
endmodule
