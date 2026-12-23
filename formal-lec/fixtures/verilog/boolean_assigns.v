// Continuous Boolean assignments: every operator, its precedence, grouping
// with parentheses, the two constants, and bit-wise application to buses.
module boolean_assigns (
    input  wire        a,
    input  wire        b,
    input  wire        c,
    input  wire [3:0]  x,
    input  wire [3:0]  y,
    output wire        y_and,
    output wire        y_or,
    output wire        y_xor,
    output wire        y_xnor,
    output wire        y_xnor_alt,
    output wire        y_not,
    output wire        y_flat,
    output wire        y_grouped,
    output wire        y_zero,
    output wire        y_one,
    output wire [3:0]  z,
    output wire [3:0]  w
);
    assign y_and      = a & b;
    assign y_or       = a | b;
    assign y_xor      = a ^ b;
    assign y_xnor     = a ^~ b;
    assign y_xnor_alt = a ~^ b;
    assign y_not      = ~a;
    assign y_flat     = a | b & c ^ ~a;    // a | ((b & c) ^ ~a)
    assign y_grouped  = ((a | b) & c) ^ a;
    assign y_zero     = 1'b0;
    assign y_one      = 1'b1;
    assign z          = x & ~y;
    assign w[3:1]     = x[3:1] ^ y[2:0];
    assign w[0]       = x[0];
endmodule
