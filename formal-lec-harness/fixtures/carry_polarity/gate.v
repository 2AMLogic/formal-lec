module full_adder_carry_flipped (
    input  a,
    input  b,
    input  cin,
    output sum,
    output cout
);
    wire p, g, pc, carry;

    xor (p, a, b);
    and (g, a, b);
    and (pc, p, cin);
    or  (carry, g, pc);
    not (cout, carry);
    xor (sum, p, cin);
endmodule
