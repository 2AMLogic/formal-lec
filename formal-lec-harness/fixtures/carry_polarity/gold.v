module full_adder (
    input  a,
    input  b,
    input  cin,
    output sum,
    output cout
);
    wire p, g, pc;

    xor (p, a, b);
    and (g, a, b);
    and (pc, p, cin);
    or  (cout, g, pc);
    xor (sum, p, cin);
endmodule
