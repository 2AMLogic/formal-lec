module adder8_ripple (
    input  [7:0] a,
    input  [7:0] b,
    input        cin,
    output [7:0] sum,
    output       cout
);
    wire [7:0] p;
    wire [7:0] g;
    wire [7:0] pc;
    wire [8:0] c;

    buf (c[0], cin);

    xor (p[0], a[0], b[0]);
    and (g[0], a[0], b[0]);
    and (pc[0], p[0], c[0]);
    or  (c[1], g[0], pc[0]);
    xor (sum[0], p[0], c[0]);

    xor (p[1], a[1], b[1]);
    and (g[1], a[1], b[1]);
    and (pc[1], p[1], c[1]);
    or  (c[2], g[1], pc[1]);
    xor (sum[1], p[1], c[1]);

    xor (p[2], a[2], b[2]);
    and (g[2], a[2], b[2]);
    and (pc[2], p[2], c[2]);
    or  (c[3], g[2], pc[2]);
    xor (sum[2], p[2], c[2]);

    xor (p[3], a[3], b[3]);
    and (g[3], a[3], b[3]);
    and (pc[3], p[3], c[3]);
    or  (c[4], g[3], pc[3]);
    xor (sum[3], p[3], c[3]);

    xor (p[4], a[4], b[4]);
    and (g[4], a[4], b[4]);
    and (pc[4], p[4], c[4]);
    or  (c[5], g[4], pc[4]);
    xor (sum[4], p[4], c[4]);

    xor (p[5], a[5], b[5]);
    and (g[5], a[5], b[5]);
    and (pc[5], p[5], c[5]);
    or  (c[6], g[5], pc[5]);
    xor (sum[5], p[5], c[5]);

    xor (p[6], a[6], b[6]);
    and (g[6], a[6], b[6]);
    and (pc[6], p[6], c[6]);
    or  (c[7], g[6], pc[6]);
    xor (sum[6], p[6], c[6]);

    xor (p[7], a[7], b[7]);
    and (g[7], a[7], b[7]);
    and (pc[7], p[7], c[7]);
    or  (c[8], g[7], pc[7]);
    xor (sum[7], p[7], c[7]);

    buf (cout, c[8]);
endmodule
