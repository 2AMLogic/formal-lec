// A 16-bit ripple-carry adder from gate primitives.
module adder16 (
    input  wire [15:0] a,
    input  wire [15:0] b,
    input  wire        cin,
    output wire [15:0] sum,
    output wire        cout
);
    wire [15:0] p;
    wire [15:0] g;
    wire [15:0] t;
    wire [16:0] c;

    buf (c[0], cin);

    xor (p[0], a[0], b[0]);
    xor (sum[0], p[0], c[0]);
    and (g[0], a[0], b[0]);
    and (t[0], p[0], c[0]);
    or  (c[1], g[0], t[0]);

    xor (p[1], a[1], b[1]);
    xor (sum[1], p[1], c[1]);
    and (g[1], a[1], b[1]);
    and (t[1], p[1], c[1]);
    or  (c[2], g[1], t[1]);

    xor (p[2], a[2], b[2]);
    xor (sum[2], p[2], c[2]);
    and (g[2], a[2], b[2]);
    and (t[2], p[2], c[2]);
    or  (c[3], g[2], t[2]);

    xor (p[3], a[3], b[3]);
    xor (sum[3], p[3], c[3]);
    and (g[3], a[3], b[3]);
    and (t[3], p[3], c[3]);
    or  (c[4], g[3], t[3]);

    xor (p[4], a[4], b[4]);
    xor (sum[4], p[4], c[4]);
    and (g[4], a[4], b[4]);
    and (t[4], p[4], c[4]);
    or  (c[5], g[4], t[4]);

    xor (p[5], a[5], b[5]);
    xor (sum[5], p[5], c[5]);
    and (g[5], a[5], b[5]);
    and (t[5], p[5], c[5]);
    or  (c[6], g[5], t[5]);

    xor (p[6], a[6], b[6]);
    xor (sum[6], p[6], c[6]);
    and (g[6], a[6], b[6]);
    and (t[6], p[6], c[6]);
    or  (c[7], g[6], t[6]);

    xor (p[7], a[7], b[7]);
    xor (sum[7], p[7], c[7]);
    and (g[7], a[7], b[7]);
    and (t[7], p[7], c[7]);
    or  (c[8], g[7], t[7]);

    xor (p[8], a[8], b[8]);
    xor (sum[8], p[8], c[8]);
    and (g[8], a[8], b[8]);
    and (t[8], p[8], c[8]);
    or  (c[9], g[8], t[8]);

    xor (p[9], a[9], b[9]);
    xor (sum[9], p[9], c[9]);
    and (g[9], a[9], b[9]);
    and (t[9], p[9], c[9]);
    or  (c[10], g[9], t[9]);

    xor (p[10], a[10], b[10]);
    xor (sum[10], p[10], c[10]);
    and (g[10], a[10], b[10]);
    and (t[10], p[10], c[10]);
    or  (c[11], g[10], t[10]);

    xor (p[11], a[11], b[11]);
    xor (sum[11], p[11], c[11]);
    and (g[11], a[11], b[11]);
    and (t[11], p[11], c[11]);
    or  (c[12], g[11], t[11]);

    xor (p[12], a[12], b[12]);
    xor (sum[12], p[12], c[12]);
    and (g[12], a[12], b[12]);
    and (t[12], p[12], c[12]);
    or  (c[13], g[12], t[12]);

    xor (p[13], a[13], b[13]);
    xor (sum[13], p[13], c[13]);
    and (g[13], a[13], b[13]);
    and (t[13], p[13], c[13]);
    or  (c[14], g[13], t[13]);

    xor (p[14], a[14], b[14]);
    xor (sum[14], p[14], c[14]);
    and (g[14], a[14], b[14]);
    and (t[14], p[14], c[14]);
    or  (c[15], g[14], t[14]);

    xor (p[15], a[15], b[15]);
    xor (sum[15], p[15], c[15]);
    and (g[15], a[15], b[15]);
    and (t[15], p[15], c[15]);
    or  (c[16], g[15], t[15]);
    buf (cout, c[16]);
endmodule
