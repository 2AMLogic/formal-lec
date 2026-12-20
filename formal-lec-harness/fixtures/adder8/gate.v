module adder8_cla (
    input  [7:0] a,
    input  [7:0] b,
    input        cin,
    output [7:0] sum,
    output       cout
);
    wire [7:0] p;
    wire [7:0] g;
    wire c1, c2, c3, c4, c5, c6, c7, c8;
    wire blk_g0, blk_p0, blk_g1, blk_p1;
    wire c1_p0c;
    wire c2_p1g0, c2_p1p0c;
    wire c3_p2g1, c3_p2p1g0, c3_p2p1p0c;
    wire c4_p3g2, c4_p3p2g1, c4_p3p2p1g0, c4_blkp0c;
    wire c5_p4c;
    wire c6_p5g4, c6_p5p4c;
    wire c7_p6g5, c7_p6p5g4, c7_p6p5p4c;
    wire c8_p7g6, c8_p7p6g5, c8_p7p6p5g4;
    wire c8_blkp1g0, c8_blkp1p0, c8_blkp1p0c;

    xor (p[0], a[0], b[0]);
    xor (p[1], a[1], b[1]);
    xor (p[2], a[2], b[2]);
    xor (p[3], a[3], b[3]);
    xor (p[4], a[4], b[4]);
    xor (p[5], a[5], b[5]);
    xor (p[6], a[6], b[6]);
    xor (p[7], a[7], b[7]);

    and (g[0], a[0], b[0]);
    and (g[1], a[1], b[1]);
    and (g[2], a[2], b[2]);
    and (g[3], a[3], b[3]);
    and (g[4], a[4], b[4]);
    and (g[5], a[5], b[5]);
    and (g[6], a[6], b[6]);
    and (g[7], a[7], b[7]);

    and (c1_p0c, p[0], cin);
    or  (c1, g[0], c1_p0c);

    and (c2_p1g0, p[1], g[0]);
    and (c2_p1p0c, p[1], p[0], cin);
    or  (c2, g[1], c2_p1g0, c2_p1p0c);

    and (c3_p2g1, p[2], g[1]);
    and (c3_p2p1g0, p[2], p[1], g[0]);
    and (c3_p2p1p0c, p[2], p[1], p[0], cin);
    or  (c3, g[2], c3_p2g1, c3_p2p1g0, c3_p2p1p0c);

    and (c4_p3g2, p[3], g[2]);
    and (c4_p3p2g1, p[3], p[2], g[1]);
    and (c4_p3p2p1g0, p[3], p[2], p[1], g[0]);
    or  (blk_g0, g[3], c4_p3g2, c4_p3p2g1, c4_p3p2p1g0);
    and (blk_p0, p[3], p[2], p[1], p[0]);
    and (c4_blkp0c, blk_p0, cin);
    or  (c4, blk_g0, c4_blkp0c);

    and (c5_p4c, p[4], c4);
    or  (c5, g[4], c5_p4c);

    and (c6_p5g4, p[5], g[4]);
    and (c6_p5p4c, p[5], p[4], c4);
    or  (c6, g[5], c6_p5g4, c6_p5p4c);

    and (c7_p6g5, p[6], g[5]);
    and (c7_p6p5g4, p[6], p[5], g[4]);
    and (c7_p6p5p4c, p[6], p[5], p[4], c4);
    or  (c7, g[6], c7_p6g5, c7_p6p5g4, c7_p6p5p4c);

    and (c8_p7g6, p[7], g[6]);
    and (c8_p7p6g5, p[7], p[6], g[5]);
    and (c8_p7p6p5g4, p[7], p[6], p[5], g[4]);
    or  (blk_g1, g[7], c8_p7g6, c8_p7p6g5, c8_p7p6p5g4);
    and (blk_p1, p[7], p[6], p[5], p[4]);
    and (c8_blkp1g0, blk_p1, blk_g0);
    and (c8_blkp1p0, blk_p1, blk_p0);
    and (c8_blkp1p0c, c8_blkp1p0, cin);
    or  (c8, blk_g1, c8_blkp1g0, c8_blkp1p0c);

    xor (sum[0], p[0], cin);
    xor (sum[1], p[1], c1);
    xor (sum[2], p[2], c2);
    xor (sum[3], p[3], c3);
    xor (sum[4], p[4], c4);
    xor (sum[5], p[5], c5);
    xor (sum[6], p[6], c6);
    xor (sum[7], p[7], c7);

    buf (cout, c8);
endmodule
