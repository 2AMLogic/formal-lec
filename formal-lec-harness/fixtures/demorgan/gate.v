module demorgan_nand_nor (
    input  a,
    input  b,
    input  c,
    input  d,
    output y0,
    output y1,
    output y2,
    output y3
);
    wire na, nb, nc;
    wire t0, nab, ncd, naob, ncod;

    not (na, a);
    not (nb, b);
    not (nc, c);

    or   (t0, na, nb, nc);
    not  (y0, t0);
    nand (nab, a, b);
    nand (ncd, c, d);
    nand (y1, nab, ncd);
    and  (y2, na, nb);
    nor  (naob, a, b);
    nor  (ncod, c, d);
    nor  (y3, naob, ncod);
endmodule
