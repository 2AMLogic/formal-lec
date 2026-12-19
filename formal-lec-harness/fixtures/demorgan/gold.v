module demorgan_and_or (
    input  a,
    input  b,
    input  c,
    input  d,
    output y0,
    output y1,
    output y2,
    output y3
);
    wire ab, cd, aob, cod;

    and (y0, a, b, c);
    and (ab, a, b);
    and (cd, c, d);
    or  (y1, ab, cd);
    nor (y2, a, b);
    or  (aob, a, b);
    or  (cod, c, d);
    and (y3, aob, cod);
endmodule
