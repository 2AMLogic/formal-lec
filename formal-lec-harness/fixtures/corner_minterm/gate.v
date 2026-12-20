module eq2_missing_corner (
    input  [1:0] a,
    input  [1:0] b,
    output       eq
);
    wire na0, na1, nb0, nb1;
    wire m0, m1, m2;

    not (na0, a[0]);
    not (na1, a[1]);
    not (nb0, b[0]);
    not (nb1, b[1]);

    and (m0, na1, na0, nb1, nb0);
    and (m1, na1, a[0], nb1, b[0]);
    and (m2, a[1], na0, b[1], nb0);

    or  (eq, m0, m1, m2);
endmodule
