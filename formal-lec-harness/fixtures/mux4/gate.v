module mux4_decoder (
    input  [3:0] d,
    input  [1:0] sel,
    output       y
);
    wire n0, n1;
    wire w0, w1, w2, w3;
    wire t0, t1, t2, t3;

    not (n0, sel[0]);
    not (n1, sel[1]);

    and (w0, n1, n0);
    and (w1, n1, sel[0]);
    and (w2, sel[1], n0);
    and (w3, sel[1], sel[0]);

    and (t0, w0, d[0]);
    and (t1, w1, d[1]);
    and (t2, w2, d[2]);
    and (t3, w3, d[3]);

    or  (y, t0, t1, t2, t3);
endmodule
