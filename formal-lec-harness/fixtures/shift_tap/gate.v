module shift_tap_off_by_one (
    input  [7:0] data,
    input  [2:0] sel,
    output       out
);
    wire n0, n1, n2;
    wire [7:0] w;
    wire [6:0] t;

    not (n0, sel[0]);
    not (n1, sel[1]);
    not (n2, sel[2]);

    and (w[0], n2, n1, n0);
    and (w[1], n2, n1, sel[0]);
    and (w[2], n2, sel[1], n0);
    and (w[3], n2, sel[1], sel[0]);
    and (w[4], sel[2], n1, n0);
    and (w[5], sel[2], n1, sel[0]);
    and (w[6], sel[2], sel[1], n0);
    and (w[7], sel[2], sel[1], sel[0]);

    and (t[0], w[0], data[1]);
    and (t[1], w[1], data[2]);
    and (t[2], w[2], data[3]);
    and (t[3], w[3], data[4]);
    and (t[4], w[4], data[5]);
    and (t[5], w[5], data[6]);
    and (t[6], w[6], data[7]);

    or  (out, t[0], t[1], t[2], t[3], t[4], t[5], t[6]);
endmodule
