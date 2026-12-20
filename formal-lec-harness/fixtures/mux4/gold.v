module mux2 (
    input  a,
    input  b,
    input  s,
    output y
);
    assign y = s ? b : a;
endmodule

module mux4_tree (
    input  [3:0] d,
    input  [1:0] sel,
    output       y
);
    wire y01, y23;

    mux2 m_lo  (.a(d[0]), .b(d[1]),  .s(sel[0]), .y(y01));
    mux2 m_hi  (.a(d[2]), .b(d[3]),  .s(sel[0]), .y(y23));
    mux2 m_top (.a(y01),  .b(y23),   .s(sel[1]), .y(y));
endmodule
