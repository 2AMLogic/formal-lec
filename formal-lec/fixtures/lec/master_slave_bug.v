// The slave opens with the master, so current data reaches q at the low sample.
module pipeline (input clk, input rst_n, input d, output q);
    wire nclk, m;
    INV invert (.A(clk), .Y(nclk));
    LATCHR master (.D(d), .G(nclk), .RN(rst_n), .Q(m));
    LATCHR slave (.D(m), .G(nclk), .RN(rst_n), .Q(q));
endmodule
