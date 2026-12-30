// The master closes at the rising edge as the slave opens.
module pipeline (input clk, input rst_n, input d, output q);
    wire nclk, m;
    INV invert (.A(clk), .Y(nclk));
    LATCHR master (.D(d), .G(nclk), .RN(rst_n), .Q(m));
    LATCHR slave (.D(m), .G(clk), .RN(rst_n), .Q(q));
endmodule
