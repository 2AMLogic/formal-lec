// The low-transparent lock-up latch passes the first stage to the second before the edge.
module pipeline (input clk, input rst_n, input d, output q);
    wire stage, nclk, held;
    INV invert (.A(clk), .Y(nclk));
    DFFR first (.D(d), .CK(clk), .RN(rst_n), .Q(stage));
    LATCH lockup (.D(stage), .G(nclk), .Q(held));
    DFFR last (.D(held), .CK(clk), .RN(rst_n), .Q(q));
endmodule
