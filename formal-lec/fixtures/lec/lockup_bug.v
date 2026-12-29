// The latch samples the pipeline input, bypassing the first stage.
module pipeline (input clk, input rst_n, input d, output q);
    wire stage, nclk, held;
    INV invert (.A(clk), .Y(nclk));
    DFFR first (.D(d), .CK(clk), .RN(rst_n), .Q(stage));
    LATCH lockup (.D(d), .G(nclk), .Q(held));
    DFFR last (.D(held), .CK(clk), .RN(rst_n), .Q(q));
endmodule
