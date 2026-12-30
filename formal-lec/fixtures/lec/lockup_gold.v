// Two rising-edge stages with asynchronous clear.
module pipeline (input clk, input rst_n, input d, output q);
    wire stage;
    DFFR first (.D(d), .CK(clk), .RN(rst_n), .Q(stage));
    DFFR last (.D(stage), .CK(clk), .RN(rst_n), .Q(q));
endmodule
