// One rising-edge sample with asynchronous clear.
module pipeline (input clk, input rst_n, input d, output q);
    DFFR sample (.D(d), .CK(clk), .RN(rst_n), .Q(q));
endmodule
