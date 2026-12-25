// Two registers in a row: the first clears on reset, the second starts free.
module pipe (
    input  wire clk,
    input  wire rst_n,
    input  wire d,
    output wire q
);
    wire r0;
    wire r1;
    wire r0n;
    wire both;
    wire differ;

    dfqr first (.D(d), .CP(clk), .CDN(rst_n), .Q(r0), .QN(r0n));
    dfq second (.D(r0), .CP(clk), .Q(r1));
    an2 u_both (.A1(r0), .A2(r1), .Z(both));
    xr2 u_differ (.A1(d), .A2(r0), .Z(differ));
    assign q = r1;
endmodule
