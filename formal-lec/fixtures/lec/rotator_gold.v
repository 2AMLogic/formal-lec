// An 8-bit barrel rotator to the left with an enable. Three stages rotate by
// one, two and four places, and the enable gates every stage select.
module rotator (
    input  wire [7:0] d,
    input  wire [2:0] sh,
    input  wire       en,
    output wire [7:0] q,
    output wire       zero
);
    wire [2:0] s;
    wire [7:0] r1;
    wire [7:0] r2;

    assign s[0] = sh[0] & en;
    assign s[1] = sh[1] & en;
    assign s[2] = sh[2] & en;

    assign r1[7] = (s[0] & d[6]) | (~s[0] & d[7]);
    assign r1[6] = (s[0] & d[5]) | (~s[0] & d[6]);
    assign r1[5] = (s[0] & d[4]) | (~s[0] & d[5]);
    assign r1[4] = (s[0] & d[3]) | (~s[0] & d[4]);
    assign r1[3] = (s[0] & d[2]) | (~s[0] & d[3]);
    assign r1[2] = (s[0] & d[1]) | (~s[0] & d[2]);
    assign r1[1] = (s[0] & d[0]) | (~s[0] & d[1]);
    assign r1[0] = (s[0] & d[7]) | (~s[0] & d[0]);

    assign r2[7] = (s[1] & r1[5]) | (~s[1] & r1[7]);
    assign r2[6] = (s[1] & r1[4]) | (~s[1] & r1[6]);
    assign r2[5] = (s[1] & r1[3]) | (~s[1] & r1[5]);
    assign r2[4] = (s[1] & r1[2]) | (~s[1] & r1[4]);
    assign r2[3] = (s[1] & r1[1]) | (~s[1] & r1[3]);
    assign r2[2] = (s[1] & r1[0]) | (~s[1] & r1[2]);
    assign r2[1] = (s[1] & r1[7]) | (~s[1] & r1[1]);
    assign r2[0] = (s[1] & r1[6]) | (~s[1] & r1[0]);

    assign q[7] = (s[2] & r2[3]) | (~s[2] & r2[7]);
    assign q[6] = (s[2] & r2[2]) | (~s[2] & r2[6]);
    assign q[5] = (s[2] & r2[1]) | (~s[2] & r2[5]);
    assign q[4] = (s[2] & r2[0]) | (~s[2] & r2[4]);
    assign q[3] = (s[2] & r2[7]) | (~s[2] & r2[3]);
    assign q[2] = (s[2] & r2[6]) | (~s[2] & r2[2]);
    assign q[1] = (s[2] & r2[5]) | (~s[2] & r2[1]);
    assign q[0] = (s[2] & r2[4]) | (~s[2] & r2[0]);
    assign zero = ~(q[7] | q[6] | q[5] | q[4] | q[3] | q[2] | q[1] | q[0]);
endmodule
