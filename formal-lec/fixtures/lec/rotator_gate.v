// The barrel rotator mapped to the gold library with its control refactored:
// the stages run in the opposite order, one multiplexer per bit applies the
// enable after them, and the zero flag reads the data input, of which the
// output is a permutation.
module rotator (
    input  wire [7:0] d,
    input  wire [2:0] sh,
    input  wire       en,
    output wire [7:0] q,
    output wire       zero
);
    wire [7:0] r4;
    wire [7:0] r2;
    wire [7:0] r1;
    wire [6:0] z;

    MUX2 u_r4_7 (.A(d[7]), .B(d[3]), .S(sh[2]), .Y(r4[7]));
    MUX2 u_r4_6 (.A(d[6]), .B(d[2]), .S(sh[2]), .Y(r4[6]));
    MUX2 u_r4_5 (.A(d[5]), .B(d[1]), .S(sh[2]), .Y(r4[5]));
    MUX2 u_r4_4 (.A(d[4]), .B(d[0]), .S(sh[2]), .Y(r4[4]));
    MUX2 u_r4_3 (.A(d[3]), .B(d[7]), .S(sh[2]), .Y(r4[3]));
    MUX2 u_r4_2 (.A(d[2]), .B(d[6]), .S(sh[2]), .Y(r4[2]));
    MUX2 u_r4_1 (.A(d[1]), .B(d[5]), .S(sh[2]), .Y(r4[1]));
    MUX2 u_r4_0 (.A(d[0]), .B(d[4]), .S(sh[2]), .Y(r4[0]));

    MUX2 u_r2_7 (.A(r4[7]), .B(r4[5]), .S(sh[1]), .Y(r2[7]));
    MUX2 u_r2_6 (.A(r4[6]), .B(r4[4]), .S(sh[1]), .Y(r2[6]));
    MUX2 u_r2_5 (.A(r4[5]), .B(r4[3]), .S(sh[1]), .Y(r2[5]));
    MUX2 u_r2_4 (.A(r4[4]), .B(r4[2]), .S(sh[1]), .Y(r2[4]));
    MUX2 u_r2_3 (.A(r4[3]), .B(r4[1]), .S(sh[1]), .Y(r2[3]));
    MUX2 u_r2_2 (.A(r4[2]), .B(r4[0]), .S(sh[1]), .Y(r2[2]));
    MUX2 u_r2_1 (.A(r4[1]), .B(r4[7]), .S(sh[1]), .Y(r2[1]));
    MUX2 u_r2_0 (.A(r4[0]), .B(r4[6]), .S(sh[1]), .Y(r2[0]));

    MUX2 u_r1_7 (.A(r2[7]), .B(r2[6]), .S(sh[0]), .Y(r1[7]));
    MUX2 u_r1_6 (.A(r2[6]), .B(r2[5]), .S(sh[0]), .Y(r1[6]));
    MUX2 u_r1_5 (.A(r2[5]), .B(r2[4]), .S(sh[0]), .Y(r1[5]));
    MUX2 u_r1_4 (.A(r2[4]), .B(r2[3]), .S(sh[0]), .Y(r1[4]));
    MUX2 u_r1_3 (.A(r2[3]), .B(r2[2]), .S(sh[0]), .Y(r1[3]));
    MUX2 u_r1_2 (.A(r2[2]), .B(r2[1]), .S(sh[0]), .Y(r1[2]));
    MUX2 u_r1_1 (.A(r2[1]), .B(r2[0]), .S(sh[0]), .Y(r1[1]));
    MUX2 u_r1_0 (.A(r2[0]), .B(r2[7]), .S(sh[0]), .Y(r1[0]));

    MUX2 u_q_7 (.A(d[7]), .B(r1[7]), .S(en), .Y(q[7]));
    MUX2 u_q_6 (.A(d[6]), .B(r1[6]), .S(en), .Y(q[6]));
    MUX2 u_q_5 (.A(d[5]), .B(r1[5]), .S(en), .Y(q[5]));
    MUX2 u_q_4 (.A(d[4]), .B(r1[4]), .S(en), .Y(q[4]));
    MUX2 u_q_3 (.A(d[3]), .B(r1[3]), .S(en), .Y(q[3]));
    MUX2 u_q_2 (.A(d[2]), .B(r1[2]), .S(en), .Y(q[2]));
    MUX2 u_q_1 (.A(d[1]), .B(r1[1]), .S(en), .Y(q[1]));
    MUX2 u_q_0 (.A(d[0]), .B(r1[0]), .S(en), .Y(q[0]));

    NOR2 u_z0 (.A(d[0]), .B(d[1]), .Y(z[0]));
    NOR2 u_z1 (.A(d[2]), .B(d[3]), .Y(z[1]));
    NOR2 u_z2 (.A(d[4]), .B(d[5]), .Y(z[2]));
    NOR2 u_z3 (.A(d[6]), .B(d[7]), .Y(z[3]));
    AND2 u_z4 (.A(z[0]), .B(z[1]), .Y(z[4]));
    AND2 u_z5 (.A(z[2]), .B(z[3]), .Y(z[5]));
    AND2 u_z6 (.A(z[4]), .B(z[5]), .Y(zero));
endmodule
