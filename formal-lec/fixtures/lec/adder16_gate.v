// The 16-bit adder as a carry-select adder mapped to the gate library. The
// low block ripples from the carry in. Each further block adds twice, once
// for either carry into it, and the carry of the block below selects.
module adder16 (
    input  wire [15:0] a,
    input  wire [15:0] b,
    input  wire        cin,
    output wire [15:0] sum,
    output wire        cout
);
    wire [3:1]  r;
    wire [4:1]  bc;
    wire [15:4] zs;
    wire [15:4] os;
    wire [16:5] zc;
    wire [16:5] oc;

    fa1 u_fa0 (.A(a[0]), .B(b[0]), .CI(cin), .S(sum[0]), .CO(r[1]));
    fa1 u_fa1 (.A(a[1]), .B(b[1]), .CI(r[1]), .S(sum[1]), .CO(r[2]));
    fa1 u_fa2 (.A(a[2]), .B(b[2]), .CI(r[2]), .S(sum[2]), .CO(r[3]));
    fa1 u_fa3 (.A(a[3]), .B(b[3]), .CI(r[3]), .S(sum[3]), .CO(bc[1]));

    fa1 u_z4 (.A(a[4]), .B(b[4]), .CI(1'b0), .S(zs[4]), .CO(zc[5]));
    fa1 u_z5 (.A(a[5]), .B(b[5]), .CI(zc[5]), .S(zs[5]), .CO(zc[6]));
    fa1 u_z6 (.A(a[6]), .B(b[6]), .CI(zc[6]), .S(zs[6]), .CO(zc[7]));
    fa1 u_z7 (.A(a[7]), .B(b[7]), .CI(zc[7]), .S(zs[7]), .CO(zc[8]));
    fa1 u_o4 (.A(a[4]), .B(b[4]), .CI(1'b1), .S(os[4]), .CO(oc[5]));
    fa1 u_o5 (.A(a[5]), .B(b[5]), .CI(oc[5]), .S(os[5]), .CO(oc[6]));
    fa1 u_o6 (.A(a[6]), .B(b[6]), .CI(oc[6]), .S(os[6]), .CO(oc[7]));
    fa1 u_o7 (.A(a[7]), .B(b[7]), .CI(oc[7]), .S(os[7]), .CO(oc[8]));
    mx2 u_ms4 (.I0(zs[4]), .I1(os[4]), .S(bc[1]), .Z(sum[4]));
    mx2 u_ms5 (.I0(zs[5]), .I1(os[5]), .S(bc[1]), .Z(sum[5]));
    mx2 u_ms6 (.I0(zs[6]), .I1(os[6]), .S(bc[1]), .Z(sum[6]));
    mx2 u_ms7 (.I0(zs[7]), .I1(os[7]), .S(bc[1]), .Z(sum[7]));
    mx2 u_mc1 (.I0(zc[8]), .I1(oc[8]), .S(bc[1]), .Z(bc[2]));

    fa1 u_z8 (.A(a[8]), .B(b[8]), .CI(1'b0), .S(zs[8]), .CO(zc[9]));
    fa1 u_z9 (.A(a[9]), .B(b[9]), .CI(zc[9]), .S(zs[9]), .CO(zc[10]));
    fa1 u_z10 (.A(a[10]), .B(b[10]), .CI(zc[10]), .S(zs[10]), .CO(zc[11]));
    fa1 u_z11 (.A(a[11]), .B(b[11]), .CI(zc[11]), .S(zs[11]), .CO(zc[12]));
    fa1 u_o8 (.A(a[8]), .B(b[8]), .CI(1'b1), .S(os[8]), .CO(oc[9]));
    fa1 u_o9 (.A(a[9]), .B(b[9]), .CI(oc[9]), .S(os[9]), .CO(oc[10]));
    fa1 u_o10 (.A(a[10]), .B(b[10]), .CI(oc[10]), .S(os[10]), .CO(oc[11]));
    fa1 u_o11 (.A(a[11]), .B(b[11]), .CI(oc[11]), .S(os[11]), .CO(oc[12]));
    mx2 u_ms8 (.I0(zs[8]), .I1(os[8]), .S(bc[2]), .Z(sum[8]));
    mx2 u_ms9 (.I0(zs[9]), .I1(os[9]), .S(bc[2]), .Z(sum[9]));
    mx2 u_ms10 (.I0(zs[10]), .I1(os[10]), .S(bc[2]), .Z(sum[10]));
    mx2 u_ms11 (.I0(zs[11]), .I1(os[11]), .S(bc[2]), .Z(sum[11]));
    mx2 u_mc2 (.I0(zc[12]), .I1(oc[12]), .S(bc[2]), .Z(bc[3]));

    fa1 u_z12 (.A(a[12]), .B(b[12]), .CI(1'b0), .S(zs[12]), .CO(zc[13]));
    fa1 u_z13 (.A(a[13]), .B(b[13]), .CI(zc[13]), .S(zs[13]), .CO(zc[14]));
    fa1 u_z14 (.A(a[14]), .B(b[14]), .CI(zc[14]), .S(zs[14]), .CO(zc[15]));
    fa1 u_z15 (.A(a[15]), .B(b[15]), .CI(zc[15]), .S(zs[15]), .CO(zc[16]));
    fa1 u_o12 (.A(a[12]), .B(b[12]), .CI(1'b1), .S(os[12]), .CO(oc[13]));
    fa1 u_o13 (.A(a[13]), .B(b[13]), .CI(oc[13]), .S(os[13]), .CO(oc[14]));
    fa1 u_o14 (.A(a[14]), .B(b[14]), .CI(oc[14]), .S(os[14]), .CO(oc[15]));
    fa1 u_o15 (.A(a[15]), .B(b[15]), .CI(oc[15]), .S(os[15]), .CO(oc[16]));
    mx2 u_ms12 (.I0(zs[12]), .I1(os[12]), .S(bc[3]), .Z(sum[12]));
    mx2 u_ms13 (.I0(zs[13]), .I1(os[13]), .S(bc[3]), .Z(sum[13]));
    mx2 u_ms14 (.I0(zs[14]), .I1(os[14]), .S(bc[3]), .Z(sum[14]));
    mx2 u_ms15 (.I0(zs[15]), .I1(os[15]), .S(bc[3]), .Z(sum[15]));
    mx2 u_mc3 (.I0(zc[16]), .I1(oc[16]), .S(bc[3]), .Z(bc[4]));
    assign cout = bc[4];
endmodule
