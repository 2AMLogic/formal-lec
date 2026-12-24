/* Interactive combinational equivalence workbench controller for formal-lec.2amlogic.com */
"use strict";

const STDCELLS_LIBERTY = `/* Si2 Liberty standard-cell Boolean models for formal-lec */
library ( cmos_stdcells ) {
  cell ( INV ) {
    pin ( A ) { direction : input; }
    pin ( Y ) { direction : output; function : "!A"; }
  }

  cell ( BUF ) {
    pin ( A ) { direction : input; }
    pin ( Y ) { direction : output; function : "A"; }
  }

  cell ( AND2 ) {
    pin ( A ) { direction : input; }
    pin ( B ) { direction : input; }
    pin ( Y ) { direction : output; function : "A & B"; }
  }

  cell ( OR2 ) {
    pin ( A ) { direction : input; }
    pin ( B ) { direction : input; }
    pin ( Y ) { direction : output; function : "A | B"; }
  }

  cell ( NAND2 ) {
    pin ( A ) { direction : input; }
    pin ( B ) { direction : input; }
    pin ( Y ) { direction : output; function : "!(A & B)"; }
  }

  cell ( NOR2 ) {
    pin ( A ) { direction : input; }
    pin ( B ) { direction : input; }
    pin ( Y ) { direction : output; function : "!(A | B)"; }
  }

  cell ( NOR3 ) {
    pin ( A ) { direction : input; }
    pin ( B ) { direction : input; }
    pin ( C ) { direction : input; }
    pin ( Y ) { direction : output; function : "!(A | B | C)"; }
  }

  cell ( XOR2 ) {
    pin ( A ) { direction : input; }
    pin ( B ) { direction : input; }
    pin ( Y ) { direction : output; function : "A ^ B"; }
  }

  cell ( XNOR2 ) {
    pin ( A ) { direction : input; }
    pin ( B ) { direction : input; }
    pin ( Y ) { direction : output; function : "(A ^ B)'"; }
  }

  cell ( AOI21 ) {
    pin ( A1 ) { direction : input; }
    pin ( A2 ) { direction : input; }
    pin ( B )  { direction : input; }
    pin ( Y )  { direction : output; function : "((A1 A2) + B)'"; }
  }

  cell ( AOI22 ) {
    pin ( A1 ) { direction : input; }
    pin ( A2 ) { direction : input; }
    pin ( B1 ) { direction : input; }
    pin ( B2 ) { direction : input; }
    pin ( Y )  { direction : output; function : "((A1 A2) + (B1 B2))'"; }
  }

  cell ( OAI21 ) {
    pin ( A1 ) { direction : input; }
    pin ( A2 ) { direction : input; }
    pin ( B )  { direction : input; }
    pin ( Y )  { direction : output; function : "((A1 + A2) B)'"; }
  }

  cell ( MUX2 ) {
    pin ( A ) { direction : input; }
    pin ( B ) { direction : input; }
    pin ( S ) { direction : input; }
    pin ( Y ) { direction : output; function : "S B + S' A"; }
  }
}`;

const PRESETS = [
  {
    id: "adder4-cla",
    num: "01",
    tag: "EQUIVALENT · RUP DRAT",
    tagKind: "equiv",
    name: "4-bit Ripple vs Carry-Lookahead",
    desc: "Serial carry chain proved equal to expanded parallel lookahead cells.",
    openLiberty: false,
    golden: `// Reference: 4-bit ripple-carry adder
module adder4 (
    input  wire [3:0] a,
    input  wire [3:0] b,
    input  wire       cin,
    output wire [3:0] sum,
    output wire       cout
);
    wire [4:0] c;

    assign c[0]   = cin;
    assign sum    = a ^ b ^ c[3:0];
    assign c[4:1] = (a & b) | ((a ^ b) & c[3:0]);
    assign cout   = c[4];
endmodule`,
    revised: `// Implementation: 4-bit carry-lookahead network mapped to Liberty cells
module adder4 (
    input  wire [3:0] a,
    input  wire [3:0] b,
    input  wire       cin,
    output wire [3:0] sum,
    output wire       cout
);
    wire [3:0] p;
    wire [3:0] g;
    wire c1, c2, c3;

    XOR2 u_p0 (.A(a[0]), .B(b[0]), .Y(p[0]));
    XOR2 u_p1 (.A(a[1]), .B(b[1]), .Y(p[1]));
    XOR2 u_p2 (.A(a[2]), .B(b[2]), .Y(p[2]));
    XOR2 u_p3 (.A(a[3]), .B(b[3]), .Y(p[3]));

    AND2 u_g0 (.A(a[0]), .B(b[0]), .Y(g[0]));
    AND2 u_g1 (.A(a[1]), .B(b[1]), .Y(g[1]));
    AND2 u_g2 (.A(a[2]), .B(b[2]), .Y(g[2]));
    AND2 u_g3 (.A(a[3]), .B(b[3]), .Y(g[3]));

    assign c1   = g[0] | (p[0] & cin);
    assign c2   = g[1] | (p[1] & g[0]) | (p[1] & p[0] & cin);
    assign c3   = g[2] | (p[2] & g[1]) | (p[2] & p[1] & g[0]) | (p[2] & p[1] & p[0] & cin);
    assign cout = g[3] | (p[3] & g[2]) | (p[3] & p[2] & g[1])
                | (p[3] & p[2] & p[1] & g[0]) | (p[3] & p[2] & p[1] & p[0] & cin);

    XOR2 u_s0 (.A(p[0]), .B(cin), .Y(sum[0]));
    XOR2 u_s1 (.A(p[1]), .B(c1),  .Y(sum[1]));
    XOR2 u_s2 (.A(p[2]), .B(c2),  .Y(sum[2]));
    XOR2 u_s3 (.A(p[3]), .B(c3),  .Y(sum[3]));
endmodule`,
    liberty: STDCELLS_LIBERTY,
    ecoTarget: "    assign c3   = g[2] | (p[2] & g[1]) | (p[2] & p[1] & g[0]) | (p[2] & p[1] & p[0] & cin);",
    ecoReplacement: "    assign c3   = g[2] | (p[2] & g[1]) | (p[2] & p[1] & g[0]); // ECO bug: dropped p[2]&p[1]&p[0]&cin",
    ecoNote: "ECO fault injected in Revised adder4: omitted 4-stage carry-propagate term (p[2] & p[1] & p[0] & cin) on c3. Fails on only 16 of 512 input vectors; cout remains EQUIVALENT while sum[3] diverges."
  },
  {
    id: "liberty-aoi-demorgan",
    num: "02",
    tag: "EQUIVALENT · .LIB CELLS",
    tagKind: "equiv",
    name: "Liberty AOI/OAI & De Morgan",
    desc: "RTL equations vs CMOS AOI22, OAI21, XNOR2, and NAND/NOR duals.",
    openLiberty: true,
    golden: `// Reference: 4-bit datapath mux, enable mask, and equality detector
module alu_slice (
    input  wire [3:0] a,
    input  wire [3:0] b,
    input  wire       sel,
    input  wire       en,
    output wire [3:0] y,
    output wire       eq_all,
    output wire       any_hi
);
    assign y[0]   = en & ((sel & b[0]) | (~sel & a[0]));
    assign y[1]   = en & ((sel & b[1]) | (~sel & a[1]));
    assign y[2]   = en & ((sel & b[2]) | (~sel & a[2]));
    assign y[3]   = en & ((sel & b[3]) | (~sel & a[3]));
    assign eq_all = ~(a[0] ^ b[0]) & ~(a[1] ^ b[1]) & ~(a[2] ^ b[2]) & ~(a[3] ^ b[3]);
    assign any_hi = en & (a[3] | b[3]);
endmodule`,
    revised: `// Implementation: pure standard-cell netlist resolved from Liberty functions
module alu_slice (
    input  wire [3:0] a,
    input  wire [3:0] b,
    input  wire       sel,
    input  wire       en,
    output wire [3:0] y,
    output wire       eq_all,
    output wire       any_hi
);
    wire sel_n, en_n;
    wire [3:0] m_n;
    wire eq0, eq1, eq2, eq3, eq01_n, eq23_n, any_hi_n;

    INV u_seln (.A(sel), .Y(sel_n));
    INV u_enn  (.A(en),  .Y(en_n));

    AOI22 u_m0 (.A1(sel_n), .A2(a[0]), .B1(sel), .B2(b[0]), .Y(m_n[0]));
    AOI22 u_m1 (.A1(sel_n), .A2(a[1]), .B1(sel), .B2(b[1]), .Y(m_n[1]));
    AOI22 u_m2 (.A1(sel_n), .A2(a[2]), .B1(sel), .B2(b[2]), .Y(m_n[2]));
    AOI22 u_m3 (.A1(sel_n), .A2(a[3]), .B1(sel), .B2(b[3]), .Y(m_n[3]));

    NOR2 u_y0 (.A(m_n[0]), .B(en_n), .Y(y[0]));
    NOR2 u_y1 (.A(m_n[1]), .B(en_n), .Y(y[1]));
    NOR2 u_y2 (.A(m_n[2]), .B(en_n), .Y(y[2]));
    NOR2 u_y3 (.A(m_n[3]), .B(en_n), .Y(y[3]));

    XNOR2 u_eq0 (.A(a[0]), .B(b[0]), .Y(eq0));
    XNOR2 u_eq1 (.A(a[1]), .B(b[1]), .Y(eq1));
    XNOR2 u_eq2 (.A(a[2]), .B(b[2]), .Y(eq2));
    XNOR2 u_eq3 (.A(a[3]), .B(b[3]), .Y(eq3));

    NAND2 u_eq01 (.A(eq0),    .B(eq1),    .Y(eq01_n));
    NAND2 u_eq23 (.A(eq2),    .B(eq3),    .Y(eq23_n));
    NOR2  u_eq   (.A(eq01_n), .B(eq23_n), .Y(eq_all));

    OAI21 u_hi_n (.A1(a[3]), .A2(b[3]), .B(en), .Y(any_hi_n));
    INV   u_hi   (.A(any_hi_n), .Y(any_hi));
endmodule`,
    liberty: STDCELLS_LIBERTY,
    ecoTarget: "    XNOR2 u_eq2 (.A(a[2]), .B(b[2]), .Y(eq2));",
    ecoReplacement: "    XOR2  u_eq2 (.A(a[2]), .B(b[2]), .Y(eq2)); // ECO bug: swapped XNOR2 for XOR2 on bit 2",
    ecoNote: "ECO fault injected in Revised alu_slice: replaced XNOR2 with XOR2 on bit-2 equality cell u_eq2. Outputs y[3:0] and any_hi stay EQUIVALENT while eq_all fails with an exact witness."
  },
  {
    id: "carry-polarity-eco",
    num: "03",
    tag: "NON-EQUIVALENT · WITNESS",
    tagKind: "bug",
    name: "Carry-Chain Polarity ECO Bug",
    desc: "Active-low carry term wired uncomplemented on bit 3; pinpoints exact vector.",
    openLiberty: false,
    startsBuggy: true,
    golden: `// Reference: 6-bit carry-chain adder with lower-half zero detector
module adder6_eco (
    input  wire [5:0] a,
    input  wire [5:0] b,
    input  wire       cin,
    output wire [5:0] sum,
    output wire       cout,
    output wire       low_zero
);
    wire [6:0] c;

    assign c[0]     = cin;
    assign sum      = a ^ b ^ c[5:0];
    assign c[6:1]   = (a & b) | ((a ^ b) & c[5:0]);
    assign cout     = c[6];
    assign low_zero = ~(sum[0] | sum[1] | sum[2]);
endmodule`,
    revised: `// Revised netlist with a subtle post-routing ECO bug on stage-3 carry u_c3
module adder6_eco (
    input  wire [5:0] a,
    input  wire [5:0] b,
    input  wire       cin,
    output wire [5:0] sum,
    output wire       cout,
    output wire       low_zero
);
    wire [5:0] p;
    wire [5:0] gn;
    wire [5:0] tn;
    wire [6:0] c;

    assign c[0] = cin;

    XOR2  u_p0 (.A(a[0]),  .B(b[0]),  .Y(p[0]));
    NAND2 u_g0 (.A(a[0]),  .B(b[0]),  .Y(gn[0]));
    NAND2 u_t0 (.A(p[0]),  .B(c[0]),  .Y(tn[0]));
    NAND2 u_c0 (.A(gn[0]), .B(tn[0]), .Y(c[1]));
    XOR2  u_s0 (.A(p[0]),  .B(c[0]),  .Y(sum[0]));

    XOR2  u_p1 (.A(a[1]),  .B(b[1]),  .Y(p[1]));
    NAND2 u_g1 (.A(a[1]),  .B(b[1]),  .Y(gn[1]));
    NAND2 u_t1 (.A(p[1]),  .B(c[1]),  .Y(tn[1]));
    NAND2 u_c1 (.A(gn[1]), .B(tn[1]), .Y(c[2]));
    XOR2  u_s1 (.A(p[1]),  .B(c[1]),  .Y(sum[1]));

    XOR2  u_p2 (.A(a[2]),  .B(b[2]),  .Y(p[2]));
    NAND2 u_g2 (.A(a[2]),  .B(b[2]),  .Y(gn[2]));
    NAND2 u_t2 (.A(p[2]),  .B(c[2]),  .Y(tn[2]));
    NAND2 u_c2 (.A(gn[2]), .B(tn[2]), .Y(c[3]));
    XOR2  u_s2 (.A(p[2]),  .B(c[2]),  .Y(sum[2]));

    XOR2  u_p3 (.A(a[3]),  .B(b[3]),  .Y(p[3]));
    NAND2 u_g3 (.A(a[3]),  .B(b[3]),  .Y(gn[3]));
    NAND2 u_t3 (.A(p[3]),  .B(c[3]),  .Y(tn[3]));
    NAND2 u_c3 (.A(gn[3]), .B(p[3]),  .Y(c[4])); // ECO BUG: wired p[3] instead of active-low tn[3]
    XOR2  u_s3 (.A(p[3]),  .B(c[3]),  .Y(sum[3]));

    XOR2  u_p4 (.A(a[4]),  .B(b[4]),  .Y(p[4]));
    NAND2 u_g4 (.A(a[4]),  .B(b[4]),  .Y(gn[4]));
    NAND2 u_t4 (.A(p[4]),  .B(c[4]),  .Y(tn[4]));
    NAND2 u_c4 (.A(gn[4]), .B(tn[4]), .Y(c[5]));
    XOR2  u_s4 (.A(p[4]),  .B(c[4]),  .Y(sum[4]));

    XOR2  u_p5 (.A(a[5]),  .B(b[5]),  .Y(p[5]));
    NAND2 u_g5 (.A(a[5]),  .B(b[5]),  .Y(gn[5]));
    NAND2 u_t5 (.A(p[5]),  .B(c[5]),  .Y(tn[5]));
    NAND2 u_c5 (.A(gn[5]), .B(tn[5]), .Y(c[6]));
    XOR2  u_s5 (.A(p[5]),  .B(c[5]),  .Y(sum[5]));

    assign cout = c[6];
    NOR3 u_lz (.A(sum[0]), .B(sum[1]), .C(sum[2]), .Y(low_zero));
endmodule`,
    liberty: STDCELLS_LIBERTY,
    repairTarget: "    NAND2 u_c3 (.A(gn[3]), .B(p[3]),  .Y(c[4])); // ECO BUG: wired p[3] instead of active-low tn[3]",
    repairReplacement: "    NAND2 u_c3 (.A(gn[3]), .B(tn[3]), .Y(c[4])); // Repaired: restored active-low tn[3] carry input",
    repairNote: "ECO fault repaired on u_c3: reconnected active-low propagate NAND output tn[3] into c[4]. All 3 endpoints now prove EQUIVALENT with a RUP-verified DRAT certificate."
  },
  {
    id: "barrel-shifter8",
    num: "04",
    tag: "EQUIVALENT · SAT SWEPT",
    tagKind: "equiv",
    name: "8-bit Barrel Shifter Refactor",
    desc: "1->2->4 assign mux tree vs 4->2->1 MUX2 network & input-side zero tree.",
    openLiberty: false,
    golden: `// Reference: 8-bit left barrel rotator (stages 1 -> 2 -> 4, output zero detect)
module barrel8 (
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
endmodule`,
    revised: `// Implementation: reversed stages (4 -> 2 -> 1), post-enable MUX2, input NOR/AND zero flag
module barrel8 (
    input  wire [7:0] d,
    input  wire [2:0] sh,
    input  wire       en,
    output wire [7:0] q,
    output wire       zero
);
    wire [7:0] r4;
    wire [7:0] r2;
    wire [7:0] r1;
    wire [5:0] z;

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
endmodule`,
    liberty: STDCELLS_LIBERTY,
    ecoTarget: "    MUX2 u_r4_7 (.A(d[7]), .B(d[3]), .S(sh[2]), .Y(r4[7]));",
    ecoReplacement: "    MUX2 u_r4_7 (.A(d[7]), .B(d[2]), .S(sh[2]), .Y(r4[7])); // ECO bug: off-by-one shift tap d[2]",
    ecoNote: "ECO fault injected in Revised barrel8: miswired 4-bit shift tap u_r4_7 pin B to d[2] instead of d[3]. Solver finds a 12-bit witness with sh[2]=1 and en=1."
  }
];

const state = {
  worker: null,
  reqId: 0,
  pending: new Map(),
  wasmBytes: 0,
  activePresetIndex: 0,
  ecoMutated: false,
  lastResponse: null,
  lastRawJson: "{}"
};

const els = {};

function bindElements() {
  els.engineStatus = document.getElementById("engine-status");
  els.wallTimePill = document.getElementById("wall-time-pill");
  els.presetTabs = document.getElementById("preset-tabs");
  els.proveBtn = document.getElementById("prove-btn");
  els.ecoBtn = document.getElementById("eco-btn");
  els.resetBtn = document.getElementById("reset-btn");
  els.toggleRup = document.getElementById("toggle-rup");
  els.toggleSweep = document.getElementById("toggle-sweep");
  els.ecoBanner = document.getElementById("eco-banner");
  els.goldenEditor = document.getElementById("golden-editor");
  els.revisedEditor = document.getElementById("revised-editor");
  els.libertyEditor = document.getElementById("liberty-editor");
  els.libertyDrawer = document.getElementById("liberty-drawer");
  els.libertySummaryMeta = document.getElementById("liberty-summary-meta");
  els.goldMeta = document.getElementById("gold-meta");
  els.revisedMeta = document.getElementById("revised-meta");

  els.verdictBanner = document.getElementById("verdict-banner");
  els.verdictKicker = document.getElementById("verdict-kicker");
  els.verdictHeadline = document.getElementById("verdict-headline");
  els.verdictDetail = document.getElementById("verdict-detail");
  els.verdictStamp = document.getElementById("verdict-stamp");

  els.statInputs = document.getElementById("stat-inputs");
  els.statInputsSub = document.getElementById("stat-inputs-sub");
  els.statOutputs = document.getElementById("stat-outputs");
  els.statOutputsSub = document.getElementById("stat-outputs-sub");
  els.statAig = document.getElementById("stat-aig");
  els.statAigSub = document.getElementById("stat-aig-sub");
  els.statSweep = document.getElementById("stat-sweep");
  els.statSweepSub = document.getElementById("stat-sweep-sub");
  els.statCnf = document.getElementById("stat-cnf");
  els.statCnfSub = document.getElementById("stat-cnf-sub");
  els.statCdcl = document.getElementById("stat-cdcl");
  els.statCdclSub = document.getElementById("stat-cdcl-sub");
  els.statRup = document.getElementById("stat-rup");
  els.statRupSub = document.getElementById("stat-rup-sub");
  els.statWall = document.getElementById("stat-wall");
  els.statWallSub = document.getElementById("stat-wall-sub");

  els.graphFocusLabel = document.getElementById("graph-focus-label");
  els.miterSvg = document.getElementById("miter-svg");
  els.nodeInspector = document.getElementById("node-inspector");

  els.outputsSummaryLabel = document.getElementById("outputs-summary-label");
  els.outputsTbody = document.getElementById("outputs-tbody");
  els.certTitle = document.getElementById("certificate-panel-title");
  els.certSub = document.getElementById("certificate-panel-sub");
  els.witnessOrProofBody = document.getElementById("witness-or-proof-body");

  els.engineReportJson = document.getElementById("engine-report-json");
  els.fullEnvelopeJson = document.getElementById("full-envelope-json");
  els.jsonByteSize = document.getElementById("json-byte-size");
  els.copyReportBtn = document.getElementById("copy-report-btn");
  els.copyEnvelopeBtn = document.getElementById("copy-envelope-btn");
}

function escapeHtml(str) {
  return String(str)
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;")
    .replace(/"/g, "&quot;");
}

function formatKb(bytes) {
  if (!bytes) return "WASM";
  return `${Math.round(bytes / 1024)} KB`;
}

function callWorker(type, payload) {
  return new Promise((resolve, reject) => {
    const id = ++state.reqId;
    state.pending.set(id, { resolve, reject });
    state.worker.postMessage(Object.assign({ id, type }, payload));
  });
}

function initWorker() {
  const workerUrl = new URL("./assets/workbench-worker.js", window.location.href).href;
  const wasmUrl = new URL("./assets/wasm/formal_lec_wasm.wasm", window.location.href).href;
  state.worker = new Worker(workerUrl);
  state.worker.onmessage = (ev) => {
    const msg = ev.data || {};
    const entry = state.pending.get(msg.id);
    if (!entry) return;
    state.pending.delete(msg.id);
    if (msg.type === "error") {
      entry.reject(new Error(msg.error || "Unknown WASM worker failure"));
    } else {
      entry.resolve(msg);
    }
  };
  state.worker.onerror = (err) => {
    setEngineStatus("WORKER ERROR", "status-error");
    console.error("WASM worker error:", err);
  };
  return callWorker("init", { wasmUrl });
}

function setEngineStatus(text, cls) {
  els.engineStatus.textContent = text;
  els.engineStatus.className = `status-pill ${cls}`;
}

function updateEditorCounts() {
  const goldLines = els.goldenEditor.value.split("\n").length;
  const revLines = els.revisedEditor.value.split("\n").length;
  const cellMatches = els.libertyEditor.value.match(/\bcell\s*\(/g);
  const cellCount = cellMatches ? cellMatches.length : 0;
  els.goldMeta.textContent = `${goldLines} lines`;
  els.revisedMeta.textContent = `${revLines} lines`;
  els.libertySummaryMeta.textContent = `${cellCount} CMOS cells · click to inspect or edit Boolean pin functions`;
}

function renderPresetTabs() {
  els.presetTabs.innerHTML = PRESETS.map((preset, idx) => {
    const active = idx === state.activePresetIndex ? "is-active" : "";
    const tagCls = preset.tagKind === "bug" ? "tag-bug" : "tag-equiv";
    return `
      <button type="button" role="tab" aria-selected="${idx === state.activePresetIndex}"
              class="preset-card ${active}" data-preset-index="${idx}">
        <div class="preset-top">
          <span class="preset-num">${escapeHtml(preset.num)}</span>
          <span class="preset-tag ${tagCls}">${escapeHtml(preset.tag)}</span>
        </div>
        <div class="preset-name">${escapeHtml(preset.name)}</div>
        <div class="preset-desc">${escapeHtml(preset.desc)}</div>
      </button>
    `;
  }).join("");

  els.presetTabs.querySelectorAll(".preset-card").forEach((btn) => {
    btn.addEventListener("click", () => {
      const idx = Number(btn.getAttribute("data-preset-index"));
      loadPreset(idx, true);
    });
  });
}

function updateEcoButtonChrome() {
  const preset = PRESETS[state.activePresetIndex];
  if (preset.startsBuggy) {
    if (!state.ecoMutated) {
      els.ecoBtn.textContent = "Repair subtle ECO bug";
      els.ecoBtn.className = "btn btn-repair";
      els.resetBtn.hidden = true;
    } else {
      els.ecoBtn.textContent = "Re-inject subtle ECO bug";
      els.ecoBtn.className = "btn btn-danger";
      els.resetBtn.hidden = false;
    }
  } else {
    els.ecoBtn.textContent = "Inject subtle ECO bug";
    els.ecoBtn.className = "btn btn-danger";
    els.resetBtn.hidden = !state.ecoMutated;
  }
}

function loadPreset(index, autoSolve) {
  state.activePresetIndex = index;
  state.ecoMutated = false;
  const preset = PRESETS[index];
  els.goldenEditor.value = preset.golden;
  els.revisedEditor.value = preset.revised;
  els.libertyEditor.value = preset.liberty;
  els.libertyDrawer.open = Boolean(preset.openLiberty);
  els.ecoBanner.hidden = true;
  els.ecoBanner.textContent = "";
  els.ecoBanner.className = "eco-banner";
  renderPresetTabs();
  updateEcoButtonChrome();
  updateEditorCounts();
  if (autoSolve) {
    runProof();
  }
}

function injectOrToggleEcoBug() {
  const preset = PRESETS[state.activePresetIndex];
  const current = els.revisedEditor.value;

  if (preset.startsBuggy) {
    if (!state.ecoMutated && current.includes(preset.repairTarget)) {
      els.revisedEditor.value = current.replace(preset.repairTarget, preset.repairReplacement);
      state.ecoMutated = true;
      els.ecoBanner.textContent = preset.repairNote;
      els.ecoBanner.className = "eco-banner is-repaired";
      els.ecoBanner.hidden = false;
    } else {
      loadPreset(state.activePresetIndex, true);
      return;
    }
  } else if (preset.ecoTarget && current.includes(preset.ecoTarget)) {
    els.revisedEditor.value = current.replace(preset.ecoTarget, preset.ecoReplacement);
    state.ecoMutated = true;
    els.ecoBanner.textContent = preset.ecoNote;
    els.ecoBanner.className = "eco-banner";
    els.ecoBanner.hidden = false;
  } else {
    // Generic fallback mutation for custom user-edited Verilog netlists
    let mutated = null;
    let note = "";
    if (current.includes(" ^ ")) {
      mutated = current.replace(" ^ ", " | ");
      note = "ECO fault injected in custom Revised Verilog: replaced bitwise XOR (^) with OR (|).";
    } else if (current.includes(" & ")) {
      mutated = current.replace(" & ", " | ");
      note = "ECO fault injected in custom Revised Verilog: replaced bitwise AND (&) with OR (|).";
    } else if (current.includes("NAND2")) {
      mutated = current.replace("NAND2", "AND2 ");
      note = "ECO fault injected in custom Revised Verilog: replaced NAND2 instance with AND2.";
    } else if (current.includes("XNOR2")) {
      mutated = current.replace("XNOR2", "XOR2 ");
      note = "ECO fault injected in custom Revised Verilog: replaced XNOR2 instance with XOR2.";
    }
    if (mutated && mutated !== current) {
      els.revisedEditor.value = mutated;
      state.ecoMutated = true;
      els.ecoBanner.textContent = note;
      els.ecoBanner.className = "eco-banner";
      els.ecoBanner.hidden = false;
    }
  }

  updateEcoButtonChrome();
  updateEditorCounts();
  runProof();
}

async function runProof() {
  setEngineStatus("SOLVING MITER...", "status-solving");
  const request = {
    golden_verilog: els.goldenEditor.value,
    revised_verilog: els.revisedEditor.value,
    liberty: els.libertyEditor.value,
    verify_rup: Boolean(els.toggleRup.checked),
    sweep: Boolean(els.toggleSweep.checked)
  };

  try {
    const { response, rawJson, wallMs } = await callWorker("solve", { request });
    state.lastResponse = response;
    state.lastRawJson = rawJson;
    setEngineStatus(`READY · ${formatKb(state.wasmBytes)} WASM`, "status-ready");
    els.wallTimePill.textContent = `${wallMs.toFixed(2)} ms`;
    renderResponse(response, rawJson, wallMs);
  } catch (err) {
    setEngineStatus("SOLVE ERROR", "status-error");
    els.verdictBanner.className = "verdict-banner verdict-error";
    els.verdictHeadline.textContent = "WASM ENGINE EXCEPTION";
    els.verdictDetail.textContent = err.message || String(err);
    els.verdictStamp.textContent = "ERROR";
  }
}

function renderResponse(resp, rawJson, wallMs) {
  const s = resp.stats;
  els.statWall.textContent = `${wallMs.toFixed(2)} ms`;
  els.statWallSub.textContent = "wasm32-wasip1 worker";

  if (resp.status === "PARSE_ERROR" || resp.status === "INCOMPARABLE") {
    els.verdictBanner.className = "verdict-banner verdict-error";
    const err = resp.error || {};
    const loc = err.line ? ` (line ${err.line})` : "";
    els.verdictKicker.textContent = `DIAGNOSTIC · ${(err.stage || "ELABORATION").toUpperCase()}${loc}`;
    els.verdictHeadline.textContent = resp.status === "PARSE_ERROR" ? "SYNTAX / MODEL PARSE ERROR" : "NETLIST KEY-POINT MISMATCH";
    els.verdictDetail.textContent = err.message || "Unable to build equivalence miter.";
    els.verdictStamp.textContent = resp.status;
    renderErrorInspector(err);
    renderJsonBlocks(resp, rawJson);
    renderEmptySchematic(err.message || "Fix parse or port mismatch to render AIG miter.");
    return;
  }

  const spaceText = s.primary_input_bits <= 30
    ? `${(2 ** s.primary_input_bits).toLocaleString()} input vectors`
    : `2^${s.primary_input_bits} input vectors`;

  if (resp.status === "EQUIVALENT") {
    els.verdictBanner.className = "verdict-banner verdict-equivalent";
    els.verdictKicker.textContent = "FORMAL MITER VERDICT · UNSATISFIABLE MITER";
    const rupSuffix = s.rup_verdict === "VERIFIED"
      ? " · RUP DRAT PROOF VERIFIED"
      : (s.rup_verdict === "SKIPPED" ? " · RUP CHECK SKIPPED" : "");
    els.verdictHeadline.textContent = `EQUIVALENT${rupSuffix}`;
    els.verdictDetail.textContent =
      `All ${s.compared_endpoints} compared endpoints (${s.compared_output_bits} output bits) proved mathematically identical across ${spaceText} in ${wallMs.toFixed(2)} ms.`;
    els.verdictStamp.textContent = s.rup_verdict === "VERIFIED" ? "RUP VERIFIED" : "EQUIVALENT";
  } else {
    const diffCount = resp.outputs.filter((o) => !o.equivalent).length;
    els.verdictBanner.className = "verdict-banner verdict-non-equivalent";
    els.verdictKicker.textContent = "FORMAL MITER VERDICT · SATISFIABLE DIFFERENCE CONE";
    els.verdictHeadline.textContent = "NON-EQUIVALENT · COUNTEREXAMPLE WITNESS FOUND";
    els.verdictDetail.textContent =
      `${diffCount} of ${s.compared_endpoints} compared endpoints diverge. Concrete ${s.primary_input_bits}-bit input vector verified by AIG simulation in ${wallMs.toFixed(2)} ms.`;
    els.verdictStamp.textContent = "COUNTEREXAMPLE";
  }

  els.statInputs.textContent = `${s.primary_input_ports} ports · ${s.primary_input_bits}b`;
  els.statInputsSub.textContent = s.state_key_points > 0
    ? `+ ${s.state_key_points} state cut(s) · ${spaceText}`
    : spaceText;

  const eqEndpoints = resp.outputs.filter((o) => o.equivalent).length;
  els.statOutputs.textContent = `${s.compared_endpoints} ports · ${s.compared_output_bits}b`;
  els.statOutputsSub.textContent = `${eqEndpoints}/${s.compared_endpoints} endpoints equivalent`;

  els.statAig.textContent = `${s.aig_and_before_hashing} -> ${s.aig_and_after_hashing} -> ${s.aig_and_after_sweeping}`;
  els.statAigSub.textContent = `raw -> hashed -> swept (${s.aig_and_with_miter} w/ miter)`;

  els.statSweep.textContent = `${s.sweep_merged_nodes} merged`;
  els.statSweepSub.textContent = `${s.sweep_refuted_candidates} refuted · ${s.swept_identical_bits}/${s.compared_output_bits}b folded`;

  els.statCnf.textContent = `${s.cnf_variables}v · ${s.cnf_clauses}c`;
  els.statCnfSub.textContent = `${s.liberty_cells} Liberty cells in scope`;

  els.statCdcl.textContent = `${s.cdcl_conflicts}c · ${s.cdcl_decisions}d`;
  els.statCdclSub.textContent = `${s.cdcl_propagations.toLocaleString()} unit propagations`;

  els.statRup.className = "stat-value";
  if (s.rup_verdict === "VERIFIED") {
    els.statRup.textContent = `${s.rup_proof_clauses} steps · VERIFIED`;
    els.statRup.classList.add("is-cyan");
    els.statRupSub.textContent = "formal_lec::rup::check OK";
  } else if (resp.status === "NON_EQUIVALENT") {
    els.statRup.textContent = "SAT WITNESS";
    els.statRup.classList.add("is-red");
    els.statRupSub.textContent = "miter root = 1 replayed";
  } else {
    els.statRup.textContent = s.rup_verdict;
    els.statRupSub.textContent = "certificate check disabled";
  }

  renderOutputsTable(resp);
  renderCertificateOrWitness(resp);
  renderMiterSvg(resp.miter_graph);
  renderJsonBlocks(resp, rawJson);
}

function renderOutputsTable(resp) {
  const eqCount = resp.outputs.filter((o) => o.equivalent).length;
  els.outputsSummaryLabel.textContent = `${eqCount} of ${resp.outputs.length} endpoints match`;

  els.outputsTbody.innerHTML = resp.outputs.map((out) => {
    const badge = out.equivalent
      ? `<span class="badge-status badge-eq">EQUIVALENT</span>`
      : `<span class="badge-status badge-neq">NON-EQUIVALENT</span>`;
    const diffInfo = (!out.equivalent && out.differing_bits && out.differing_bits.length > 0)
      ? `<div class="stat-sub">diff bits: [${out.differing_bits.join(", ")}]</div>`
      : "";
    return `
      <tr>
        <td>
          <strong>${escapeHtml(out.range_label)}</strong>
          <div class="stat-sub">${escapeHtml(out.kind)}</div>
        </td>
        <td>${out.width}b</td>
        <td>${escapeHtml(out.resolution)}${diffInfo}</td>
        <td>${badge}</td>
      </tr>
    `;
  }).join("");
}

function formatDiffBitsHtml(bits, mask) {
  let out = "";
  for (let i = 0; i < bits.length; i++) {
    const cls = mask[i] === "1" ? "bit-diff" : "bit-match";
    out += `<span class="${cls}">${escapeHtml(bits[i])}</span>`;
  }
  return `<span class="bit-row">${out}</span>`;
}

function renderCertificateOrWitness(resp) {
  if (resp.status === "EQUIVALENT") {
    els.certTitle.textContent = "RUP-VERIFIED DRAT UNSAT CERTIFICATE";
    const cert = resp.rup_certificate;
    if (!cert) {
      els.certSub.textContent = "RUP verification skipped";
      els.witnessOrProofBody.innerHTML = `<p class="empty-cell">Enable "Verify RUP DRAT certificate" above to check every learned CDCL clause via independent Reverse Unit Propagation.</p>`;
      return;
    }
    els.certSub.textContent = `${cert.dimacs_header} · ${cert.total_steps} DRAT steps`;
    const truncNote = cert.truncated
      ? `<div class="stat-sub">Showing bounded preview (${cert.drat_preview.length} of ${cert.total_steps} steps, ending with empty-clause refutation 0).</div>`
      : `<div class="stat-sub">Complete DRAT refutation trace (${cert.total_steps} steps, ending with empty clause 0).</div>`;
    els.witnessOrProofBody.innerHTML = `
      <div class="cert-meta-box">
        <div class="cert-title-line">
          <span>CHECKER: <code>formal_lec::rup::check(&amp;cnf, &amp;proof)</code></span>
          <span class="badge-status badge-eq">${escapeHtml(cert.verdict)}</span>
        </div>
        <div>BASIS: <code>${escapeHtml(cert.proof_basis)}</code> · HEADER: <code>${escapeHtml(cert.dimacs_header)}</code> · LEARNED LEMMAS: <strong>${cert.learned_lemmas}</strong></div>
        ${truncNote}
      </div>
      <pre class="drat-pre">${escapeHtml(cert.drat_preview.join("\n"))}</pre>
    `;
    return;
  }

  // NON_EQUIVALENT witness inspector
  els.certTitle.textContent = "CONCRETE COUNTEREXAMPLE WITNESS";
  const failing = resp.outputs.filter((o) => !o.equivalent && o.counterexample);
  const first = failing[0];
  if (!first) {
    els.certSub.textContent = "Witness unavailable";
    els.witnessOrProofBody.innerHTML = `<p class="empty-cell">No counterexample witness payload found.</p>`;
    return;
  }
  const cex = first.counterexample;
  els.certSub.textContent = `Primary stimulus separating ${failing.map((f) => f.name).join(", ")}`;

  const inputRows = cex.inputs.map((sig) => `
    <tr>
      <td><strong>${escapeHtml(sig.name)}</strong> (${sig.width}b)</td>
      <td><code>${escapeHtml(sig.binary)}</code></td>
      <td><code>${escapeHtml(sig.hex)}</code></td>
    </tr>
  `).join("");

  const mismatchRows = failing.map((out) => {
    const c = out.counterexample;
    return `
      <tr>
        <td><strong>${escapeHtml(out.range_label)}</strong></td>
        <td>${formatDiffBitsHtml(c.golden_value.bits, c.xor_mask)} <span class="stat-sub">(${escapeHtml(c.golden_value.hex)})</span></td>
        <td>${formatDiffBitsHtml(c.revised_value.bits, c.xor_mask)} <span class="stat-sub">(${escapeHtml(c.revised_value.hex)})</span></td>
        <td><code>${escapeHtml(c.xor_mask)}</code></td>
      </tr>
    `;
  }).join("");

  els.witnessOrProofBody.innerHTML = `
    <div class="json-subhead">PRIMARY INPUT BIT VECTOR (REPLAYED IN AIG SIMULATOR)</div>
    <div class="table-wrap">
      <table class="data-table">
        <thead>
          <tr><th>INPUT PORT</th><th>SIZED BINARY</th><th>HEX</th></tr>
        </thead>
        <tbody>${inputRows}</tbody>
      </table>
    </div>
    <div class="json-subhead">DIVERGING OUTPUTS (RED UNDERLINE MARKS GOLDEN != REVISED BITS)</div>
    <div class="table-wrap">
      <table class="data-table">
        <thead>
          <tr><th>OUTPUT</th><th>GOLDEN</th><th>REVISED</th><th>XOR MASK</th></tr>
        </thead>
        <tbody>${mismatchRows}</tbody>
      </table>
    </div>
  `;
}

function renderErrorInspector(err) {
  els.outputsSummaryLabel.textContent = "0 endpoints compared";
  els.outputsTbody.innerHTML = `<tr><td colspan="4" class="empty-cell">Comparison halted before miter solve.</td></tr>`;
  els.certTitle.textContent = "ELABORATION & PARSER DIAGNOSTICS";
  els.certSub.textContent = err.stage || "diagnostic";
  const diags = Array.isArray(err.diagnostics) && err.diagnostics.length > 0
    ? err.diagnostics.map((d) =>
      `[${d.kind}]${d.side ? ` (${d.side})` : ""} ${d.name}: ${d.detail}`
    ).join("\n")
    : (err.message || "Unknown diagnostic");
  els.witnessOrProofBody.innerHTML = `<pre class="drat-pre">${escapeHtml(diags)}</pre>`;
}

function renderJsonBlocks(resp, rawJson) {
  els.engineReportJson.textContent = resp.engine_report
    ? JSON.stringify(resp.engine_report)
    : JSON.stringify({ verdict: resp.verdict, error: resp.error });
  els.fullEnvelopeJson.textContent = JSON.stringify(resp, null, 2);
  els.jsonByteSize.textContent = `${rawJson.length.toLocaleString()} bytes`;
}

function renderEmptySchematic(message) {
  els.graphFocusLabel.textContent = "No miter graph";
  els.miterSvg.setAttribute("viewBox", "0 0 1080 220");
  els.miterSvg.innerHTML = `
    <rect x="0" y="0" width="1080" height="220" fill="#0b0e13"/>
    <text x="540" y="114" fill="#ffa028" font-family="monospace" font-size="13" text-anchor="middle">${escapeHtml(message)}</text>
  `;
}

function renderMiterSvg(graph) {
  if (!graph || !Array.isArray(graph.nodes) || graph.nodes.length === 0) {
    renderEmptySchematic("Empty miter cone.");
    return;
  }

  els.graphFocusLabel.textContent = graph.focus_label;

  const width = 1120;
  const maxLayer = Math.max(2, graph.max_layer);
  const byLayer = new Map();
  for (const node of graph.nodes) {
    if (!byLayer.has(node.layer)) byLayer.set(node.layer, []);
    byLayer.get(node.layer).push(node);
  }

  const laneOrder = { gold: 0, shared: 1, revised: 2, input: 1, miter: 1 };
  for (const list of byLayer.values()) {
    list.sort((a, b) => {
      const la = laneOrder[a.lane] ?? 1;
      const lb = laneOrder[b.lane] ?? 1;
      if (la !== lb) return la - lb;
      return (a.aig_node_id ?? 0) - (b.aig_node_id ?? 0);
    });
  }

  let maxInputOrXorCount = 1;
  const maxLaneCounts = { gold: 1, shared: 1, revised: 1 };
  for (const [layer, list] of byLayer.entries()) {
    const isInternalAndLayer = layer > 0 && layer < maxLayer - 1;
    if (isInternalAndLayer) {
      for (const lane of ["gold", "shared", "revised"]) {
        const c = list.filter((n) => n.lane === lane).length;
        if (c > maxLaneCounts[lane]) maxLaneCounts[lane] = c;
      }
    } else if (list.length > maxInputOrXorCount) {
      maxInputOrXorCount = list.length;
    }
  }

  const nodePitch = 30;
  const bandLabelAllowance = 36;
  const goldBandH = Math.max(64, maxLaneCounts.gold * nodePitch + bandLabelAllowance);
  const sharedBandH = Math.max(64, maxLaneCounts.shared * nodePitch + bandLabelAllowance);
  const revisedBandH = Math.max(64, maxLaneCounts.revised * nodePitch + bandLabelAllowance);
  const bandsTotalH = goldBandH + sharedBandH + revisedBandH + 24;
  const outerColH = maxInputOrXorCount * 34;

  const padX = 76;
  const padTop = 44;
  const padBottom = 32;
  const usableH = Math.max(320, bandsTotalH, outerColH);
  const height = padTop + usableH + padBottom;
  const usableW = width - padX * 2;

  const scale = usableH / bandsTotalH;
  const ySplit1 = padTop + goldBandH * scale;
  const ySplit2 = ySplit1 + (sharedBandH + 12) * scale;
  const bandRanges = {
    gold: [padTop + 20, ySplit1 - 16],
    shared: [ySplit1 + 32, ySplit2 - 16],
    revised: [ySplit2 + 32, padTop + usableH - 12]
  };

  const positions = new Map();

  for (const [layer, list] of byLayer.entries()) {
    const x = padX + (layer / maxLayer) * usableW;
    const isInternalAndLayer = layer > 0 && layer < maxLayer - 1;

    if (isInternalAndLayer) {
      const bands = {
        gold: list.filter((n) => n.lane === "gold"),
        shared: list.filter((n) => n.lane === "shared"),
        revised: list.filter((n) => n.lane === "revised")
      };
      for (const lane of ["gold", "shared", "revised"]) {
        const items = bands[lane];
        const [y0, y1] = bandRanges[lane];
        items.forEach((node, idx) => {
          const y = items.length === 1
            ? (y0 + y1) / 2
            : y0 + (idx / (items.length - 1)) * Math.max(0, y1 - y0);
          positions.set(node.id, { x, y, node });
        });
      }
    } else {
      list.forEach((node, idx) => {
        const y = list.length === 1
          ? padTop + usableH / 2
          : (padTop + 14) + (idx / (list.length - 1)) * (usableH - 28);
        positions.set(node.id, { x, y, node });
      });
    }
  }

  // Background grid + lane guides
  const parts = [];
  parts.push(`<rect x="0" y="0" width="${width}" height="${height}" fill="#0b0e13"/>`);

  for (let gx = 40; gx < width; gx += 40) {
    parts.push(`<line x1="${gx}" y1="0" x2="${gx}" y2="${height}" stroke="#121821" stroke-width="1"/>`);
  }
  for (let gy = 40; gy < height; gy += 40) {
    parts.push(`<line x1="0" y1="${gy}" x2="${width}" y2="${gy}" stroke="#121821" stroke-width="1"/>`);
  }

  // Band dividers and labels
  const bandX0 = padX + (0.55 / maxLayer) * usableW;
  const bandX1 = padX + ((maxLayer - 1.45) / maxLayer) * usableW;
  if (bandX1 > bandX0 + 80) {
    parts.push(`<line x1="${bandX0}" y1="${ySplit1.toFixed(1)}" x2="${bandX1}" y2="${ySplit1.toFixed(1)}" stroke="#1d2430" stroke-dasharray="4 4" stroke-width="1"/>`);
    parts.push(`<line x1="${bandX0}" y1="${ySplit2.toFixed(1)}" x2="${bandX1}" y2="${ySplit2.toFixed(1)}" stroke="#1d2430" stroke-dasharray="4 4" stroke-width="1"/>`);
    parts.push(`<text x="${bandX0 + 6}" y="${padTop - 4}" fill="#cc7d1a" font-family="monospace" font-size="10" letter-spacing="1.2">GOLDEN AIG CONE</text>`);
    parts.push(`<text x="${bandX0 + 6}" y="${(ySplit1 + 13).toFixed(1)}" fill="#8d97a5" font-family="monospace" font-size="10" letter-spacing="1.2">SHARED HASHED AIG</text>`);
    parts.push(`<text x="${bandX0 + 6}" y="${(ySplit2 + 13).toFixed(1)}" fill="#2aa8b0" font-family="monospace" font-size="10" letter-spacing="1.2">REVISED AIG CONE</text>`);
  }
  parts.push(`<text x="${padX}" y="22" fill="#8d97a5" font-family="monospace" font-size="10" text-anchor="middle" letter-spacing="1">INPUTS</text>`);
  const xorX = padX + ((maxLayer - 1) / maxLayer) * usableW;
  parts.push(`<text x="${xorX}" y="22" fill="#8d97a5" font-family="monospace" font-size="10" text-anchor="middle" letter-spacing="1">MITER XOR</text>`);
  parts.push(`<text x="${padX + usableW}" y="22" fill="#8d97a5" font-family="monospace" font-size="10" text-anchor="middle" letter-spacing="1">PROOF SINK</text>`);

  // Draw edges
  for (const edge of graph.edges) {
    const src = positions.get(edge.from);
    const dst = positions.get(edge.to);
    if (!src || !dst) continue;

    const x1 = src.x + 26;
    const y1 = src.y;
    const x2 = dst.x - 28;
    const y2 = dst.y;
    const midX = (x1 + x2) / 2;

    let stroke = "#2a3342";
    let strokeW = 1.25;
    if (edge.sensitized && dst.node.differs) {
      stroke = "#ff4d4d";
      strokeW = 2.1;
    } else if (edge.sensitized) {
      stroke = "#9c3b3b";
      strokeW = 1.5;
    } else if (edge.role === "gold_probe") {
      stroke = "#cc7d1a";
      strokeW = 1.45;
    } else if (edge.role === "revised_probe") {
      stroke = "#2aa8b0";
      strokeW = 1.45;
    } else if (edge.role === "miter_disjunct") {
      stroke = "#3ee0e8";
      strokeW = 1.45;
    }

    const dash = edge.inverted ? ` stroke-dasharray="4 2"` : "";
    parts.push(
      `<path d="M ${x1.toFixed(1)} ${y1.toFixed(1)} C ${midX.toFixed(1)} ${y1.toFixed(1)}, ${midX.toFixed(1)} ${y2.toFixed(1)}, ${x2.toFixed(1)} ${y2.toFixed(1)}" fill="none" stroke="${stroke}" stroke-width="${strokeW}"${dash}/>`
    );

    if (edge.inverted) {
      parts.push(
        `<circle cx="${(x2 - 3.5).toFixed(1)}" cy="${y2.toFixed(1)}" r="3.2" fill="#0b0e13" stroke="#ffa028" stroke-width="1.4"/>`
      );
    }
  }

  // Draw nodes
  for (const { x, y, node } of positions.values()) {
    let fill = "#10141b";
    let stroke = "#8d97a5";
    let textFill = "#c6cdd6";
    let boxW = 54;
    let boxH = 24;

    if (node.kind === "input" || node.kind === "state" || node.kind === "const0") {
      fill = "#10141b";
      stroke = "#c6cdd6";
      boxW = 58;
    } else if (node.kind === "cut_cone") {
      fill = "#161b24";
      stroke = "#8d97a5";
      boxW = 62;
    } else if (node.kind === "and_gold") {
      fill = "#22170c";
      stroke = "#ffa028";
      textFill = "#ffa028";
      boxW = 48;
    } else if (node.kind === "and_shared") {
      fill = "#161e29";
      stroke = "#c6cdd6";
      textFill = "#eef2f7";
      boxW = 48;
    } else if (node.kind === "and_revised") {
      fill = "#0d2026";
      stroke = "#3ee0e8";
      textFill = "#3ee0e8";
      boxW = 48;
    } else if (node.kind === "miter_xor") {
      boxW = 68;
      boxH = 27;
      if (node.differs) {
        fill = "#2b1015";
        stroke = "#ff4d4d";
        textFill = "#ff4d4d";
      } else {
        fill = "#0e2027";
        stroke = "#3ee0e8";
        textFill = "#3ee0e8";
      }
    } else if (node.kind === "miter_root") {
      boxW = 78;
      boxH = 36;
      if (node.differs) {
        fill = "#321016";
        stroke = "#ff4d4d";
        textFill = "#ff4d4d";
      } else {
        fill = "#0d252c";
        stroke = "#3ee0e8";
        textFill = "#3ee0e8";
      }
    }

    const rx = (x - boxW / 2).toFixed(1);
    const ry = (y - boxH / 2).toFixed(1);
    const sub = node.sublabel ? ` (${node.sublabel})` : "";
    const inspectorText =
      `NODE ${node.label}${sub} · kind=${node.kind} · lane=${node.lane} · depth=${node.layer}` +
      (node.aig_node_id !== null && node.aig_node_id !== undefined ? ` · aig_id=${node.aig_node_id}` : "") +
      (node.value !== null && node.value !== undefined ? ` · witness_val=${node.value ? 1 : 0}` : "");

    parts.push(`<g class="svg-node-group" data-inspect="${escapeHtml(inspectorText)}">`);
    parts.push(
      `<rect x="${rx}" y="${ry}" width="${boxW}" height="${boxH}" fill="${fill}" stroke="${stroke}" stroke-width="${node.differs ? 2 : 1.3}"/>`
    );

    if (node.sublabel && (node.kind === "miter_xor" || node.kind === "miter_root")) {
      parts.push(
        `<text x="${x.toFixed(1)}" y="${(y - 2).toFixed(1)}" fill="${textFill}" font-family="monospace" font-size="10.5" font-weight="700" text-anchor="middle">${escapeHtml(node.label)}</text>`
      );
      parts.push(
        `<text x="${x.toFixed(1)}" y="${(y + 9).toFixed(1)}" fill="#c6cdd6" font-family="monospace" font-size="8.5" text-anchor="middle">${escapeHtml(node.sublabel)}</text>`
      );
    } else {
      const labelText = node.value !== null && node.value !== undefined && node.kind === "input"
        ? `${node.label}=${node.value ? 1 : 0}`
        : node.label;
      parts.push(
        `<text x="${x.toFixed(1)}" y="${(y + 3.5).toFixed(1)}" fill="${textFill}" font-family="monospace" font-size="10.5" font-weight="700" text-anchor="middle">${escapeHtml(labelText)}</text>`
      );
    }
    parts.push(`</g>`);
  }

  els.miterSvg.setAttribute("viewBox", `0 0 ${width} ${height}`);
  els.miterSvg.innerHTML = parts.join("");

  els.miterSvg.querySelectorAll(".svg-node-group").forEach((g) => {
    const show = () => {
      els.nodeInspector.textContent = g.getAttribute("data-inspect");
    };
    g.addEventListener("mouseenter", show);
    g.addEventListener("click", show);
  });
}

async function copyText(button, text, label) {
  try {
    await navigator.clipboard.writeText(text);
    button.textContent = "COPIED TO CLIPBOARD";
    setTimeout(() => {
      button.textContent = label;
    }, 1400);
  } catch (_) {
    button.textContent = "COPY FAILED";
  }
}

async function boot() {
  bindElements();
  const params = new URLSearchParams(window.location.search);
  const presetParam = params.get("preset");
  let initialIndex = 0;
  if (presetParam) {
    const byId = PRESETS.findIndex((p) => p.id === presetParam || p.num === presetParam);
    const byNum = Number(presetParam) - 1;
    if (byId >= 0) {
      initialIndex = byId;
    } else if (Number.isInteger(byNum) && byNum >= 0 && byNum < PRESETS.length) {
      initialIndex = byNum;
    }
  }
  loadPreset(initialIndex, false);

  els.proveBtn.addEventListener("click", () => runProof());
  els.ecoBtn.addEventListener("click", () => injectOrToggleEcoBug());
  els.resetBtn.addEventListener("click", () => loadPreset(state.activePresetIndex, true));
  els.toggleRup.addEventListener("change", () => runProof());
  els.toggleSweep.addEventListener("change", () => runProof());

  for (const ed of [els.goldenEditor, els.revisedEditor, els.libertyEditor]) {
    ed.addEventListener("input", updateEditorCounts);
    ed.addEventListener("keydown", (ev) => {
      if ((ev.metaKey || ev.ctrlKey) && ev.key === "Enter") {
        ev.preventDefault();
        runProof();
      }
    });
  }

  els.copyReportBtn.addEventListener("click", () => {
    copyText(els.copyReportBtn, els.engineReportJson.textContent, "Copy Engine Report JSON");
  });
  els.copyEnvelopeBtn.addEventListener("click", () => {
    copyText(els.copyEnvelopeBtn, els.fullEnvelopeJson.textContent, "Copy Full Envelope JSON");
  });

  try {
    const ready = await initWorker();
    state.wasmBytes = ready.wasmBytes || 0;
    setEngineStatus(`READY · ${formatKb(state.wasmBytes)} WASM`, "status-ready");
    if (params.get("eco") === "1") {
      injectOrToggleEcoBug();
    } else {
      await runProof();
    }
  } catch (err) {
    setEngineStatus("WASM LOAD FAILED", "status-error");
    els.verdictBanner.className = "verdict-banner verdict-error";
    els.verdictHeadline.textContent = "FAILED TO INITIALIZE WASM WORKER";
    els.verdictDetail.textContent = err.message || String(err);
    els.verdictStamp.textContent = "ERROR";
  }
}

document.addEventListener("DOMContentLoaded", boot);
