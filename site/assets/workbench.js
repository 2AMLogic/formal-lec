/* Interactive combinational equivalence workbench controller for formal-lec.2amlogic.com */
"use strict";

const PALETTE = {
  night950: "#0b0e13",
  night900: "#10141b",
  night800: "#161b24",
  night700: "#232a36",
  fog400: "#8d97a5",
  fog200: "#c6cdd6",
  orange: "#ffa028",
  orangeDim: "#cc7d1a",
  cyan: "#3ee0e8",
  cyanDim: "#2aa8b0",
  red: "#ff4d4d"
};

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
    shortName: "4b Adder CLA",
    tagKind: "equiv",
    name: "4-bit Ripple vs Carry-Lookahead",
    desc: "Serial carry chain proved equal to expanded parallel lookahead cells.",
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
    shortName: "Liberty AOI/OAI",
    tagKind: "equiv",
    name: "Liberty AOI/OAI & De Morgan",
    desc: "RTL equations vs CMOS AOI22, OAI21, XNOR2, and NAND/NOR duals.",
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
    shortName: "Polarity ECO",
    tagKind: "bug",
    name: "Carry-Chain Polarity ECO Bug",
    desc: "Active-low carry term wired uncomplemented on bit 3; pinpoints exact vector.",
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
    shortName: "8b Barrel",
    tagKind: "equiv",
    name: "8-bit Barrel Shifter Refactor",
    desc: "1->2->4 assign mux tree vs 4->2->1 MUX2 network & input-side zero tree.",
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
  activeTab: "proof",
  ecoMutated: false,
  lastResponse: null,
  lastRawJson: "{}"
};

const els = {};

function bindElements() {
  els.engineStatus = document.getElementById("engine-status");
  els.presetTabs = document.getElementById("preset-tabs");
  els.proveBtn = document.getElementById("prove-btn");
  els.ecoBtn = document.getElementById("eco-btn");
  els.resetBtn = document.getElementById("reset-btn");
  els.toggleRup = document.getElementById("toggle-rup");
  els.toggleSweep = document.getElementById("toggle-sweep");
  els.copyJsonBtn = document.getElementById("copy-json-btn");

  els.verdictBanner = document.getElementById("verdict-banner");
  els.verdictStamp = document.getElementById("verdict-stamp");
  els.verdictHeadline = document.getElementById("verdict-headline");
  els.verdictDetail = document.getElementById("verdict-detail");
  els.ecoBanner = document.getElementById("eco-banner");

  els.statPorts = document.getElementById("stat-ports");
  els.statAig = document.getElementById("stat-aig");
  els.statSweep = document.getElementById("stat-sweep");
  els.statCdcl = document.getElementById("stat-cdcl");
  els.statRup = document.getElementById("stat-rup");
  els.statWall = document.getElementById("stat-wall");

  els.graphFocusLabel = document.getElementById("graph-focus-label");
  els.miterSvg = document.getElementById("miter-svg");
  els.nodeInspector = document.getElementById("node-inspector");

  els.tabBtns = Array.from(document.querySelectorAll(".tab-btn[data-tab]"));
  els.tabPanes = {
    proof: document.getElementById("tab-pane-proof"),
    verilog: document.getElementById("tab-pane-verilog"),
    liberty: document.getElementById("tab-pane-liberty")
  };

  els.outputsSummaryLabel = document.getElementById("outputs-summary-label");
  els.outputsTbody = document.getElementById("outputs-tbody");
  els.certTitle = document.getElementById("certificate-panel-title");
  els.certSub = document.getElementById("certificate-panel-sub");
  els.witnessOrProofBody = document.getElementById("witness-or-proof-body");

  els.goldenEditor = document.getElementById("golden-editor");
  els.revisedEditor = document.getElementById("revised-editor");
  els.libertyEditor = document.getElementById("liberty-editor");
  els.libertySummaryMeta = document.getElementById("liberty-summary-meta");
  els.goldMeta = document.getElementById("gold-meta");
  els.revisedMeta = document.getElementById("revised-meta");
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

function switchTab(tabId) {
  if (!els.tabPanes[tabId]) return;
  state.activeTab = tabId;
  for (const btn of els.tabBtns) {
    const active = btn.getAttribute("data-tab") === tabId;
    btn.classList.toggle("is-active", active);
    btn.setAttribute("aria-selected", String(active));
  }
  for (const [key, pane] of Object.entries(els.tabPanes)) {
    pane.hidden = key !== tabId;
  }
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
    setEngineStatus("WASM · ERROR", "status-error");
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
  els.goldMeta.textContent = `${goldLines} lines · Cmd/Ctrl+Enter to prove`;
  els.revisedMeta.textContent = `${revLines} lines`;
  els.libertySummaryMeta.textContent = `${cellCount} CMOS cells · Boolean pin function models`;
}

function renderPresetTabs() {
  els.presetTabs.innerHTML = PRESETS.map((preset, idx) => {
    const active = idx === state.activePresetIndex ? "is-active" : "";
    const dotCls = preset.tagKind === "bug" ? "preset-dot-bug" : "preset-dot-equiv";
    const tooltip = `${preset.name}: ${preset.desc}`;
    return `
      <button type="button" role="tab" aria-selected="${idx === state.activePresetIndex}"
              class="preset-pill ${active}" data-preset-index="${idx}" title="${escapeHtml(tooltip)}">
        <span class="preset-dot ${dotCls}" aria-hidden="true"></span>
        <span class="preset-num">${escapeHtml(preset.num)}</span>
        <span>${escapeHtml(preset.shortName)}</span>
      </button>
    `;
  }).join("");

  els.presetTabs.querySelectorAll(".preset-pill").forEach((btn) => {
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
      els.ecoBtn.textContent = "Repair ECO bug";
      els.ecoBtn.className = "btn btn-repair";
      els.resetBtn.hidden = true;
    } else {
      els.ecoBtn.textContent = "Re-inject ECO bug";
      els.ecoBtn.className = "btn btn-danger";
      els.resetBtn.hidden = false;
    }
  } else {
    els.ecoBtn.textContent = "Inject ECO bug";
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
  els.ecoBanner.hidden = true;
  els.ecoBanner.textContent = "";
  els.ecoBanner.className = "eco-banner";
  renderPresetTabs();
  updateEcoButtonChrome();
  updateEditorCounts();
  switchTab("proof");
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
  switchTab("proof");
  runProof();
}

async function runProof() {
  setEngineStatus("WASM · SOLVING", "status-solving");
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
    setEngineStatus(`WASM · READY (${formatKb(state.wasmBytes)})`, "status-ready");
    renderResponse(response, wallMs);
  } catch (err) {
    setEngineStatus("WASM · ERROR", "status-error");
    els.verdictBanner.className = "verdict-bar verdict-error";
    els.verdictStamp.textContent = "ERROR";
    els.verdictHeadline.textContent = "WASM ENGINE EXCEPTION";
    els.verdictDetail.textContent = err.message || String(err);
  }
}

function renderResponse(resp, wallMs) {
  const s = resp.stats;
  els.statWall.textContent = `${wallMs.toFixed(2)} ms`;

  if (resp.status === "PARSE_ERROR" || resp.status === "INCOMPARABLE") {
    els.verdictBanner.className = "verdict-bar verdict-error";
    const err = resp.error || {};
    const loc = err.line ? ` (L${err.line})` : "";
    const rejected = Array.isArray(err.diagnostics)
      && err.diagnostics.some((d) => d.kind === "certificate_rejected");
    els.verdictStamp.textContent = resp.status;
    els.verdictHeadline.textContent = resp.status === "PARSE_ERROR"
      ? `SYNTAX / MODEL PARSE ERROR${loc}`
      : rejected
        ? "PROOF CHECKER REJECTED THE CERTIFICATE"
        : "NETLIST KEY-POINT MISMATCH";
    els.verdictDetail.textContent = err.message
      || (rejected ? "The DRAT refutation of the miter failed RUP verification." : "Unable to build equivalence miter.");
    els.statPorts.textContent = "--";
    els.statAig.textContent = "--";
    els.statSweep.textContent = "--";
    els.statCdcl.textContent = "--";
    els.statRup.className = "tele-val";
    els.statRup.textContent = "--";
    if (s.rup_verdict === "REJECTED") {
      els.statRup.textContent = "REJECTED";
      els.statRup.classList.add("is-red");
    }
    renderErrorInspector(err);
    renderEmptySchematic(err.message || "Fix parse or port mismatch to render AIG miter.");
    switchTab("proof");
    return;
  }

  const spaceText = s.primary_input_bits <= 30
    ? `${(2 ** s.primary_input_bits).toLocaleString()} input vectors`
    : `2^${s.primary_input_bits} input vectors`;

  const eqEndpoints = resp.outputs.filter((o) => o.equivalent).length;

  if (resp.status === "EQUIVALENT") {
    els.verdictBanner.className = "verdict-bar verdict-equivalent";
    els.verdictStamp.textContent = s.rup_verdict === "VERIFIED" ? "RUP VERIFIED" : "EQUIVALENT";
    els.verdictHeadline.textContent = `EQUIVALENT (${eqEndpoints}/${s.compared_endpoints} ENDPOINTS)`;
    const cnfText = s.cnf_variables != null && s.cnf_clauses != null
      ? ` (${s.cnf_variables}v / ${s.cnf_clauses}c Tseitin CNF)`
      : "";
    els.verdictDetail.textContent =
      `All ${s.compared_endpoints} compared endpoints (${s.compared_output_bits} output bits) proved identical across ${spaceText} in ${wallMs.toFixed(2)} ms${cnfText}.`;
  } else {
    const diffCount = resp.outputs.filter((o) => !o.equivalent).length;
    els.verdictBanner.className = "verdict-bar verdict-non-equivalent";
    els.verdictStamp.textContent = "NON-EQUIVALENT";
    els.verdictHeadline.textContent = `COUNTEREXAMPLE (${diffCount}/${s.compared_endpoints} DIVERGE)`;
    els.verdictDetail.textContent =
      `${diffCount} of ${s.compared_endpoints} compared endpoints diverge. Concrete ${s.primary_input_bits}-bit input vector verified by AIG simulation in ${wallMs.toFixed(2)} ms.`;
  }

  els.statPorts.textContent = `${s.primary_input_ports}in (${s.primary_input_bits}b) / ${s.compared_endpoints}out (${s.compared_output_bits}b)`;
  els.statAig.textContent = `${s.aig_and_before_hashing}->${s.aig_and_after_hashing}->${s.aig_and_after_sweeping}`;
  els.statSweep.textContent = `${s.sweep_merged_nodes} merged`;
  els.statCdcl.textContent = s.cdcl_conflicts != null
    ? `${s.cdcl_conflicts}c / ${s.cdcl_decisions}d / ${s.cdcl_propagations.toLocaleString()}p`
    : "--";

  els.statRup.className = "tele-val";
  if (s.rup_verdict === "VERIFIED") {
    els.statRup.textContent = `${s.rup_proof_clauses} steps · OK`;
    els.statRup.classList.add("is-cyan");
  } else if (resp.status === "NON_EQUIVALENT") {
    els.statRup.textContent = "SAT WITNESS";
    els.statRup.classList.add("is-red");
  } else {
    els.statRup.textContent = s.rup_verdict;
  }

  renderOutputsTable(resp);
  renderCertificateOrWitness(resp);
  renderMiterSvg(resp.miter_graph);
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
          <span class="stat-sub">(${escapeHtml(out.kind)})</span>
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
      els.witnessOrProofBody.innerHTML = `<p class="empty-cell">Enable RUP in the toolbar to check every learned CDCL clause via independent Reverse Unit Propagation.</p>`;
      return;
    }
    els.certSub.textContent = `${cert.dimacs_header} · ${cert.total_steps} DRAT steps`;
    const truncNote = cert.truncated
      ? `<div class="stat-sub">Bounded preview (${cert.drat_preview.length} of ${cert.total_steps} steps, ending with empty clause 0).</div>`
      : `<div class="stat-sub">Complete DRAT refutation trace (${cert.total_steps} steps, ending with empty clause 0).</div>`;
    els.witnessOrProofBody.innerHTML = `
      <div class="cert-meta-box">
        <div class="cert-title-line">
          <span>CHECKER: <code>formal_lec::rup::check(&amp;cnf, &amp;proof)</code></span>
          <span class="badge-status badge-eq">${escapeHtml(cert.verdict)}</span>
        </div>
        <div>BASIS: <code>${escapeHtml(cert.proof_basis)}</code> · LEARNED LEMMAS: <strong>${cert.learned_lemmas}</strong></div>
        ${truncNote}
      </div>
      <pre class="drat-pre">${escapeHtml(cert.drat_preview.join("\n"))}</pre>
    `;
    return;
  }

  els.certTitle.textContent = "CONCRETE COUNTEREXAMPLE WITNESS";
  const failing = resp.outputs.filter((o) => !o.equivalent && o.counterexample);
  const first = failing[0];
  if (!first) {
    els.certSub.textContent = "Witness unavailable";
    els.witnessOrProofBody.innerHTML = `<p class="empty-cell">No counterexample witness payload found.</p>`;
    return;
  }
  const cex = first.counterexample;
  els.certSub.textContent = `Stimulus separating ${failing.map((f) => f.name).join(", ")}`;

  const inputRows = cex.inputs.map((sig) => `
    <tr>
      <td><strong>${escapeHtml(sig.name)}</strong> (${sig.width}b)</td>
      <td><code>${escapeHtml(sig.binary)}</code></td>
      <td><code>${escapeHtml(sig.hex)}</code></td>
    </tr>
  `).join("");

  const mismatchRows = failing.map((out) => {
    const c = out.counterexample;
    // Say which revised endpoint was read when it is not the golden one.
    const notes = [];
    if (c.revised_value.name !== out.name || c.revised_kind !== out.kind) {
      notes.push(`read at ${c.revised_value.name} (${c.revised_kind})`);
    }
    if (c.revised_complemented) {
      notes.push("complemented for comparison");
    }
    const revisedNote = notes.length
      ? `<div class="stat-sub">${escapeHtml(notes.join("; "))}</div>`
      : "";
    return `
      <tr>
        <td><strong>${escapeHtml(out.range_label)}</strong></td>
        <td>${formatDiffBitsHtml(c.golden_value.bits, c.xor_mask)} <span class="stat-sub">(${escapeHtml(c.golden_value.hex)})</span></td>
        <td>${formatDiffBitsHtml(c.revised_value.bits, c.xor_mask)} <span class="stat-sub">(${escapeHtml(c.revised_value.hex)})</span>${revisedNote}</td>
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
  const certificate = err.stage === "certificate";
  els.outputsSummaryLabel.textContent = "0 endpoints compared";
  els.outputsTbody.innerHTML = `<tr><td colspan="4" class="empty-cell">${certificate ? "No verdict: the proof checker rejected the certificate." : "Comparison halted before miter solve."}</td></tr>`;
  els.certTitle.textContent = certificate ? "CERTIFICATE DIAGNOSTICS" : "ELABORATION & PARSER DIAGNOSTICS";
  els.certSub.textContent = err.stage || "diagnostic";
  const diags = Array.isArray(err.diagnostics) && err.diagnostics.length > 0
    ? err.diagnostics.map((d) =>
      `[${d.kind}]${d.side ? ` (${d.side})` : ""} ${d.name}: ${d.detail}`
    ).join("\n")
    : (err.message || "Unknown diagnostic");
  els.witnessOrProofBody.innerHTML = `<pre class="drat-pre">${escapeHtml(diags)}</pre>`;
}

function renderEmptySchematic(message) {
  els.graphFocusLabel.textContent = "No miter graph";
  els.miterSvg.setAttribute("viewBox", "0 0 900 220");
  els.miterSvg.innerHTML = `
    <rect x="0" y="0" width="900" height="220" fill="${PALETTE.night950}"/>
    <text x="450" y="114" fill="${PALETTE.orange}" font-family="var(--mono)" font-size="13" text-anchor="middle">${escapeHtml(message)}</text>
  `;
}

function renderMiterSvg(graph) {
  if (!graph || !Array.isArray(graph.nodes) || graph.nodes.length === 0) {
    renderEmptySchematic("Empty miter cone.");
    return;
  }

  els.graphFocusLabel.textContent = graph.focus_label;

  const widthBase = 1060;
  const maxLayer = Math.max(2, graph.max_layer);
  const maxAndLayer = Math.max(1, maxLayer - 2);

  // Scale horizontal canvas width smoothly for deep multi-stage AIG cones (e.g. 12-14 levels on 6b adder)
  // so adjacent 46px AIG columns always keep >=24px inter-column breathing room for wires & inverter bubbles.
  const xInput = 64;
  const xFirstAnd = 192;
  const minAndPitch = 70;
  const andSpan = Math.max(widthBase - 192 - 108 - 176, Math.max(0, maxAndLayer - 1) * minAndPitch);
  const xLastAnd = xFirstAnd + andSpan;
  const xXor = xLastAnd + 108;
  const xSink = xXor + 118;
  const width = xSink + 58;

  // Separate cut_cone truncation badge from primary INPUTS column so it never looks like an extra input port.
  const cutNode = graph.nodes.find((n) => n.kind === "cut_cone") || null;
  const regularNodes = graph.nodes.filter((n) => n.kind !== "cut_cone");

  const byLayer = new Map();
  for (const node of regularNodes) {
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
  const maxLaneCounts = { gold: 0, shared: 0, revised: 0 };
  const totalLaneCounts = { gold: 0, shared: 0, revised: 0 };
  for (const [layer, list] of byLayer.entries()) {
    const isInternalAndLayer = layer > 0 && layer < maxLayer - 1;
    if (isInternalAndLayer) {
      for (const lane of ["gold", "shared", "revised"]) {
        const c = list.filter((n) => n.lane === lane).length;
        totalLaneCounts[lane] += c;
        if (c > maxLaneCounts[lane]) maxLaneCounts[lane] = c;
      }
    } else if (list.length > maxInputOrXorCount) {
      maxInputOrXorCount = list.length;
    }
  }

  const hasSharedNodes = totalLaneCounts.shared > 0;
  const nodePitch = 30;
  // Reserve a dedicated 38px top header band inside each populated zone and 20px bottom clearance.
  const zoneTopClear = 38;
  const zoneBottomClear = 20;

  function calcBandMinH(maxCount) {
    if (maxCount <= 0) return 34;
    return Math.max(70, zoneTopClear + Math.max(0, maxCount - 1) * nodePitch + zoneBottomClear);
  }

  const goldMinH = calcBandMinH(maxLaneCounts.gold);
  const sharedMinH = hasSharedNodes ? calcBandMinH(maxLaneCounts.shared) : 0;
  const disjointDividerH = hasSharedNodes ? 0 : 22;
  const revisedMinH = calcBandMinH(maxLaneCounts.revised);

  const conesMinH = goldMinH + sharedMinH + disjointDividerH + revisedMinH;
  const outerColH = Math.max(1, maxInputOrXorCount - 1) * 34 + 54;

  const padTop = 36;
  const cutFooterH = cutNode ? 36 : 0;
  const padBottom = 24;
  const usableH = Math.max(320, conesMinH, outerColH);
  const extraH = Math.max(0, usableH - conesMinH);
  const height = padTop + usableH + cutFooterH + padBottom;

  // Distribute any surplus height proportionally into populated bands while preserving exact header clearance.
  const goldWeight = totalLaneCounts.gold > 0 ? Math.max(1, maxLaneCounts.gold) : 0;
  const sharedWeight = hasSharedNodes ? Math.max(1, maxLaneCounts.shared) : 0;
  const revisedWeight = totalLaneCounts.revised > 0 ? Math.max(1, maxLaneCounts.revised) : 0;
  const activeWeightSum = Math.max(1, goldWeight + sharedWeight + revisedWeight);

  const goldBandH = goldMinH + extraH * (goldWeight / activeWeightSum);
  const sharedBandH = hasSharedNodes
    ? sharedMinH + extraH * (sharedWeight / activeWeightSum)
    : 0;
  const revisedBandH = revisedMinH + extraH * (revisedWeight / activeWeightSum);

  const goldTop = padTop;
  const ySplit1 = goldTop + goldBandH;
  const ySplit2 = hasSharedNodes ? ySplit1 + sharedBandH : ySplit1 + disjointDividerH;
  const revisedBottom = padTop + usableH;

  const bandRanges = {
    gold: [goldTop + zoneTopClear, ySplit1 - zoneBottomClear],
    shared: [ySplit1 + zoneTopClear, ySplit2 - zoneBottomClear],
    revised: [ySplit2 + zoneTopClear, revisedBottom - zoneBottomClear]
  };

  function layerToX(layer) {
    if (layer <= 0) return xInput;
    if (layer >= maxLayer) return xSink;
    if (layer === maxLayer - 1) return xXor;
    if (maxAndLayer <= 1) return (xFirstAnd + xLastAnd) * 0.5;
    return xFirstAnd + ((layer - 1) / (maxAndLayer - 1)) * (xLastAnd - xFirstAnd);
  }

  function nodeBoxDims(node) {
    if (node.kind === "input" || node.kind === "state" || node.kind === "const0") return { w: 58, h: 23 };
    if (node.kind === "cut_cone") return { w: 132, h: 22 };
    if (node.kind === "miter_xor") return { w: 68, h: 26 };
    if (node.kind === "miter_root") return { w: 76, h: 34 };
    return { w: 46, h: 23 };
  }

  const positions = new Map();
  const inputTrunkX = new Map();

  for (const [layer, list] of byLayer.entries()) {
    const x = layerToX(layer);
    const isInternalAndLayer = layer > 0 && layer < maxLayer - 1;

    if (isInternalAndLayer) {
      const bands = {
        gold: list.filter((n) => n.lane === "gold"),
        shared: list.filter((n) => n.lane === "shared"),
        revised: list.filter((n) => n.lane === "revised")
      };
      for (const lane of ["gold", "shared", "revised"]) {
        const items = bands[lane];
        if (!items.length) continue;
        const [y0, y1] = bandRanges[lane];
        items.forEach((node, idx) => {
          const y = items.length === 1
            ? (y0 + y1) / 2
            : y0 + (idx / (items.length - 1)) * Math.max(0, y1 - y0);
          positions.set(node.id, { x, y, node });
        });
      }
    } else {
      const topY = padTop + 26;
      const botY = padTop + usableH - 18;
      list.forEach((node, idx) => {
        const y = list.length === 1
          ? (topY + botY) / 2
          : topY + (idx / (list.length - 1)) * Math.max(0, botY - topY);
        positions.set(node.id, { x, y, node });
        if (layer === 0) {
          // Stagger input fanout trunks cleanly inside x = 104..144, >=17px clear of Col-1 inverter bubbles (x=161).
          const slot = list.length <= 1 ? 0.5 : (idx % 8) / Math.min(7, Math.max(1, list.length - 1));
          inputTrunkX.set(node.id, 104 + slot * 38);
        }
      });
    }
  }

  if (cutNode) {
    // Place +N AIG omitted-cone badge in the bottom-right footer of the AIG cone area.
    const cutX = xLastAnd - 20;
    const cutY = padTop + usableH + 20;
    positions.set(cutNode.id, { x: cutX, y: cutY, node: cutNode });
  }

  const parts = [];
  parts.push(`<rect x="0" y="0" width="${width}" height="${height}" fill="${PALETTE.night950}"/>`);

  for (let gx = 40; gx < width; gx += 40) {
    parts.push(`<line x1="${gx}" y1="0" x2="${gx}" y2="${height}" stroke="${PALETTE.night900}" stroke-width="1"/>`);
  }
  for (let gy = 40; gy < height; gy += 40) {
    parts.push(`<line x1="0" y1="${gy}" x2="${width}" y2="${gy}" stroke="${PALETTE.night900}" stroke-width="1"/>`);
  }

  const bandX0 = xFirstAnd - 32;
  const bandX1 = xLastAnd + 32;

  // Top zone divider & dedicated zone headers (guaranteed >=10.5px above top AIG boxes).
  const goldHeaderText = totalLaneCounts.gold > 0 ? "GOLDEN AIG CONE" : "GOLDEN AIG CONE: 0 UNIQUE NODES (100% HASHED)";
  const revHeaderText = totalLaneCounts.revised > 0 ? "REVISED AIG CONE" : "REVISED AIG CONE: 0 UNIQUE NODES (100% HASHED)";
  parts.push(`<line x1="${bandX0}" y1="${goldTop.toFixed(1)}" x2="${bandX1}" y2="${goldTop.toFixed(1)}" stroke="${PALETTE.night700}" stroke-dasharray="4 4" stroke-width="1"/>`);
  parts.push(`<text x="${bandX0 + 6}" y="${(goldTop + 18).toFixed(1)}" fill="${PALETTE.orangeDim}" font-family="var(--mono)" font-size="10" letter-spacing="1.2">${goldHeaderText}</text>`);

  if (hasSharedNodes) {
    parts.push(`<line x1="${bandX0}" y1="${ySplit1.toFixed(1)}" x2="${bandX1}" y2="${ySplit1.toFixed(1)}" stroke="${PALETTE.night700}" stroke-dasharray="4 4" stroke-width="1"/>`);
    parts.push(`<text x="${bandX0 + 6}" y="${(ySplit1 + 16).toFixed(1)}" fill="${PALETTE.fog400}" font-family="var(--mono)" font-size="10" letter-spacing="1.2">SHARED HASHED AIG</text>`);
    parts.push(`<line x1="${bandX0}" y1="${ySplit2.toFixed(1)}" x2="${bandX1}" y2="${ySplit2.toFixed(1)}" stroke="${PALETTE.night700}" stroke-dasharray="4 4" stroke-width="1"/>`);
    parts.push(`<text x="${bandX0 + 6}" y="${(ySplit2 + 18).toFixed(1)}" fill="${PALETTE.cyanDim}" font-family="var(--mono)" font-size="10" letter-spacing="1.2">${revHeaderText}</text>`);
  } else {
    const midSplitY = (ySplit1 + ySplit2) * 0.5;
    parts.push(`<line x1="${bandX0}" y1="${midSplitY.toFixed(1)}" x2="${bandX1}" y2="${midSplitY.toFixed(1)}" stroke="${PALETTE.night700}" stroke-dasharray="4 4" stroke-width="1"/>`);
    const pillText = "SHARED HASHED AIG: 0 NODES (DISJOINT CONES)";
    const pillW = 296;
    const pillX = Math.round((bandX0 + bandX1) * 0.5 - pillW * 0.5);
    parts.push(`<rect x="${pillX}" y="${(midSplitY - 9).toFixed(1)}" width="${pillW}" height="18" fill="${PALETTE.night900}" stroke="${PALETTE.night700}" stroke-width="1"/>`);
    parts.push(`<text x="${(pillX + pillW * 0.5).toFixed(1)}" y="${(midSplitY + 3.5).toFixed(1)}" fill="${PALETTE.fog400}" font-family="var(--mono)" font-size="9.5" text-anchor="middle" letter-spacing="0.8">${pillText}</text>`);
    parts.push(`<text x="${bandX0 + 6}" y="${(ySplit2 + 18).toFixed(1)}" fill="${PALETTE.cyanDim}" font-family="var(--mono)" font-size="10" letter-spacing="1.2">${revHeaderText}</text>`);
  }

  parts.push(`<text x="${xInput}" y="21" fill="${PALETTE.fog400}" font-family="var(--mono)" font-size="10" text-anchor="middle" letter-spacing="1">INPUTS</text>`);
  parts.push(`<text x="${xXor}" y="21" fill="${PALETTE.fog400}" font-family="var(--mono)" font-size="10" text-anchor="middle" letter-spacing="1">MITER XOR</text>`);
  parts.push(`<text x="${xSink}" y="21" fill="${PALETTE.fog400}" font-family="var(--mono)" font-size="10" text-anchor="middle" letter-spacing="1">SINK</text>`);

  for (const edge of graph.edges) {
    const src = positions.get(edge.from);
    const dst = positions.get(edge.to);
    if (!src || !dst) continue;

    const srcDims = nodeBoxDims(src.node);
    const dstDims = nodeBoxDims(dst.node);
    const x1 = src.x + srcDims.w * 0.5;
    const y1 = src.y;
    const dstLeft = dst.x - dstDims.w * 0.5;
    const bubbleCx = dstLeft - 3.8;
    const x2 = edge.inverted ? dstLeft - 7.2 : dstLeft;
    const y2 = dst.y;

    let stroke = PALETTE.night700;
    let strokeW = 1.25;
    if (edge.sensitized && dst.node.differs) {
      stroke = PALETTE.red;
      strokeW = 2.1;
    } else if (edge.sensitized) {
      stroke = PALETTE.red;
      strokeW = 1.45;
    } else if (edge.role === "gold_probe") {
      stroke = PALETTE.orangeDim;
      strokeW = 1.45;
    } else if (edge.role === "revised_probe") {
      stroke = PALETTE.cyanDim;
      strokeW = 1.45;
    } else if (edge.role === "miter_disjunct") {
      stroke = PALETTE.cyan;
      strokeW = 1.45;
    }

    const dash = edge.inverted ? ` stroke-dasharray="4 2"` : "";
    let dPath;

    if (src.node.kind === "cut_cone" && dst.node.kind === "miter_xor") {
      // Route omitted-cone probe wires cleanly up the dedicated right-hand cone-output gutter.
      const busX = edge.role === "gold_probe" ? xXor - 56 : xXor - 48;
      const r = 6;
      const dirY = y2 <= y1 ? -1 : 1;
      if (Math.abs(y2 - y1) < 14) {
        dPath = `M ${x1.toFixed(1)} ${y1.toFixed(1)} L ${x2.toFixed(1)} ${y2.toFixed(1)}`;
      } else {
        dPath = [
          `M ${x1.toFixed(1)} ${y1.toFixed(1)}`,
          `L ${(busX - r).toFixed(1)} ${y1.toFixed(1)}`,
          `Q ${busX.toFixed(1)} ${y1.toFixed(1)} ${busX.toFixed(1)} ${(y1 + dirY * r).toFixed(1)}`,
          `L ${busX.toFixed(1)} ${(y2 - dirY * r).toFixed(1)}`,
          `Q ${busX.toFixed(1)} ${y2.toFixed(1)} ${(busX + r).toFixed(1)} ${y2.toFixed(1)}`,
          `L ${x2.toFixed(1)} ${y2.toFixed(1)}`
        ].join(" ");
      }
    } else if (src.node.layer === 0 && dst.node.layer === 1) {
      // Route Input -> Column-1 wires via staggered orthogonal trunks in the left gutter clear of inverter bubbles.
      const trunkX = inputTrunkX.get(src.node.id) ?? 124;
      const r = 6;
      if (Math.abs(y2 - y1) < 13) {
        dPath = `M ${x1.toFixed(1)} ${y1.toFixed(1)} C ${trunkX.toFixed(1)} ${y1.toFixed(1)}, ${trunkX.toFixed(1)} ${y2.toFixed(1)}, ${x2.toFixed(1)} ${y2.toFixed(1)}`;
      } else {
        const dirY = y2 > y1 ? 1 : -1;
        dPath = [
          `M ${x1.toFixed(1)} ${y1.toFixed(1)}`,
          `L ${(trunkX - r).toFixed(1)} ${y1.toFixed(1)}`,
          `Q ${trunkX.toFixed(1)} ${y1.toFixed(1)} ${trunkX.toFixed(1)} ${(y1 + dirY * r).toFixed(1)}`,
          `L ${trunkX.toFixed(1)} ${(y2 - dirY * r).toFixed(1)}`,
          `Q ${trunkX.toFixed(1)} ${y2.toFixed(1)} ${(trunkX + r).toFixed(1)} ${y2.toFixed(1)}`,
          `L ${x2.toFixed(1)} ${y2.toFixed(1)}`
        ].join(" ");
      }
    } else if (src.node.layer === 0 && dst.node.layer > 1) {
      const trunkX = inputTrunkX.get(src.node.id) ?? 124;
      const c2X = trunkX + (x2 - trunkX) * 0.55;
      dPath = `M ${x1.toFixed(1)} ${y1.toFixed(1)} C ${trunkX.toFixed(1)} ${y1.toFixed(1)}, ${c2X.toFixed(1)} ${y2.toFixed(1)}, ${x2.toFixed(1)} ${y2.toFixed(1)}`;
    } else {
      const midX = (x1 + x2) / 2;
      dPath = `M ${x1.toFixed(1)} ${y1.toFixed(1)} C ${midX.toFixed(1)} ${y1.toFixed(1)}, ${midX.toFixed(1)} ${y2.toFixed(1)}, ${x2.toFixed(1)} ${y2.toFixed(1)}`;
    }

    parts.push(
      `<path d="${dPath}" fill="none" stroke="${stroke}" stroke-width="${strokeW}"${dash}/>`
    );

    if (edge.inverted) {
      parts.push(
        `<circle cx="${bubbleCx.toFixed(1)}" cy="${y2.toFixed(1)}" r="3.2" fill="${PALETTE.night950}" stroke="${PALETTE.orange}" stroke-width="1.4"/>`
      );
    }
  }

  for (const { x, y, node } of positions.values()) {
    let fill = PALETTE.night900;
    let stroke = PALETTE.fog400;
    let textFill = PALETTE.fog200;
    const dims = nodeBoxDims(node);
    const boxW = dims.w;
    const boxH = dims.h;

    if (node.kind === "input" || node.kind === "state" || node.kind === "const0") {
      fill = PALETTE.night900;
      stroke = PALETTE.fog200;
    } else if (node.kind === "cut_cone") {
      fill = PALETTE.night800;
      stroke = PALETTE.fog400;
      textFill = PALETTE.fog200;
    } else if (node.kind === "and_gold") {
      fill = PALETTE.night900;
      stroke = PALETTE.orange;
      textFill = PALETTE.orange;
    } else if (node.kind === "and_shared") {
      fill = PALETTE.night800;
      stroke = PALETTE.fog400;
      textFill = PALETTE.fog200;
    } else if (node.kind === "and_revised") {
      fill = PALETTE.night900;
      stroke = PALETTE.cyan;
      textFill = PALETTE.cyan;
    } else if (node.kind === "miter_xor") {
      fill = PALETTE.night950;
      if (node.differs) {
        stroke = PALETTE.red;
        textFill = PALETTE.red;
      } else {
        stroke = PALETTE.cyan;
        textFill = PALETTE.cyan;
      }
    } else if (node.kind === "miter_root") {
      fill = PALETTE.night900;
      if (node.differs) {
        stroke = PALETTE.red;
        textFill = PALETTE.red;
      } else {
        stroke = PALETTE.cyan;
        textFill = PALETTE.cyan;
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
      `<rect x="${rx}" y="${ry}" width="${boxW}" height="${boxH}" fill="${fill}" stroke="${stroke}" stroke-width="${node.differs ? 1.8 : 1}"/>`
    );

    if (node.sublabel && (node.kind === "miter_xor" || node.kind === "miter_root")) {
      parts.push(
        `<text x="${x.toFixed(1)}" y="${(y - 2).toFixed(1)}" fill="${textFill}" font-family="var(--mono)" font-size="10.5" font-weight="700" text-anchor="middle">${escapeHtml(node.label)}</text>`
      );
      parts.push(
        `<text x="${x.toFixed(1)}" y="${(y + 9).toFixed(1)}" fill="${PALETTE.fog200}" font-family="var(--mono)" font-size="8.5" text-anchor="middle">${escapeHtml(node.sublabel)}</text>`
      );
    } else if (node.kind === "cut_cone") {
      parts.push(
        `<text x="${x.toFixed(1)}" y="${(y + 3.5).toFixed(1)}" fill="${textFill}" font-family="var(--mono)" font-size="9.5" font-weight="700" text-anchor="middle">${escapeHtml(node.label)} OMITTED</text>`
      );
    } else {
      const labelText = node.value !== null && node.value !== undefined && node.kind === "input"
        ? `${node.label}=${node.value ? 1 : 0}`
        : node.label;
      parts.push(
        `<text x="${x.toFixed(1)}" y="${(y + 3.5).toFixed(1)}" fill="${textFill}" font-family="var(--mono)" font-size="10.5" font-weight="700" text-anchor="middle">${escapeHtml(labelText)}</text>`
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
    button.textContent = "COPIED JSON";
    setTimeout(() => {
      button.textContent = label;
    }, 1400);
  } catch (_) {
    button.textContent = "COPY FAILED";
  }
}

async function boot() {
  bindElements();

  for (const btn of els.tabBtns) {
    btn.addEventListener("click", () => {
      switchTab(btn.getAttribute("data-tab"));
    });
  }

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

  els.copyJsonBtn.addEventListener("click", () => {
    const payload = state.lastResponse
      ? JSON.stringify(state.lastResponse, null, 2)
      : state.lastRawJson;
    copyText(els.copyJsonBtn, payload, "Copy JSON");
  });

  try {
    const ready = await initWorker();
    state.wasmBytes = ready.wasmBytes || 0;
    setEngineStatus(`WASM · READY (${formatKb(state.wasmBytes)})`, "status-ready");
    if (params.get("eco") === "1") {
      injectOrToggleEcoBug();
    } else {
      await runProof();
    }
  } catch (err) {
    setEngineStatus("WASM · FAILED", "status-error");
    els.verdictBanner.className = "verdict-bar verdict-error";
    els.verdictStamp.textContent = "ERROR";
    els.verdictHeadline.textContent = "FAILED TO INITIALIZE WASM WORKER";
    els.verdictDetail.textContent = err.message || String(err);
  }
}

document.addEventListener("DOMContentLoaded", boot);
