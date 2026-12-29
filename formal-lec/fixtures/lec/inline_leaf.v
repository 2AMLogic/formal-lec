// A hierarchy for the concurrent assertions written in a child module, in
// cells of the gate library.
//
// `leaf` is instantiated three times directly under `top` and once more
// below `mid`, so each of its assertions is checked four times, once per
// instance, and binds through what the instance joins the ports of `leaf` to:
//
// - `u0` joins `a` to a net of another name, `x`, and `b` to `b0`;
// - `u1` joins `a` to the part select `w[7:6]` of a bus declared `[7:4]`, so
//   `a[1]` of the instance reads `w[7]`;
// - `u2` joins `a` to a concatenation whose lower bit is a constant, so
//   `a[0]` reads `1'b0` and `a == 2'b11` can never match there, and leaves
//   `y` unconnected;
// - `m0.inner` reads the ports of `mid`, which `top` joins to `x` and `b2`.
//
// The internal nets `n` and `d` of an instance are its own, under its path.
// The clock `ck` of `leaf` is the input `clk` of `top` in every instance.
module top (
    input  wire       clk,
    input  wire       rst_n,
    input  wire [1:0] x,
    input  wire       b0,
    input  wire [7:4] w,
    input  wire       b1,
    input  wire       c,
    input  wire       b2,
    output wire       y0,
    output wire       y1,
    output wire       y2
);
    leaf u0 (.ck(clk), .rst_n(rst_n), .a(x), .b(b0), .y(y0));
    leaf u1 (.ck(clk), .rst_n(rst_n), .a(w[7:6]), .b(b1), .y(y1));
    leaf u2 (.ck(clk), .rst_n(rst_n), .a({c, 1'b0}), .b(b1), .y());
    mid  m0 (.ck(clk), .rst_n(rst_n), .a(x), .b(b2), .y(y2));

    top_hold: assert property (@(posedge clk) rst_n |-> y0 == $past(y0));
endmodule

// One level more: its `leaf` reads the ports of `mid`, which `top` joins.
module mid (
    input  wire       ck,
    input  wire       rst_n,
    input  wire [1:0] a,
    input  wire       b,
    output wire       y
);
    leaf inner (.ck(ck), .rst_n(rst_n), .a(a), .b(b), .y(y));

    assert property (@(posedge ck) b |-> ##2 y);
endmodule

// One bit of a two-bit AND: `y` is `a[1] ^ a[0]` and `b`, registered with
// an asynchronous clear.
module leaf (
    input  wire       ck,
    input  wire       rst_n,
    input  wire [1:0] a,
    input  wire       b,
    output wire       y
);
    wire n;
    wire d;

    xr2 u_xor (.A1(a[1]), .A2(a[0]), .Z(n));
    an2 u_and (.A1(n), .A2(b), .Z(d));
    dfqr r (.D(d), .CP(ck), .CDN(rst_n), .Q(y));

    p_xor: assert property (@(posedge ck) n == (a[1] ^ a[0]));
    assert property (@(posedge ck) b && a == 2'b11 |=> y);
    p_hold: assert property (@(posedge ck) rst_n |-> y == $past(y));
    seen: cover property (@(posedge ck) y);
endmodule
