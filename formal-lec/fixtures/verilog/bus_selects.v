// Bit and slice selection with declared indexing: a descending range, an
// ascending range and an offset range, selected in gates and on either side
// of a continuous assignment.
module bus_selects (
    input  wire [7:0]  data,
    input  wire [0:3]  asc,
    input  wire [15:8] offset,
    input  wire        en,
    output wire [7:0]  q,
    output wire [3:0]  hi,
    output wire [1:0]  pair,
    output wire [0:3]  asc_q,
    output wire [9:8]  off_q,
    output wire        top,
    output wire        bottom,
    output wire        mixed
);
    wire [7:0] gated;
    wire [0:1] asc_pair;
    wire       en_n;

    not (en_n, en);

    and (gated[7], data[7], en);
    and (gated[6], data[6], en);
    and (gated[5], data[5], en);
    and (gated[4], data[4], en);
    and (gated[3], data[3], en_n);
    and (gated[2], data[2], en_n);
    and (gated[1], data[1], en);
    and (gated[0], data[0], en);

    /* whole buses, slices and single bits on either side */
    assign q[7:4]   = gated[7:4];
    assign q[3:2]   = gated[3:2];
    assign q[1]     = gated[1];
    assign q[0]     = gated[0];
    assign hi       = data[7:4];
    assign pair     = data[2:1];
    assign asc_q[0]   = asc[0];
    assign asc_q[1:3] = asc[1:3];
    assign asc_pair   = asc[1:2];
    assign off_q    = offset[9:8];
    assign top      = data[7];
    assign bottom   = asc[3];
    assign mixed    = offset[10] ^ asc_pair[0];
endmodule
