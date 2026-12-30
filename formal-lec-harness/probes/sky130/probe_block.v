// SPDX-License-Identifier: MIT
//
// The block of the SKY130 HD probe (scripts/sky130-probe.sh), written for it:
// an eight-word register file, a 16-bit ALU, a multiply-accumulate unit, a
// CRC-16 over the results and an event counter, in one clock domain with an
// asynchronous active-low reset.
//
// With PROBE_REDUCED defined the register file has four words and the ALU has
// no shifts and no multiplier, and the CRC register takes the ALU result as it
// is. The ports are the same. The probe compares this smaller block too,
// because the comparisons of the full one do not finish.
module probe_block (
    input  wire        clk,
    input  wire        rst_n,
    input  wire        valid,
    input  wire [3:0]  op,
    input  wire [2:0]  src_a,
    input  wire [2:0]  src_b,
    input  wire [2:0]  dst,
    input  wire [15:0] imm,
    input  wire        use_imm,
    output reg  [15:0] result,
    output reg  [31:0] acc,
    output reg  [15:0] crc,
    output reg  [11:0] events,
    output reg         zero,
    output reg         carry,
    output reg         ready
);
`ifdef PROBE_REDUCED
    localparam WORDS = 4;
    localparam INDEX = 2;
`else
    localparam WORDS = 8;
    localparam INDEX = 3;
`endif

    reg [15:0] regs [0:WORDS-1];

    wire [15:0] a = regs[src_a[INDEX-1:0]];
    wire [15:0] b = use_imm ? imm : regs[src_b[INDEX-1:0]];

    reg [15:0] alu;
    reg        alu_carry;

    always @* begin
        alu_carry = 1'b0;
        case (op)
            4'd0:    {alu_carry, alu} = {1'b0, a} + {1'b0, b};
            4'd1:    {alu_carry, alu} = {1'b0, a} - {1'b0, b};
            4'd2:    alu = a & b;
            4'd3:    alu = a | b;
            4'd4:    alu = a ^ b;
`ifndef PROBE_REDUCED
            4'd5:    alu = a << b[3:0];
            4'd6:    alu = a >> b[3:0];
            4'd7:    alu = $signed(a) >>> b[3:0];
`endif
            4'd8:    alu = {15'd0, a < b};
            4'd9:    alu = {15'd0, $signed(a) < $signed(b)};
`ifndef PROBE_REDUCED
            4'd10:   alu = a[7:0] * b[7:0];
`endif
            4'd11:   alu = acc[15:0];
            4'd12:   alu = acc[31:16];
            4'd13:   alu = crc;
            default: alu = b;
        endcase
    end

    // CRC-16 with the polynomial x^16 + x^12 + x^5 + 1, a word at a time.
    function [15:0] crc_step(input [15:0] state, input [15:0] data);
        integer i;
        begin
            crc_step = state;
            for (i = 15; i >= 0; i = i - 1)
                crc_step = {crc_step[14:0], 1'b0}
                    ^ ({16{crc_step[15] ^ data[i]}} & 16'h1021);
        end
    endfunction

    integer k;

    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            for (k = 0; k < WORDS; k = k + 1)
                regs[k] <= 16'd0;
            result <= 16'd0;
            acc    <= 32'd0;
            crc    <= 16'hffff;
            events <= 12'd0;
            zero   <= 1'b0;
            carry  <= 1'b0;
            ready  <= 1'b0;
        end else begin
            ready <= valid;
            if (valid) begin
                regs[dst[INDEX-1:0]] <= alu;
                result    <= alu;
                zero      <= alu == 16'd0;
                carry     <= alu_carry;
`ifdef PROBE_REDUCED
                crc       <= alu;
`else
                crc       <= crc_step(crc, alu);
`endif
                events    <= events + 12'd1;
                if (op == 4'd15)
                    acc <= 32'd0;
                else if (op == 4'd10)
                    acc <= acc + {16'd0, alu};
            end
        end
    end
endmodule
