// The same controller with its state one-hot encoded and the reset state all
// zeros: IDLE is 3'b000, RUN is 3'b001 and DONE is 3'b010. It holds one
// register more than the binary encoding, and that register never leaves 0.
module fsm (
    input  wire clk,
    input  wire rst_n,
    input  wire go,
    input  wire step,
    output wire busy,
    output wire done
);
    wire [2:0] state;
    wire [2:0] nxt;
    wire       idle;
    wire       run;

    assign idle = ~state[2] & ~state[1] & ~state[0];
    assign run  = state[0];
    assign nxt[0] = (idle & go) | (run & ~step);
    assign nxt[1] = run & step;
    assign nxt[2] = 1'b0;
    assign busy = state[0];
    assign done = state[1];

    DFFR state_reg_0 (.D(nxt[0]), .CK(clk), .RN(rst_n), .Q(state[0]));
    DFFR state_reg_1 (.D(nxt[1]), .CK(clk), .RN(rst_n), .Q(state[1]));
    DFFR state_reg_2 (.D(nxt[2]), .CK(clk), .RN(rst_n), .Q(state[2]));
endmodule
