// A three-state controller whose state is binary encoded: IDLE is 2'b00, RUN
// is 2'b01 and DONE is 2'b10. It starts on `go`, stays in RUN while `step`
// is low, and reports `done` for the one cycle it spends in DONE.
module fsm (
    input  wire clk,
    input  wire rst_n,
    input  wire go,
    input  wire step,
    output wire busy,
    output wire done
);
    wire [1:0] state;
    wire [1:0] nxt;
    wire       idle;
    wire       run;

    assign idle = ~state[1] & ~state[0];
    assign run  = ~state[1] & state[0];
    assign nxt[0] = (idle & go) | (run & ~step);
    assign nxt[1] = run & step;
    assign busy = state[0];
    assign done = state[1];

    DFFR state_reg_0 (.D(nxt[0]), .CK(clk), .RN(rst_n), .Q(state[0]));
    DFFR state_reg_1 (.D(nxt[1]), .CK(clk), .RN(rst_n), .Q(state[1]));
endmodule
