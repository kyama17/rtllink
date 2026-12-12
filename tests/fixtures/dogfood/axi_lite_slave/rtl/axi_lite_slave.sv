// issue #102 dogfood fixture: AXI-Lite slave style multi-cycle FSM + regs.
// NOT a bundled example and NOT compiled by CI: the hermetic pinned netlist
// tests/fixtures/dogfood/axi_lite_slave/netlist.json is the trusted image.
module axi_lite_slave (
  input  logic       clk_i,
  input  logic       rst_ni,
  input  logic       req_i,       // mapped to SVA `req_i`
  input  logic       sel_i,       // register-select / write strobe
  input  logic       req_chk_i,   // checker request (SVA antecedent)
  input  logic [3:0] data_i,
  output logic [3:0] data_o,
  output logic       ready_o,
  output logic [1:0] state_o
);
  localparam logic [1:0] IDLE = 2'd0, ADDR = 2'd1, DATA = 2'd2, RESP = 2'd3;
  logic [1:0] state;
  logic [3:0] reg_q;

  assign state_o = state;
  assign data_o  = reg_q;
  assign ready_o = req_i && (state == ADDR);

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      state <= IDLE;
      reg_q <= 4'h0;
    end else begin
      // One state advance per accepted beat; write once in ADDR.
      state <= state + {{1'b0}, req_i};
      if ((state == ADDR) && req_i && sel_i)
        reg_q <= data_i;
    end
  end
endmodule
