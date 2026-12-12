// issue #102 dogfood fixture: simple memory controller around a blackbox SRAM.
// `u_sram` is declared in design.toml [design] blackbox = ["sram_1rw"]; the
// emitter abstracts its Y output, so no SRAM behaviour is claimed.
module sram_memctrl (
  input  logic       clk_i,
  input  logic       rst_ni,
  input  logic       req_i,
  input  logic       sel_i,
  input  logic       req_chk_i,
  input  logic [3:0] data_i,
  output logic [3:0] data_o,
  output logic [3:0] sram_rdata_o,
  output logic       ready_o,
  output logic [1:0] state_o
);
  logic [1:0] state;
  logic [3:0] data_q;
  logic [3:0] sram_rdata;

  assign state_o      = state;
  assign data_o       = data_q;
  assign sram_rdata_o = sram_rdata;
  assign ready_o      = req_i && (state == 2'd2);

  // Blackbox instance: address = data_i, read data = abstract input.
  sram_1rw u_sram (.A(data_i), .Y(sram_rdata));

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      state  <= 2'd0;
      data_q <= 4'h0;
    end else begin
      state <= state + {{1'b0}, req_i};
      if ((state == 2'd2) && req_i && sel_i)
        data_q <= sram_rdata;          // latch one SRAM read
    end
  end
endmodule
