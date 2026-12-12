// issue #102 dogfood fixture: SPI controller with a shift register and a
// byte-load FSM.  The pinned netlist is netlist.json next to this file.
module spi_ctrl (
  input  logic       clk_i,
  input  logic       rst_ni,
  input  logic       req_i,       // serial bit / transfer beat
  input  logic       sel_i,       // load a new byte
  input  logic       req_chk_i,
  input  logic [3:0] data_i,
  output logic [3:0] data_o,
  output logic       ready_o,
  output logic [1:0] state_o
);
  logic [1:0] state;
  logic [3:0] shift_q;

  assign state_o = state;
  assign data_o  = shift_q;
  assign ready_o = req_i && (state == 2'd1);

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      state   <= 2'd0;
      shift_q <= 4'h0;
    end else begin
      state <= state + {{1'b0}, req_i};
      if ((state == 2'd1) && sel_i)
        shift_q <= data_i;             // parallel load
      else
        shift_q <= shift_q << req_i;   // shift on each beat
    end
  end
endmodule
