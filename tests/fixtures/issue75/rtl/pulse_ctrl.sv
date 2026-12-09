// Issue #75 fixture: a small block with a synchronous reset and an enable.
// The source list is supplied by rtl/filelist.f (no hand-edited design.toml).
`include "pulse_defs.svh"

module pulse_ctrl (
  input  logic             clk_i,
  input  logic             rst_ni,
  input  logic             en_i,
  input  logic             sync_i,
  input  logic [PULSE_WIDTH-1:0] d_i,
  output logic [PULSE_WIDTH-1:0] q_o,
  output logic [PULSE_WIDTH-1:0] e_o
);
  always_ff @(posedge clk_i) begin
    if (sync_i) q_o <= PULSE_SYNC_VALUE;
    else        q_o <= d_i;
  end
  always_ff @(posedge clk_i) begin
    if (en_i) e_o <= d_i;
  end
endmodule
