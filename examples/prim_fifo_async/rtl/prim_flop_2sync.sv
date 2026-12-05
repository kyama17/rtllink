// Documented shim: minimal two-flop synchronizer for Yosys 0.71.
// Upstream prim_flop_2sync is a technology-select wrapper around
// prim_generic_flop_2sync (prim_generic/rtl) with a SIMULATION-only
// prim_cdc_rand_delay branch; neither wrapper nor cdc_rand_delay is
// needed for the structural CDC netlist, so this shim keeps only the
// two flops with the same Width/ResetValue parameter interface.
module prim_flop_2sync #(
  parameter int Width = 16,
  parameter logic [Width-1:0] ResetValue = '0
) (
  input logic clk_i,
  input logic rst_ni,
  input logic [Width-1:0] d_i,
  output logic [Width-1:0] q_o
);
  logic [Width-1:0] intq;
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) intq <= ResetValue;
    else         intq <= d_i;
  end
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) q_o <= ResetValue;
    else         q_o <= intq;
  end
endmodule
