// issue #184 onboarding fixture: minimal single-clock, two-valued 4-bit counter.
// Unmodified RTL used by tests/test_issue184_onboarding.py with the checked-in
// hermetic netlist.json (fixture image, not Yosys output).
module counter (
  input  logic       clk_i,
  input  logic       rst_ni,
  input  logic       en_i,
  output logic [3:0] q_o
);
  logic [3:0] q;
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni)   q <= 4'b0000;
    else if (en_i) q <= q + 4'b0001;
  end
  assign q_o = q;
endmodule
