// issue #137 opt-in E2E fixture: a deliberately SMALL synchronous FIFO model.
//
// This is NOT the OpenTitan RTL used by the #131 fixture.  It exists so a real
// SymbiYosys binary can be exercised end-to-end (tool log -> result JSON ->
// rtllink gate -> verify) without requiring the full real-IP include tree.
// The assertions use Yosys's boolean SVA subset (no temporal operators), which
// is unrelated to --sva/--sva-lean lowering; that direct SVA -> Lean subset is
// intentionally left unchanged (#58).
module prim_fifo_sync (
  input  logic       clk_i,
  input  logic       rst_ni,
  input  logic       push_i,
  input  logic       pop_i,
  output logic       empty_o,
  output logic       full_o,
  output logic [3:0] depth_o
);
  logic [3:0] depth_q;

  always @(posedge clk_i) begin
    if (!rst_ni)
      depth_q <= 4'd0;
    else if (push_i && !full_o)
      depth_q <= depth_q + 4'd1;
    else if (pop_i && !empty_o)
      depth_q <= depth_q - 4'd1;
  end

  assign empty_o = (depth_q == 4'd0);
  assign full_o  = (depth_q == 4'd15);
  assign depth_o = depth_q;

  // Clock is inherited from the enclosing always block: Yosys accepts the
  // boolean subset of `assert property` / `cover property` in this form.
  always @(posedge clk_i) begin
    assume property (!(push_i && pop_i));
    assert property (!(empty_o && full_o));
    assert property (!full_o || (depth_o == 4'd15));
    assert property (!empty_o || (depth_o == 4'd0));
    cover property (depth_o >= 4'd4);
  end
endmodule
