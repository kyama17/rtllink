// Unmodified SystemVerilog, one small block (issue #101).
// Two independent Yosys JSON images are built from this exact file: one with
// read_verilog -sv and one with the yosys-slang read_slang plugin.  No patch,
// shim, `define` or parameter is applied.  The reset is synchronous so both
// frontends lower it into the standard $dff / $mux cell set the generic emitter
// accepts without an emitter change.
module counter (
  input  logic       clk,
  input  logic       rst_n,
  input  logic       en,
  output logic [3:0] q
);
  always_ff @(posedge clk) begin
    if (!rst_n)
      q <= 4'b0000;
    else if (en)
      q <= q + 4'd1;
  end
endmodule
