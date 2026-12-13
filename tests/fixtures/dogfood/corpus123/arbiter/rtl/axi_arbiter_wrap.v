// issue #123 corpus harness around verilog-axi arbiter + priority_encoder
// (unmodified, MIT).  Thin wrapper only: req_i gates the requests, sel_i
// gates them too, req_chk_i forces acknowledge, ready_i = grant_valid and
// data_o observes grant/grant_encoded.  No cell-level techmap is involved.
module axi_arbiter_wrap (
  input  wire        clk_i,
  input  wire        rst_ni,
  input  wire        req_i,
  input  wire        sel_i,
  input  wire        req_chk_i,
  input  wire [15:0] data_i,
  output wire        ready_i,
  output wire [10:0] data_o
);
  wire [7:0] request = data_i[7:0] & {8{req_i & sel_i}};
  wire [7:0] acknowledge = data_i[15:8] | {8{req_chk_i}};
  wire [7:0] grant;
  wire       grant_valid;
  wire [2:0] grant_encoded;

  arbiter #(
    .PORTS(8),
    .ARB_TYPE_ROUND_ROBIN(1),
    .ARB_BLOCK(1),
    .ARB_BLOCK_ACK(0),
    .ARB_LSB_HIGH_PRIORITY(0)
  ) u_arb (
    .clk(clk_i), .rst(~rst_ni),
    .request(request), .acknowledge(acknowledge),
    .grant(grant), .grant_valid(grant_valid), .grant_encoded(grant_encoded)
  );

  assign ready_i = grant_valid;
  assign data_o = {grant_encoded, grant};
endmodule
