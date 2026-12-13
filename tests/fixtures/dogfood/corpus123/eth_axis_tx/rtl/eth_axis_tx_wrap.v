// issue #123 corpus harness around verilog-ethernet eth_axis_tx (unmodified, MIT).
// Thin wrapper only: renames clk/rst and the AXI-stream handshake onto the
// rtllink dogfood convention (clk_i/rst_ni/req_i/sel_i/req_chk_i/data_i ->
// ready_i/data_o).  No cell-level techmap is involved.
module eth_axis_tx_wrap (
  input  wire        clk_i,
  input  wire        rst_ni,
  input  wire        req_i,
  input  wire        sel_i,
  input  wire        req_chk_i,
  input  wire [31:0] data_i,
  output wire        ready_i,
  output wire [31:0] data_o
);
  wire        s_eth_hdr_ready;
  wire        s_eth_payload_axis_tready;
  wire [7:0]  m_axis_tdata;
  wire        m_axis_tkeep;
  wire        m_axis_tvalid;
  wire        m_axis_tlast;
  wire        m_axis_tuser;
  wire        busy;

  eth_axis_tx #(.DATA_WIDTH(8)) u_tx (
    .clk(clk_i),
    .rst(~rst_ni),
    .s_eth_hdr_valid(req_i),
    .s_eth_hdr_ready(s_eth_hdr_ready),
    .s_eth_dest_mac({16'h0, data_i}),
    .s_eth_src_mac({16'h1, data_i}),
    .s_eth_type(data_i[31:16]),
    .s_eth_payload_axis_tdata(data_i[7:0]),
    .s_eth_payload_axis_tkeep(1'b1),
    .s_eth_payload_axis_tvalid(sel_i),
    .s_eth_payload_axis_tready(s_eth_payload_axis_tready),
    .s_eth_payload_axis_tlast(data_i[8]),
    .s_eth_payload_axis_tuser(data_i[9]),
    .m_axis_tdata(m_axis_tdata),
    .m_axis_tkeep(m_axis_tkeep),
    .m_axis_tvalid(m_axis_tvalid),
    .m_axis_tready(req_chk_i),
    .m_axis_tlast(m_axis_tlast),
    .m_axis_tuser(m_axis_tuser),
    .busy(busy)
  );

  assign ready_i = s_eth_hdr_ready;
  assign data_o = {17'b0, busy, m_axis_tvalid, m_axis_tlast, m_axis_tuser,
                   s_eth_payload_axis_tready, s_eth_hdr_ready, m_axis_tkeep,
                   m_axis_tdata};
endmodule
