// issue #123 corpus harness around verilog-ethernet eth_axis_rx (unmodified, MIT).
// Thin wrapper only: renames clk/rst and the AXI-stream handshake onto the
// rtllink dogfood convention.  No cell-level techmap is involved; the
// $reduce_bool cell in the image is handled by the generic table (#121).
module eth_axis_rx_wrap (
  input  wire        clk_i,
  input  wire        rst_ni,
  input  wire        req_i,
  input  wire        sel_i,
  input  wire        req_chk_i,
  input  wire [31:0] data_i,
  output wire        ready_i,
  output wire [49:0] data_o
);
  wire        s_axis_tready;
  wire        m_eth_hdr_valid;
  wire [47:0] m_eth_dest_mac;
  wire [47:0] m_eth_src_mac;
  wire [15:0] m_eth_type;
  wire [31:0] m_eth_payload_axis_tdata;
  wire [3:0]  m_eth_payload_axis_tkeep;
  wire        m_eth_payload_axis_tvalid;
  wire        m_eth_payload_axis_tlast;
  wire        m_eth_payload_axis_tuser;
  wire        busy;
  wire        error_header_early_termination;

  eth_axis_rx #(.DATA_WIDTH(32), .KEEP_ENABLE(1), .KEEP_WIDTH(4)) u_rx (
    .clk(clk_i),
    .rst(~rst_ni),
    .s_axis_tdata(data_i),
    .s_axis_tkeep(4'hf),
    .s_axis_tvalid(req_i & sel_i),
    .s_axis_tready(s_axis_tready),
    .s_axis_tlast(data_i[0]),
    .s_axis_tuser(data_i[1]),
    .m_eth_hdr_valid(m_eth_hdr_valid),
    .m_eth_hdr_ready(req_chk_i),
    .m_eth_dest_mac(m_eth_dest_mac),
    .m_eth_src_mac(m_eth_src_mac),
    .m_eth_type(m_eth_type),
    .m_eth_payload_axis_tdata(m_eth_payload_axis_tdata),
    .m_eth_payload_axis_tkeep(m_eth_payload_axis_tkeep),
    .m_eth_payload_axis_tvalid(m_eth_payload_axis_tvalid),
    .m_eth_payload_axis_tready(req_chk_i),
    .m_eth_payload_axis_tlast(m_eth_payload_axis_tlast),
    .m_eth_payload_axis_tuser(m_eth_payload_axis_tuser),
    .busy(busy),
    .error_header_early_termination(error_header_early_termination)
  );

  assign ready_i = s_axis_tready;
  assign data_o = {busy, error_header_early_termination, m_eth_hdr_valid,
                   m_eth_payload_axis_tvalid, m_eth_payload_axis_tlast,
                   m_eth_payload_axis_tuser, m_eth_payload_axis_tkeep,
                   m_eth_type, m_eth_dest_mac[15:0],
                   m_eth_payload_axis_tdata[7:0]};
endmodule
