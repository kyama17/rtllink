// issue #123 corpus harness around verilog-axi axil_adapter (unmodified, MIT).
// Thin wrapper only: downsizes AXI-Lite 32 -> 8 bits (exercising the $pmux
// arms of #119), drives the slave side from the dogfood convention and ties
// the master ready inputs to req_chk_i.  No cell-level techmap is involved.
module axil_adapter_wrap (
  input  wire        clk_i,
  input  wire        rst_ni,
  input  wire        req_i,
  input  wire        sel_i,
  input  wire        req_chk_i,
  input  wire [31:0] data_i,
  output wire        ready_i,
  output wire [35:0] data_o
);
  wire        s_axil_awready, s_axil_wready, s_axil_bvalid, s_axil_arready;
  wire [1:0]  s_axil_bresp;
  wire [31:0] s_axil_rdata;
  wire [1:0]  s_axil_rresp;
  wire        s_axil_rvalid;
  wire [31:0] m_axil_awaddr;
  wire [2:0]  m_axil_awprot;
  wire        m_axil_awvalid;
  wire [7:0]  m_axil_wdata;
  wire        m_axil_wstrb;
  wire        m_axil_wvalid;
  wire        m_axil_arvalid;
  wire [2:0]  m_axil_arprot;
  wire [31:0] m_axil_araddr;

  axil_adapter #(
    .ADDR_WIDTH(32), .S_DATA_WIDTH(32), .M_DATA_WIDTH(8)
  ) u_axil (
    .clk(clk_i), .rst(~rst_ni),
    .s_axil_awaddr(data_i), .s_axil_awprot(3'b0),
    .s_axil_awvalid(req_i), .s_axil_awready(s_axil_awready),
    .s_axil_wdata(data_i), .s_axil_wstrb(4'hf),
    .s_axil_wvalid(req_i & sel_i), .s_axil_wready(s_axil_wready),
    .s_axil_bresp(s_axil_bresp), .s_axil_bvalid(s_axil_bvalid),
    .s_axil_bready(req_chk_i),
    .s_axil_araddr(data_i), .s_axil_arprot(3'b0),
    .s_axil_arvalid(sel_i), .s_axil_arready(s_axil_arready),
    .s_axil_rdata(s_axil_rdata), .s_axil_rresp(s_axil_rresp),
    .s_axil_rvalid(s_axil_rvalid), .s_axil_rready(req_chk_i),
    .m_axil_awaddr(m_axil_awaddr), .m_axil_awprot(m_axil_awprot),
    .m_axil_awvalid(m_axil_awvalid), .m_axil_awready(req_chk_i),
    .m_axil_wdata(m_axil_wdata), .m_axil_wstrb(m_axil_wstrb),
    .m_axil_wvalid(m_axil_wvalid), .m_axil_wready(req_chk_i),
    .m_axil_bresp(2'b0), .m_axil_bvalid(1'b0), .m_axil_bready(),
    .m_axil_araddr(m_axil_araddr), .m_axil_arprot(m_axil_arprot),
    .m_axil_arvalid(m_axil_arvalid), .m_axil_arready(req_chk_i),
    .m_axil_rdata(8'b0), .m_axil_rresp(2'b0), .m_axil_rvalid(1'b0),
    .m_axil_rready()
  );

  assign ready_i = s_axil_awready;
  assign data_o = {s_axil_awready, s_axil_wready, s_axil_bvalid,
                   s_axil_arready, s_axil_rvalid, s_axil_bresp, s_axil_rresp,
                   m_axil_awvalid, m_axil_wvalid, m_axil_arvalid,
                   m_axil_wdata, m_axil_awaddr[7:0], s_axil_rdata[7:0]};
endmodule
