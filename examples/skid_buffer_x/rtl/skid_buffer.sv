// Reference RTL corresponding to SilicaMine.Protocol.SkidBuffer (`skidCircuit`).
// Registered 2-entry valid/ready skid buffer with zero combinational feedthrough.
module skid_buffer #(
  parameter int DATA_W = 32
) (
  input  logic              clk,
  input  logic              rst_n,

  // Upstream interface
  input  logic              in_valid,
  output logic              in_ready,
  input  logic [DATA_W-1:0] in_data,

  // Downstream interface
  output logic              out_valid,
  input  logic              out_ready,
  output logic [DATA_W-1:0] out_data
);

  logic              main_valid_q, skid_valid_q;
  logic [DATA_W-1:0] main_data_q,  skid_data_q;

  assign out_valid = main_valid_q;
  assign out_data  = main_data_q;
  assign in_ready  = ~skid_valid_q;

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      main_valid_q <= 1'b0;
      skid_valid_q <= 1'b0;
      main_data_q  <= '0;
      skid_data_q  <= '0;
    end else begin
      unique case ({main_valid_q, skid_valid_q})
        2'b00: begin
          if (in_valid) begin
            main_valid_q <= 1'b1;
            main_data_q  <= in_data;
          end
        end
        2'b10: begin
          if (out_ready) begin
            if (in_valid) begin
              main_valid_q <= 1'b1;
              main_data_q  <= in_data;
            end else begin
              main_valid_q <= 1'b0;
            end
          end else if (in_valid) begin
            skid_valid_q <= 1'b1;
            skid_data_q  <= in_data;
          end
        end
        2'b11: begin
          if (out_ready) begin
            main_valid_q <= 1'b1;
            main_data_q  <= skid_data_q;
            skid_valid_q <= 1'b0;
          end
        end
        default: begin
          // Unreachable under invariant (skid_valid_q -> main_valid_q)
          main_valid_q <= 1'b1;
          main_data_q  <= skid_data_q;
          skid_valid_q <= 1'b0;
        end
      endcase
    end
  end

endmodule
