`include "vectors.vh"
module core_tb;
  reg clk = 0;
  reg reset = 0;
  reg enable = 0;
  wire [7:0] q_out;
  counter_core dut(.clk(clk), .reset(reset), .enable(enable), .q_out(q_out));

  reg [17:0] vec [0:`CORE_N-1];
  integer k;
  integer errors = 0;
  initial begin
    $readmemh("core_vectors.hex", vec);
    for (k = 0; k < `CORE_N; k = k + 1) begin
      dut.q = vec[k][17:10];
      reset = vec[k][9];
      enable = vec[k][8];
      #5 clk = 1;
      #1 if (q_out !== vec[k][7:0]) begin
        errors = errors + 1;
        if (errors <= 5)
          $display("mismatch: q=%0d reset=%b enable=%b expected=%0d actual=%0d",
                   vec[k][17:10], vec[k][9], vec[k][8], vec[k][7:0], q_out);
      end
      #4 clk = 0;
    end
    if (errors == 0) $display("PASS: %0d transitions", `CORE_N);
    else $display("FAIL: %0d of %0d transitions", errors, `CORE_N);
    $finish;
  end
endmodule
