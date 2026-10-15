`include "vectors.vh"
module board_tb;
  reg CLK = 0;
  reg BUT1 = 1;
  reg BUT2 = 1;
  wire LED1;
  wire LED2;
  counter_board dut(.CLK(CLK), .BUT1(BUT1), .BUT2(BUT2), .LED1(LED1), .LED2(LED2));

  reg [11:0] vec [0:`BOARD_N-1];
  integer k;
  integer errors = 0;
  initial begin
    $dumpfile("board.vcd");
    $dumpvars(0, board_tb);
    $readmemh("board_vectors.hex", vec);
    for (k = 0; k < `BOARD_N; k = k + 1) begin
      BUT1 = vec[k][11];
      BUT2 = vec[k][10];
      #5 CLK = 1;
      #1 if ({LED1, LED2, dut.q} !== vec[k][9:0]) begin
        errors = errors + 1;
        if (errors <= 5)
          $display("mismatch at edge %0d: expected LED1=%b LED2=%b q=%0d, actual LED1=%b LED2=%b q=%0d",
                   k, vec[k][9], vec[k][8], vec[k][7:0], LED1, LED2, dut.q);
      end
      #4 CLK = 0;
    end
    if (errors == 0) $display("PASS: %0d edges", `BOARD_N);
    else $display("FAIL: %0d of %0d edges", errors, `BOARD_N);
    $finish;
  end
endmodule
