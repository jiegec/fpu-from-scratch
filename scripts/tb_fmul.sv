// Testbench for the combinational FMul V1/V2/V3.
//
// Reads one "a b" hex pair per line from vec.hex, drives all four
// roundingMode encodings, and writes four results per vector to res.hex.
//
// The DUT module name and data width are selected at compile time:
//   iverilog -g2012 -DDUT_MODULE=FMulV3 -DWIDTH=32 ...
`timescale 1ns/1ps

`ifndef DUT_MODULE
`define DUT_MODULE FMulV1
`endif

`ifndef WIDTH
`define WIDTH 32
`endif

module tb_fmul;
  localparam integer W = `WIDTH;

  reg  [W-1:0] a;
  reg  [W-1:0] b;
  reg  [1:0]   rm;
  wire [W-1:0] res;

  integer      fin;
  integer      fout;
  integer      r;
  reg [W-1:0]  va;
  reg [W-1:0]  vb;

  `DUT_MODULE dut (
      .io_a(a),
      .io_b(b),
      .io_roundingMode(rm),
      .io_res(res)
  );

  initial begin
    fin = $fopen("vec.hex", "r");
    if (fin == 0) begin
      $display("ERROR: cannot open vec.hex");
      $finish;
    end
    fout = $fopen("res.hex", "w");
    if (fout == 0) begin
      $display("ERROR: cannot open res.hex");
      $finish;
    end

    while (!$feof(fin)) begin
      r = $fscanf(fin, "%h %h", va, vb);
      if (r == 2) begin
        a = va;
        b = vb;

        rm = 2'd0;  // RNE
        #1;
        $fdisplay(fout, "%h", res);
        rm = 2'd1;  // RTZ
        #1;
        $fdisplay(fout, "%h", res);
        rm = 2'd2;  // RUP
        #1;
        $fdisplay(fout, "%h", res);
        rm = 2'd3;  // RDN
        #1;
        $fdisplay(fout, "%h", res);
      end
    end

    $fclose(fin);
    $fclose(fout);
    $finish;
  end
endmodule
