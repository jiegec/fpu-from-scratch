// Testbench for the combinational FMul V1/V2/V3/V4/V5.
//
// Reads one "a b" hex pair per line from vec.hex, drives all five
// roundingMode encodings, and writes five results per vector to res.hex.
// io_tininessMode is tied to after-rounding; flags are left unobserved here.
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
`ifdef OPERANDS3
  reg  [W-1:0] c;
`endif
  reg  [2:0]   rm;
  reg          tininess;
  wire [W-1:0] res;
  wire         flag_invalid;
  wire         flag_divide_by_zero;
  wire         flag_overflow;
  wire         flag_underflow;
  wire         flag_inexact;

  integer      fin;
  integer      fout;
  integer      r;
  reg [W-1:0]  va;
  reg [W-1:0]  vb;
`ifdef OPERANDS3
  reg [W-1:0]  vc;
`endif

  `DUT_MODULE dut (
      .io_a(a),
      .io_b(b),
`ifdef OPERANDS3
      .io_c(c),
`endif
      .io_roundingMode(rm),
      .io_tininessMode(tininess),
      .io_res(res),
      .io_flags_invalid(flag_invalid),
      .io_flags_divide_by_zero(flag_divide_by_zero),
      .io_flags_overflow(flag_overflow),
      .io_flags_underflow(flag_underflow),
      .io_flags_inexact(flag_inexact)
  );

  task run_modes;
    begin
      rm = 3'd0;  // RNE
      #1;
      $fdisplay(fout, "%h", res);
      rm = 3'd1;  // RTZ
      #1;
      $fdisplay(fout, "%h", res);
      rm = 3'd2;  // RUP
      #1;
      $fdisplay(fout, "%h", res);
      rm = 3'd3;  // RDN
      #1;
      $fdisplay(fout, "%h", res);
      rm = 3'd4;  // RNA
      #1;
      $fdisplay(fout, "%h", res);
    end
  endtask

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

    tininess = 1'b1;  // after rounding
`ifdef OPERANDS3
    while (!$feof(fin)) begin
      r = $fscanf(fin, "%h %h %h", va, vb, vc);
      if (r == 3) begin
        a = va;
        b = vb;
        c = vc;
        run_modes;
      end
    end
`else
    while (!$feof(fin)) begin
      r = $fscanf(fin, "%h %h", va, vb);
      if (r == 2) begin
        a = va;
        b = vb;
        run_modes;
      end
    end
`endif

    $fclose(fin);
    $fclose(fout);
    $finish;
  end
endmodule
