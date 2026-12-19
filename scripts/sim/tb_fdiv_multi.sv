// Testbench for the FDivMultiCycleV1 Decoupled interface.
//
// Reads one "a b" hex pair per line from vec.hex, drives each rounding mode
// through the request/response handshake, and writes one result per mode.
`timescale 1ns/1ps

`ifndef DUT_MODULE
`define DUT_MODULE FDivMultiCycleV1
`endif

`ifndef WIDTH
`define WIDTH 32
`endif

module tb_fdiv_multi;
  localparam integer W = `WIDTH;

  reg           clock;
  reg           reset;
  wire          input_ready;
  reg           input_valid;
  reg  [W-1:0]  a;
  reg  [W-1:0]  b;
  reg  [2:0]    rm;
  reg           tininess;
  wire          output_valid;
  wire [W-1:0]  res;
  wire          flag_invalid;
  wire          flag_divide_by_zero;
  wire          flag_overflow;
  wire          flag_underflow;
  wire          flag_inexact;

  integer       fin;
  integer       fout;
  integer       r;
  integer       m;
  integer       guard;
  reg  [W-1:0]  va;
  reg  [W-1:0]  vb;

  `DUT_MODULE dut (
      .clock(clock),
      .reset(reset),
      .io_input_ready(input_ready),
      .io_input_valid(input_valid),
      .io_input_bits_a(a),
      .io_input_bits_b(b),
      .io_input_bits_roundingMode(rm),
      .io_input_bits_tininessMode(tininess),
      .io_output_valid(output_valid),
      .io_output_bits_res(res),
      .io_output_bits_flags_invalid(flag_invalid),
      .io_output_bits_flags_divide_by_zero(flag_divide_by_zero),
      .io_output_bits_flags_overflow(flag_overflow),
      .io_output_bits_flags_underflow(flag_underflow),
      .io_output_bits_flags_inexact(flag_inexact)
  );

  task tick;
    begin
      #5 clock = 1'b1;
      #5 clock = 1'b0;
    end
  endtask

  initial begin
    clock = 1'b0;
    reset = 1'b1;
    input_valid = 1'b0;
    a = {W{1'b0}};
    b = {W{1'b0}};
    rm = 3'd0;
    tininess = 1'b1;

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

    tick(); tick(); tick(); tick();
    reset = 1'b0;

    while (!$feof(fin)) begin
      r = $fscanf(fin, "%h %h", va, vb);
      if (r == 2) begin
        a = va;
        b = vb;
        for (m = 0; m < 5; m = m + 1) begin
          rm = m[2:0];
          guard = 0;
          while (input_ready !== 1'b1 && guard < 10000) begin
            tick();
            guard = guard + 1;
          end
          if (input_ready !== 1'b1) begin
            $display("ERROR: input_ready timeout");
            $finish;
          end
          input_valid = 1'b1;
          tick();
          input_valid = 1'b0;
          guard = 0;
          while (output_valid !== 1'b1 && guard < 10000) begin
            tick();
            guard = guard + 1;
          end
          if (output_valid !== 1'b1) begin
            $display("ERROR: output_valid timeout");
            $finish;
          end
          $fdisplay(fout, "%h", res);
          tick();
        end
      end
    end

    $fclose(fin);
    $fclose(fout);
    $finish;
  end
endmodule
