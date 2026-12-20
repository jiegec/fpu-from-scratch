// Sequential CVFPU (FPnew) division wrapper with a local valid/ready
// handshake.  It instantiates the default THMULTI DivSqrt unit
// (fpnew_divsqrt_th_64_multi, the OpenC910 radix-16 divider) for division
// only.  The port protocol matches FDivMultiCycleIO so the latency harness can
// drive it without a CVFPU-specific testbench.
module cvfpu_fdiv #(
  parameter int unsigned WIDTH = 32,
  parameter fpnew_pkg::fp_format_e FMT = fpnew_pkg::FP32,
  parameter fpnew_pkg::fmt_logic_t FMT_CONFIG = 5'b10000
) (
  input  logic             clock,
  input  logic             reset,               // active high
  input  logic             io_input_valid,
  output logic             io_input_ready,
  input  logic [WIDTH-1:0] io_input_bits_a,
  input  logic [WIDTH-1:0] io_input_bits_b,
  input  logic [2:0]       io_input_bits_roundingMode,
  input  logic             io_input_bits_tininessMode,
  output logic             io_output_valid,
  output logic [WIDTH-1:0] io_output_bits_res,
  output logic             io_output_bits_flags_invalid,
  output logic             io_output_bits_flags_divide_by_zero,
  output logic             io_output_bits_flags_overflow,
  output logic             io_output_bits_flags_underflow,
  output logic             io_output_bits_flags_inexact
);
  logic [1:0][WIDTH-1:0] operands;
  logic [4:0][1:0]       is_boxed;
  fpnew_pkg::roundmode_e rnd_mode;
  fpnew_pkg::status_t    status;

  always_comb begin
    operands[0] = io_input_bits_a;
    operands[1] = io_input_bits_b;
    is_boxed = '1;
    // Local: RNE=0, RTZ=1, RUP=2, RDN=3, RNA=4.
    // FPnew: RNE=0, RTZ=1, RDN=2, RUP=3, RMM=4.
    case (io_input_bits_roundingMode)
      3'd0: rnd_mode = fpnew_pkg::RNE;
      3'd1: rnd_mode = fpnew_pkg::RTZ;
      3'd2: rnd_mode = fpnew_pkg::RUP;
      3'd3: rnd_mode = fpnew_pkg::RDN;
      default: rnd_mode = fpnew_pkg::RMM;
    endcase
  end

  // FPnew has no tininess-mode input and detects underflow after rounding.
  logic unused_tininess;
  assign unused_tininess = io_input_bits_tininessMode;

  fpnew_divsqrt_th_64_multi #(
    .FpFmtConfig(FMT_CONFIG),
    .NumPipeRegs(0),
    .PipeConfig(fpnew_pkg::AFTER),
    .TagType(logic),
    .AuxType(logic)
  ) u_divsqrt (
    .clk_i                (clock),
    .rst_ni               (~reset),
    .operands_i           (operands),
    .is_boxed_i           (is_boxed),
    .rnd_mode_i           (rnd_mode),
    .op_i                 (fpnew_pkg::DIV),
    .dst_fmt_i            (FMT),
    .tag_i                (1'b0),
    .mask_i               (1'b0),
    .aux_i                (1'b0),
    .vectorial_op_i       (1'b0),
    .in_valid_i           (io_input_valid),
    .in_ready_o           (io_input_ready),
    .divsqrt_done_o       (),
    .simd_synch_done_i    (1'b0),
    .divsqrt_ready_o      (),
    .simd_synch_rdy_i     (1'b0),
    .flush_i              (1'b0),
    .result_o             (io_output_bits_res),
    .status_o             (status),
    .extension_bit_o      (),
    .tag_o                (),
    .mask_o               (),
    .aux_o                (),
    .out_valid_o          (io_output_valid),
    .out_ready_i          (1'b1),
    .busy_o               (),
    .reg_ena_i            ('0),
    .early_out_valid_o    ()
  );

  assign io_output_bits_flags_invalid        = status.NV;
  assign io_output_bits_flags_divide_by_zero = status.DZ;
  assign io_output_bits_flags_overflow       = status.OF;
  assign io_output_bits_flags_underflow      = status.UF;
  assign io_output_bits_flags_inexact        = status.NX;
endmodule

module CvfpuFDIV_fp32(
  input  logic        clock,
  input  logic        reset,
  input  logic        io_input_valid,
  output logic        io_input_ready,
  input  logic [31:0] io_input_bits_a,
  input  logic [31:0] io_input_bits_b,
  input  logic [2:0]  io_input_bits_roundingMode,
  input  logic        io_input_bits_tininessMode,
  output logic        io_output_valid,
  output logic [31:0] io_output_bits_res,
  output logic        io_output_bits_flags_invalid,
  output logic        io_output_bits_flags_divide_by_zero,
  output logic        io_output_bits_flags_overflow,
  output logic        io_output_bits_flags_underflow,
  output logic        io_output_bits_flags_inexact
);
  cvfpu_fdiv #(.WIDTH(32), .FMT(fpnew_pkg::FP32), .FMT_CONFIG(5'b10000)) u (
    .clock(clock),
    .reset(reset),
    .io_input_valid(io_input_valid),
    .io_input_ready(io_input_ready),
    .io_input_bits_a(io_input_bits_a),
    .io_input_bits_b(io_input_bits_b),
    .io_input_bits_roundingMode(io_input_bits_roundingMode),
    .io_input_bits_tininessMode(io_input_bits_tininessMode),
    .io_output_valid(io_output_valid),
    .io_output_bits_res(io_output_bits_res),
    .io_output_bits_flags_invalid(io_output_bits_flags_invalid),
    .io_output_bits_flags_divide_by_zero(io_output_bits_flags_divide_by_zero),
    .io_output_bits_flags_overflow(io_output_bits_flags_overflow),
    .io_output_bits_flags_underflow(io_output_bits_flags_underflow),
    .io_output_bits_flags_inexact(io_output_bits_flags_inexact)
  );
endmodule

module CvfpuFDIV_fp64(
  input  logic        clock,
  input  logic        reset,
  input  logic        io_input_valid,
  output logic        io_input_ready,
  input  logic [63:0] io_input_bits_a,
  input  logic [63:0] io_input_bits_b,
  input  logic [2:0]  io_input_bits_roundingMode,
  input  logic        io_input_bits_tininessMode,
  output logic        io_output_valid,
  output logic [63:0] io_output_bits_res,
  output logic        io_output_bits_flags_invalid,
  output logic        io_output_bits_flags_divide_by_zero,
  output logic        io_output_bits_flags_overflow,
  output logic        io_output_bits_flags_underflow,
  output logic        io_output_bits_flags_inexact
);
  cvfpu_fdiv #(.WIDTH(64), .FMT(fpnew_pkg::FP64), .FMT_CONFIG(5'b01000)) u (
    .clock(clock),
    .reset(reset),
    .io_input_valid(io_input_valid),
    .io_input_ready(io_input_ready),
    .io_input_bits_a(io_input_bits_a),
    .io_input_bits_b(io_input_bits_b),
    .io_input_bits_roundingMode(io_input_bits_roundingMode),
    .io_input_bits_tininessMode(io_input_bits_tininessMode),
    .io_output_valid(io_output_valid),
    .io_output_bits_res(io_output_bits_res),
    .io_output_bits_flags_invalid(io_output_bits_flags_invalid),
    .io_output_bits_flags_divide_by_zero(io_output_bits_flags_divide_by_zero),
    .io_output_bits_flags_overflow(io_output_bits_flags_overflow),
    .io_output_bits_flags_underflow(io_output_bits_flags_underflow),
    .io_output_bits_flags_inexact(io_output_bits_flags_inexact)
  );
endmodule
