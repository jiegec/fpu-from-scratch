// Combinational CVFPU (FPnew) multiplier wrapper.
//
// fpnew_fma_multi is used in MUL mode.  In MUL mode FPnew ignores the addend
// value and internally selects +/-0 according to the rounding mode.  This is
// therefore the CVFPU FMA datapath in multiply mode, not a dedicated mul
// datapath.
module cvfpu_fmul #(
  parameter int unsigned WIDTH = 32,
  parameter fpnew_pkg::fp_format_e FMT = fpnew_pkg::FP32,
  parameter fpnew_pkg::fmt_logic_t FMT_CONFIG = 5'b00001
) (
  input  logic [WIDTH-1:0] io_a,
  input  logic [WIDTH-1:0] io_b,
  input  logic [2:0]       io_roundingMode,
  input  logic             io_tininessMode,
  output logic [WIDTH-1:0] io_res,
  output logic             io_flags_invalid,
  output logic             io_flags_divide_by_zero,
  output logic             io_flags_overflow,
  output logic             io_flags_underflow,
  output logic             io_flags_inexact
);
  logic [2:0][WIDTH-1:0] operands;
  logic [4:0][2:0] is_boxed;
  fpnew_pkg::roundmode_e rnd_mode;
  fpnew_pkg::status_t status;

  always_comb begin
    operands = '0;
    operands[0] = io_a;
    operands[1] = io_b;
    is_boxed = '1;
    // Local: RNE=0, RTZ=1, RUP=2, RDN=3, RNA=4.
    // FPnew: RNE=0, RTZ=1, RDN=2, RUP=3, RMM=4.
    case (io_roundingMode)
      3'd0: rnd_mode = fpnew_pkg::RNE;
      3'd1: rnd_mode = fpnew_pkg::RTZ;
      3'd2: rnd_mode = fpnew_pkg::RUP;
      3'd3: rnd_mode = fpnew_pkg::RDN;
      default: rnd_mode = fpnew_pkg::RMM;
    endcase
    // FPnew has no tininess-mode input; it detects underflow after rounding.
    // Keep the port for interface compatibility.
    if (io_tininessMode) begin end
  end

  fpnew_fma_multi #(
    .FpFmtConfig(FMT_CONFIG),
    .NumPipeRegs(0),
    .PipeConfig(fpnew_pkg::BEFORE),
    .TagType(logic),
    .AuxType(logic)
  ) u_fma (
    .clk_i(1'b0),
    .rst_ni(1'b1),
    .operands_i(operands),
    .is_boxed_i(is_boxed),
    .rnd_mode_i(rnd_mode),
    .op_i(fpnew_pkg::MUL),
    .op_mod_i(1'b0),
    .src_fmt_i(FMT),
    .src2_fmt_i(FMT),
    .dst_fmt_i(FMT),
    .tag_i(1'b0),
    .mask_i(1'b0),
    .aux_i(1'b0),
    .in_valid_i(1'b1),
    .in_ready_o(),
    .flush_i(1'b0),
    .result_o(io_res),
    .status_o(status),
    .extension_bit_o(),
    .tag_o(),
    .mask_o(),
    .aux_o(),
    .out_valid_o(),
    .out_ready_i(1'b1),
    .busy_o(),
    .reg_ena_i(1'b0),
    .early_out_valid_o()
  );

  assign io_flags_invalid          = status.NV;
  assign io_flags_divide_by_zero   = status.DZ;
  assign io_flags_overflow         = status.OF;
  assign io_flags_underflow        = status.UF;
  assign io_flags_inexact          = status.NX;
endmodule

module CvfpuFMUL_fp16(
  input  logic [15:0] io_a,
  input  logic [15:0] io_b,
  input  logic [2:0]  io_roundingMode,
  input  logic        io_tininessMode,
  output logic [15:0] io_res,
  output logic        io_flags_invalid,
  output logic        io_flags_divide_by_zero,
  output logic        io_flags_overflow,
  output logic        io_flags_underflow,
  output logic        io_flags_inexact
);
  cvfpu_fmul #(.WIDTH(16), .FMT(fpnew_pkg::FP16), .FMT_CONFIG(5'b00100)) u (
    .io_a(io_a), .io_b(io_b), .io_roundingMode(io_roundingMode),
    .io_tininessMode(io_tininessMode), .io_res(io_res),
    .io_flags_invalid(io_flags_invalid),
    .io_flags_divide_by_zero(io_flags_divide_by_zero),
    .io_flags_overflow(io_flags_overflow),
    .io_flags_underflow(io_flags_underflow),
    .io_flags_inexact(io_flags_inexact)
  );
endmodule

module CvfpuFMUL_fp32(
  input  logic [31:0] io_a,
  input  logic [31:0] io_b,
  input  logic [2:0]  io_roundingMode,
  input  logic        io_tininessMode,
  output logic [31:0] io_res,
  output logic        io_flags_invalid,
  output logic        io_flags_divide_by_zero,
  output logic        io_flags_overflow,
  output logic        io_flags_underflow,
  output logic        io_flags_inexact
);
  cvfpu_fmul #(.WIDTH(32), .FMT(fpnew_pkg::FP32), .FMT_CONFIG(5'b10000)) u (
    .io_a(io_a), .io_b(io_b), .io_roundingMode(io_roundingMode),
    .io_tininessMode(io_tininessMode), .io_res(io_res),
    .io_flags_invalid(io_flags_invalid),
    .io_flags_divide_by_zero(io_flags_divide_by_zero),
    .io_flags_overflow(io_flags_overflow),
    .io_flags_underflow(io_flags_underflow),
    .io_flags_inexact(io_flags_inexact)
  );
endmodule

module CvfpuFMUL_bf16(
  input  logic [15:0] io_a,
  input  logic [15:0] io_b,
  input  logic [2:0]  io_roundingMode,
  input  logic        io_tininessMode,
  output logic [15:0] io_res,
  output logic        io_flags_invalid,
  output logic        io_flags_divide_by_zero,
  output logic        io_flags_overflow,
  output logic        io_flags_underflow,
  output logic        io_flags_inexact
);
  cvfpu_fmul #(.WIDTH(16), .FMT(fpnew_pkg::FP16ALT), .FMT_CONFIG(5'b00001)) u (
    .io_a(io_a), .io_b(io_b), .io_roundingMode(io_roundingMode),
    .io_tininessMode(io_tininessMode), .io_res(io_res),
    .io_flags_invalid(io_flags_invalid),
    .io_flags_divide_by_zero(io_flags_divide_by_zero),
    .io_flags_overflow(io_flags_overflow),
    .io_flags_underflow(io_flags_underflow),
    .io_flags_inexact(io_flags_inexact)
  );
endmodule

module CvfpuFMUL_fp64(
  input  logic [63:0] io_a,
  input  logic [63:0] io_b,
  input  logic [2:0]  io_roundingMode,
  input  logic        io_tininessMode,
  output logic [63:0] io_res,
  output logic        io_flags_invalid,
  output logic        io_flags_divide_by_zero,
  output logic        io_flags_overflow,
  output logic        io_flags_underflow,
  output logic        io_flags_inexact
);
  cvfpu_fmul #(.WIDTH(64), .FMT(fpnew_pkg::FP64), .FMT_CONFIG(5'b01000)) u (
    .io_a(io_a), .io_b(io_b), .io_roundingMode(io_roundingMode),
    .io_tininessMode(io_tininessMode), .io_res(io_res),
    .io_flags_invalid(io_flags_invalid),
    .io_flags_divide_by_zero(io_flags_divide_by_zero),
    .io_flags_overflow(io_flags_overflow),
    .io_flags_underflow(io_flags_underflow),
    .io_flags_inexact(io_flags_inexact)
  );
endmodule
