#!/usr/bin/env python3
"""Plot the Yosys/OpenSTA area and delay results produced by synth_eval.py."""

import csv
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.environ.setdefault("MPLCONFIGDIR", os.path.join(ROOT, ".cache", "mpl"))

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

CSV = os.path.join(ROOT, "synth", "results.csv")
OUT = os.path.join(ROOT, "synth", "area_delay.png")
FMTS = ["bf16", "fp16", "tf32", "fp32"]
VERSIONS = ["v1", "v2", "v3", "v4", "v5"]
COLORS = ["#4C72B0", "#55A868", "#C44E52", "#8172B2", "#CCB974"]


def main():
    rows = {(r["format"], r["version"]): r for r in csv.DictReader(open(CSV))}
    fig, axes = plt.subplots(2, 4, figsize=(17, 7.5))
    for col, fmt in enumerate(FMTS):
        area = [float(rows[(fmt, v)]["area_um2"]) for v in VERSIONS]
        delay = [float(rows[(fmt, v)]["delay_ns"]) for v in VERSIONS]
        for row, vals, unit in ((0, area, "um^2"), (1, delay, "ns")):
            ax = axes[row, col]
            bars = ax.bar(VERSIONS, vals, color=COLORS, width=0.72)
            for bar, val in zip(bars, vals):
                ax.text(bar.get_x() + bar.get_width() / 2, val,
                        f"{val:.0f}" if row == 0 else f"{val:.2f}",
                        ha="center", va="bottom", fontsize=8)
            if col == 0:
                ax.set_ylabel("area (um^2)" if row == 0 else "delay (ns)")
            if row == 0:
                ax.set_title(fmt)
            ax.grid(axis="y", alpha=0.3)
            ax.set_axisbelow(True)
    fig.suptitle("FMul on Nangate45: Yosys area, OpenSTA worst input-to-output delay")
    fig.tight_layout()
    fig.savefig(OUT, dpi=160)
    print("wrote", OUT)


if __name__ == "__main__":
    main()
