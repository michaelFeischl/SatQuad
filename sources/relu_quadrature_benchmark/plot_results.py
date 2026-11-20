"""Plot median measured runtime and actual absolute error from timings.csv."""
import csv
import sys
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from statistics import median

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FuncFormatter, MaxNLocator

HERE = Path(__file__).resolve().parent
NAMES = {"ramp": ("Affine ramp", "#275B91", "o"),
         "hinge": ("Single hinge", "#AD5721", "s"),
         "tent": ("Tent", "#087B6F", "^")}


def main():
    data = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "timings.csv"
    destination = Path(sys.argv[2]) if len(sys.argv) > 2 else HERE / "precision_vs_time.png"
    groups = defaultdict(list)
    with data.open(newline="") as f:
        for r in csv.DictReader(f):
            groups[r["network"], int(r["k"])].append(r)
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10,
                         "axes.spines.top": False, "axes.spines.right": False,
                         "axes.labelcolor": "#243244", "xtick.color": "#465160",
                         "ytick.color": "#465160", "axes.edgecolor": "#AEB8C2",
                         "savefig.facecolor": "white"})
    fig, (left, right) = plt.subplots(1, 2, figsize=(11.2, 5.2))
    fig.subplots_adjust(left=.082, right=.985, top=.75, bottom=.20, wspace=.32)
    fig.text(.081, .938, "ReLU quadrature with Ganak", fontsize=19, fontweight="bold",
             ha="left", color="#152B3B")
    for name, (label, col, mark) in NAMES.items():
        bits = sorted(k for n, k in groups if n == name)
        samples = [[float(x["total_seconds"]) for x in groups[name,k]] for k in bits]
        sec = [median(v) for v in samples]
        err = [float(Fraction(groups[name,k][0]["absolute_error"])) for k in bits]
        left.errorbar(bits, sec, yerr=[[s-min(v) for s,v in zip(sec,samples)],
                                      [max(v)-s for s,v in zip(sec,samples)]],
                      label=label, color=col, marker=mark, markersize=5.5, linewidth=1.8,
                      capsize=2.5, elinewidth=.85)
        right.plot(sec, err, color=col, marker=mark, markersize=5.5,
                   linewidth=1.5, label=label)
    left.set_title("Time to reach the requested precision", loc="left", fontweight="bold", pad=11)
    right.set_title("Accuracy against the exact integral", loc="left", fontweight="bold", pad=11)
    left.set(xlabel="Requested precision, k (bits)", ylabel="Total wall time (s)", yscale="log")
    right.set(xlabel="Median total wall time (s)", ylabel="Absolute integration error",
              xscale="log", yscale="log")
    ks=sorted({k for _, k in groups})
    if len(ks) <= 12:
        left.set_xticks(ks)
    else:
        left.xaxis.set_major_locator(MaxNLocator(integer=True))
    sec_tick = FuncFormatter(lambda val, _pos: f"{val:g}")
    left.yaxis.set_major_formatter(sec_tick)
    right.xaxis.set_major_formatter(sec_tick)
    for ax in (left,right):
        ax.grid(axis="both",which="major",color="#E0E6EB",linewidth=.8)
        ax.set_axisbelow(True)
        ax.tick_params(which="both", direction="out", length=3, width=.6)
    handles,labels=right.get_legend_handles_labels()
    fig.legend(handles,labels,loc="upper left",bbox_to_anchor=(.076,.907),ncol=3,
               frameon=False,handlelength=1.8,columnspacing=2)
    reps={len(rows) for rows in groups.values()}
    repeat_text=f"{next(iter(reps))} runs" if len(reps)==1 else "repeated runs"
    fig.text(.081,.048, f"Points show medians of {repeat_text} per setting. Whiskers show the full timing range. "
             "Timings include CNF construction and model counting.", fontsize=8.8, color="#435565")
    fig.savefig(destination, dpi=190)
    plt.close(fig)


if __name__ == "__main__":
    main()
