"""Plot SAT versus MC error against measured wall time for every suite."""
import argparse
import csv
from collections import defaultdict
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.ticker import LogLocator
import numpy as np


STYLE = {"SAT": ("#aa4817", "s", "SAT (uncorrected floor)"),
         "MC": ("#205e98", "o", "Uniform MC")}


def read_cases(path):
    cases = defaultdict(lambda: defaultdict(lambda: defaultdict(list)))
    with path.open(newline="") as f:
        for r in csv.DictReader(f):
            title = r["network"]
            cases[title][r["method"]][int(r["k"] or r["samples"])].append(r)
    return cases


def plot(cases, title, destination):
    fig, axes = plt.subplots(1, len(cases), squeeze=False, sharex=True, sharey=True,
                             figsize=(11.5, 4.5))
    fig.subplots_adjust(left=.08, right=.98, top=.70, bottom=.22, wspace=.14)
    fig.suptitle(title, y=.98, fontsize=16, weight="bold")
    for col, (case, data) in enumerate(cases.items()):
        ax = axes[0, col]
        ax.set_title(case, fontsize=11, pad=9)
        ax.set(xscale="log", yscale="log")
        ax.grid(which="major", color="#d5dce2", linewidth=.65)
        ax.set_axisbelow(True)
        for method, groups in data.items():
            color, marker, _ = STYLE[method]
            x, rmse, lower, upper = [], [], [], []
            for _, rows in sorted(groups.items()):
                x.append(np.median([float(r["seconds"]) for r in rows]))
                errors = [float(r["relative_error"]) for r in rows]
                lo, hi = np.percentile(errors, (25, 75))
                rmse.append(np.sqrt(np.mean(np.square(errors))))
                lower.append(lo)
                upper.append(hi)
            if method == "MC":
                ax.fill_between(x, lower, upper, color=color, alpha=.17, linewidth=0)
            ax.plot(x, rmse, c=color, marker=marker, ms=4, lw=1.3)
        ax.xaxis.set_major_locator(LogLocator(base=10, numticks=5))
    axes[0, 0].set_ylabel("Relative RMSE")
    fig.supxlabel("Median wall time per estimate (seconds)", y=.105, fontsize=11)
    fig.text(.5, .025, "Points show relative RMSE. Shading spans the middle 50% of MC relative errors.",
             ha="center", fontsize=9, color="#424f59")
    methods = {method for case in cases.values() for method in case}
    samples = [n for case in cases.values() for n in case.get("MC", {})]
    handles = []
    for method, (color, marker, label) in STYLE.items():
        if method in methods:
            if method == "MC":
                first, last = (n.bit_length() - 1 for n in (min(samples), max(samples)))
                label += rf" ($N=2^{{{first}}}$–$2^{{{last}}}$)"
            handles.append(Line2D([], [], color=color, marker=marker, ms=5, label=label))
    fig.legend(handles=handles, loc="upper center", bbox_to_anchor=(.5, .90),
               ncol=len(handles), frameon=False)
    fig.savefig(destination, dpi=160)
    plt.close(fig)


def log_slope(x, error):
    """Least-squares exponent for error = C * x**s over the tested budgets."""
    if np.ptp(x) == 0 or np.any(error <= 0):
        return None
    return float(np.polyfit(np.log(x), np.log(error), 1)[0])


def write_rates(suites, directory):
    fields = ("suite", "network", "method", "settings", "min_median_seconds",
              "max_median_seconds", "relative_rmse_slope_vs_seconds")
    with (directory / "convergence_rates.csv").open("w", newline="") as f:
        writer = csv.DictWriter(f, fields)
        writer.writeheader()
        for suite, cases in suites.items():
            for case, methods in cases.items():
                if set(methods) != {"SAT", "MC"}:
                    raise ValueError(f"{case}: expected both SAT and MC")
                for method, groups in methods.items():
                    rmse, seconds = [], []
                    for _, rows in sorted(groups.items()):
                        rmse.append(np.sqrt(np.mean(np.square([float(r["relative_error"]) for r in rows]))))
                        seconds.append(np.median([float(r["seconds"]) for r in rows]))
                    writer.writerow(dict(suite=suite, network=case.replace("\n", ", "), method=method,
                                         settings=len(groups), min_median_seconds=min(seconds),
                                         max_median_seconds=max(seconds),
                                         relative_rmse_slope_vs_seconds=log_slope(np.array(seconds), np.array(rmse))))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, default=Path("."))
    args = parser.parse_args()
    cases = read_cases(args.directory / "bumps_timings.csv")
    suites = {"8D and 12D bumps": cases}
    plot(cases, "SAT versus MC on high-dimensional bumps", args.directory / "bumps_accuracy.png")
    from plot_size import plot_size
    plot_size(args.directory)
    write_rates(suites, args.directory)
    from write_results import write_results
    write_results(suites, args.directory)


if __name__ == "__main__":
    main()
