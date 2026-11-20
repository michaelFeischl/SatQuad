"""Plot the medians and interquartile error ranges of the cube experiments."""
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


STYLE = {"SAT": ("#aa4817", "s", "SAT (midpoint)"),
         "MC": ("#205e98", "o", "Uniform MC"),
         "Nearest SAT": ("#9a407a", "D", "SAT (nearest)")}


def read_cases(path, dimension=None):
    cases = defaultdict(lambda: defaultdict(lambda: defaultdict(list)))
    with path.open(newline="") as f:
        for r in csv.DictReader(f):
            if dimension is not None:
                if int(r["dimension"]) != dimension:
                    continue
                title = f'{r["depth"]} hidden layer' + ("s" if r["depth"] != "1" else "")
                title += f' · width {r["width"]}'
                if r["output_divisor"] != "1":
                    title += f'\noutput ÷ {r["output_divisor"]}'
            else:
                title = r["network"]
            cases[title][r["method"]][int(r["k"] or r["samples"])].append(r)
    return cases


def plot(cases, title, destination, bumps=False):
    fig, axes = plt.subplots(2, len(cases), squeeze=False, sharex=True, sharey="row",
                             figsize=(1.35 + 3.05 * len(cases), 6.6))
    fig.subplots_adjust(left=.105 if len(cases) > 2 else .14, right=.98,
                        top=.77, bottom=.15, wspace=.12, hspace=.18)
    fig.suptitle(title, x=.5, y=.985, fontsize=16, weight="bold")
    metrics = ("relative_error" if bumps else "absolute_error", "relative_error")
    for col, (case, data) in enumerate(cases.items()):
        axes[0, col].set_title(case, fontsize=10, pad=7)
        for row, metric in enumerate(metrics):
            ax = axes[row, col]
            ax.set(xscale="log", yscale="log")
            ax.grid(which="major", color="#d5dce2", linewidth=.65)
            ax.set_axisbelow(True)
            if bumps:
                ax.axhline(1, color="#414b50", ls=":", lw=1)
            for method, groups in data.items():
                color, marker, _ = STYLE[method]
                if bumps and row and method == "SAT":
                    smallest = min(float(r[metric]) for rows in groups.values() for r in rows)
                    ax.text(.035, .94, f"Midpoint SAT min. ≈ {smallest:.1e}", color=color,
                            transform=ax.transAxes, va="top", fontsize=9)
                    continue
                x, median, lower, upper = [], [], [], []
                for _, rows in sorted(groups.items()):
                    x.append(np.median([float(r["seconds"]) for r in rows]))
                    lo, mid, hi = np.percentile([float(r[metric]) for r in rows], (25, 50, 75))
                    median.append(mid)
                    lower.append(lo)
                    upper.append(hi)
                if method.endswith("MC"):
                    ax.fill_between(x, lower, upper, color=color, alpha=.17, linewidth=0)
                ax.plot(x, median, c=color, marker=marker, ms=4, lw=1.3)
            ax.xaxis.set_major_locator(LogLocator(base=10, numticks=5))
    if bumps:
        axes[1, 0].set_ylim(top=4)
    labels = ("Relative error (full range)", "Relative error (detail)") if bumps else (
        "Absolute error", "Relative error")
    for row, label in enumerate(labels):
        axes[row, 0].set_ylabel(label)
    fig.supxlabel("Median wall time per estimate (seconds)", y=.075, fontsize=11)
    fig.text(.5, .025, "Points show median errors. Shading spans the middle 50% of MC trials."
             + ("  Dotted line = 100% relative error." if bumps else ""),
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
    fig.legend(handles=handles, loc="upper center", bbox_to_anchor=(.5, .929),
               ncol=len(handles), frameon=False)
    fig.savefig(destination, dpi=160)
    plt.close(fig)


def log_slope(x, error):
    """Least-squares exponent for error = C * x**s over the tested budgets."""
    if np.ptp(x) == 0 or np.any(error <= 0):
        return None
    return float(np.polyfit(np.log(x), np.log(error), 1)[0])


def plot_rates(suites, directory):
    fig, axes = plt.subplots(2, 2, figsize=(11.4, 8.7), layout="constrained")
    fig.suptitle("Uniform Monte Carlo convergence with sample count", weight="bold")
    colors = ("#205e98", "#ad4e18", "#21765c", "#824a8d")
    fields = ("suite", "network", "method", "budget", "min_budget", "max_budget",
              "settings", "min_median_seconds", "max_median_seconds",
              "relative_rmse_slope_vs_samples", "relative_rmse_slope_vs_seconds")
    with (directory / "convergence_rates.csv").open("w", newline="") as f:
        writer = csv.DictWriter(f, fields)
        writer.writeheader()
        for ax, (suite, cases) in zip(axes.flat, suites.items(), strict=True):
            ax.set(xscale="log", yscale="log", xlabel="Uniform samples per trial, N",
                   ylabel="Relative root mean square error")
            ax.set_title(suite, loc="left", weight="bold")
            ax.grid(which="major", color="#d5dce2", linewidth=.65)
            ax.set_axisbelow(True)
            for i, (case, methods) in enumerate(cases.items()):
                label = case.replace("\n", ", ")
                for method, groups in methods.items():
                    budget = np.array(sorted(groups))
                    rmse, seconds = [], []
                    for size in budget:
                        rows = groups[size]
                        errors = [float(r["relative_error"]) for r in rows]
                        rmse.append(np.sqrt(np.mean(np.square(errors))))
                        seconds.append(np.median([float(r["seconds"]) for r in rows]))
                    rmse = np.array(rmse)
                    is_mc = method == "MC"
                    writer.writerow(dict(suite=suite, network=label, method=method,
                                         budget="N" if is_mc else "k", min_budget=budget[0],
                                         max_budget=budget[-1], settings=len(budget),
                                         min_median_seconds=min(seconds), max_median_seconds=max(seconds),
                                         relative_rmse_slope_vs_samples=log_slope(budget, rmse) if is_mc else None,
                                         relative_rmse_slope_vs_seconds=log_slope(seconds, rmse)))
                    if is_mc:
                        ax.plot(budget, rmse, color=colors[i], marker=("o", "s", "^", "D")[i],
                                mfc="none" if i == 3 else colors[i], ms=4.5, lw=1.4, label=label)
                        if i == 0:
                            # A guide on the final four doublings of N. Its
                            # vertical position is arbitrary in each panel.
                            guide = np.array([max(budget[0], budget[-1] / 16), budget[-1]])
                            ax.plot(guide, 1.8 * rmse[-1] * (guide / budget[-1]) ** -0.5,
                                    color="#333333", ls="--", lw=1.2, label=r"$N^{-1/2}$ slope")
            ax.legend(fontsize=8, frameon=False)
    fig.savefig(directory / "mc_sample_rates.png", dpi=170)
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, default=Path("."))
    args = parser.parse_args()
    suites = {}
    for d in (2, 3):
        cases = read_cases(args.directory / "cube_timings.csv", d)
        suites[f"{d}D depth and width sweep"] = cases
        plot(cases,
             f"Network shape and quadrature accuracy in {d}D",
             args.directory / f"cube_accuracy_{d}d.png")
    for suite, title in [("structured", "High precision on two structured 2D networks"),
                         ("bumps", "Integrating bumps with tiny support")]:
        cases = read_cases(args.directory / f"{suite}_timings.csv")
        suites["Structured 2D networks" if suite == "structured" else "Tiny-support bumps"] = cases
        plot(cases,
             title, args.directory / f"{suite}_accuracy.png", bumps=suite == "bumps")
    plot_rates(suites, args.directory)


if __name__ == "__main__":
    main()
