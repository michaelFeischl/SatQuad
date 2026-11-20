"""Plot SAT runtime and relative accuracy versus network parameter count."""
import csv
import math
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np


def size_groups(directory):
    groups = defaultdict(list)
    with (directory / 'size_timings.csv').open() as f:
        for row in csv.DictReader(f):
            groups[int(row['hidden_neurons'])].append(row)
    return dict(sorted(groups.items()))


def construction_references(groups, directory):
    """Normalize two bit-operation bounds at the smallest completed size."""
    from benchmark_size import widths

    records = []
    for h, trials in groups.items():
        row = trials[0]
        dimension, m = int(row['dimension']), int(row['m'])
        # Common fixed-point denominator is 2*d*max(n_a). All coefficients
        # have magnitude <= 1, with input weights equal to 1, so p=f.
        denominator = 2 * dimension * max(widths(int(row['level'])))
        assert denominator & (denominator - 1) == 0
        p = denominator.bit_length() - 1
        depth, w = 2, max(dimension, h)
        word_bits = m + 2 + depth * (p + w.bit_length())
        parameters = int(row['parameters'])
        s_width = depth * w**2 * p * word_bits
        s_parameters = parameters * p * word_bits
        completed = [float(r['build_seconds']) for r in trials if r['status'] == 'ok']
        records.append(dict(hidden_neurons=h, parameters=parameters, L=depth, w=w,
                            m=m, p=p, B=word_bits, S_width=s_width, S_parameters=s_parameters,
                            width_bit_cost=s_width * math.log2(2 + s_width),
                            parameter_bit_cost=s_parameters * math.log2(2 + s_parameters),
                            measured_build_seconds=float(np.median(completed)) if completed else None))
    anchor = next(r for r in records if r['measured_build_seconds'] is not None)
    for row in records:
        row['anchor_parameters'] = anchor['parameters']
        for kind in ('width', 'parameter'):
            row[kind + '_reference_seconds'] = (anchor['measured_build_seconds']
                * row[kind + '_bit_cost'] / anchor[kind + '_bit_cost'])
    with (directory / 'construction_reference.csv').open('w', newline='') as f:
        writer = csv.DictWriter(f, list(records[0]), lineterminator='\n')
        writer.writeheader()
        writer.writerows(records)
    return records


def plot_size(directory):
    groups = size_groups(directory)
    references = construction_references(groups, directory)
    fig, (time_ax, build_ax, error_ax) = plt.subplots(1, 3, figsize=(14.5, 5.2))
    fig.subplots_adjust(left=.06, right=.985, top=.73, bottom=.26, wspace=.32)
    fig.suptitle('8D SAT runtime versus network size at fixed accuracy', y=.98, weight='bold', fontsize=15)
    first = next(iter(groups.values()))[0]
    target = float(Fraction(first['relative_tolerance']))
    deadline = float(first['timeout_seconds'])
    fig.text(.5, .88, f'Relative-error target {target:.0%}; input/output bits m = k = {first["k"]}; {len(next(iter(groups.values())))} trials per size',
             ha='center', fontsize=10)
    params, times, counts, builds, errors, bounds, censored = [], [], [], [], [], [], []
    for rows in groups.values():
        params.append(int(rows[0]['parameters']))
        good = [r for r in rows if r['status'] == 'ok']
        for values, field in [(times, 'seconds'), (counts, 'count_seconds'), (builds, 'build_seconds'),
                              (errors, 'relative_error')]:
            values.append(np.median([float(r[field]) for r in good]) if good else np.nan)
        bounds.append(float(rows[0]['relative_bound']))
        if len(good) < len(rows):
            censored.append(int(rows[0]['parameters']))
    for ax in (time_ax, build_ax, error_ax):
        ax.set_xscale('log')
        ax.set_xticks(params, [str(p) for p in params], rotation=35)
        ax.minorticks_off()
        ax.grid(color='#d5dce2', linewidth=.65)
        ax.set_axisbelow(True)
        ax.set_xlabel('Network parameters P')
    time_ax.set_title('SAT wall time', fontsize=11)
    time_ax.set_yscale('log')
    time_ax.plot(params, times, 's-', color='#aa4817', label='Total SAT time')
    time_ax.plot(params, counts, 'o--', color='#205e98', label='Counting time', ms=4)
    time_ax.plot(params, builds, 'd-', color='#21765c', label='Construction time', ms=4)
    time_ax.axhline(deadline, color='#777777', ls=':', lw=1)
    if censored:
        time_ax.scatter(censored, [deadline]*len(censored), marker='^', color='#aa4817', s=75,
                        label=f'Timeout: > {deadline:g} s', zorder=4)
    time_ax.set_ylabel('Median wall time (seconds)')
    time_ax.legend(fontsize=8, frameon=False, loc='center right', bbox_to_anchor=(1, .45))
    build_ax.set_title('Construction: measured and theoretical growth', fontsize=10)
    build_ax.set_yscale('log')
    build_ax.plot(params, builds, 'd-', color='#21765c', ms=4, label='Measured construction')
    build_ax.plot(params, [r['width_reference_seconds'] for r in references], '--',
                  color='#824a8d', label=r'$S_w\log_2(2+S_w)$')
    build_ax.plot(params, [r['parameter_reference_seconds'] for r in references], ':',
                  color='#ad7218', lw=2, label=r'$S_P\log_2(2+S_P)$')
    build_ax.set_ylabel('Construction time / normalized guide (s)')
    build_ax.legend(fontsize=8, frameon=False, loc='upper left')
    error_ax.set_title('Relative accuracy', fontsize=11)
    error_ax.plot(params, 100*np.array(errors), 's-', color='#aa4817', label='Measured relative error')
    error_ax.plot(params, 100*np.array(bounds), 'o--', color='#205e98', label='Certified relative bound')
    error_ax.axhline(100*target, color='#555555', ls=':', label='Fixed target')
    error_ax.set_ylabel('Relative error (%)')
    error_ax.set_ylim(bottom=0, top=110*target)
    error_ax.legend(fontsize=7.5, frameon=False, loc='upper right', bbox_to_anchor=(1, .90))
    fig.text(.5, .095, r'$S_w=Lw^2pB$, $S_P=PpB$: both guides match measured construction at the smallest completed size.',
             ha='center', fontsize=10, color='#424f59')
    fig.text(.5, .035, 'Guides show growth rates, not absolute runtime bounds. Triangles mark timeouts; P includes zero weights.',
             ha='center', fontsize=9, color='#424f59')
    fig.savefig(directory / 'size_scaling.png', dpi=180)
    plt.close(fig)


if __name__ == '__main__':
    plot_size(Path('.'))
