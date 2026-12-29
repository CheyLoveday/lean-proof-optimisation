#!/usr/bin/env python3
"""Plot the exact width-256 defect orbit and its phase coordinates."""

import sys

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap

from replay import phase_data, rotate, step


def main(output):
    width = 256
    background = tuple(int(i % 4 != 3) for i in range(width))
    first_rows = phase_data(width)['canonical_rows_times_0_to_5']
    row = tuple(map(int, first_rows[0]))
    time_two = tuple(map(int, first_rows[2]))
    differences = []
    for t in range(387):
        differences.append(tuple(a ^ b for a, b in zip(row, background)))
        if t < 386:
            row, background = step(row), step(background)
    assert row == time_two
    assert differences[5] == rotate(differences[2], 2)

    fig, (local, full) = plt.subplots(
        1, 2, figsize=(7.1, 3.25), gridspec_kw={'width_ratios': (1.2, 1)},
    )
    palette = ListedColormap(['#f2f4f6', '#b64a19'])
    sites = range(-4, 14)
    closeup = [[differences[t][i % width] for i in sites] for t in range(16)]
    local.imshow(closeup, cmap=palette, vmin=0, vmax=1, interpolation='none',
                 aspect='auto', extent=(-4.5, 13.5, 15.5, -.5))
    local.set(title='First 16 rows', xlabel='Site index', ylabel='Generation',
              xticks=range(-4, 14, 2), yticks=(0, 2, 5, 8, 11, 15))
    local.annotate('',
                   xy=(4, 5), xytext=(2, 2),
                   arrowprops={'arrowstyle': '->', 'color': '#263b50', 'lw': 1.4})
    local.text(4.3, 3.3, '3 steps, 2 sites', color='#263b50', fontsize=9)

    full.imshow(differences, cmap=palette, vmin=0, vmax=1,
                interpolation='none', aspect='auto')
    full.set(title='Through the first return', xlabel='Site index',
             xticks=(0, 64, 128, 192, 255), yticks=(0, 96, 192, 288, 386))
    for axis in (local, full):
        axis.tick_params(labelsize=9, length=3)
    fig.subplots_adjust(left=.085, right=.985, bottom=.24, top=.88, wspace=.23)
    fig.text(.5, .047, 'One time step adds 2 to q · one cell right adds 3 to q',
             ha='center', fontsize=10)
    fig.savefig(output, metadata={'CreationDate': None, 'ModDate': None})


if __name__ == '__main__':
    main(sys.argv[1])
