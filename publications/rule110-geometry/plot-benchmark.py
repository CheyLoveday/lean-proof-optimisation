#!/usr/bin/env python3
"""Plot the historical matched comparison used in the paper."""

from statistics import mean
import sys

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import StrMethodFormatter

from replay import DEPTHS, benchmark_records


records = benchmark_records()
fig, ax = plt.subplots(figsize=(7.1, 3.35), layout='constrained')
ax.set_axisbelow(True)
ax.grid(axis='y', color='#d7dee2', linewidth=0.65)
ax.spines[['top', 'right']].set_visible(False)
styles = {'Moving': ('Moving frame', '#275978', 'o', -.22),
          'Halo': ('Halo Four', '#a34813', 's', 0),
          'HaloCopy': ('Halo Four copy', '#5a436e', '^', .22)}
for position, depth in enumerate(DEPTHS):
    for arm, (name, colour, marker, offset) in styles.items():
        samples = sorted((r['input'], r['repeat'], r['callgrind_ir']) for r in records
                         if r['depth'] == depth and r['arm'] == arm)
        assert len(samples) == 4
        x = position + offset
        values = [sample[2] for sample in samples]
        ax.scatter([x + j for j in (-.064, -.026, .026, .064)], values,
                   c=colour, marker=marker, s=12, alpha=.62, linewidths=0)
        ax.scatter(x, mean(values), c=colour, marker=marker, s=54, zorder=3,
                   linewidths=.7, edgecolors='white', label=name if position == 0 else None)
ax.set_xticks(range(3), ('2', '4', '8'))
ax.set(xlabel='Evolution depth (generations)', ylabel='Local Callgrind instruction reads', xlim=(-.48, 2.48))
ax.yaxis.set_major_formatter(StrMethodFormatter('{x:,.0f}'))
ax.legend(frameon=False, loc='upper left', ncol=1, fontsize=9)
fig.savefig(sys.argv[1], metadata={'CreationDate': None, 'ModDate': None})
