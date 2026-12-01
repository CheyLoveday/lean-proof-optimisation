"""Render the historical comparison panels from the portable receipts."""
from hashlib import sha256
import json
from pathlib import Path
from statistics import mean

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt


ROOT = Path(__file__).resolve().parents[2]
RECOVERED = ROOT / "evidence" / "measurements" / "recovered"
OUTPUT = ROOT / "figures" / "rendered"
BASELINE = "#536a81"
CANDIDATE = "#116a63"
ADVERSE = "#a14d2a"
INK = "#172932"
UNIT = 1_000_000


def read(path: Path):
    return json.loads(path.read_bytes())


def save(fig, name, title, inputs):
    sources = " | ".join(
        f"{path.relative_to(ROOT)} SHA-256 {sha256(path.read_bytes()).hexdigest()}"
        for path in inputs
    )
    fig.savefig(
        OUTPUT / name,
        metadata={
            "Title": title,
            "Description": f"Generated view. {sources}. Command: python3 figures/source/optimisation_figures.py",
            "Date": None,
        },
    )
    plt.close(fig)


def configure_axis(axis):
    axis.spines[["top", "right", "left"]].set_visible(False)
    axis.tick_params(length=0, pad=4)
    axis.grid(axis="x", alpha=0.26)
    axis.set_axisbelow(True)


def plot_evolution():
    pair_file = RECOVERED / "r110-linux-pairs.json"
    practice_file = RECOVERED / "r110-practice.json"
    older_file = RECOVERED / "r110-practice-trail.json"
    practice = read(practice_file)["totals"]
    older = read(older_file)["totals"]
    pairs = read(pair_file)["comparisons"]
    fig, (host, linux) = plt.subplots(1, 2, figsize=(11.2, 3.6), layout="constrained")

    runs = {
        "028 · unnumbered": older["028"],
        "032 · run 1327": older["032"],
        "046 · run 1380": practice["046"],
        "Halo4 · run 1393": practice["Halo4"],
    }
    host_bars = host.barh(list(runs), [v / UNIT for v in runs.values()], color=[BASELINE] * 3 + [CANDIDATE])
    host.bar_label(host_bars, labels=[f"{v / UNIT:.3f}" for v in runs.values()], padding=5)
    host.set(xlim=(0, 4.2), xlabel="Million instructions, sum of three displayed medians")
    host.set_title("Hosted public-practice displays", loc="left", weight="bold")
    host.invert_yaxis()
    configure_axis(host)

    for y, label in enumerate(("052-vs-046", "052-vs-051", "054-vs-052", "054-vs-046")):
        pair = pairs[label]
        values = pair["callgrind_ir_sum_repeats"]
        base = [x / UNIT for x in values[pair["baseline_label"]]]
        after = [x / UNIT for x in values["candidate"]]
        linux.barh(y - .16, mean(base), height=.27, color=BASELINE, label="Baseline" if y == 0 else None)
        linux.barh(y + .16, mean(after), height=.27, color=CANDIDATE, label="Intervention" if y == 0 else None)
        linux.scatter(base, [y - .16] * len(base), marker="|", c=INK, s=110, zorder=4)
        linux.scatter(after, [y + .16] * len(after), marker="|", c=INK, s=110, zorder=4)
    linux.set(yticks=range(4), yticklabels=("046 → 052", "051 → 052", "052 → 054", "046 → 054"),
              xlim=(0, 6.1), xlabel="Million Callgrind Ir, mean of two six-case totals")
    linux.set_title("Matched local Linux target replay", loc="left", weight="bold")
    linux.invert_yaxis()
    linux.legend(frameon=False, loc="lower right", bbox_to_anchor=(1.0, 1.0), fontsize=8, ncol=2, handlelength=1.0, columnspacing=.65)
    configure_axis(linux)
    save(fig, "optimisation-rule110-evolution.svg", "Rule 110 optimisation evolution", [practice_file, older_file, pair_file])


def plot_observations():
    path = ROOT / "evidence" / "experiment-registry.jsonl"
    rows = {row["experiment_id"]: row for row in map(json.loads, path.read_text().splitlines())}
    panels = (
        ("Replay instruction references", [
            ("Mertens · 6 inputs", "historical:mertens:mertens-l2-odd-half-succ-induction", 0),
            ("SHA-256 · 1 input", "historical:sha256:roundsK", 0),
        ]),
        ("Replay wall and peak RSS", [
            ("Permanent wall · 15 inputs", "historical:permanent:l3-support-full-plan", 0),
            ("Permanent RSS · max of 15", "historical:permanent:l3-support-full-plan", 1),
        ]),
        ("Correctness export size", [
            ("Permanent L5", "historical:permanent:l5-theorem-substitution", 0),
            ("Permanent L6", "historical:permanent:l6-theorem-substitution", 0),
            ("SHA-256", "historical:sha256:roundsK", 1),
        ]),
        ("Profiled compile process", [
            ("Prime count · wall", "historical:primecount:explicit-step-subset", 0),
            ("Prime count · tactics", "historical:primecount:explicit-step-subset", 2),
        ]),
    )
    fig, axes = plt.subplots(2, 2, figsize=(11.9, 5.2), layout="constrained")
    for axis, (title, measurements) in zip(axes.flat, panels, strict=True):
        values = [rows[key]["metrics"][index]["relative_change_percent"] for _, key, index in measurements]
        axis.barh([item[0] for item in measurements], values,
                  color=[CANDIDATE if n < 0 else ADVERSE for n in values], height=.47)
        for y, value in enumerate(values):
            axis.text(value + (-1.8 if value < 0 else 1.8), y, f"{value:+.2f}%",
                      ha="right" if value < 0 else "left", va="center")
        axis.axvline(0, color=INK, lw=.7)
        axis.set(xlim=(-88, 31), xlabel="Change from the named baseline")
        axis.set_title(title, loc="left", weight="bold")
        axis.invert_yaxis()
        configure_axis(axis)
    save(fig, "replay-resource-effects.svg", "Scoped historical resource observations", [path])


def plot_pareto():
    m_file = RECOVERED / "mertens-fourway.json"
    p_file = RECOVERED / "permanent-threeway.json"
    s_file = ROOT / "evidence" / "measurements" / "sha256-replay.json"
    m, p, s = read(m_file), read(p_file), read(s_file)
    fig, axes = plt.subplots(1, 3, figsize=(13.0, 4.35), layout="constrained")

    def point(axis, xy, title, offset, on_frontier):
        axis.scatter(*xy, c=CANDIDATE if on_frontier else BASELINE,
                     marker="D" if on_frontier else "o", s=55, zorder=3)
        axis.annotate(title, xy, xytext=offset, textcoords="offset points", fontsize=8)

    labels = {
        "mertens-000-official": ("Factor list", (-71, -14)),
        "mertens-l2-odd-half-succ-induction": ("Odd tail, successor", (6, -23)),
        "mertens-l2-odd-half-filter-cancellation": ("Odd tail, filtered", (6, 16)),
        "mertens-l3-per-value-2adic": ("Full-range 2-adic", (-74, 11)),
    }
    for name, r in m["aggregates"].items():
        label, offset = labels[name]
        point(axes[0], (r["callgrind_ir_sum"] / 1e9, r["max_replay_rss_kib"] / 1024),
              f"{label}\n{r['max_per_case_target_export_bytes'] / UNIT:.6f} MB", offset,
              name in m["pareto"]["observed_nondominated"])
    axes[0].set(xlabel="Billion Callgrind Ir", ylabel="Maximum replay RSS (MiB)", xlim=(2.5, 7.75), ylim=(111,216))
    axes[0].set_title("Mertens · six cases\nLabels give max target export", loc="left", weight="bold")

    labels = {"l0": ("Reference", (-57, -13)), "l2": ("Dimension 16", (5, 21)), "l3": ("Uniform support", (-7, -23))}
    for name, r in p["arms"].items():
        label, offset = labels[name]
        point(axes[1], (r["sum_case_wall_ns"] / 1e9, r["max_replay_rss_kib"] / (1024**2)),
              f"{label}\n{r['comparator_full_export_bytes'] / UNIT:.3f} MB", offset,
              name in p["pareto"]["observed_nondominated"])
    axes[1].set(xlabel="Summed replay wall (s)", ylabel="Maximum replay RSS (GiB)", xlim=(22,125), ylim=(.9,8.8))
    axes[1].set_title("Permanent · fifteen cases\nLabels give full comparator export", loc="left", weight="bold")

    for name, label, offset in (("baseline", "Zipped", (-4, 12)), ("candidate", "Direct traversal", (8, 1))):
        point(axes[2], (s["ir_medians"][name] / UNIT, s["raw_closure"][name]["bytes"] / UNIT), label, offset, True)
    axes[2].set(xlabel="Million Callgrind Ir", ylabel="Full correctness export (MB)", xlim=(613, 687), ylim=(1.275,1.475))
    axes[2].set_title("SHA-256 · one case\nTwo-objective pair", loc="left", weight="bold")
    for axis in axes:
        configure_axis(axis)
    fig.suptitle("Observed Pareto frontiers within cohorts · diamonds mark nondominated observations", x=.02, ha="left")
    save(fig, "pareto-frontiers.svg", "Observed Pareto frontiers within comparable cohorts", [m_file, p_file, s_file])


def plot_dependency():
    path_file = RECOVERED / "permanent-dependency-paths.json"
    receipt_file = ROOT / "evidence" / "verification" / "permanent.json"
    data, receipt = read(path_file), read(receipt_file)
    fig, axes = plt.subplots(2, 1, figsize=(10.8, 3.5), layout="constrained")
    for axis, variant in zip(axes, ("l5", "l6"), strict=True):
        left = data[variant]["before"]["shortest_dependency_path"]
        right = data[variant]["after"]["shortest_dependency_path"]
        common = 0
        for old, new in zip(left, right, strict=True):
            if old != new:
                break
            common += 1
        assert common == len(left) - 1
        axis.set(xlim=(-.2, 10.5), ylim=(0, 2.2))
        axis.axis("off")
        nodes = [
            (1.3,1.05,left[0]), (3.8,1.05, left[-3].split(".",1)[1]),
            (6.25,1.05,left[-2].split(".",1)[1]),
            (9.1,1.58,left[-1]), (9.1,.51,right[-1].split(".",1)[1])
        ]
        for xpos,ypos,value in nodes:
            colour = "#e6f3ee" if ypos < .9 else "#ebeff3"
            axis.text(xpos,ypos,value,ha="center",va="center",fontsize=9,
                      bbox={"boxstyle":"round,pad=.35","facecolor":colour,"edgecolor":"none"},zorder=3)
        for start,end in (((2.25,1.05),(3.22,1.05)), ((4.35,1.05),(5.68,1.05)),
                          ((7.0,1.08),(8.31,1.57)), ((7.0,1.03),(8.25,.52))):
            axis.annotate("",xy=end,xytext=start,arrowprops={"arrowstyle":"->","color":BASELINE})
        axis.text(2.57,1.26,"reachable path",ha="center",fontsize=7)
        axis.text(7.94,1.7,"baseline",ha="center",fontsize=7)
        axis.text(7.83,.52,"replacement",ha="center",fontsize=7)
        compare = receipt["comparisons"][variant]["graph"]
        axis.set_title(
            f"{variant.upper()} · {compare['removed_names']} removed names, "
            f"{compare['introduced_names']} introduced, {compare['strict_dominated_nodes']} strictly dominated baseline nodes",
            loc="left", weight="bold",
        )
    save(fig, "dependency-permanent.svg", "Permanent proof dependency path before and after theorem substitution", [path_file, receipt_file])


def main():
    plt.rcParams.update({
        "font.family": ["DejaVu Sans", "Arial", "sans-serif"],
        "font.size": 9,
        "text.color": INK,
        "axes.labelcolor": INK,
        "svg.fonttype": "none",
        "svg.hashsalt": "lean-proof-optimisation-theorem-first",
    })
    plot_evolution()
    plot_observations()
    plot_pareto()
    plot_dependency()


if __name__ == "__main__":
    main()
