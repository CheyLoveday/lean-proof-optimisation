"""Render the historical SHA-256 replay and closure figure."""

from hashlib import sha256
import json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt


def main() -> None:
    figure_dir = Path(__file__).resolve().parent
    source = figure_dir.parent / "evidence/measurements/sha256-replay.json"
    data = source.read_bytes()
    record = json.loads(data)
    arms = ("baseline", "candidate")
    ir = [record["ir_medians"][arm] / 1_000_000 for arm in arms]
    closure = [record["raw_closure"][arm]["bytes"] / 1_000_000 for arm in arms]

    plt.rcParams.update({
        "font.family": ["DejaVu Sans", "Arial", "sans-serif"],
        "font.size": 10,
        "svg.fonttype": "none",
        "svg.hashsalt": "lean-proof-optimisation-sha256",
        "text.color": "#17272f",
        "axes.labelcolor": "#344c56",
        "xtick.color": "#344c56",
        "ytick.color": "#344c56",
    })
    figure, (replay_axis, export_axis) = plt.subplots(
        1, 2, figsize=(9.8, 2.65), layout="constrained",
    )
    panels = (
        (replay_axis, ir, "Four-step local replay", "Million Callgrind instruction references", 815, [0, 200, 400, 600, 800]),
        (export_axis, closure, "Full correctness export", "MB (1 MB = 1,000,000 bytes)", 1.78, [0, 0.4, 0.8, 1.2, 1.6]),
    )
    for axis, values, title, label, limit, ticks in panels:
        bars = axis.barh(["Baseline", "roundsK"], values, color=["#617384", "#146d69"], height=0.44)
        axis.bar_label(bars, labels=[f"{value:,.3f}" for value in values], padding=5, fontsize=9)
        axis.invert_yaxis()
        axis.set(xlim=(0, limit), xticks=ticks, xlabel=label)
        axis.set_title(title, loc="left", fontweight="bold", pad=10)
        axis.set_axisbelow(True)
        axis.grid(axis="x", color="#d8e0e4", linewidth=0.6)
        axis.spines[["top", "right", "left", "bottom"]].set_visible(False)
        axis.tick_params(axis="both", length=0, pad=4)
    figure.savefig(
        figure_dir / "sha256-trade-off.svg",
        metadata={
            "Title": "Local SHA-256 replay and correctness export",
            "Description": (
                "Generated from evidence/measurements/sha256-replay.json. "
                f"Source SHA-256 {sha256(data).hexdigest()}. "
                "Generation command: python3 figures/render_sha256.py."
            ),
            "Date": None,
        },
    )
    plt.close(figure)


if __name__ == "__main__":
    main()
