#!/usr/bin/env python3
"""Draw Rule 110 figures and check the finite examples from the locked rule."""

from hashlib import sha256
from itertools import product
from pathlib import Path
from xml.sax.saxutils import escape


SOURCE = Path(__file__).resolve()
OUTPUT = SOURCE.parents[1] / "rendered"
INK = "#12283a"
MUTED = "#506678"
LINE = "#d4dde3"
PALE = "#e7f2f4"
TEAL = "#006f79"
ORANGE = "#bb400d"
PAPER = "#fbfdfe"


def rule(left, centre, right):
    return (centre or right) ^ (left and centre and right)


def step(row):
    return tuple(rule(row[i - 1], row[i], row[(i + 1) % len(row)]) for i in range(len(row)))


def orbit(row, count):
    states = [row]
    for _ in range(count):
        states.append(step(states[-1]))
    return states


def bits(value, width):
    return tuple(bool((value >> i) & 1) for i in range(width))


def word(row):
    return sum(int(value) << i for i, value in enumerate(row))


def phase(i):
    return i % 4 != 3


def defects(row, reference):
    return {i for i, (a, b) in enumerate(zip(row, reference)) if a != b}


def svg_text(x, y, value, *, size=15, colour=INK, anchor="start", weight=400):
    return (f'<text x="{x}" y="{y}" font-size="{size}" fill="{colour}" '
            f'text-anchor="{anchor}" font-weight="{weight}">{escape(str(value))}</text>')


def rect(x, y, width, height, fill, *, stroke="none", rx=0):
    return (f'<rect x="{x}" y="{y}" width="{width}" height="{height}" rx="{rx}" '
            f'fill="{fill}" stroke="{stroke}"/>')


def line(x1, y1, x2, y2, colour=LINE):
    return f'<path d="M{x1},{y1} L{x2},{y2}" fill="none" stroke="{colour}"/>'


def save(name, title, description, width, height, elements):
    OUTPUT.mkdir(exist_ok=True)
    svg = [
        '<?xml version="1.0" encoding="UTF-8"?>',
        f'<svg xmlns="http://www.w3.org/2000/svg" role="img" viewBox="0 0 {width} {height}">',
        f'<title>{escape(title)}</title>',
        f'<desc>{escape(description)}</desc>',
        f'<metadata>Generated view. Source figures/source/rule110_figures.py '
        f'SHA-256 {sha256(SOURCE.read_bytes()).hexdigest()}. '
        f'Command: python3 figures/source/rule110_figures.py.</metadata>',
        rect(0, 0, width, height, PAPER, rx=12),
        '<g font-family="system-ui, sans-serif">',
        *elements,
        '</g>',
        '</svg>',
    ]
    (OUTPUT / name).write_text("\n".join(svg) + "\n", encoding="utf-8")


def causal_and_extinction():
    elements = [
        svg_text(27, 32, "Backward cone of output site 0", size=19, weight=700),
        svg_text(27, 54, "Endpoints of the input interval at each evolution depth", size=13, colour=MUTED),
        svg_text(562, 32, "A single defect disappears at t = 3", size=19, weight=700),
        svg_text(562, 54, "Exact cyclic witness, sites 0–12 of the width-256 ring", size=13, colour=MUTED),
        line(536, 24, 536, 347),
    ]
    left, top, cell = 65, 78, 22
    for x in range(-8, 13):
        elements.append(svg_text(left + (x + 8) * cell + 9, top - 8,
                                 x, size=11, colour=MUTED, anchor="middle"))
    for time in range(13):
        lo = -((2 * time + 2) // 3)
        hi = time
        assert -lo == 2 * (time // 3) + time % 3
        elements.append(svg_text(left - 12, top + time * 18 + 13, time, size=12, anchor="end"))
        for x in range(-8, 13):
            fill = PAPER
            if lo <= x <= hi:
                fill = TEAL if x in (lo, hi) else PALE
            elements.append(rect(left + (x + 8) * cell, top + time * 18, 18, 15, fill, stroke=LINE, rx=2))
    elements.extend([
        svg_text(27, 339, "Depth t", size=13, colour=MUTED),
        svg_text(192, 339, "input sites −ceil(2t/3) … t", size=14, colour=TEAL, weight=600),
    ])

    a = orbit(bits(0x2E8, 256), 3)
    b = orbit(bits(0x3E8, 256), 3)
    disagreements = [{8}, {7, 8}, {6, 7, 8}, set()]
    assert [defects(x, y) for x, y in zip(a, b)] == disagreements
    assert word(a[-1]) == word(b[-1]) == 0x3B7
    for site in range(13):
        elements.append(svg_text(609 + site * 31, 78, site, size=12, colour=MUTED, anchor="middle"))
    for t, (row_a, row_b) in enumerate(zip(a, b)):
        y0 = 94 + t * 58
        elements.append(svg_text(563, y0 + 26, f"t={t}", size=14, weight=600))
        for offset, row in enumerate((row_a, row_b)):
            y = y0 + offset * 20
            for site in range(13):
                fill = ORANGE if site in disagreements[t] else TEAL if row[site] else PALE
                elements.append(rect(598 + site * 31, y, 22, 18, fill, rx=2))
                elements.append(svg_text(609 + site * 31, y + 13, int(row[site]), size=11,
                                         colour="#ffffff" if fill != PALE else INK, anchor="middle", weight=600))
    elements.append(svg_text(563, 339, "A above B at each time; orange marks disagreement.", size=13, colour=MUTED))
    save("rule110-cone-extinction.svg", "Sharp input cone and exact extinction witness",
         "Left: cells in the input interval from minus ceiling of two t over three to t. Right: comparing two rows reveals one differing cell initially, differences at one and two steps, and equality at step three.",
         1035, 363, elements)


def travelling_orbit():
    ring = tuple(phase(i) for i in range(256))
    shifted = tuple(value ^ (i == 0) for i, value in enumerate(ring))
    states = orbit(shifted, 386)
    reference = orbit(ring, 386)
    seen = {}
    for time, row in enumerate(states[:-1]):
        assert row not in seen, (time, seen.get(row))
        seen[row] = time
    assert seen[states[-1]] == 2
    assert defects(states[2], reference[2]) == {255, 1, 2}
    for time in range(2, 384):
        assert states[time + 3] == states[time][-2:] + states[time][:-2]

    elements = [
        svg_text(26, 34, "Travelling defect on the 256-cell ring", size=22, weight=700),
        svg_text(26, 59, "Disturbance relative to the unperturbed period-four row", size=15, colour=MUTED),
        svg_text(45, 94, "First 21 generations", size=15, weight=700),
        svg_text(606, 94, "Full orbit, including the first repeated state", size=15, weight=700),
    ]
    positions = list(range(-5, 20))
    for t in range(21):
        yy = 124 + t * 14
        if t in {0, 2, 5, 8, 11, 14, 17, 20}:
            elements.append(svg_text(58, yy + 10, t, size=11, colour=MUTED, anchor="end"))
        affected = defects(states[t], reference[t])
        for j, site in enumerate(positions):
            fill = ORANGE if site % 256 in affected else PALE
            elements.append(rect(68 + 19 * j, yy, 16, 12, fill))
    for j, site in enumerate(positions):
        if site % 2 == 0:
            elements.append(svg_text(76 + 19 * j, 425, site, size=11, colour=MUTED, anchor="middle"))
    elements.append(svg_text(300, 453, "Display uses signed representatives for sites", size=12, colour=MUTED, anchor="middle"))
    elements.append(rect(630, 124, 328.0, 287.0, PALE))
    for t, (row, background) in enumerate(zip(states, reference)):
        for i in sorted(defects(row, background)):
            elements.append(rect(round(630 + 1.28 * i, 2), round(124 + 0.74 * t, 2), 1.30, 0.77, ORANGE))
    for t in (0, 96, 192, 288, 386):
        y = round(124 + 0.74 * t, 2)
        elements.append(svg_text(620, y + 4, t, size=10, colour=MUTED, anchor="end"))
        elements.append(line(623, y, 629, y, MUTED))
    for i in (0, 64, 128, 192, 255):
        x = round(630 + 1.28 * i, 2)
        elements.append(svg_text(x, 425, i, size=11, colour=MUTED, anchor="middle"))
    elements.append(svg_text(793, 453, "2 transient states, then 384 recurrent states", size=12, colour=MUTED, anchor="middle"))
    save("rule110-travelling-orbit.svg", "Exact travelling-defect orbit",
         "Two plots show the differing sites between the perturbed and unperturbed 256-ring orbit. The first repeated full state is the state at time two, repeated at time 386.",
         1000, 478, elements)


def predecessor_graph():
    pairs = list(product((False, True), repeat=2))
    labels = {
        (a, b, c): int(rule(a, b, c)) for a, b, c in product((False, True), repeat=3)
    }
    masks = [0, 0]
    for (a, b, c), label in labels.items():
        masks[label] |= 1 << (4 * pairs.index((a, b)) + pairs.index((b, c)))
    assert masks == [0x8101, 0x42C2]

    positions = {"00":(122,155), "01":(357,155), "10":(122,300), "11":(357,300)}
    routes = {
        "000":("M105,134 C49,92 130,65 132,130", 94, 87),
        "001":("M148,151 L331,151", 239, 142),
        "010":("M338,175 C282,245 215,270 147,292", 252, 248),
        "011":("M361,181 L361,274", 377, 232),
        "100":("M120,274 L120,181", 104, 232),
        "101":("M146,285 C209,241 269,199 332,166", 218, 224),
        "110":("M331,302 L148,302", 239, 327),
        "111":("M380,316 C435,362 471,275 384,287", 450, 319),
    }
    elements = [
        '<defs>',
        f'<marker id="arr-zero" markerWidth="8" markerHeight="8" refX="7" refY="4" orient="auto"><path d="M0,0 L8,4 L0,8 Z" fill="{ORANGE}"/></marker>',
        f'<marker id="arr-one" markerWidth="8" markerHeight="8" refX="7" refY="4" orient="auto"><path d="M0,0 L8,4 L0,8 Z" fill="{TEAL}"/></marker>',
        '</defs>',
        svg_text(29, 34, "Four-state predecessor automaton", size=20, weight=700),
        svg_text(29, 59, "A triple abc gives an edge ab → bc labelled by the Rule 110 output.", size=14, colour=MUTED),
    ]
    for abc, label in labels.items():
        cells = "".join(str(int(x)) for x in abc)
        route, x, y = routes[cells]
        marker = "one" if label else "zero"
        colour = TEAL if label else ORANGE
        elements.append(f'<path d="{route}" fill="none" stroke="{colour}" stroke-width="2.2" marker-end="url(#arr-{marker})"/>')
        elements.append(svg_text(x, y, label, size=16, colour=colour, weight=700, anchor="middle"))
    for name, (x, y) in positions.items():
        elements.append(f'<circle cx="{x}" cy="{y}" r="25" fill="{PAPER}" stroke="{INK}" stroke-width="2"/>')
        elements.append(svg_text(x, y + 6, name, size=17, anchor="middle", weight=700))
    elements.extend([
        svg_text(29, 376, "0-edge", size=15, colour=ORANGE, weight=700),
        svg_text(105, 376, "1-edge", size=15, colour=TEAL, weight=700),
        svg_text(186, 376, "A cyclic predecessor corresponds to a closed walk.", size=14, colour=MUTED),
    ])
    save("rule110-predecessor.svg", "Labelled pair predecessor graph",
         "Four nodes represent pairs. Every binary triple gives a directed edge from its first pair to its second pair, labelled with the Rule 110 value.",
         550, 398, elements)


def q3_phase():
    elements = [
        svg_text(28, 37, "Arithmetic phase conjugacy", size=22, weight=700),
        svg_text(28, 62, "q3 uses one live bit in each three-bit lane. The high-phase loop keeps that bit two positions higher.", size=14, colour=MUTED),
        svg_text(30, 130, "low phase", size=15, weight=700),
        svg_text(30, 206, "high phase", size=15, weight=700),
        svg_text(28, 260, "Low phase returns each selected lane through a right shift by 2.", size=14, colour=MUTED),
        svg_text(28, 285, "High phase retains it across iterations and normalises once at readout.", size=14, colour=MUTED),
    ]
    lane_count = 5
    phase_planes = (sum(1 << (3*i) for i in range(lane_count)),
                    sum(1 << (3*i+2) for i in range(lane_count)))
    for row, plane in enumerate(phase_planes):
        y = 105 + 76 * row
        for bit_index in range(3 * lane_count):
            x = 156 + (bit_index % 3) * 29 + (bit_index // 3) * 100
            fill = TEAL if plane & (1 << bit_index) else PALE
            elements.append(rect(x, y, 25, 36, fill, rx=3))
            elements.append(svg_text(x + 12.5, y + 23, bit_index, size=12, anchor="middle",
                                     colour="#ffffff" if fill == TEAL else MUTED))
    elements.append(svg_text(28, 315, "4H = C + 3M  ⇒  Tₕ(4x) = 4T(x)", size=17, colour=TEAL, weight=700))
    save("rule110-arithmetic-phase.svg", "q3 phase and lane positions",
         "The low phase selects bit positions 0, 3, 6 and so on. The high phase selects positions 2, 5, 8 and so on. The arithmetic identity lets the loop carry the high phase.",
         740, 344, elements)


def main():
    assert [int(rule(*row)) for row in product((False, True), repeat=3)] == [0, 1, 1, 1, 0, 1, 1, 0]
    causal_and_extinction()
    travelling_orbit()
    predecessor_graph()
    q3_phase()


if __name__ == "__main__":
    main()
