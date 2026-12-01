"""Exact finite analysis of the Rule 110 bit-sliced forward step.

Everything here is exhaustive over the stated finite domain: all rows of width w,
all three-input bitwise circuits up to a gate budget, all belt programs up to a
cost budget.  No sampling.  Primitive cost model (stated, not measured):
one unit per Nat primitive application in the term -- mul, shiftLeft,
shiftRight, land, lor, xor, add, sub.  Numeral literals cost 0; a closed
constant subterm of the form (1 <<< 256) +/- 1 costs 2.
"""
import itertools, sys
from functools import lru_cache

W = 8  # default width for the exhaustive row checks (all 2**W rows)


# ---------- exact semantics ----------

def rule110(l, c, r):
    return not (l and c and r) and not (l and not c and not r) and (l or c or r)


def bit(x, i, w):
    return (x >> i) & 1


def step_row(m, w=W):
    """Locked Spec: cyclic row, bit i <- rule110(cell i-1, i, i+1)."""
    out = 0
    for i in range(w):
        l = bit(m, (i + w - 1) % w, w)
        c = bit(m, i, w)
        r = bit(m, (i + 1) % w, w)
        if rule110(l, c, r):
            out |= 1 << i
    return out


def rotl(m, w=W):
    return ((m << 1) | (m >> (w - 1))) & ((1 << w) - 1)


def rotr(m, w=W):
    return (m >> 1) | ((m & 1) << (w - 1))


M = lambda w=W: (1 << w) - 1
DUP = lambda w=W: (1 << w) + 1


def step_mul_belt(m, w=W):
    """Measured core Trial.evolveStep, at width w, with the constants hoisted."""
    y = m * DUP(w)
    r = (y >> 1) & M(w)
    l = y >> (w - 1)
    return (m | r) ^ (l & (m & r))


def step_mul_belt_inline(m, w=W):
    """The same, written with (1 <<< w) +/- 1 inline, as in the source."""
    y = m * ((1 << w) + 1)
    r = (y >> 1) & ((1 << w) - 1)
    l = y >> (w - 1)
    return (m | r) ^ (l & (m & r))


def step_mul_untruncated(m, w=W):
    """Control: drop the mask on r (a type-I bug: high garbage reaches bit >= w)."""
    y = m * DUP(w)
    r = y >> 1
    l = y >> (w - 1)
    return (m | r) ^ (l & (m & r))


def step_mul_truncate_out(m, w=W):
    """Variant: belt of cost 3 (no mask), truncate the final output instead."""
    y = m * DUP(w)
    r = y >> 1
    l = y >> (w - 1)
    return ((m | r) ^ (l & (m & r))) & M(w)


def step_explicit(m, w=W):
    """R110Positive.evolveStep: explicit cyclic rotations, R computed twice."""
    r = (m >> 1) | ((m & 1) << (w - 1))
    l = (m << 1) | (m >> (w - 1))
    return (m | r) ^ (l & m & r)


def step_explicit_open(m, w=W):
    """Open (zero) boundary control: no wrap at all."""
    r = m >> 1
    l = m << 1
    return (m | r) ^ (l & m & r)


def step_open_row(m, w=W):
    out = 0
    for i in range(w):
        l = bit(m, i - 1, w) if i >= 1 else 0
        c = bit(m, i, w)
        r = bit(m, i + 1, w) if i + 1 < w else 0
        if rule110(l, c, r):
            out |= 1 << i
    return out


def check_identities(widths=range(3, 14)):
    rows = []
    for w in widths:
        ok = {"mul_belt": True, "inline": True, "trunc_out": True,
              "explicit": True, "untrunc_ever_wrong": False}
        for m in range(1 << w):
            t = step_row(m, w)
            ok["mul_belt"] &= step_mul_belt(m, w) == t
            ok["inline"] &= step_mul_belt_inline(m, w) == t
            ok["trunc_out"] &= step_mul_truncate_out(m, w) == t
            ok["explicit"] &= step_explicit(m, w) == t
            ok["untrunc_ever_wrong"] |= step_mul_untruncated(m, w) != t
        rows.append((w, ok))
    return rows


def check_belt_lemma(widths=range(3, 14)):
    """The belt algebra itself: (y>>>1)&M = rotr(m,1); (y>>>(w-1))&...*m = rotl(m,1)&m."""
    out = []
    for w in widths:
        r_ok = l_ok = l_exact = sup_ok = True
        for m in range(1 << w):
            y = m * DUP(w)
            r_ok &= (y >> 1) & M(w) == rotr(m, w)
            # l is used only through &&& (m &&& r): that is where it must be right
            l_ok &= (y >> (w - 1)) & m == rotl(m, w) & m
            l_exact &= (y >> (w - 1)) == rotl(m, w)
            sup_ok &= (y >> 1) >= (y >> 1) & M(w)  # trivial, kept for symmetry
        out.append((w, r_ok, l_ok, l_exact,
                    all((( m * DUP(w)) >> (w - 1)) < (1 << (w + 1)) for m in range(1 << w))))
    return out


def check_open_equals_open(widths=range(3, 14)):
    out = []
    for w in widths:
        ok = all(step_explicit_open(m, w) == step_open_row(m, w) for m in range(1 << w))
        cyc = any(step_row(m, w) != step_explicit_open(m, w) for m in range(1 << w))
        cnt = sum(1 for m in range(1 << w) if step_row(m, w) != step_explicit_open(m, w))
        out.append((w, ok, cyc, cnt, 1 << w))
    return out


# ---------- cellwise (combine-layer) circuit synthesis ----------
# Rule 110's cell function as a function of the three bits (l,c,r).
L, C, R = 0, 1, 2
INPUTS = list(itertools.product([0, 1], repeat=3))  # index into this tuple gives (l,c,r)


def f110(v):
    return 1 if rule110(bool(v[L]), bool(v[C]), bool(v[R])) else 0


TARGET = tuple(f110(v) for v in INPUTS)


def basis_functions():
    """All 2-input Boolean functions on the 3-input variable set, as truth tables,
    together with a name.  Basis: AND, OR, XOR, and unary NOT (cost 1 each,
    a NOT is `xor with the all-ones constant`, which is one Nat primitive)."""
    vs = [tuple(v[i] for v in INPUTS) for i in range(3)]
    ones = tuple([1] * 8)
    zeros = tuple([0] * 8)
    base = {"l": vs[0], "c": vs[1], "r": vs[2], "1": ones, "0": zeros}
    return base


def synth_combine(max_gates=5):
    """Exhaustive: every cell function reachable from {l,c,r,0,1} with <= max_gates
    binary gates over {and, or, xor}.  NOT is xor with 1 (one gate).  We dedupe on
    the truth table, so the search is over functions, not syntax: complete over
    the whole 3-input bitwise basis at each budget."""
    base = basis_functions()
    by_cost = {0: {v: name for name, v in base.items()}}   # table -> expr
    best = {}
    for name, v in base.items():
        best.setdefault(v, (0, name))
    for g in range(1, max_gates + 1):
        cur = {}
        for i in range(g):
            j = g - 1 - i
            if i not in by_cost or j not in by_cost:
                continue
            for ta, ea in by_cost[i].items():
                for tb, eb in by_cost[j].items():
                    for opname, op in (("|", lambda x, y: x | y),
                                       ("&", lambda x, y: x & y),
                                       ("^", lambda x, y: x ^ y)):
                        t = tuple(op(x, y) for x, y in zip(ta, tb))
                        if t not in best:
                            cur.setdefault(t, f"({ea} {opname} {eb})")
        by_cost[g] = cur
        for t, e in cur.items():
            if t not in best:
                best[t] = (g, e)
    return best


def synth_belt(max_cost=4, w=6):
    """Exhaustive over belt programs: pairs of one-variable programs built from
    m by unary/literal-constant primitives, cost 1 each:
      <<1, >>1, <<(w-1), >>(w-1), *(2^w+1), ^M, &M
    (a binary op with a numeral literal is one Nat primitive).
    We search all programs of cost <= max_cost for the right-neighbour and
    left-neighbour roles and report the exact pairs that realise the cyclic pair.
    """
    dom = list(range(1 << w))
    MM = (1 << w) - 1
    unary = {
        "<<1": lambda x, w=w: x << 1,
        ">>1": lambda x, w=w: x >> 1,
        f"<<{w-1}": lambda x, w=w: x << (w - 1),
        f">>{w-1}": lambda x, w=w: x >> (w - 1),
        f"*{w}": lambda x, w=w: x * ((1 << w) + 1),
        "^M": lambda x, m=MM: x ^ m,
        "&M": lambda x, m=MM: x & m,
    }
    # programs by cost: dict tuple-of-values -> expr string
    by_cost = {0: {tuple(dom): "m"}}
    for c in range(1, max_cost + 1):
        cur = {}
        # apply a unary primitive to something of cost c-1
        for t, e in by_cost[c - 1].items():
            for name, f in unary.items():
                tt = tuple(f(x) for x in t)
                cur.setdefault(tt, f"({name} {e})")
        # combine two programs of cost i and c-1-i with a binary primitive
        for i in range(c):
            j = c - 1 - i
            if i not in by_cost or j not in by_cost:
                continue
            for t1, e1 in by_cost[i].items():
                for t2, e2 in by_cost[j].items():
                    for name, f in (("|", lambda a, b: a | b), ("&", lambda a, b: a & b),
                                    ("^", lambda a, b: a ^ b)):
                        tt = tuple(f(a, b) for a, b in zip(t1, t2))
                        cur.setdefault(tt, f"({e1} {name} {e2})")
        by_cost[c] = cur
    want_r = tuple(rotr(m, w) for m in dom)
    want_l = tuple(rotl(m, w) for m in dom)
    want_l_masked = tuple(rotl(m, w) & m for m in dom)
    hits = {}
    for cr in range(max_cost + 1):
        if cr not in by_cost or want_r not in by_cost[cr]:
            continue
        for cl in range(max_cost + 1 - cr):
            if cl not in by_cost:
                continue
            if want_l in by_cost[cl]:
                hits.setdefault(cr + cl, []).append(
                    (by_cost[cr][want_r], by_cost[cl][want_l], "rotl exact"))
            elif want_l_masked in by_cost[cl]:
                hits.setdefault(cr + cl, []).append(
                    (by_cost[cr][want_r], by_cost[cl][want_l_masked], "rotl only via &m"))
    return hits, {c: len(v) for c, v in by_cost.items()}


# ---------- operation counts of the actual terms ----------
IDIOMS = {
    "A mul-belt, literal constants (hoisted)": [
        "mul", "shr1", "shr255", "andM",      # y, (y>>1)&M, y>>255  -- plus the mask
        "or", "and", "and", "xor"],           # combine
    "B measured core as written": [
        "shl1_256", "add1", "mul", "shr1", "shl1_256", "sub1", "andM",
        "shr255", "or", "and", "and", "xor"],
    "C explicit rotations, rotateL1 shared": [
        "shr1", "and1", "shl255", "or",       # rotateL1  4
        "shl1", "shr255", "or",               # rotateR1  3
        "or", "and", "and", "xor"],           # combine   4
    "D explicit rotations as written (rotateL1 twice)": [
        "shr1", "and1", "shl255", "or", "shr1", "and1", "shl255", "or",
        "shl1", "shr255", "or",
        "or", "and", "and", "xor"],
    "E open boundary (zero), no wrap": [
        "shr1", "shl1", "or", "and", "and", "xor"],
    "F belt cost 3 + truncate output": [
        "mul", "shr1", "shr255", "or", "and", "and", "xor", "andM"],
}


def report():
    print("== 1. exhaustive row-level identity checks (all 2^w rows, w=3..13) ==")
    for w, ok in check_identities():
        print(f"  w={w:2d} " + " ".join(f"{k}={v}" for k, v in ok.items()))
    print()
    print("== 2. belt algebra, exhaustive (all 2^w rows) ==")
    print("  w  r==rotr  l&m==rotl&m  l==rotl(exact)  l bounded by 2^(w+1)")
    for row in check_belt_lemma():
        print("  " + "  ".join(str(x) for x in row))
    print()
    print("== 3. open boundary control ==")
    for w, ok, differs, cnt, tot in check_open_equals_open():
        print(f"  w={w:2d} open_idiom_matches_open_spec={ok} cyclic_differs_somewhere={differs} "
              f"({cnt}/{tot} rows)")
    print()
    print("== 4. cellwise combine synthesis: complete over 3-input bitwise functions ==")
    best = synth_combine(5)
    print(f"  distinct functions reachable with <=5 gates: {len(best)} of 256")
    print(f"  min gates for rule110 cell function: {best[TARGET][0]}")
    print(f"  a witness: {best[TARGET][1]}")
    # all 4-gate realisations (may be several; report count)
    for g in range(0, 6):
        cnt = sum(1 for v in best.values() if v[0] == g)
        print(f"  functions at exact cost {g}: {cnt}")
    print()
    print("== 5. belt-layer synthesis ==")
    for w in (5, 6):
        hits, sizes = synth_belt(4, w)
        print(f"  w={w}: program counts by cost {sizes}")
        if hits:
            for cost in sorted(hits):
                print(f"   total belt cost {cost}: {len(hits[cost])} pair(s); example {hits[cost][0]}")
        else:
            print("   no pair within cost 4")
    print()
    print("== 6. primitive counts, per step ==")
    for k, v in IDIOMS.items():
        print(f"  {len(v):3d}  {k}")
    print()
    print("== 7. coupled-state carry accounting (per step, same primitive model) ==")
    print("  carry (m) only            : 8   [belt 4 + combine 4]")
    print("  carry (m, s=rotr m)       : l=rotl 3, combine 4, then s'=rotr m' cheapest 3")
    print("                              = 3+4+3 = 10 (11 if s' is hand-rotated, 4)")
    print("  carry (m, s, t=rotl m)    : combine 4 + regenerate both from one belt 4 = 8")
    print("                              (tie; the carried s,t are then dead values)")
    print("  pair-state (l,c) word     : needs 512 bits of state = 2 Nat words")
    print("                              + same 4-gate combine per cell, no belt sharing")




# ---------- belt-layer DAG synthesis (sharing counted once) ----------

def synth_belt_dag(w=5, max_cost=4, bank_cap=4, verbose=True):
    """Exhaustive over straight-line programs (DAGs) that build a *bank* of values
    from m, with the real sharing: a computed value may be reused for free.
    Primitives (cost 1 each): <<1, >>1, <<(w-1), >>(w-1), *(2^w+1), ^M, &M,
    and the binary ops | & ^.
    Goal states:
      (G1) bank contains rotr(m,1) exactly and a  v  with (v & m) = (rotl(m,1) & m)
      (G2) bank contains rotr(m,1) exactly and rotl(m,1) exactly
    Returns {goal: (min_cost, witness)}.
    """
    dom = list(range(1 << w))
    MM = (1 << w) - 1
    unary = {
        "<<1": lambda x: x << 1,
        ">>1": lambda x: x >> 1,
        f"<<{w-1}": lambda x: x << (w - 1),
        f">>{w-1}": lambda x: x >> (w - 1),
        f"*{w}": lambda x: x * ((1 << w) + 1),
        "^M": lambda x: x ^ MM,
        "&M": lambda x: x & MM,
    }
    bin_ops = {"|": lambda a, b: a | b, "&": lambda a, b: a & b, "^": lambda a, b: a ^ b}

    m_tab = tuple(dom)
    want_r = tuple(rotr(m, w) for m in dom)
    want_l = tuple(rotl(m, w) for m in dom)
    want_lm = tuple(rotl(m, w) & m for m in dom)
    rmask = tuple(m & MM for m in dom)          # the value m itself, masked
    mt = tuple(m & m for m in dom)

    def goals(bank):
        g = set()
        if want_r in bank:
            for v in bank:
                if tuple(a & b for a, b in zip(v, mt)) == want_lm:
                    g.add("G1: r=rotr, v&m=rotl&m")
                    break
                if v == want_l:
                    g.add("G2: r=rotr, l=rotl exact")
        return g

    g_expr = {m_tab: "m"}          # table -> witness expression (first found)
    found = {}
    seen = {frozenset([m_tab])}
    cur = {frozenset([m_tab])}

    for cost in range(0, max_cost + 1):
        if verbose:
            print(f"   belt DAG cost {cost}: {len(cur)} banks")
        nxt = set()
        for bank in cur:
            bl = list(bank)
            for g in goals(set(bl)):
                if g not in found:
                    found[g] = (cost, [g_expr[t] for t in bl])
            if cost == max_cost:
                continue
            additions = []
            for t in bl:
                for name, f in unary.items():
                    nt = tuple(f(x) for x in t)
                    if nt not in bank:
                        additions.append((nt, f"({name} {g_expr[t]})"))
            for a in range(len(bl)):
                for b in range(a, len(bl)):
                    for name, f in bin_ops.items():
                        nt = tuple(f(x, y) for x, y in zip(bl[a], bl[b]))
                        if nt not in bank:
                            additions.append((nt, f"({g_expr[bl[a]]} {name} {g_expr[bl[b]]})"))
            for nt, e in additions:
                nb = set(bl) | {nt}
                if len(nb) > bank_cap:
                    continue
                if nt not in g_expr:
                    g_expr[nt] = e
                key = frozenset(nb)
                if key not in seen:
                    nxt.add(key)
        seen |= nxt
        cur = nxt
        if not cur:
            break
    return found


def report_belt_dag():
    print()
    print("== 8. belt-layer DAG synthesis (sharing counted once, exhaustive per cost) ==")
    for w in (4, 5):
        print(f" belt at width w={w}:")
        found = synth_belt_dag(w=w, max_cost=4, bank_cap=5, verbose=False)
        if not found:
            print("   no belt DAG within cost 4")
        for g in sorted(found, key=lambda k: found[k][0]):
            cost, ex = found[g]
            print(f"   cost {cost}: {g}")
            print(f"     registers: {ex}")



# ---------- extended belt search: all literal multipliers and all shifts ----------

def synth_belt_dag_ext(w=4, max_cost=3, bank_cap=4, verbose=True):
    """Wider primitive set than `synth_belt_dag`: instead of only `>>1`, `>>(w-1)`,
    `<<1`, `<<(w-1)` and `*(2^w+1)`, allow `>>s`, `<<s` for every s in 1..2w and
    `*k` for every k in 1..2^(w+2), plus `^M`, `&M`.  Same goal.  Complete for the
    budget because with k ops at most k new values exist, so bank cap k+1 is
    lossless.  Exhaustive over that (larger) primitive set at that budget."""
    dom = list(range(1 << w))
    MM = (1 << w) - 1
    unary = {}
    for s in range(1, 2 * w + 1):
        unary[f">>{s}"] = (lambda s: lambda x: x >> s)(s)
        unary[f"<<{s}"] = (lambda s: lambda x: x << s)(s)
    for k in range(1, (1 << (w + 2)) + 1):
        unary[f"*{k}"] = (lambda k: lambda x: x * k)(k)
    unary["^M"] = lambda x: x ^ MM
    unary["&M"] = lambda x: x & MM
    bin_ops = {"|": lambda a, b: a | b, "&": lambda a, b: a & b, "^": lambda a, b: a ^ b}

    m_tab = tuple(dom)
    want_r = tuple(rotr(m, w) for m in dom)
    want_l = tuple(rotl(m, w) for m in dom)
    want_lm = tuple(rotl(m, w) & m for m in dom)
    mt = tuple(m & m for m in dom)

    def goals(bank):
        g = []
        if want_r in bank:
            for v in bank:
                if v == want_l:
                    g.append("G2 r=rotr,l=rotl exact")
                if tuple(a & b for a, b in zip(v, mt)) == want_lm:
                    g.append("G1 r=rotr,v&m=rotl&m")
        return g

    g_expr = {m_tab: "m"}
    found = {}
    seen = {frozenset([m_tab])}
    cur = {frozenset([m_tab])}
    for cost in range(0, max_cost + 1):
        if verbose:
            print(f"   ext belt cost {cost}: {len(cur)} banks")
        nxt = set()
        for bank in cur:
            bl = list(bank)
            for g in goals(set(bl)):
                found.setdefault(g, (cost, [g_expr[t] for t in bl]))
            if cost == max_cost:
                continue
            additions = []
            for t in bl:
                for name, f in unary.items():
                    nt = tuple(f(x) for x in t)
                    if nt not in bank:
                        additions.append((nt, f"({name} {g_expr[t]})"))
            for a in range(len(bl)):
                for b in range(a, len(bl)):
                    for name, f in bin_ops.items():
                        nt = tuple(f(x, y) for x, y in zip(bl[a], bl[b]))
                        if nt not in bank:
                            additions.append((nt, f"({g_expr[bl[a]]} {name} {g_expr[bl[b]]})"))
            for nt, e in additions:
                nb = set(bl) | {nt}
                if len(nb) > bank_cap:
                    continue
                if nt not in g_expr:
                    g_expr[nt] = e
                key = frozenset(nb)
                if key not in seen:
                    nxt.add(key)
        seen |= nxt
        cur = nxt
        if not cur:
            break
    return found


def report_belt_ext():
    print()
    print("== 9. extended belt search: every shift 1..2w and every multiplier 1..2^(w+2) ==")
    for w in (3, 4):
        print(f" width w={w}, budget 3:")
        found = synth_belt_dag_ext(w=w, max_cost=3, bank_cap=4, verbose=True)
        if not found:
            print("   NOTHING within cost 3: no belt reaches the cyclic neighbour pair")
        for g in sorted(found):
            print(f"   cost {found[g][0]}: {g} -> {found[g][1]}")




# ---------- image of stepRow vs the "avoids 01010" relaxation ----------

def report_image(widths=(8, 10, 12)):
    print()
    print("== 10. image of stepRow vs {rows avoiding the word 01010 cyclically} ==")
    for w in widths:
        img = set()
        for m in range(1 << w):
            img.add(step_row(m, w))

        def avoids(y):
            s = [(y >> i) & 1 for i in range(w)]
            for i in range(w):
                if [s[(i + j) % w] for j in range(5)] == [0, 1, 0, 1, 0]:
                    return False
            return True

        avoid = {y for y in range(1 << w) if avoids(y)}
        print(f"  w={w:2d} rows={1<<w:5d} image={len(img):5d} avoids01010={len(avoid):5d} "
              f"image<=avoid={img <= avoid} avoid\\image={len(avoid - img):5d} "
              f"image\\avoid={len(img - avoid):5d}")


if __name__ == "__main__":
    report()
    report_belt_dag()
    report_belt_ext()
    report_image()
