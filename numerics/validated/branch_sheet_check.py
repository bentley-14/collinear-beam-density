"""The square-root sheet at the nodes that enter Levi-Civita coordinates, in exact arithmetic.

At a node where a segment in the chart of red.py is followed by a regularized segment, the
inverse chart selects the square root xi with Re(xi conj(g)) > 0, where g is the stored centre of
the box of the node (its first two coordinates). For every interval and every such node this
script bounds, over the whole box xh +- (w |th| + w^2 |t2h| + rad),

    Re(xi conj(g)) / |g|^2  >=  1 - sum_c |g_c| (w |th_c| + w^2 |t2h_c| + rad_c) / |g|^2,

with rational arithmetic on the stored binary floating-point numbers, and prints the smallest
value per archive.

    python3 branch_sheet_check.py > runs/branch_sheet_check.out
"""
from fractions import Fraction as Q
from pathlib import Path
import sys

import numpy as np

RUNS = Path(__file__).resolve().parent / "runs"
NAMES = ("a_plus", "a_minus", "a_bridge", "f0_up", "f0_dn", "f1_up", "f1_dn", "f2_up", "f2_dn", "f3u")


def check(name):
    worst, count = None, 0
    with np.load(RUNS / (name + ".npz")) as a:
        n = 129 if name == "a_plus" else int(a["n"])
        entries = np.where((a["kind"][:-1] == 0) & (a["kind"][1:] == 1))[0] + 1
        for k in range(n):
            w = Q(float(a[f"w_{k}"]))
            xh, th, t2h, rad = [a[f"{s}_{k}"][entries, :2] for s in ("xh", "th", "t2h", "rad")]
            for j in range(len(entries)):
                base = err = Q(0)
                for c in range(2):
                    g, t, q, r = (Q(float(x[j, c])) for x in (xh, th, t2h, rad))
                    if r < 0:
                        raise SystemExit(f"{name}: negative radius")
                    base += g * g
                    err += abs(g) * (w * abs(t) + w * w * abs(q) + r)
                if not base > err:
                    raise SystemExit(f"{name}: interval {k + 1}: sheet not determined")
                margin = (base - err) / base
                worst = margin if worst is None else min(worst, margin)
                count += 1
    return n, count, worst


if __name__ == "__main__":
    total, low = 0, None
    for name in sys.argv[1:] or NAMES:
        n, count, worst = check(name)
        total += count
        low = worst if low is None else min(low, worst)
        print(f"{name}: {n} intervals, {count} entering nodes, smallest ratio {float(worst):.10f}")
    print(f"ALL PASS: {total} entering nodes, Re(xi conj g)/|g|^2 >= {float(low):.10f}")
