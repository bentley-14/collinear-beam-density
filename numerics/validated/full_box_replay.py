"""Flow from every point of the full node boxes (the fields hexR, hexL of the Lean hypothesis).

For each segment j and each interval k, the box of node j is the Cartesian hull
xh +- (w |th| + w^2 |t2h| + rad). The run of verify_chain.py follows the parametrized family
inside this box. This script replays the validated integrator of kset.py from the whole box:
for each segment it first tries one hull of the boxes of many consecutive intervals and bisects
the list of intervals when that hull fails. A box is never narrowed with the family parameter.
One JSON line per archive is printed; a line with a nonempty "unresolved" ends the run with
status 1.

    python3 full_box_replay.py [ARCHIVE ...] > runs/full_box_replay.jsonl
"""
import hashlib
import json
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from kset import bounds_box, fresh, good, replay

NAMES = ("a_plus", "a_minus", "a_bridge", "f0_up", "f0_dn", "f1_up", "f1_dn", "f2_up", "f2_dn", "f3u")


def up(x):
    return np.nextafter(x, np.inf)


def archive(name):
    path = HERE / "runs" / (name + ".npz")
    with np.load(path) as data:
        dts, kind = data["dts"], data["kind"]
        count = 129 if name == "a_plus" else int(data["n"])
        if not (np.all(data["pair"][kind == 1] == 1) and kind[-1] == 0):
            raise SystemExit(f"{name}: unexpected layout")
        lo = np.zeros((count, len(dts) + 1, 7))
        hi = lo.copy()
        for k in range(count):
            c, t, q, r = (data[f"{key}_{k}"] for key in ("xh", "th", "t2h", "rad"))
            w = float(data[f"w_{k}"])
            if not (w >= 0 and np.all(r >= 0)):
                raise SystemExit(f"{name}: negative width or radius")
            width = up(up(up(w * abs(t)) + up(up(w * w) * abs(q))) + r)
            lo[k, :, :6] = np.nextafter(c - width, -np.inf)
            hi[k, :, :6] = up(c + width)
    end = fresh()
    bounds_box(0, lo[:, -1].min(axis=0), hi[:, -1].max(axis=0), end)
    if not (good(end) and np.all(np.isfinite(end[:4]))):
        raise SystemExit(f"{name}: last node boxes not regular")
    records, failures = [], []
    for j, T in enumerate(dts):
        if not 1e-100 < T < 1e10:
            raise SystemExit(f"{name}: duration out of range")

        def check(a, b):
            lower, upper = lo[a:b, j].min(axis=0), hi[a:b, j].max(axis=0)
            for m in (2, 8, 32, 128):
                h = T / m  # exact: division by a power of two in the range tested above
                stats = fresh()
                if (replay(kind[j], lower, upper, h, m, 12, stats) == 0 and good(stats)
                        and np.all(np.isfinite(stats[:4])) and (kind[j] == 0 or stats[6] > 0)):
                    records.append([j, a, b, m, float(stats[1]), float(stats[2])])
                    return
                if b - a > 1 and m >= 8:
                    break
            if b - a == 1:
                failures.append([j, a])
            else:
                mid = (a + b) // 2
                check(a, mid)
                check(mid, b)

        check(0, count)
    if sum(b - a for j, a, b, m, p, q in records) + len(failures) != count * len(dts):
        raise SystemExit(f"{name}: cases not covered")
    return dict(archive=name, sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                segments=len(dts), intervals=count, cases=count * len(dts), order=12,
                terminal_P_M=end[1:3].tolist(),
                columns=["segment", "first_index", "exclusive_end", "steps", "P_lower", "M_lower"],
                passes=records, unresolved=failures)


if __name__ == "__main__":
    total = 0
    for name in sys.argv[1:] or NAMES:
        result = archive(name)
        print(json.dumps(result, separators=(",", ":"), allow_nan=False), flush=True)
        if result["unresolved"]:
            raise SystemExit(f"{name}: unresolved segment boxes")
        total += result["cases"]
    print(f"ALL PASS: {total} pairs of an interval and a segment", file=sys.stderr)
