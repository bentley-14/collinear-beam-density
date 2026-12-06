"""The two summary steps of the pipeline: the coverage of the circle and the kset summary. They are run from
the output directory of reproduce.sh, with circle_cover.py and kset.py taken from numerics/validated (unchanged). The
outputs can be compared byte for byte with runs/coverage.rat.out and runs/kset_summary.out.

The records are validated before the circle cover is computed, against the
interval counts of the chain data (runs/<chain>.npz): a_plus must have intervals 1 to 129 (first 0, last 128), 129
finite angle pairs with lo < hi and 129 finite positive clearances; each combined record must have the number of
intervals of its chains (n_a + n_b - 1 for a joined pair), a finite lo < hi and a finite positive |xi|^2 bound. On any
failure the script prints "NOT valid as stated: ..." and exits 1 without computing the cover; a gap in the cover also
exits 1 (circle_cover.py). The kset summary exits 1 unless all 1278 intervals have an explicit Kset.

    cd OUT && python3 summaries.py coverage > runs/coverage.rat.out
    cd OUT && python3 summaries.py kset     > runs/kset_summary.out
"""
import json, math, os, subprocess, sys
import numpy as np

VALIDATED = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "validated"))

COMBINED = dict(a_minus_bridge=("a_minus", "a_bridge"), f0=("f0_up", "f0_dn"), f1=("f1_up", "f1_dn"), f2=("f2_up", "f2_dn"), f3u=("f3u",))
fin = lambda x: isinstance(x, (int, float)) and not isinstance(x, bool) and math.isfinite(x)

def coverage():
    iv = []; bad = []; lines = []
    lines.append("# RATIONAL_FRAMES pass: the coverage of the six ranges on the .rat records.")
    r = json.load(open("runs/a_plus.rat.range_0_128.json")); ps = r.get("psis") or []; cl = r.get("clearance") or []
    if not (r.get("first") == 0 and r.get("last") == 128): bad.append("a_plus: record is not for intervals 1 to 129")
    if not (len(ps) == 129 and all(len(p) == 2 and fin(p[0]) and fin(p[1]) and p[0] < p[1] for p in ps)): bad.append("a_plus: not 129 valid angle pairs")
    if not (len(cl) == 129 and all(fin(c) and c > 0 for c in cl)): bad.append("a_plus: clearance not positive on all of intervals 1 to 129")
    lines.append("# a_plus 1..129: runs/a_plus.rat.range_0_128.json (psis of intervals 1 and 129, clearance > 0 on all: %s)" % (not bad))
    if not bad:
        a, b = ps[0], ps[-1]
        iv.append((a[1], b[0]) if a[1] < b[0] else (b[1], a[0]))
    for f, chains in COMBINED.items():
        d = json.load(open("runs/%s.rat.verified.json" % f))
        want = sum(int(np.load("runs/%s.npz" % c)["n"]) for c in chains) - (len(chains) - 1)
        if d.get("intervals") != want: bad.append("%s: %s intervals, expected %d" % (f, d.get("intervals"), want))
        if not (fin(d.get("lo")) and fin(d.get("hi")) and d["lo"] < d["hi"]): bad.append("%s: angle range not finite with lo < hi" % f)
        if not (fin(d.get("ximin")) and d["ximin"] > 0): bad.append("%s: |xi|^2 bound not positive" % f)
        if bad: continue
        lines.append("# %s: runs/%s.rat.verified.json, %d intervals, |xi|^2 >= %.4f" % (f, f, d["intervals"], d["ximin"]))
        iv.append((d["lo"], d["hi"]))
    if bad:
        print("NOT valid as stated: " + "; ".join(bad)); sys.exit(1)
    print("\n".join(lines))
    args = [repr(x) for p in iv for x in p]
    print("# command: python3 circle_cover.py --intervals " + " ".join(args), flush=True)
    sys.exit(subprocess.run([sys.executable, os.path.join(VALIDATED, "circle_cover.py"), "--intervals"] + args).returncode)

def kset():
    sys.path.insert(0, VALIDATED)
    from kset import choose
    recs = ["a_plus_0_128"] + ["a_minus", "a_bridge", "f0_up", "f0_dn", "f1_up", "f1_dn", "f2_up", "f2_dn", "f3u"]
    G = dict(N=0.0, P=float("inf"), M=float("inf"), S=0.0); bad = []; total = 0
    print("# KSET pass: field hS on every interval of the ten chains")
    for r in recs:
        s = json.load(open("runs/%s.kset.json" % r))["summary"]; total += s["intervals"]
        print("%-14s %4d intervals, %4d with an explicit Kset; n = %s, delta = %s, B = %s" % (r, s["intervals"], s["passed"],
              *(s["triple"][k] if s["triple"] else None for k in ("n", "delta", "B"))))
        if s["failed"]: bad.append((r, s["failed"])); continue
        b = s["bounds"]; G = dict(N=max(G["N"], b["N"]), P=min(G["P"], b["P"]), M=min(G["M"], b["M"]), S=max(G["S"], b["S"]))
    t = choose(G["N"], G["P"], G["M"], G["S"]) if not bad else None
    if t and total == 1278: print("ALL %d intervals: every piece lies in Kset n delta B with n = %s, delta = %s, B = %s" % (total, *t))
    else: print("NOT all intervals: failures %s, %d intervals of 1278" % (bad, total)); sys.exit(1)

if __name__ == "__main__":
    {"coverage": coverage, "kset": kset}[sys.argv[1]]()
