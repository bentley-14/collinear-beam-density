"""The range hypothesis `hrange` of FinalCertificate.ShootChain (HndChain.lean), in exact arithmetic.

    python3 hrange_check.py > runs/hrange_check.out

For each of the six ranges c of lean/CollinearScattering/CircleCover.lean (chainLo c, chainHi c, parsed from the
Lean source as exact decimals) and the chain that carries it, with lo k, hi k the rotation enclosure [plo, phi] of
interval k (verify_chain.py) and 0, K the two end intervals of the chain:

    (hi 0 <= chainLo c  and  chainHi c <= lo K)   or   (hi K <= chainLo c  and  chainHi c <= lo 0).

Ranges and chains: 0 a_plus (intervals 1 and 129), 1 a_minus + a_bridge, 2 f0_up + f0_dn, 3 f1_up + f1_dn,
4 f2_up + f2_dn, 5 f3u. A combined chain runs from the last interval of its first chain through the common first
interval to the last interval of its second chain, so its end intervals are the two last intervals.

Values used, all exact binary64 numbers read from the stored records:
  a_plus     psis of intervals 1 and 129 in runs/a_plus.rat.range_0_128.json;
  the others runs/<chain>.rat.verified.json: lo = phi of one end interval and hi = plo of the other
             (verify_chain.py: (phi_first, plo_last) if phi_first < plo_last, else (phi_last, plo_first)).
Which end each value belongs to is read from the "rotation in [.., ..]" lines of runs/<chain>.rat_verify.out
(printed with six decimals, so within 5e-7 of the enclosure); each exact value is checked to lie within 5e-7 of
the printed number it is identified with. The inequalities are decided with Fractions on the exact values.
Exit status 1 and a FAIL line if any check fails.
"""
import json, os, re, sys
from decimal import Decimal
from fractions import Fraction as Q

HERE = os.path.dirname(os.path.abspath(__file__))
RUNS = os.path.join(HERE, "runs")
LEAN = os.path.join(HERE, "..", "..", "lean", "CollinearScattering", "CircleCover.lean")
RANGES = [("a_plus",), ("a_minus", "a_bridge"), ("f0_up", "f0_dn"), ("f1_up", "f1_dn"), ("f2_up", "f2_dn"), ("f3u",)]
HALF = Q(1, 2 * 10 ** 6)

def lean_table(src, name):
    m = re.search(r"def %s : Fin 6 → ℝ\n((?:  \| \d => -?[0-9.]+\n)+)" % name, src)
    if not m: raise SystemExit("FAIL: %s not found in %s" % (name, LEAN))
    rows = re.findall(r"  \| (\d) => (-?[0-9.]+)", m.group(1))
    if [int(i) for i, _ in rows] != list(range(6)): raise SystemExit("FAIL: %s is not a table of six values" % name)
    return [Q(Decimal(v)) for _, v in rows]

def printed(chain):
    """(plo, phi) of each interval, as printed (six decimals), in interval order"""
    out = {}
    for line in open(os.path.join(RUNS, chain + ".rat_verify.out")):
        m = re.match(r"interval +(\d+): test passed .* rotation in \[(-?[0-9.]+), (-?[0-9.]+)\] rad", line)
        if m: out[int(m.group(1))] = (Q(Decimal(m.group(2))), Q(Decimal(m.group(3))))
    n = len(out)
    if sorted(out) != list(range(1, n + 1)): raise SystemExit("FAIL: %s: interval lines not 1..n" % chain)
    return [out[i] for i in range(1, n + 1)]

def near(x, p, what):
    if not abs(Q(x) - p) <= HALF: raise SystemExit("FAIL: %s: stored %r is not within 5e-7 of the printed %s" % (what, x, float(p)))

def chain_ends(chain):
    """exact (hi of interval 1, lo of the last interval) or (lo, hi) roles, as a dict with the exact value of
    phi at one end and plo at the other: ('first' | 'last') -> {'phi' or 'plo': Fraction}"""
    p = printed(chain)
    d = json.load(open(os.path.join(RUNS, chain + ".rat.verified.json")))
    if d["intervals"] != len(p): raise SystemExit("FAIL: %s: %d intervals in the record, %d printed" % (chain, d["intervals"], len(p)))
    (f_lo, f_hi), (l_lo, l_hi) = p[0], p[-1]
    if f_hi + 2 * HALF < l_lo - 2 * HALF:          # rotation increases from the first interval to the last
        near(d["lo"], f_hi, chain + " phi of interval 1"); near(d["hi"], l_lo, chain + " plo of the last interval")
        return {"first": {"phi": Q(d["lo"])}, "last": {"plo": Q(d["hi"])}}
    if l_hi + 2 * HALF < f_lo - 2 * HALF:          # decreases
        near(d["lo"], l_hi, chain + " phi of the last interval"); near(d["hi"], f_lo, chain + " plo of interval 1")
        return {"last": {"phi": Q(d["lo"])}, "first": {"plo": Q(d["hi"])}}
    raise SystemExit("FAIL: %s: end enclosures overlap" % chain)

def main():
    src = open(LEAN, encoding="utf-8").read()
    lo_t, hi_t = lean_table(src, "chainLo"), lean_table(src, "chainHi")
    print("hrange_check.py: the range inequalities of CertificateRanges.rotationCoverageMod_of_certificates, exact")
    print("chainLo, chainHi parsed from %s" % os.path.relpath(LEAN, os.path.join(HERE, "..", "..")))
    bad = 0; worst = None
    for c, chains in enumerate(RANGES):
        L, H = lo_t[c], hi_t[c]
        if len(chains) == 1 and chains[0] == "a_plus":
            r = json.load(open(os.path.join(RUNS, "a_plus.rat.range_0_128.json")))
            if not (r["first"] == 0 and r["last"] == 128 and len(r["psis"]) == 129): raise SystemExit("FAIL: a_plus record is not for intervals 1 to 129")
            a, b = r["psis"][0], r["psis"][-1]
            ends = [{"plo": Q(a[0]), "phi": Q(a[1])}, {"plo": Q(b[0]), "phi": Q(b[1])}]
            what = "a_plus intervals 1 and 129"
        elif len(chains) == 1:
            e = chain_ends(chains[0])
            ends = [e["first"], e["last"]]
            what = "%s first and last interval" % chains[0]
        else:
            ea, eb = chain_ends(chains[0]), chain_ends(chains[1])
            ends = [ea["last"], eb["last"]]
            what = "last intervals of %s and %s" % chains
        opts = []
        for x, y in ((ends[0], ends[1]), (ends[1], ends[0])):
            if "phi" in x and "plo" in y:
                opts.append((x["phi"] <= L and H <= y["plo"], L - x["phi"], y["plo"] - H))
        ok = any(o[0] for o in opts)
        if ok:
            m = min(min(o[1], o[2]) for o in opts if o[0])
            worst = m if worst is None else min(worst, m)
        else:
            bad += 1
        best = max(opts, key=lambda o: min(o[1], o[2])) if opts else None
        print("range %d [%.6f, %.6f] (%s): %s; margins %s" % (c, float(L), float(H), what, "holds" if ok else "FAIL",
              "none (end values not identified)" if best is None else "%.3e (low end), %.3e (high end)" % (float(best[1]), float(best[2]))))
    if bad:
        print("FAIL: %d of 6 ranges" % bad); sys.exit(1)
    print("ALL HOLD: 6 ranges, 12 inequalities, smallest margin %.3e rad" % float(worst))

if __name__ == "__main__":
    main()
