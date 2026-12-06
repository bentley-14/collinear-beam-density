"""Exact recheck of the joins between consecutive intervals. No integration; only the stored .npz data and an enclosure T_k of the certified node vector.

    python3 join_recheck.py [--tight plain|rat] [CHAIN ...]       default: plain, the ten chains

verify_chain.py (block `if prev is not None`) tests the join of interval k to interval k+1 in
round-to-nearest with slack terms for the rounding. Here the same statement is decided in exact rational arithmetic (fractions;
every stored binary64 value is an exact dyadic rational), with the quadratic family boxes of family.krawczyk_fam:

  box of interval i at sigma:  c_i(sigma) +- rad_i,   c_i(sigma) = xh_i + sigma th_i + sigma^2 t2h_i,   |sigma| <= w_i.

Join k -> k+1 (direction d = +-1 of the chain, sigma_end = d w_k, cA = c_k(sigma_end), all exact). Let X be any vector
with |X - cA| <= T_k componentwise (the certified node vector of interval k at sigma_end is one, see below). Then
sigma'(X) := dvec_{k+1} . X_mid - s0_{k+1} lies in S' = [dvec.cA_mid - |dvec|.T_mid - s0, dvec.cA_mid + |dvec|.T_mid - s0]
(exact). Checked, exactly:
  (a) S' is inside [-w_{k+1}, w_{k+1}];
  (b) for every coordinate:  sup over sigma' in S' of |cA - c_{k+1}(sigma')|  +  T_k  <=  rad_{k+1}
      (the sup is the exact range of the quadratic over S', vertex included).
Then |X - c_{k+1}(sigma'(X))| <= rad_{k+1}: X lies in the uniqueness box of interval k+1 at the parameter sigma'(X),
and sigma'(X) is the value of the family row of interval k+1 at X. This is the computational part of the Lean statement
"the node vector of interval k at its end parameter is a zero of the system of interval k+1 at some sigma' in
[-w_{k+1}, w_{k+1}], inside the box c_{k+1}(sigma') +- rad_{k+1}" (with the zero property itself from the equations
being the same up to the family row, and huniq of k+1).

The enclosure T_k (--tight):
  plain  the `bound` stored in the .npz: the Krawczyk enclosure (`tight` of verify_chain.py, b <- |C F| + Z b) of the
         interval test in the code's own float frames (the plain mode of verify_chain.py). It encloses the zero of that system in the box; using it for the Lean (RATIONAL_FRAMES) node vector
         uses that both systems have the same zero in the same box (both say: x_0 on the local unstable
         manifold of L^-, x_N on the local stable manifold of E^+, same segment, energy, phase and family rows).
  rat    the `tight` of the RATIONAL_FRAMES test itself, from runs/<chain>.rat.tight*.npz written by rat_tight.py (needs
         the full re-integration of every interval; step 4 of reproduce.sh). It encloses the node vector of the RATIONAL_FRAMES system itself.
  Condition (b) uses the enclosure T_k, which is smaller than the radius rad_k of the uniqueness box (the Lean field
  hin); T_k is a computed field (node vector of k at sigma_end within T_k of cA).

Also checked, for the pairs combined by combine_chains.py (a_minus/a_bridge, f0, f1, f2 up/dn): same layout, same s0,
w, xh, dvec of the first intervals, and T_A <= rad_B componentwise on the first interval (then sigma' = 0 exactly).

Writes runs/<chain>.joins_rigorous.json (plain) or runs/<chain>.rat.joins_rigorous.json (rat) and
runs/combine[.rat].joins_rigorous.json; prints a summary (runs/joins_rigorous[.rat].out through reproduce.sh).
Floats in the json are given as float.hex (exact) and as decimals (rounded outward where they bound something).

With --tight rat a file is used only if its `layout` equals frame_print of the chain and its `settings` are those
of rat_tight.py (written by rat_tight.py); otherwise the script stops with an error. The exit status is 1 unless every join in the coverage range of
every chain is checked and passes and, when all chains are run, all four pairs pass.
"""
import sys, os, glob, json, math, time
from fractions import Fraction as Q
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
RUNS = os.path.join(HERE, "runs")
CHAINS = ["a_plus", "a_minus", "a_bridge", "f0_up", "f0_dn", "f1_up", "f1_dn", "f2_up", "f2_dn", "f3u"]
PAIRS = [("a_minus", "a_bridge"), ("f0_up", "f0_dn"), ("f1_up", "f1_dn"), ("f2_up", "f2_dn")]
COVER_LAST = dict(a_plus=128)          # a_plus is used for intervals 1 to 129 (indices 0 to 128)

def q_up(q):
    f = float(q); return f if Q(f) >= q else math.nextafter(f, math.inf)

def q_dn(q):
    f = float(q); return f if Q(f) <= q else math.nextafter(f, -math.inf)

def qv(a):
    return [Q(float(x)) for x in np.asarray(a, dtype=np.float64).reshape(-1)]

def quad_range(x, t, q, lo, hi):
    """exact min and max of x + s t + s^2 q over s in [lo, hi]"""
    zs = [lo, hi]
    if q != 0:
        v = -t / (2 * q)
        if lo < v < hi: zs.append(v)
    vals = [x + z * (t + z * q) for z in zs]
    return min(vals), max(vals)

def fingerprint(d, i):
    """verify_chain.fingerprint, repeated here so that this script does not import the numba modules"""
    import hashlib
    h = hashlib.sha256()
    for k in ("s0", "w", "xh", "th", "t2h", "rad", "dvec", "rL", "rE", "drop", "argc"):
        h.update(np.ascontiguousarray(d["%s_%d" % (k, i)]).tobytes())
    return h.hexdigest()

def frame_print(d):
    """verify_chain.frame_print, repeated here for the same reason"""
    import hashlib
    h = hashlib.sha256()
    for k in ("dts", "kind", "pair", "mid", "vhat", "direction"):
        h.update(np.ascontiguousarray(d[k]).tobytes())
    return h.hexdigest()

RAT_SETTINGS = "RATIONAL_FRAMES=1 krawczyk_fam m=64 hmax=0.05 refine 60 x (1+1e-11)"     # rat_tight.SETTINGS

def load_tights(chain, d, source):
    """per interval index: the enclosure T (array (N+1, 6)) or None"""
    n = int(d["n"])
    if source == "plain":
        return {i: np.asarray(d["bound_%d" % i], dtype=np.float64) for i in range(n)}
    out = {}
    for f in sorted(glob.glob(os.path.join(RUNS, chain + ".rat.tight*.npz"))):
        if f.endswith(".tmp.npz"): continue
        t = np.load(f)
        if "layout" not in t.files or str(t["layout"]) != frame_print(d): raise RuntimeError("%s: layout missing or differs from %s.npz" % (f, chain))
        if "settings" not in t.files or str(t["settings"]) != RAT_SETTINGS: raise RuntimeError("%s: settings missing or not %r" % (f, RAT_SETTINGS))
        for key in t.files:
            if not key.startswith("tight_"): continue
            i = int(key.split("_")[1])
            if not bool(t["ok_%d" % i]): continue
            if str(t["print_%d" % i]) != fingerprint(d, i): raise RuntimeError("%s: interval %d data differ from %s.npz" % (f, i + 1, chain))
            out[i] = np.asarray(t[key], dtype=np.float64)
    return out

def check_join(d, k, T, direction):
    """join of interval k (index) to k + 1 with the enclosure T of the node vector of k at its end"""
    g = lambda key, i: d["%s_%d" % (key, i)]
    mid = int(d["mid"])
    wA = Q(float(g("w", k))); sA = direction * wA
    xA, tA, qA = qv(g("xh", k)), qv(g("th", k)), qv(g("t2h", k))
    cA = [x + sA * (t + sA * q) for x, t, q in zip(xA, tA, qA)]
    Tq = qv(T)
    xB, tB, qB, rB = qv(g("xh", k + 1)), qv(g("th", k + 1)), qv(g("t2h", k + 1)), qv(g("rad", k + 1))
    wB = Q(float(g("w", k + 1))); s0B = Q(float(g("s0", k + 1))); dv = qv(g("dvec", k + 1))
    smid = sum(dv[j] * cA[6 * mid + j] for j in range(6)); srad = sum(abs(dv[j]) * Tq[6 * mid + j] for j in range(6))
    slo, shi = smid - srad - s0B, smid + srad - s0B
    in_w = -wB <= slo and shi <= wB
    worst_ratio = Q(0); min_margin = None; arg = None; t_le_rad = True
    for c in range(len(cA)):
        lo, hi = quad_range(xB[c], tB[c], qB[c], slo, shi)
        sup = max(cA[c] - lo, hi - cA[c])
        need = sup + Tq[c]
        m = rB[c] - need
        if min_margin is None or m < min_margin: min_margin = m; arg = c
        r = need / rB[c]
        if r > worst_ratio: worst_ratio = r
    rA = qv(g("rad", k)); t_le_rad = all(a <= b for a, b in zip(Tq, rA))
    same = {key: bool(np.array_equal(g(key, k), g(key, k + 1))) for key in ("dvec", "drop", "argc", "rL", "rE")}
    ok = bool(in_w and min_margin >= 0)
    s0A = Q(float(g("s0", k)))
    return dict(k=k + 1, next=k + 1 + 1, ok=ok,
                sigma_end_hex=float(sA).hex(), s_end_exact=str(s0A + sA), s_end_note="s0_k + d w_k, family parameter of interval k (dvec_k)",
                sigma_next=[q_dn(slo), q_up(shi)], sigma_next_hex=[q_dn(slo).hex(), q_up(shi).hex()],
                w_next_hex=float(wB).hex(), sigma_in_w=bool(in_w), w_margin=q_dn(wB - max(abs(slo), abs(shi))),
                box_margin=q_dn(min_margin), worst_ratio=q_up(worst_ratio), worst_at=[arg // 6, arg % 6],
                T_le_rad_k=bool(t_le_rad), same_as_previous=same)

def check_chain(chain, source):
    d = np.load(os.path.join(RUNS, chain + ".npz")); n = int(d["n"]); direction = int(d["direction"])
    T = load_tights(chain, d, source)
    rec = os.path.exists(os.path.join(RUNS, chain + ".rat.verified.json")) or (chain == "a_plus" and os.path.exists(os.path.join(RUNS, "a_plus.rat.range_0_128.json")))
    last = COVER_LAST.get(chain, n - 1)
    rows = []; missing = []
    for k in range(n - 1):
        if k not in T: missing.append(k + 1); continue
        r = check_join(d, k, T[k], direction); r["in_coverage"] = k + 1 <= last
        rows.append(r)
    cov = [r for r in rows if r["in_coverage"]]
    summ = dict(chain=chain, tight=source, intervals=n, direction=direction, joins=n - 1, checked=len(rows), joins_in_coverage=last,
                checked_in_coverage=len(cov), passed=sum(r["ok"] for r in rows), passed_in_coverage=sum(r["ok"] for r in cov),
                failed=[r["k"] for r in rows if not r["ok"]], missing_tight=missing, rat_record=bool(rec),
                worst_ratio=max((r["worst_ratio"] for r in rows), default=None), min_box_margin=min((r["box_margin"] for r in rows), default=None),
                min_w_margin=min((r["w_margin"] for r in rows), default=None), all_T_le_rad=all(r["T_le_rad_k"] for r in rows),
                dvec_changes=sum(not r["same_as_previous"]["dvec"] for r in rows))
    return summ, rows

def check_pair(a, b, source):
    A = np.load(os.path.join(RUNS, a + ".npz")); B = np.load(os.path.join(RUNS, b + ".npz"))
    frame = all(np.array_equal(A[k], B[k]) for k in ("dts", "kind", "pair")) and int(A["mid"]) == int(B["mid"]) and float(A["vhat"]) == float(B["vhat"])
    centre = all(np.array_equal(A[k + "_0"], B[k + "_0"]) for k in ("s0", "w", "xh", "dvec"))
    identical = all(np.array_equal(A[k + "_0"], B[k + "_0"]) for k in ("s0", "w", "xh", "th", "t2h", "rad", "dvec", "rL", "rE", "drop", "argc"))
    opposite = int(A["direction"]) == -int(B["direction"])
    TA = load_tights(a, A, source).get(0)
    res = dict(pair=[a, b], frame_equal=bool(frame), centre_equal=bool(centre), first_intervals_identical=bool(identical), opposite=bool(opposite))
    if TA is None: res.update(ok=None, note="no enclosure T for the first interval of %s" % a); return res
    TQ, RB = qv(TA), qv(B["rad_0"])
    ratio = max(t / r for t, r in zip(TQ, RB)); margin = min(r - t for t, r in zip(TQ, RB))
    res.update(ok=bool(frame and centre and opposite and margin >= 0), T_over_rad_max=q_up(ratio), margin=q_dn(margin),
               note="X (node vector of %s interval 1 at sigma = 0, |X - xh| <= T) has sigma' = 0 in %s interval 1 (same s0, dvec, xh) and lies in xh +- rad of %s" % (a, b, b))
    return res

def main():
    args = sys.argv[1:]; source = "plain"
    if args[:1] == ["--tight"]: source = args[1]; args = args[2:]
    if source not in ("plain", "rat"): raise SystemExit("--tight plain|rat")
    chains = args or CHAINS
    tag = "" if source == "plain" else ".rat"
    t0 = time.time(); bad = []
    print("join_recheck.py: exact rational recheck of the joins, enclosure T = %s (%s)" % (
        source, "stored .npz bound, plain-mode Krawczyk enclosure" if source == "plain" else "tight of the RATIONAL_FRAMES test, runs/<chain>.rat.tight*.npz"))
    for c in chains:
        summ, rows = check_chain(c, source)
        if not summ["checked_in_coverage"] == summ["passed_in_coverage"] == summ["joins_in_coverage"]: bad.append(c)
        json.dump(dict(summary=summ, joins=rows, doc=__doc__), open(os.path.join(RUNS, c + tag + ".joins_rigorous.json"), "w"), indent=0)
        print("%-9s %3d intervals: %3d of %3d joins checked (%d of %d in the coverage range), %3d pass%s; worst (sup|cA - cB| + T) / rad_next = %s, "
              "smallest box margin %s, smallest margin of |sigma'| to w %s; T <= rad_k on all: %s; dvec changes %d; .rat record: %s%s" % (
              c, summ["intervals"], summ["checked"], summ["joins"], summ["checked_in_coverage"], summ["joins_in_coverage"], summ["passed"],
              "" if not summ["failed"] else " (FAIL at joins after intervals %s)" % summ["failed"],
              "%.6f" % summ["worst_ratio"] if summ["worst_ratio"] is not None else "-", "%.3e" % summ["min_box_margin"] if summ["min_box_margin"] is not None else "-",
              "%.3e" % summ["min_w_margin"] if summ["min_w_margin"] is not None else "-", summ["all_T_le_rad"], summ["dvec_changes"], summ["rat_record"],
              "" if not summ["missing_tight"] else "; no enclosure T for %d intervals (run rat_tight.py)" % len(summ["missing_tight"])), flush=True)
    if not args:
        pr = [check_pair(a, b, source) for a, b in PAIRS]
        json.dump(dict(pairs=pr), open(os.path.join(RUNS, "combine" + tag + ".joins_rigorous.json"), "w"), indent=0)
        for p in pr:
            print("combine %-8s / %-8s: layout equal %s, s0 w xh dvec equal %s, identical first intervals %s, opposite directions %s; T_A <= rad_B: %s (max T/rad %s)" % (
                p["pair"][0], p["pair"][1], p["frame_equal"], p["centre_equal"], p["first_intervals_identical"], p["opposite"], p["ok"],
                "%.4f" % p["T_over_rad_max"] if "T_over_rad_max" in p else "-"))
        bad += ["/".join(p["pair"]) for p in pr if p["ok"] is not True]
    print("(%.0f s)" % (time.time() - t0))
    sys.exit(1 if bad else 0)

if __name__ == "__main__":
    main()
