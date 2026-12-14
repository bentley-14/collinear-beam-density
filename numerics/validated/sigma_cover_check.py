"""The cells of the residual bound of family.krawczyk_fam (m = 64), in exact arithmetic, and their effect on the
interval tests and the join enclosures. No integration; stored data only.

    python3 sigma_cover_check.py > runs/sigma_cover_check.out

family.krawczyk_fam bounds the residual on the curve sigma -> (c(sigma), s0 + sigma), |sigma| <= w, by its values
at the floating point midpoints s_k = -w + (2k+1) w / m (k = 0..m-1, computed in binary64) plus eta times a bound of
the sigma-derivative, eta = up(w / m), with the term

    eta (F1 + 2 w |F2|) >= 0,        F1 + 2 w |F2| >= sup over |sigma| <= w of |d/dsigma F(c(sigma), s0 + sigma)|

(F1 at sigma = 0, F2 the sigma^2 coefficient enclosed over all of [-w, w] by the structured jets). The rounding of
s_k can leave points of [-w, w] farther than eta from every s_k. Here, for every interval:

  (1) g = max over sigma in [-w, w] of min_k |sigma - s_k|, exactly (Fractions, the s_k and eta reproduced with the
      same binary64 operations), and lam = max(1, g / eta).
  (2) The bound with eta replaced by g. Every term of fmag is nonnegative and only the eta term changes, so the
      exact fmag(g) <= lam fmag; cf, bound = cf + (Z rad)(1 + 4 gam) are monotone and linear in fmag with nonnegative
      coefficients, so bound(g) <= lam bound. The float sums that form fmag (three additions in round to nearest),
      the last addition of bound and the stored ratio worst = max(bound / rad) each add at most a relative 2^-53;
      a factor 1 + 2^-50 covers the five. The test holds with g if
          lam * worst * (1 + 2^-50) < 1,
      decided exactly, with worst the value stored by rat_tight.py (runs/<chain>.rat.tight*.npz; the same call as
      the RATIONAL_FRAMES test of verify_chain.py; checked against the three decimals printed in
      runs/<chain>.rat_verify.out).
  (3) The refined enclosure tight (b <- min(b, (cf + Z b)(1 + 1e-11)), started at bound) scales the same way: by
      induction b(g) <= lam (1 + 2^-50) b. The joins and the four pairs of join_recheck.py --tight rat are
      recomputed exactly with tight replaced by lam (1 + 2^-50) tight, rounded up (the join conditions are monotone
      in the enclosure).
  (4) The point c_k is evaluated in binary64; the code bounds |c_k - c(s_k)| by
      delta = 8 2^-52 (|xh| + w |th| + w^2 |t2h|) and bounds the effect with the Jacobian enclosure of the box
      c(s_k) +- rad, which needs delta <= rad. (The evaluation xh + s_k th + s_k s_k t2h has five roundings and
      |s_k| <= w, so its error is below 5 2^-53 (|xh| + w |th| + w^2 |t2h|) (1 + 2^-50) <= delta.) Checked exactly
      for every component.

Intervals: all of each chain, a_plus 1 to 129. Exit status 1 and a FAIL line on any failure.
"""
import glob, math, os, re, sys
from fractions import Fraction as Q
import numpy as np
import join_recheck as jr

HERE = os.path.dirname(os.path.abspath(__file__))
RUNS = os.path.join(HERE, "runs")
CHAINS = jr.CHAINS
M = 64

def cells(w, m):
    """exact g and eta for the float midpoints of family.krawczyk_fam"""
    s = sorted(Q(-w + (2 * k + 1) * w / m) for k in range(m))
    eta = math.nextafter(w / m, math.inf)
    W = Q(w)
    g = max([s[0] + W, W - s[-1]] + [(b - a) / 2 for a, b in zip(s, s[1:])])
    return g, Q(eta)

def stored_tests(chain, d):
    """per interval index: (tight, worst) of the RATIONAL_FRAMES test, from rat_tight.py"""
    out = {}
    for f in sorted(glob.glob(os.path.join(RUNS, chain + ".rat.tight*.npz"))):
        if f.endswith(".tmp.npz"): continue
        t = np.load(f)
        if str(t["layout"]) != jr.frame_print(d) or str(t["settings"]) != jr.RAT_SETTINGS: raise SystemExit("FAIL: %s: layout or settings differ" % f)
        for key in t.files:
            if not key.startswith("tight_"): continue
            i = int(key.split("_")[1])
            if not bool(t["ok_%d" % i]) or str(t["print_%d" % i]) != jr.fingerprint(d, i): raise SystemExit("FAIL: %s: interval %d not a passed test of these data" % (f, i + 1))
            out[i] = (np.asarray(t[key], dtype=np.float64), float(t["worst_%d" % i]))
    return out

def printed_worst(chain):
    out = {}
    for f in glob.glob(os.path.join(RUNS, chain + ".rat_verify*.out")):
        for line in open(f):
            m = re.match(r"interval +(\d+): test passed \(largest bound/radius ([0-9.]+)\)", line)
            if m: out[int(m.group(1)) - 1] = Q(m.group(2))
    return out

def main():
    jr.RUNS = RUNS                     # run_module.py may have redirected RUNS
    print("sigma_cover_check.py: exact cells of the residual bound (m = %d), the tests and joins with the exact cell size, delta <= rad" % M)
    LAM = {}; bad = []; count = 0
    worst_exc = Q(0); worst_marg = None; worst_delta = Q(0); gaps = 0
    for c in CHAINS:
        d = np.load(os.path.join(RUNS, c + ".npz")); n = int(d["n"])
        last = jr.COVER_LAST.get(c, n - 1)
        tests = stored_tests(c, d); pw = printed_worst(c)
        cexc = Q(0); cmarg = None; cdel = Q(0); cnt = 0
        for i in range(last + 1):
            if i not in tests: bad.append("%s interval %d: no stored test" % (c, i + 1)); continue
            tight, worst = tests[i]
            w = float(d["w_%d" % i])
            g, eta = cells(w, M)
            if g > eta: gaps += 1
            lam = max(Q(1), g / eta); LAM[(c, i)] = lam
            cexc = max(cexc, lam - 1)
            if i in pw and not abs(Q(worst) - pw[i]) <= Q(1, 2000): bad.append("%s interval %d: stored worst %r, printed %s" % (c, i + 1, worst, float(pw[i])))
            val = lam * Q(worst) * (1 + Q(1, 2 ** 50))
            marg = 1 - val
            cmarg = marg if cmarg is None else min(cmarg, marg)
            if not val < 1: bad.append("%s interval %d: lam * worst = %s" % (c, i + 1, float(val)))
            # (4) delta <= rad
            W = Q(w)
            for x, t, q, r in zip(*(np.asarray(d["%s_%d" % (k, i)], dtype=np.float64).reshape(-1) for k in ("xh", "th", "t2h", "rad"))):
                delta = Q(8, 2 ** 52) * (abs(Q(x)) + W * abs(Q(t)) + W * W * abs(Q(q)))
                if not delta <= Q(r): bad.append("%s interval %d: delta > rad" % (c, i + 1)); break
                cdel = max(cdel, delta / Q(r))
            cnt += 1
        count += cnt; worst_exc = max(worst_exc, cexc); worst_delta = max(worst_delta, cdel)
        worst_marg = cmarg if worst_marg is None else min(worst_marg, cmarg)
        print("%-9s %3d intervals: largest (g - eta) / eta %.3e, smallest 1 - lam worst (1 + 2^-50) %.6f, largest delta / rad %.4f" % (
            c, cnt, float(cexc), float(cmarg), float(cdel)), flush=True)

    # (3) the joins and pairs of join_recheck.py --tight rat with the scaled enclosures
    orig = jr.load_tights
    def scaled(chain, d, source):
        T = orig(chain, d, "rat")
        out = {}
        for i, t in T.items():
            if (chain, i) not in LAM: continue
            f = LAM[(chain, i)] * (1 + Q(1, 2 ** 50))
            out[i] = np.array([jr.q_up(Q(float(x)) * f) for x in t.reshape(-1)]).reshape(t.shape)
        return out
    jr.load_tights = scaled
    jtot = 0; jratio = Q(0)
    for c in CHAINS:
        summ, rows = jr.check_chain(c, "rat")
        if not summ["checked_in_coverage"] == summ["passed_in_coverage"] == summ["joins_in_coverage"]:
            bad.append("%s: joins with the scaled enclosure: %d of %d pass" % (c, summ["passed_in_coverage"], summ["joins_in_coverage"]))
        jtot += summ["passed_in_coverage"]
        jratio = max([jratio] + [Q(r["worst_ratio"]) for r in rows if r["in_coverage"]])
    pairs = [jr.check_pair(a, b, "rat") for a, b in jr.PAIRS]
    for p in pairs:
        if p["ok"] is not True: bad.append("pair %s/%s with the scaled enclosure" % tuple(p["pair"]))
    jr.load_tights = orig
    print("joins with tight scaled by lam (1 + 2^-50): %d pass in the coverage ranges, worst (sup|cA - cB| + T) / rad_next %.6f; pairs: %s" % (
        jtot, float(jratio), ", ".join("%s/%s %s" % (p["pair"][0], p["pair"][1], "ok" if p["ok"] is True else "FAIL") for p in pairs)))
    if bad:
        for b in bad: print("FAIL: " + b)
        sys.exit(1)
    print("ALL PASS: %d intervals certified with the exact cell size (%d with g > eta), largest (g - eta) / eta %.3e, "
          "smallest remaining margin 1 - lam worst (1 + 2^-50) %.3e, largest delta / rad %.4f; %d joins and 4 pairs" % (
          count, gaps, float(worst_exc), float(worst_marg), float(worst_delta), jtot))

if __name__ == "__main__":
    main()
