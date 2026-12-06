"""The rest-point hypotheses of the Lean certificate theorem, evaluated for the chains.

The Lean theorem `Reduced.admissible_of_certificate` assumes, at each of the two rest points, the structure
`RestData`: a fixed linear part (A on the unstable coordinates, D on the stable ones) with

    <x, A x> >= a |x|^2,   <y, D y> <= -b |y|^2,
    |D_u g(z) - A o fst| <= l,   |D_s g(z) - D o snd| <= l      for max(|u|, |s|) <= rho,   l < a, l < b,

a slope L with   l < (b - l) L,  l L < a - l   (unstable manifold, at L^-)   or
                 l < (a - l) L,  l L < b - l   (stable manifold, at E^+),

the end conditions  |u_1(0)| + l rho / a <= rho  and  |s_2(0)| + l rho / b <= rho,  and at E^+ the slow cone:
D is block diagonal for (bending pair) + (angular momentum, strong stable), with
    <x, D_p x> >= -mu |x|^2,   <y, D_r y> <= -nu |y|^2,
    2 l max(1, L) <= nu - mu - 2 l max(1, L)     (sigma = 1),      mu + 2 l max(1, L) < 1,
and |fast part| <= |slow part|, slow part not zero, at the last node.

manifolds.py checks a different form (blocks depending on the point, no reference part). This script computes
the Lean form from the same interval Jacobian over the cube |z_i| <= r (which contains the ball of radius r):
the reference blocks are the midpoints of the interval blocks (at E^+ with the two off-diagonal blocks of the
stable part set to zero), a, b, mu, nu come from Gershgorin's theorem applied to the symmetric parts of the
reference blocks, and l is the Frobenius norm of the deviation of the diagonal block plus the Frobenius norm of
the off-diagonal block (the operator norm on the product with the maximum norm is at most the sum).

It then checks every scalar hypothesis and both end conditions on every interval of a chain, and compares the
slope and the decay rate with those that the interval test of the chain used.

The bounds on the reduced field are obtained here, in interval arithmetic. The script does not run the interval
tests; it reports the ratio of the slope in the Lean form to the slope of manifolds.cone_constants. The interval
tests with the slopes of the Lean form are the LEAN_SLOPE mode of verify_chain.py (verify_chain.ends_for).

    python3 lean_constants.py runs/a_bridge [runs/a_plus ...]
"""
import sys
import numpy as np
from ivl import dn, up, iadd, isub, imul
from manifolds import rest_frames, cone_constants
from krawczyk import end_coordinates, iv_matvec
from manifolds import PE

def _sym_abs(M, i, j):
    lo, hi = iadd(M[i, j], M[i, j], M[j, i], M[j, i]); return up(0.5 * max(abs(lo), abs(hi)))

def _gersh_low(M, idx):
    """lower bound of <x, M x> / |x|^2 on the coordinates idx, M a float matrix taken as exact"""
    out = np.inf
    for i in idx:
        s = M[i, i]
        for j in idx:
            if j != i: s = dn(s - _sym_abs(M, i, j))
        out = min(out, s)
    return out

def _gersh_high(M, idx):
    out = -np.inf
    for i in idx:
        s = M[i, i]
        for j in idx:
            if j != i: s = up(s + _sym_abs(M, i, j))
        out = max(out, s)
    return out

def _frob_dev(Alo, Ahi, ref, rows, cols):
    """Frobenius bound for A(z) - ref over the cube, on the block rows x cols"""
    s = 0.0
    for i in rows:
        for j in cols:
            lo, hi = isub(Alo[i, j], Ahi[i, j], ref[i, j], ref[i, j])
            m = max(abs(lo), abs(hi)); s = up(s + up(m * m))
    return up(np.sqrt(s))

def lean_constants(which, r, W):
    o = cone_constants(which, r, W)
    Alo, Ahi = o["A"]
    iu = [0, 1, 2] if which == "L" else [0, 1]
    ist = [3, 4, 5] if which == "L" else [2, 3, 4, 5]
    ref = 0.5 * (Alo + Ahi)                         # any fixed matrix would do; the midpoint is a good choice
    slow = [2, 3]; fast = [4, 5]
    if which == "E":
        for i in slow:
            for j in fast: ref[i, j] = 0.0; ref[j, i] = 0.0
    a = _gersh_low(ref, iu); b = -_gersh_high(ref, ist)
    du = _frob_dev(Alo, Ahi, ref, iu, iu); ds = _frob_dev(Alo, Ahi, ref, ist, ist)
    ell = max(up(du + o["e_us"]), up(ds + o["e_su"]))
    out = dict(which=which, r=r, a=a, b=b, ell=ell, du=du, ds=ds, e_us=o["e_us"], e_su=o["e_su"],
               L_old=o.get("L", np.nan), rate_old=o.get("rate", np.nan), brow=o.get("brow", np.nan), ok_old=o.get("ok", False))
    ok = a > 0 and b > 0 and ell < a and ell < b
    if not ok: out["ok"] = False; return out
    if which == "L":      # l < (b - l) L,  l L < a - l
        L = up(1.01 * up(ell / dn(b - ell))) + 1e-300
        ok = ell < dn(dn(b - ell) * L) and up(ell * L) < dn(a - ell)
        rate = dn(dn(a - ell) - up(ell * L))
    else:                 # l < (a - l) L,  l L < b - l
        L = up(1.01 * up(ell / dn(a - ell))) + 1e-300
        ok = ell < dn(dn(a - ell) * L) and up(ell * L) < dn(b - ell)
        rate = dn(dn(b - ell) - up(ell * L))
        mu = -_gersh_low(ref, slow); nu = -_gersh_high(ref, fast)
        lm = up(ell * max(1.0, L))
        gap = up(2 * lm) <= dn(dn(nu - mu) - up(2 * lm))          # sigma = 1
        rate1 = up(mu + up(2 * lm)) < 1.0
        out.update(mu=mu, nu=nu, gap=bool(gap), rate1=bool(rate1))
        ok = ok and gap and rate1
    out.update(L=L, rate=rate, ok=bool(ok), ref=ref)    # ref: the fixed reference linear part
    return out

def check_chain(prefix, fr):
    d = np.load(prefix + ".npz"); n = int(d["n"])
    worst = dict(baseL=0.0, baseE=0.0, Lratio_L=0.0, Lratio_E=0.0, tail=0.0, tail_old=0.0, ellL=0.0, ellE=0.0)
    bad = []
    mins = dict(aL=np.inf, bL=np.inf, aE=np.inf, bE=np.inf, gap=np.inf)
    for i in range(n):
        g = lambda k: d["%s_%d" % (k, i)]
        rL = float(g("rL")); rE = float(g("rE"))
        cL = lean_constants("L", rL, fr["WL"]); cE = lean_constants("E", rE, fr["WE"])
        xh, th, t2h, rad, w = g("xh"), g("th"), g("t2h"), g("rad"), float(g("w"))
        big = np.nextafter(w * np.abs(th) * (1 + 1e-15) + w * w * np.abs(t2h) * (1 + 1e-15) + rad, np.inf)
        (uL, mL), (sE, mE) = end_coordinates(xh, big, dict(WL=fr["WL"], WE=fr["WE"]))
        ok = cL["ok"] and cE["ok"]
        if ok:
            baseL = up(uL + up(up(cL["ell"] * rL) / cL["a"])); baseE = up(sE + up(up(cE["ell"] * rE) / cE["b"]))
            ok = baseL <= rL and baseE <= rE and mL <= rL and mE <= rE
            # the slow cone at the last node, sigma = 1 (as run_family.slow_ok, without its extra flag)
            x = xh[-1]; rr = big[-1]
            lo = np.array([dn(dn(x[c] - rr[c]) - PE[1][c]) for c in range(6)]); hi = np.array([up(up(x[c] + rr[c]) - PE[0][c]) for c in range(6)])
            zlo, zhi = iv_matvec(fr["WE"], lo, hi)
            low = lambda k: 0.0 if zlo[k] <= 0.0 <= zhi[k] else min(abs(zlo[k]), abs(zhi[k]))
            high = lambda k: max(abs(zlo[k]), abs(zhi[k]))
            slow_ok = dn(low(2) ** 2 + low(3) ** 2) > up(high(4) ** 2 + high(5) ** 2)
            ok = ok and bool(slow_ok)
            worst["baseL"] = max(worst["baseL"], baseL / rL); worst["baseE"] = max(worst["baseE"], baseE / rE)
            worst["Lratio_L"] = max(worst["Lratio_L"], cL["L"] / cL["L_old"]); worst["Lratio_E"] = max(worst["Lratio_E"], cE["L"] / cE["L_old"])
            tail = up(up(cL["brow"] * up((1 + cL["L"]) * uL)) / cL["rate"]) + up(up(cE["brow"] * up((1 + cE["L"]) * sE)) / cE["rate"])
            tail_old = up(up(cL["brow"] * up((1 + cL["L_old"]) * uL)) / cL["rate_old"]) + up(up(cE["brow"] * up((1 + cE["L_old"]) * sE)) / cE["rate_old"])
            worst["tail"] = max(worst["tail"], tail); worst["tail_old"] = max(worst["tail_old"], tail_old)
            worst["ellL"] = max(worst["ellL"], cL["ell"]); worst["ellE"] = max(worst["ellE"], cE["ell"])
            mins["aL"] = min(mins["aL"], cL["a"]); mins["bL"] = min(mins["bL"], cL["b"])
            mins["aE"] = min(mins["aE"], cE["a"]); mins["bE"] = min(mins["bE"], cE["b"])
            mins["gap"] = min(mins["gap"], cE["nu"] - cE["mu"])
        if not ok: bad.append(i + 1)
    print("%s: %d intervals, Lean-form rest-point hypotheses and end conditions hold on %d" % (prefix, n, n - len(bad)))
    if bad: print("   FAIL on intervals", bad)
    print("   L^-: a >= %.5f, b >= %.5f, l <= %.3e;   E^+: a >= %.5f, b >= %.5f, l <= %.3e, nu - mu >= %.5f" % (
        mins["aL"], mins["bL"], worst["ellL"], mins["aE"], mins["bE"], worst["ellE"], mins["gap"]))
    print("   end conditions: (|u_1(0)| + l rho / a) / rho <= %.4f,  (|s_2(0)| + l rho / b) / rho <= %.4f" % (worst["baseL"], worst["baseE"]))
    print("   slope in the Lean form / slope used by the interval tests: <= %.3f at L^-, <= %.3f at E^+" % (worst["Lratio_L"], worst["Lratio_E"]))
    print("   bound for the two tails of the rotation: %.3e rad in the Lean form, %.3e rad as used" % (worst["tail"], worst["tail_old"]))
    return len(bad) == 0

if __name__ == "__main__":
    fr = rest_frames()
    good = True
    for prefix in sys.argv[1:]:
        good = check_chain(prefix, fr) and good
    print("ALL HOLD" if good else "SOME FAIL")
