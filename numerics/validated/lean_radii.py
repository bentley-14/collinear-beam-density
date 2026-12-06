"""End conditions of the stored chains with the frozen rational frames and the explicit constants proved in Lean.
Run through verify_chain.py:

    LEAN_RADII=1 python3 verify_chain.py runs/a_plus [FIRST LAST]     prints per interval, writes PREFIX[_FIRST_LAST].radii.json
    python3 lean_radii.py --coverage                                   coverage with the rotation ranges shrunk (below)

No integration is run. Inputs: the stored data of the end nodes of every interval (xh, th, t2h, rad, w of the .npz:
the hulls of node 0 and node N over the parameter interval, as in family.krawczyk_fam), the float frames and
per-interval constants of a LEAN_SLOPE test of the chain (read from PREFIX.frames.json), and the frozen
frames and Lean constants of numerics/radius/gen/frame_Eplus.json, frame_Lminus.json:

    L^-: theorem restData_Lminus_explicit (lean/CollinearScattering/RadiusLminus.lean), frame W' = WL rounded to 15
         decimals, a = aL, b = bL, l(rho) = ell0 + ellK rho for rho <= 1e-6, ball = max of the Euclidean norms of the
         unstable (z0..z2) and stable (z3..z5) blocks;
    E^+: theorem restData_Eplus_explicit (RadiusEplus.lean), W' = WE rounded, unstable z0, z1, stable z2..z5.

What is checked, per interval, in exact rational arithmetic (fractions.Fraction; the rest points by the enclosures
PL, PE of manifolds.py, square roots rounded up and checked by squaring):

  rho      the radius of the Lean ball (frame W') that contains the code's cube |W (x - p)|_inf <= r: for each block,
           the Euclidean norm of the rows of W' T over the cube, T an enclosure of W^{-1} (manifolds.inverse_enclosure);
           required rho <= 1e-6. l = l(rho).
  rest     l < a, l < b, and the slope hypotheses of Reduced.admissible_of_certificate with L = 1.01 l / (b - l) at L^-
           (l < (b - l) L, l L < a - l) and L = 1.01 l / (a - l) at E^+ (l < (a - l) L, l L < b - l); at E^+ the slow
           cone with sigma = 1: l max(1, L) (1 + sigma^2) <= (nu - mu - 2 l max(1, L)) sigma, mu + l max(1, L) (1 + sigma) < 1,
           mu = -D00, nu = -max(D22, D33) of the Lean reference D.
  ball     the hull of node 0 (node N) in frame W': both block norms <= rho (the analogue of the cube test `inside`).
  hbase    |u_1(0)| + l rho / a <= rho at L^-, |s_2(0)| + l rho / b <= rho at E^+, |.| the Euclidean norm of the
           block in frame W' over the hull (hypotheses hbase1, hbase2).
  slow     at node N in frame W': min |(z2, z3)|^2 > max |(z4, z5)|^2 (hslow with sigma = 1 and hp0).
  slope    the transversality hypothesis hnd uses the cones |s'| <= L |u'| in frame W'. In the frame W of the stored
           test such a cone lies in |s| <= L_W |u| with L_W = (L + e (1 + L)) / (1 - e (1 + L)), e >= |W W'^{-1} - I|
           (Frobenius). The test covers it if L_W <= the slope of the LEAN_SLOPE test (max of the slope of
           manifolds.cone_constants and the recorded slope of lean_constants), since a cone of slope L_W is a set of
           graphs of linear maps with entries <= L_W, all of which the Jacobian enclosure of the test contains.
  tails    the bound of the two rotation tails with the Lean constants: brow' (1 + L) |u'| / (a - l - l L) at L^-,
           brow' (1 + L) |s'| / (b - l - l L) at E^+, brow' = sum_j |W'^{-1}_{3j}|; compared with the tails of the
           LEAN_SLOPE test. Where the Lean tail is larger, the rotation range of the chain is shrunk by the excess (--coverage).

For comparison the same end conditions are evaluated with the code's constants as in the LEAN_SLOPE mode: float
frame of frames.json, per-interval a, b, l of lean_constants on the cube of half-width r, rho = r.

This mode does not evaluate the Krawczyk contraction: its end rows (residual, slope enclosure, second-order terms,
the manifold terms LL |u|, LE |s|) are those of the float frames with the code's slopes, and the existence part of
the test rests on the manifold lemma of manifolds.py in the float frame (cube r), whose backward / forward orbits
stay in the cube and hence in the Lean ball of radius rho. The interval tests in the frames W' themselves, with the
full integration of every interval, are the RATIONAL_FRAMES mode (rational_ends below).
"""
import sys, os, json, math, re, time
from fractions import Fraction as Q
import numpy as np
from manifolds import rest_frames, inverse_enclosure, cone_constants, PL, PE
from krawczyk import end_coordinates
from ivl import up

HERE = os.path.dirname(os.path.abspath(__file__))
GEN = os.path.join(HERE, "..", "radius", "gen")

def sqrt_up(q):
    """a rational s >= sqrt(q), q >= 0 rational"""
    if q <= 0: return Q(0)
    s = Q(math.sqrt(float(q)))
    while s * s < q: s = Q(math.nextafter(float(s), math.inf))
    return s

def iv_rows(W, lo, hi, rows):
    """exact interval enclosure of the rows of W (Fractions) applied to the box [lo, hi] (Fractions)"""
    out = []
    for i in rows:
        a = b = Q(0)
        for j in range(6):
            c = W[i][j]
            if c == 0: continue
            x, y = c * lo[j], c * hi[j]
            a += min(x, y); b += max(x, y)
        out.append((a, b))
    return out

def amax(iv): return max(abs(iv[0]), abs(iv[1]))
def amin(iv): return Q(0) if iv[0] <= 0 <= iv[1] else min(abs(iv[0]), abs(iv[1]))

def lean_side(which):
    """frozen frame, its exact inverse, the reference blocks and the constants, all exact"""
    f = json.load(open(os.path.join(GEN, "frame_Eplus.json" if which == "E" else "frame_Lminus.json")))
    W = [[Q(x) for x in r] for r in f["W"]]; Wi = [[Q(x) for x in r] for r in f["Wi"]]; ref = [[Q(x) for x in r] for r in f["ref"]]
    c = f["lean_constants"]
    out = dict(W=W, Wi=Wi, ref=ref, e0=Q(c["e0"]), K=Q(c["K0"]), R=Q(c["R"]),
               a=Q(c["aE"] if which == "E" else c["aL"]), b=Q(c["bE"] if which == "E" else c["bL"]),
               iu=[0, 1] if which == "E" else [0, 1, 2], ist=[2, 3, 4, 5] if which == "E" else [3, 4, 5])
    if which == "E":
        out["mu"] = -ref[2][2]; out["nu"] = -max(ref[4][4], ref[5][5])
        assert ref[2][2] == ref[3][3] and ref[2][3] == -ref[3][2] and all(ref[i][j] == 0 for i in (2, 3) for j in (4, 5))
    out["brow"] = sum(abs(x) for x in Wi[3])
    return out

def frame_checks(lean, Wf):
    """rho per unit r (block norms of W' T over the unit cube) and e >= |W W'^{-1} - I|_F, for the float frame Wf"""
    Tlo, Thi = inverse_enclosure(Wf)
    W = lean["W"]
    Mabs = [[Q(0)] * 6 for _ in range(6)]
    for i in range(6):
        for j in range(6):
            a = b = Q(0)
            for k in range(6):
                c = W[i][k]
                if c == 0: continue
                x, y = c * Q(float(Tlo[k, j])), c * Q(float(Thi[k, j]))
                a += min(x, y); b += max(x, y)
            Mabs[i][j] = max(abs(a), abs(b))
    per_r = max(sqrt_up(sum(sum(Mabs[i][j] for j in range(6)) ** 2 for i in blk)) for blk in (lean["iu"], lean["ist"]))
    E2 = Q(0)
    for i in range(6):
        for j in range(6):
            v = sum(Q(float(Wf[i, k])) * lean["Wi"][k][j] for k in range(6)) - (1 if i == j else 0)
            E2 += v * v
    return per_r, sqrt_up(E2)

def rest_checks(lean, rho, which):
    l = lean["e0"] + lean["K"] * rho; a, b = lean["a"], lean["b"]
    ok = rho <= lean["R"] and l < a and l < b
    if which == "L":
        L = Q(101, 100) * l / (b - l); ok = ok and l < (b - l) * L and l * L < a - l; rate = a - l - l * L
    else:
        L = Q(101, 100) * l / (a - l); ok = ok and l < (a - l) * L and l * L < b - l; rate = b - l - l * L
        lm = l * max(1, L); sig = 1
        ok = ok and lm * (1 + sig ** 2) <= (lean["nu"] - lean["mu"] - 2 * lm) * sig and lean["mu"] + lm * (1 + sig) < 1
    return dict(ell=l, L=L, rate=rate, ok=bool(ok))

def hull(x, th, t2h, rad, w):
    lo, hi = [], []
    for c in range(6):
        r = Q(float(w)) * abs(Q(float(th[c]))) + Q(float(w)) ** 2 * abs(Q(float(t2h[c]))) + Q(float(rad[c]))
        lo.append(Q(float(x[c])) - r); hi.append(Q(float(x[c])) + r)
    return lo, hi

def coords(lean, p, lo, hi):
    dlo = [lo[c] - Q(float(p[1][c])) for c in range(6)]; dhi = [hi[c] - Q(float(p[0][c])) for c in range(6)]
    return iv_rows(lean["W"], dlo, dhi, range(6))

def bnorm(z, idx): return sqrt_up(sum(amax(z[k]) ** 2 for k in idx))

def check(prefix, first=None, last=None):
    t0 = time.time()
    d = np.load(prefix + ".npz"); n = int(d["n"])
    first = 0 if first is None else first; last = n - 1 if last is None else last
    fj = json.load(open(prefix + ".frames.json"))
    Wf = {k: np.array([[float.fromhex(x) for x in r] for r in fj["frames"][k]["W"]]) for k in ("WL", "WE")}
    fr = rest_frames()
    same_frames = all(np.array_equal(Wf[k], fr[k]) for k in ("WL", "WE"))
    LS = dict(L=lean_side("L"), E=lean_side("E"))
    rounded = all(LS[w]["W"][i][j] == Q(round(Q(float(Wf[k][i, j])) * 10 ** 15)) / 10 ** 15
                  for w, k in (("L", "WL"), ("E", "WE")) for i in range(6) for j in range(6))
    perL, eL = frame_checks(LS["L"], Wf["WL"]); perE, eE = frame_checks(LS["E"], Wf["WE"])
    print("mode LEAN_RADII: end conditions with the frozen rational frames and the explicit Lean constants (lean_radii.py); no integration")
    print("recorded frames %s.frames.json equal to manifolds.rest_frames(): %s; frozen frames = recorded frames rounded to 15 decimals: %s" % (prefix, same_frames, rounded))
    print("rho / r (Lean ball containing the cube): %.15f at L^-, %.15f at E^+;  |W W'^-1 - I|_F <= %.3e at L^-, %.3e at E^+" % (perL, perE, eL, eE))
    rows = []; fails = []
    for i in range(first, last + 1):
        g = lambda k: d["%s_%d" % (k, i)]
        xh, th, t2h, rad, w = g("xh"), g("th"), g("t2h"), g("rad"), float(g("w"))
        rL, rE = float(g("rL")), float(g("rE"))
        rec = fj["intervals"][i]; assert rec["interval"] == i + 1 and float.fromhex(rec["rL"]) == rL and float.fromhex(rec["rE"]) == rE
        h = lambda blk, k: float.fromhex(rec[blk][k])
        # code constants, as in the LEAN_SLOPE mode (family.krawczyk_fam, lean_constants.check_chain)
        big = np.nextafter(w * np.abs(th) * (1 + 1e-15) + w * w * np.abs(t2h) * (1 + 1e-15) + rad, np.inf)
        (uL, mL), (sE, mE) = end_coordinates(xh, big, dict(WL=Wf["WL"], WE=Wf["WE"]))
        cbL = up(uL + up(up(h("L", "ell") * rL) / h("L", "a"))) / rL; cbE = up(sE + up(up(h("E", "ell") * rE) / h("E", "b"))) / rE
        c_inside = mL <= rL and uL <= rL and mE <= rE and sE <= rE
        oL = cone_constants("L", rL, Wf["WL"]); oE = cone_constants("E", rE, Wf["WE"])
        LLu = max(oL["L"], h("L", "slope")); LEu = max(oE["L"], h("E", "slope"))
        rLu = min(oL["rate"], h("L", "rate")); rEu = min(oE["rate"], h("E", "rate"))
        tail_used = up(up(oL["brow"] * up((1 + LLu) * uL)) / rLu) + up(up(oE["brow"] * up((1 + LEu) * sE)) / rEu)
        # Lean constants, frozen frames, exact
        rhoL = perL * Q(rL); rhoE = perE * Q(rE)
        kL = rest_checks(LS["L"], rhoL, "L"); kE = rest_checks(LS["E"], rhoE, "E")
        lo, hi = hull(xh[0], th[0], t2h[0], rad[0], w); zL = coords(LS["L"], PL, lo, hi)
        lo, hi = hull(xh[-1], th[-1], t2h[-1], rad[-1], w); zE = coords(LS["E"], PE, lo, hi)
        uLp, sLp = bnorm(zL, LS["L"]["iu"]), bnorm(zL, LS["L"]["ist"])
        uEp, sEp = bnorm(zE, LS["E"]["iu"]), bnorm(zE, LS["E"]["ist"])
        ballL = max(uLp, sLp) / rhoL; ballE = max(uEp, sEp) / rhoE
        hbL = (uLp + kL["ell"] * rhoL / LS["L"]["a"]) / rhoL; hbE = (sEp + kE["ell"] * rhoE / LS["E"]["b"]) / rhoE
        slow_lo = amin(zE[2]) ** 2 + amin(zE[3]) ** 2; slow_hi = amax(zE[4]) ** 2 + amax(zE[5]) ** 2
        slow = slow_lo > slow_hi
        adj = lambda L, e: (L + e * (1 + L)) / (1 - e * (1 + L))
        sL = adj(kL["L"], eL) / Q(LLu); sE_ = adj(kE["L"], eE) / Q(LEu)
        tail_lean = LS["L"]["brow"] * (1 + kL["L"]) * uLp / kL["rate"] + LS["E"]["brow"] * (1 + kE["L"]) * sEp / kE["rate"]
        ok = kL["ok"] and kE["ok"] and ballL <= 1 and ballE <= 1 and hbL <= 1 and hbE <= 1 and slow and sL <= 1 and sE_ <= 1
        if not ok: fails.append(i + 1)
        r = dict(interval=i + 1, ok=bool(ok), rest_ok=[kL["ok"], kE["ok"]], rho=[float(rhoL), float(rhoE)], ell=[float(kL["ell"]), float(kE["ell"])],
                 L=[float(kL["L"]), float(kE["L"])], ball=[float(ballL), float(ballE)], hbase=[float(hbL), float(hbE)],
                 slow_ratio=float(slow_hi / slow_lo) if slow_lo > 0 else float("inf"), slope_ratio=[float(sL), float(sE_)],
                 tail_lean=float(tail_lean), tail_used=float(tail_used), tail_excess=float(max(Q(0), tail_lean - Q(tail_used))),
                 code=dict(inside=bool(c_inside), hbase=[cbL, cbE], cube=[max(mL, uL) / rL, max(mE, sE) / rE], ell=[h("L", "ell"), h("E", "ell")]))
        rows.append(r)
        print("interval %3d: %s  rho = %.4e, %.4e, l = %.3e, %.3e;  ball %.4f, %.4f;  hbase %.4f, %.4f (code %.4f, %.4f);  slow |fast|^2/|slow|^2 %.3e;  "
              "slope / slope used %.3e, %.3e;  tails %.3e (used %.3e)" % (
              i + 1, "ok  " if ok else "FAIL", rhoL, rhoE, kL["ell"], kE["ell"], ballL, ballE, hbL, hbE, cbL, cbE, r["slow_ratio"],
              sL, sE_, tail_lean, tail_used), flush=True)
    wl = lambda k, j: max(r[k][j] for r in rows)
    summ = dict(chain=os.path.basename(prefix), first=first + 1, last=last + 1, intervals=len(rows), passed=len(rows) - len(fails), failed=fails,
                same_frames=bool(same_frames), rounded=bool(rounded), rho_per_r=[float(perL), float(perE)], frame_err=[float(eL), float(eE)],
                worst=dict(hbase=[wl("hbase", 0), wl("hbase", 1)], ball=[wl("ball", 0), wl("ball", 1)], slow_ratio=max(r["slow_ratio"] for r in rows),
                           slope_ratio=[wl("slope_ratio", 0), wl("slope_ratio", 1)], rho=[wl("rho", 0), wl("rho", 1)], ell=[wl("ell", 0), wl("ell", 1)],
                           tail_lean=max(r["tail_lean"] for r in rows), tail_used=max(r["tail_used"] for r in rows),
                           tail_excess=max(r["tail_excess"] for r in rows)),
                code=dict(hbase=[max(r["code"]["hbase"][0] for r in rows), max(r["code"]["hbase"][1] for r in rows)],
                          cube=[max(r["code"]["cube"][0] for r in rows), max(r["code"]["cube"][1] for r in rows)],
                          all_inside=all(r["code"]["inside"] for r in rows), ell=[max(r["code"]["ell"][0] for r in rows), max(r["code"]["ell"][1] for r in rows)]),
                seconds=time.time() - t0)
    W_ = summ["worst"]; C_ = summ["code"]
    print("\n%s intervals %d to %d: %d of %d pass all end conditions with the Lean constants%s" % (
        prefix, first + 1, last + 1, summ["passed"], len(rows), "" if not fails else "; FAIL on %s" % fails))
    print("   Lean (frames W', rho = ball containing the cube):  hbase <= %.4f (L^-), %.4f (E^+);  ball <= %.4f, %.4f;  slow |fast|^2/|slow|^2 <= %.3e;"
          "  slope ratio <= %.3e, %.3e;  rho <= %.3e, %.3e;  l <= %.3e, %.3e" % (
          W_["hbase"][0], W_["hbase"][1], W_["ball"][0], W_["ball"][1], W_["slow_ratio"], W_["slope_ratio"][0], W_["slope_ratio"][1],
          W_["rho"][0], W_["rho"][1], W_["ell"][0], W_["ell"][1]))
    print("   code constants (float frames, rho = r):           hbase <= %.4f (L^-), %.4f (E^+);  cube <= %.4f, %.4f;  l <= %.3e, %.3e" % (
          C_["hbase"][0], C_["hbase"][1], C_["cube"][0], C_["cube"][1], C_["ell"][0], C_["ell"][1]))
    print("   rotation tails: <= %.3e rad with the Lean constants, <= %.3e rad as used; largest excess %.3e rad" % (W_["tail_lean"], W_["tail_used"], W_["tail_excess"]))
    print("   (%.1f s)" % summ["seconds"])
    tag = "" if (first == 0 and last == n - 1) else "_%d_%d" % (first, last)
    json.dump(dict(summary=summ, intervals=rows), open("%s%s.radii.json" % (prefix, tag), "w"), indent=0)
    return summ

# RATIONAL_FRAMES=1: the interval tests themselves in the frozen frames W'. verify_chain.ends_for calls
# rational_ends on the end conditions of the LEAN_SLOPE mode; krawczyk.frame_coords, end_row_radius and end_coordinates
# then use the interval enclosures of W' (entrywise outward rounded) in every end row (residual, slope enclosure,
# second-order terms, manifold terms), in the ball test and in the slow cone of run_family.slow_ok.
_RAT = {}

def _q_up(q):
    f = float(q); return f if Q(f) >= q else math.nextafter(f, math.inf)

def _q_dn(q):
    f = float(q); return f if Q(f) <= q else math.nextafter(f, -math.inf)

def _rat_setup():
    if _RAT: return _RAT
    fr = rest_frames()
    for which, k in (("L", "WL"), ("E", "WE")):
        lean = lean_side(which)
        if not all(lean["W"][i][j] == Q(round(Q(float(fr[k][i, j])) * 10 ** 15)) / 10 ** 15 for i in range(6) for j in range(6)):
            raise RuntimeError("the frozen frame at %s is not manifolds.rest_frames()['%s'] rounded to 15 decimals" % (which, k))
        per, _ = frame_checks(lean, fr[k])
        lo = np.array([[_q_dn(x) for x in r] for r in lean["W"]]); hi = np.array([[_q_up(x) for x in r] for r in lean["W"]])
        mid = np.array([[float(x) for x in r] for r in lean["W"]])          # nearest float, inside [lo, hi]
        _RAT[which] = dict(lean=lean, per=per, lo=lo, hi=hi, mid=mid, brow=_q_up(lean["brow"]))
    return _RAT

SLOPE_LOW = dict(L=Q(63, 100), E=Q(377, 1000))     # admissible_of_certificate_explicit: (63/100) l1 <= L1, (377/1000) l2 <= L2

def rational_ends(e, rL, rE):
    """End conditions of the RATIONAL_FRAMES mode from those of the LEAN_SLOPE mode `e` for the stored cubes rL, rE.
    rho = (rho / r of frame_checks) r rounded up (the Lean ball, frame W', that contains the code's cube), required
    <= 1e-6; l = ell(rho) rounded up; slope = max(slope of the LEAN_SLOPE mode, (63/100) l resp. (377/1000) l rounded
    up), required <= 1 (the ranges of CertificateExplicit.admissible_of_certificate_explicit); a, b of the Lean theorems
    rounded down; decay rates a - l - l L (L^-), b - l - l L (E^+) rounded down, required > 0; tail factor brow' =
    sum_j |W'^{-1}_{3j}| rounded up. The rows of W' are enclosed entrywise by floats (WLiv, WEiv); WL, WE are the
    nearest floats, used as midpoints of the end rows of the slope enclosure."""
    S = _rat_setup(); out = dict(e)
    for which, r, Lkey, rkey in (("L", rL, "LL", "rL"), ("E", rE, "LE", "rE")):
        s = S[which]; lean = s["lean"]
        rho = _q_up(s["per"] * Q(float(r)))
        if not Q(rho) <= lean["R"]: raise RuntimeError("RATIONAL_FRAMES: rho = %g > 1e-6 at %s" % (rho, which))
        ell = _q_up(lean["e0"] + lean["K"] * Q(rho))
        L = max(float(e[Lkey]), _q_up(SLOPE_LOW[which] * Q(ell)))
        if not L <= 1.0: raise RuntimeError("RATIONAL_FRAMES: slope %g > 1 at %s" % (L, which))
        decay = lean["a"] if which == "L" else lean["b"]
        rate = _q_dn(decay - Q(ell) - Q(ell) * Q(L))
        if not rate > 0: raise RuntimeError("RATIONAL_FRAMES: decay rate not positive at %s" % which)
        out[Lkey] = L; out[rkey] = rho
        out["W" + which] = s["mid"]; out["W" + which + "iv"] = (s["lo"], s["hi"])
        out["rate" + which] = rate; out["tail" + which] = s["brow"]
        if which == "L": out.update(ellL=ell, aL=_q_dn(lean["a"]))
        else: out.update(ellE=ell, bE=_q_dn(lean["b"]))
    return out

# --coverage: the rotation ranges listed in FAMILIES, each shrunk at both ends by the largest excess of the Lean tails
# over the tails used, over all intervals of the chains of that range (a valid enclosure with a larger tail bound is the
# stored one widened by the excess, so the end values move inward by at most that much).
FAMILIES = [("a_plus 1..129", ["a_plus_0_128"], -1.8548252619773626, 0.02042153754832824),
            ("a_minus_bridge", ["a_minus", "a_bridge"], -2.506885084246615, -1.8481463393129527),
            ("f0", ["f0_up", "f0_dn"], -2.745226682168739, -2.4987526297542737),
            ("f1", ["f1_up", "f1_dn"], -2.910138386490371, -2.734749208437499),
            ("f2", ["f2_up", "f2_dn"], -3.118963446841606, -2.896740305377597),
            ("f3u", ["f3u"], 3.116629282760987, 3.1708363526015284)]

def coverage():
    from circle_cover import gaps
    runs = os.path.join(HERE, "runs"); iv = []
    print("# LEAN_RADII: the coverage ranges shrunk by the excess of the Lean rotation tails (runs/*.radii.json)")
    for name, files, lo, hi in FAMILIES:
        ex = max(json.load(open(os.path.join(runs, f + ".radii.json")))["summary"]["worst"]["tail_excess"] for f in files)
        ex = up(ex * (1 + 1e-12)) + 1e-15 if ex > 0 else 0.0
        a, b = up(lo + ex), -up(-hi + ex)
        iv.append((a, b))
        print("%s: excess %.3e rad; [%r, %r] rad = [%.6f, %.6f] degrees" % (name, ex, a, b, math.degrees(a), math.degrees(b)))
    g = gaps(iv)
    if not g: print("COVERED: every angle is congruent modulo 2 pi to a verified rotation or to its negative.")
    else: print("NOT covered. Gaps (degrees): " + ", ".join("[%.6f, %.6f]" % (math.degrees(a), math.degrees(b)) for a, b in g))
    # branch check of verify_chain.py (union of consecutive enclosures < 6.0), from the printed outputs of the LEAN_SLOPE mode (6 decimals)
    pat = re.compile(r"^interval\s+(\d+): test passed.*rotation in \[([-\d.]+), ([-\d.]+)\]")
    worst = 0.0
    for f in ("a_plus", "a_minus", "a_bridge", "f0_up", "f0_dn", "f1_up", "f1_dn", "f2_up", "f2_dn", "f3u"):
        prev = None
        for line in open(os.path.join(runs, f + ".lean_verify.out")):
            m = pat.match(line)
            if not m: continue
            cur = (float(m.group(2)), float(m.group(3)))
            if prev is not None: worst = max(worst, max(cur[1], prev[1]) - min(cur[0], prev[0]))
            prev = cur
    print("branch check: largest union of two consecutive enclosures in runs/*.lean_verify.out %.6f rad (+ 2e-6 for the printed digits"
          " + twice the excess); the check requires < 6.0" % worst)

if __name__ == "__main__":
    if sys.argv[1:] == ["--coverage"]: coverage()
