"""Re-checks a chain written by run_family.py from its saved data alone, with no search and no adaptivity:
for every interval the test of family.py is evaluated once with the stored centre, derivative vectors,
half-width and radii; for every pair of consecutive intervals the joining inclusion is evaluated with the
bounds obtained in this run; the side conditions and the rotation enclosures are recomputed.

    python3 verify_chain.py runs/a_plus [FIRST LAST]
    python3 verify_chain.py runs/a_minus extend

With FIRST LAST (counted from 0) only that range is checked; if it passes, PREFIX.range_FIRST_LAST.json records
it.

The last lines state what the chain proves; this is the statement to cite.

"extend" is for a chain that was verified, then continued by run_family.py: the check starts again at the
last interval of the earlier verification (so that interval is tested twice and the next one is joined to
it) and the two results are combined. The earlier result is used only if the data of that interval are
unchanged.
"""
import sys, os, time, json, hashlib
import numpy as np
from ivl import dn, up
from krawczyk import cone_ends
from family import krawczyk_fam, lc_clearance
from run_family import tails, slow_ok

def fingerprint(d, i):
    """SHA-256 of the stored data of interval i (everything the test and the joining use)."""
    h = hashlib.sha256()
    for k in ("s0", "w", "xh", "th", "t2h", "rad", "dvec", "rL", "rE", "drop", "argc"):
        h.update(np.ascontiguousarray(d["%s_%d" % (k, i)]).tobytes())
    return h.hexdigest()

def frame_print(d):
    """SHA-256 of the data common to all intervals of a chain (layout of the nodes, charts, family direction).
    These do not change when a chain is continued by run_family.py, so a range verified before the chain grew
    can be recognised as a range of the longer chain."""
    h = hashlib.sha256()
    for k in ("dts", "kind", "pair", "mid", "vhat", "direction"):
        h.update(np.ascontiguousarray(d[k]).tobytes())
    return h.hexdigest()

# RATIONAL_FRAMES=1: the LEAN_SLOPE mode with every use of the frames WL, WE in the interval tests replaced by
# the frozen rational frames W' of the Lean theorems (enclosed entrywise by floats), the ball of radius rho in frame W'
# (block norms) in place of the cube, and the radii, slopes, rates and tail factors of lean_radii.rational_ends, which
# lie in the ranges of CertificateExplicit.admissible_of_certificate_explicit. Implies LEAN_SLOPE; files carry ".rat".
RAT = os.environ.get("RATIONAL_FRAMES") == "1"
LEAN = os.environ.get("LEAN_SLOPE") == "1" or RAT
# CLEARANCE=1: on every interval whose |xi|^2 bound from the structured integration is
# not positive, run family.lc_clearance (a time-tube replay) and
# report per interval, and for the chain the longest run of intervals from the first one with positive clearance
# and the rotations it attains. Off by default; reproduce.sh sets it.
CLEARANCE = os.environ.get("CLEARANCE") == "1"
# LEAN_RADII=1: no interval test is run; the end conditions of the stored intervals are rechecked with the
# frozen rational frames and the explicit constants of the Lean theorems restData_Lminus_explicit, restData_Eplus_explicit
# (lean_radii.py, which states what is and is not rechecked). Writes PREFIX[_FIRST_LAST].radii.json.
RADII = os.environ.get("LEAN_RADII") == "1"
# KSET=1: no Krawczyk test; the field hS of ComputedCertificate (every piece in Clustering.Kset n delta B)
# from the tubes of the structured integration of family.seg_sig (kset.py, which states what is covered). Writes
# PREFIX[_FIRST_LAST].kset.json.
KSET = os.environ.get("KSET") == "1"

def directed_sum(v, rnd):
    """sum of the floats v with every partial sum rounded by rnd (ivl.dn or ivl.up): a rigorous lower (upper) bound"""
    s = 0.0
    for x in v: s = rnd(s + float(x))
    return s

def ends_for(rL, rE):
    """End conditions for the cubes of half-widths rL, rE. With LEAN_SLOPE=1 the slopes of the two manifold
    functions are at least those of the Lean manifold theorem and the decay rates at most those of that
    theorem, computed by lean_constants.py from a fixed reference linear part; the
    rest-point hypotheses of the Lean theorem are required to hold on both cubes. A chain verified in this
    mode is recorded in files with the extra tag "lean"."""
    e = cone_ends(rL, rE)
    if LEAN:
        from lean_constants import lean_constants
        cL = lean_constants("L", rL, e["WL"]); cE = lean_constants("E", rE, e["WE"])
        if not (cL["ok"] and cE["ok"]): raise RuntimeError("the rest-point hypotheses of the Lean theorem fail on the cubes %g, %g" % (rL, rE))
        e = dict(e, LL=max(e["LL"], cL["L"]), LE=max(e["LE"], cE["L"]), rateL=min(e["rateL"], cL["rate"]), rateE=min(e["rateE"], cE["rate"]),
                 ellL=cL["ell"], aL=cL["a"], ellE=cE["ell"], bE=cE["b"])      # for hbase1, hbase2 in family.krawczyk_fam
    if RAT:
        from lean_radii import rational_ends
        e = rational_ends(e, rL, rE)
    return e

def main():
    prefix = sys.argv[1]
    if RADII:
        from lean_radii import check
        check(prefix, *([int(sys.argv[2]), int(sys.argv[3])] if len(sys.argv) > 3 else [])); return
    if KSET:
        from kset import check as kcheck
        kcheck(prefix, *([int(sys.argv[2]), int(sys.argv[3])] if len(sys.argv) > 3 else [])); return
    d = np.load(prefix + ".npz"); n = int(d["n"]); direction = int(d["direction"])
    # VERIFY_TAG: appended to the names of the files written, so that a rerun does not overwrite a
    # stored record
    outp = prefix + (".rat" if RAT else ".lean" if LEAN else "") + os.environ.get("VERIFY_TAG", "")
    if LEAN and not RAT: print("mode LEAN_SLOPE: slopes and rates of the Lean manifold theorem (lean_constants.py)")
    if RAT: print("mode RATIONAL_FRAMES: end rows, ball, slow cone and tails in the frozen rational frames W' with the radii, slopes and rates of lean_radii.rational_ends")
    rat = dict(rhoL=0.0, rhoE=0.0, LLmin=np.inf, LLmax=0.0, LEmin=np.inf, LEmax=0.0, lowL=0.0, lowE=0.0)
    first = int(sys.argv[2]) if len(sys.argv) > 3 else 0; last = int(sys.argv[3]) if len(sys.argv) > 3 else n - 1
    old = None
    if len(sys.argv) == 3 and sys.argv[2] == "extend":
        old = json.load(open(outp + ".verified.json")); first = old["intervals"] - 1
        if old.get("last_sum") != float(np.sum(d["xh_%d" % first])) or first >= n - 1:
            print("nothing to extend, or the data of interval %d differ from those verified earlier" % (first + 1)); return
    base = dict(dts=d["dts"], kind=d["kind"], pair=d["pair"], mid=int(d["mid"]), vhat=float(d["vhat"]))
    N = len(d["xh_0"]) - 1
    prev = None; good = True; psis = []; xmin = np.inf; t0 = time.time(); changes = 0; bmax = [0.0, 0.0]
    clear = []; summed = True; smax = 0.0; dmarg = np.inf
    for i in range(first, last + 1):
        g = lambda k: d["%s_%d" % (k, i)]
        prob = dict(base, dvec=g("dvec"), sval=float(g("s0")), drop=g("drop"), argc=g("argc"), ends=ends_for(float(g("rL")), float(g("rE"))))
        xh, th, t2h, rad, w = g("xh"), g("th"), g("t2h"), g("rad"), float(g("w"))
        if RAT:
            en = prob["ends"]
            rat = dict(rhoL=max(rat["rhoL"], en["rL"]), rhoE=max(rat["rhoE"], en["rE"]), LLmin=min(rat["LLmin"], en["LL"]), LLmax=max(rat["LLmax"], en["LL"]),
                       LEmin=min(rat["LEmin"], en["LE"]), LEmax=max(rat["LEmax"], en["LE"]),
                       lowL=max(rat["lowL"], 0.63 * en["ellL"] / en["LL"]), lowE=max(rat["lowE"], 0.377 * en["ellE"] / en["LE"]))
        ok, info = krawczyk_fam(prob, xh, th, t2h, w, rad, m=64, hmax=0.05)
        if isinstance(info, str) or not ok:
            print("interval %d: TEST FAILS (%s)" % (i + 1, info if isinstance(info, str) else "worst %.3f, inside %s, mono %s" % (info["worst"], info["inside"], info["mono"]))); good = False; prev = None; continue
        b = info["bound"].reshape(-1).copy()
        for k in range(60):
            b = np.minimum(b, np.nextafter((info["cfv"] + info["Z"] @ b) * (1 + 1e-11), np.inf))
        tight = b.reshape(N + 1, 6)
        slow = slow_ok(prob, xh, th, t2h, w, rad)
        joined = True
        if prev is not None:
            cA = prev["xh"] + (direction * prev["w"]) * prev["th"] + prev["w"] ** 2 * prev["t2h"]
            dv = prob["dvec"]; mid = prob["mid"]
            smid = float(dv @ cA[mid]); srad = float(np.abs(dv) @ prev["tight"][mid]) + 1e-13
            sig = smid - prob["sval"]
            cB = xh + sig * th + sig * sig * t2h
            slack = srad * (np.abs(th) + 2 * w * np.abs(t2h)) + 1e-13 * (1 + np.abs(cA))
            joined = abs(sig) + srad <= w and bool(np.all(np.abs(cA - cB) + prev["tight"] + slack <= rad))
        tl = tails(prob, info); psi = info["psi"]
        plo = dn(float(np.sum(psi[:, 0])) - 1e-12 - tl); phi = up(float(np.sum(psi[:, 1])) + 1e-12 + tl)
        # The sum above is in round-to-nearest with a slack of 1e-12. The same sums with
        # directed rounding give a rigorous enclosure; the printed one must contain it.
        dlo = dn(directed_sum(psi[:, 0], dn) - tl); dhi = up(directed_sum(psi[:, 1], up) + tl)
        smax = max(smax, directed_sum(np.maximum(np.abs(psi[:, 0]), np.abs(psi[:, 1])), up)); dmarg = min(dmarg, dlo - plo, phi - dhi)
        if not (plo <= dlo and dhi <= phi): summed = False; good = False; print("interval %d: the rounded-to-nearest angle sum does not contain the directed one" % (i + 1))
        cl = ""
        if CLEARANCE:
            if info["ximin"] > 0: clear.append(float(info["ximin"]))
            else:
                r = lc_clearance(xh, th, t2h, rad, w, base["dts"], base["kind"])
                clear.append(r["min_xi_squared"])
                cl = ", clearance replay: " + ("|xi|^2 >= %.3e on every regular-chart segment (%d cells)" % (r["min_xi_squared"], len(r["cells"])) if r["min_xi_squared"] > 0
                                               else "NOT certified (unresolved cells %s)" % r["unresolved"])
        # Branch of the angle. Inside one interval the enclosed quantity is the rotation plus a fixed
        # multiple of 2 pi (the chart changes take an argument on a branch chosen near stored reference
        # values). At the orbit common to two consecutive intervals both enclosures hold, so if their union
        # is shorter than 2 pi the two multiples are equal. Without this check a jump by a full turn between
        # two intervals would not be excluded.
        branch = True; same_par = True
        if prev is not None:
            branch = max(phi, prev["phi"]) - min(plo, prev["plo"]) < 6.0
            same_par = bool(np.array_equal(prob["dvec"], prev["dvec"]))
            if not same_par: changes += 1
        if not (slow and joined and branch): good = False
        psis.append((plo, phi)); xmin = min(xmin, float(info["ximin"]))
        print("interval %3d: test passed (largest bound/radius %.3f), joined to the previous one: %s, same branch of the angle: %s, slow mode: %s, |xi|^2 >= %.4f, rotation in [%.6f, %.6f] rad (%.0f s)%s" % (
            i + 1, info["worst"], joined if prev is not None else "first", branch if prev is not None else "first", slow, info["ximin"], plo, phi, time.time() - t0,
            "" if same_par else "  [family parameter changed here]")
            + ("" if info.get("base") is None else ", hbase ratios (Lean end conditions) %.4f, %.4f" % info["base"]) + cl, flush=True)
        if info.get("base") is not None: bmax = [max(bmax[0], info["base"][0]), max(bmax[1], info["base"][1])]
        prev = dict(xh=xh, th=th, t2h=t2h, w=w, tight=tight, plo=plo, phi=phi, dvec=prob["dvec"].copy())
    if good and psis:
        a, b = psis[0], psis[-1]
        lo, hi = (a[1], b[0]) if a[1] < b[0] else (b[1], a[0])
        print("\nCHAIN VERIFIED: %d consecutive intervals, all tests passed, all joined, same branch of the angle at every joint, slow mode nonzero throughout." % len(psis))
        print("The family parameter was changed at %d joints. The enclosed angle is the rotation plus one fixed multiple of 2 pi for the whole chain." % changes)
        print("It is a continuous family of transversal connecting orbits from L^- to E_2^+ (three equal masses, collision manifold)")
        print("on which the rotation takes every value in [%.6f, %.6f] rad = [%.4f, %.4f] degrees." % (lo, hi, np.degrees(lo), np.degrees(hi)))
        print("Lower bound of |xi|^2 on the regular segments over the whole chain: %.4f (%s)." % (xmin, "no binary collision" if xmin > 0 else "a binary collision of the regularized pair is not excluded on some intervals"))
        if LEAN: print("End conditions of the Lean theorem checked in every test: (|u_1(0)| + l rho / a) / rho <= %.4f, (|s_2(0)| + l rho / b) / rho <= %.4f." % tuple(bmax))
        if RAT: print("Frozen rational frames W': rho <= %.4e (L^-), %.4e (E^+) (<= 1e-6); slopes in [%.4e, %.4e] (L^-), [%.4e, %.4e] (E^+) (<= 1); "
                      "(63/100) l / slope <= %.4f, (377/1000) l / slope <= %.4f (<= 1)." % (rat["rhoL"], rat["rhoE"], rat["LLmin"], rat["LLmax"], rat["LEmin"], rat["LEmax"], rat["lowL"], rat["lowE"]))
        print("Angle sums: the printed enclosures contain those summed with directed rounding (smallest margin %.3e rad); largest sum of |psi_i| over the segments of one interval: %.4f rad." % (dmarg, smax))
        kc = None
        if CLEARANCE:
            bad = [first + k + 1 for k, c in enumerate(clear) if not c > 0]
            kc = next((k for k, c in enumerate(clear) if not c > 0), len(clear))
            print("Collision clearance (|xi|^2 > 0 on every regular-chart segment, verifier bound or clearance replay): %s." % (
                "all intervals" if not bad else "fails on intervals %s" % bad))
            if kc > 0:
                pa, pb = psis[0], psis[kc - 1]
                clo, chi = (pa[1], pb[0]) if pa[1] < pb[0] else (pb[1], pa[0])
                print("Intervals %d to %d have positive clearance; on them the rotation takes every value in [%r, %r] rad = [%.6f, %.6f] (empty if the first exceeds the second)." % (
                    first + 1, first + kc, float(clo), float(chi), clo, chi))
        if old is not None:
            # one continuous family over intervals 1 to n: the two runs share interval first + 1
            lo, hi, xmin = min(lo, old["lo"]), max(hi, old["hi"]), min(xmin, old["ximin"])
            print("Combined with the earlier verification of intervals 1 to %d (interval %d was tested in both runs):" % (first + 1, first + 1))
            print("chain of %d intervals, every rotation in [%.6f, %.6f] rad = [%.4f, %.4f] degrees is attained; lower bound of |xi|^2: %.4f." % (
                n, lo, hi, np.degrees(lo), np.degrees(hi), xmin))
        if (first == 0 or old is not None) and last == n - 1:
            json.dump(dict(intervals=n, lo=lo, hi=hi, ximin=xmin, last_sum=float(np.sum(d["xh_%d" % last]))), open(outp + ".verified.json", "w"))
        if len(sys.argv) > 3:      # a range: record it
            json.dump(dict(first=first, last=last, n=n, psi_first=list(psis[0]), psi_last=list(psis[-1]), ximin=xmin, changes=changes,
                           frame=frame_print(d), prints=[fingerprint(d, i) for i in range(first, last + 1)],
                           psis=[list(p) for p in psis], clearance=clear if CLEARANCE else None),
                      open("%s.range_%d_%d.json" % (outp, first, last), "w"))
    else:
        print("\nchain NOT verified")

if __name__ == "__main__":
    main()
