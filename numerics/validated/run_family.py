"""Certified continuation of a family of connecting orbits (three equal masses, collision manifold):
a chain of parameter intervals, each passing the test of family.py, consecutive ones joined rigorously.

    python3 run_family.py START.npz OUT_PREFIX DIRECTION MAX_PIECES [W0 [STOP]]

START.npz: a layout and an approximate solution (keys xh, dts, kind, pair, mid, vhat, dvec, sval).
DIRECTION: +1 or -1 (sense in which the family parameter s = dvec . x_mid is followed).
STOP: the chain ends when the rotation enclosure of an interval lies beyond this value (radians) in the sense
in which the rotation moves.
Output: OUT_PREFIX.log (one line per interval), OUT_PREFIX.npz (all data needed to repeat every test).

What is certified for each interval [s0 - w, s0 + w] (see family.py, krawczyk.py, manifolds.py):
  * for every s in it, exactly one solution of the boundary-value system in the box around the predictor,
    continuous in s; by the manifold bounds it is an orbit of the collision manifold from L^- to E_2^+;
  * these orbits are not asymptotic to the strong stable directions at E_2^+; they have no binary collision
    in the chart of red.py, and none in the regular chart on the intervals whose recorded lower bound of
    |xi|^2 is positive (the regular chart itself is valid through a collision of its pair, so an interval
    with bound 0 is still a certified interval of connecting orbits of the regularized flow);
  * an enclosure of their rotation angle, the sum of the angle increments plus the two tails.
Joining: at the common end point of two consecutive intervals the solution of the first lies in the box of
the second (checked with the existence radius of the first), so by uniqueness they are the same orbit and
the chain is one continuous family. The rotation is then a continuous function on the chain, and every value
between the enclosure of the first interval and that of the last is attained.
"""
import sys, os, time
import numpy as np
from ivl import dn, up
from krawczyk import assemble, residual_pt, layout, dropped, cone_ends, end_coordinates, frame_coords
from family import krawczyk_fam
from manifolds import PE

def load(fn):
    d = np.load(fn)
    prob = dict(dts=d["dts"], kind=d["kind"], pair=d["pair"], mid=int(d["mid"]), vhat=float(d["vhat"]), dvec=d["dvec"], sval=float(d["sval"]))
    return prob, d["xh"]

def prepare(prob, xh, hmax):
    """Newton refinement at prob["sval"], tangent and half second derivative of the family (floating point)."""
    N = len(xh) - 1; n = 6 * (N + 1); zero = np.zeros((N + 1, 6))
    for it in range(3):
        out, msg = assemble(prob, xh, zero, hmax, 16, 1e-13)
        if out is None: raise RuntimeError(msg)
        F = 0.5 * (out[0] + out[1]); M = out[2]
        if it == 2 or np.abs(F).max() < 1e-12: break
        xh = xh + np.linalg.solve(M, -F).reshape(N + 1, 6)
    C = np.linalg.inv(M)
    e = np.zeros(n); e[6 * N + 4] = 1.0
    th = (C @ e).reshape(N + 1, 6)
    eps = 1e-4
    lay = layout(xh, prob["kind"], prob["pair"], prob.get("argc"))
    (a0, b0), _ = residual_pt(prob, xh, prob["sval"], hmax, 16, lay)
    (ap, bp), _ = residual_pt(prob, xh + eps * th, prob["sval"] + eps, hmax, 16, lay)
    (am, bm), _ = residual_pt(prob, xh - eps * th, prob["sval"] - eps, hmax, 16, lay)
    D2 = (0.5 * (ap + bp) - (a0 + b0) + 0.5 * (am + bm)) / eps ** 2
    t2h = (-0.5 * (C @ D2)).reshape(N + 1, 6)
    return xh, th, t2h, float(np.abs(F).max()), lay

def perron(A):
    v = np.ones(A.shape[0]); mu = 0.0
    for k in range(100):
        v2 = A @ v; mu = np.linalg.norm(v2) / np.linalg.norm(v); v = v2 / np.linalg.norm(v2)
    return mu

def certify(prob, xh, th, t2h, w, rad0, need, model, m, hmax, log):
    """Radii by fixed point iteration. need: componentwise lower bound for the radii (from the joining
    condition); model: (cf, Z) of the previous interval or None, used only to guess consistent radii.
    Returns (ok, info, rad, attempts). On success info["tight"] is a bound for the distance of the solution
    from the predictor, obtained by iterating  b <- |C F| + Z b  from the bound of the test (each iterate is a
    valid bound because the solution is a fixed point of the Krawczyk map)."""
    N = len(xh) - 1
    rad = np.maximum(rad0, need)
    if model is not None:              # the radii that the previous interval's bounds would call for
        rho = model[0].copy()
        for k in range(4000): rho = model[0] + model[1] @ rho
        if np.all(np.isfinite(rho)) and rho.max() < 1e-2:
            rad = np.maximum(1.8 * rho.reshape(N + 1, 6), need)
            for k in range(40):
                new = np.maximum(rad, 1.5 * (model[0] + model[1] @ rad.reshape(-1)).reshape(N + 1, 6))
                if np.all(new <= rad * (1 + 1e-9)) or new.max() > 20 * rad.max(): break
                rad = new
    for it in range(4):
        rad = np.maximum(rad, 5e-11)       # floor: in the tails the bound is dominated by the rounding level of the residual
        ok, info = krawczyk_fam(prob, xh, th, t2h, w, rad, m=m, hmax=hmax)
        if isinstance(info, str): log("      test not evaluated: " + info); return False, None, rad, it + 1
        if ok:
            b = info["bound"].reshape(-1).copy()
            for k in range(60):
                b = np.minimum(b, np.nextafter((info["cfv"] + info["Z"] @ b) * (1 + 1e-11), np.inf))
            info["tight"] = b.reshape(N + 1, 6)
            return True, info, rad, it + 1
        mu = perron(info["Z"])
        ratio = info["bound"] / rad; iw = np.unravel_index(int(np.argmax(ratio)), ratio.shape)
        log("      attempt %d failed: largest bound/radius %.3f at node %d component %d (radius there %.2e, required by joining %.2e), %d of %d components above 1, Perron radius %.3f, inside %s, mono %s" % (
            it + 1, info["worst"], iw[0], iw[1], rad[iw], need[iw], int((ratio >= 1).sum()), ratio.size, mu, info["inside"], info["mono"]))
        if mu > 0.85 or not (info["inside"] and info["mono"]):
            log("      failed: Perron radius %.2f, inside %s, mono %s" % (mu, info["inside"], info["mono"])); return False, info, rad, it + 1
        rho = info["cfv"].copy()
        for k in range(4000): rho = info["cfv"] + info["Z"] @ rho
        rad = np.maximum(np.maximum(1.5 * rho.reshape(N + 1, 6), need), 1e-13)
    log("      failed: no radii after 4 attempts (worst %.2f)" % info["worst"])
    return False, info, rad, 4

def tails(prob, info):
    """bound for the rotation before the first node and after the last one: |Im beta_1| <= brow |z|_inf and
    |z(t)| decays at least at the rates of the manifold lemma"""
    e = prob["ends"]
    tl = up(e["tailL"] * up((1 + e["LL"]) * info["uL"]) / e["rateL"])
    te = up(e["tailE"] * up((1 + e["LE"]) * info["sE"]) / e["rateE"])
    return up(tl + te)

def slow_ok(prob, xh, th, t2h, w, rad):
    """on the hull of the last node: |bending coordinates| > |(angular momentum, strong stable) coordinates|"""
    x = xh[-1]
    r = w * np.abs(th[-1]) + w * w * np.abs(t2h[-1]) + rad[-1]
    lo = np.array([dn(dn(x[c] - r[c]) - PE[1][c]) for c in range(6)]); hi = np.array([up(up(x[c] + r[c]) - PE[0][c]) for c in range(6)])
    zlo, zhi = frame_coords(prob["ends"], "E", lo, hi)     # the frame W' in RATIONAL_FRAMES mode
    def low(i): return 0.0 if zlo[i] <= 0.0 <= zhi[i] else min(abs(zlo[i]), abs(zhi[i]))
    def high(i): return max(abs(zlo[i]), abs(zhi[i]))
    return bool(prob["ends"]["slow"] and dn(low(2) ** 2 + low(3) ** 2) > up(high(4) ** 2 + high(5) ** 2))

def main():
    start, prefix, direction, maxp = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    w = float(sys.argv[5]) if len(sys.argv) > 5 else 0.012
    stop = float(sys.argv[6]) if len(sys.argv) > 6 else None
    hmax = 0.05; m = 64; wmax = 0.03; overlap = 0.03
    prob, xh = load(start)
    logf = open(prefix + ".log", "a")
    def log(msg):
        print(msg, flush=True); logf.write(msg + "\n"); logf.flush()
    log("# start %s direction %+d, %d nodes, %s" % (start, direction, len(xh), time.strftime("%Y-%m-%d %H:%M:%S")))
    pieces = []; prev = None; rad_prev = None; rad_prev_w = w; model = None; t_start = time.time()
    N = len(xh) - 1
    if os.path.exists(prefix + ".npz"):          # resume a chain: continue after its last interval
        d = np.load(prefix + ".npz")
        prob.update(dts=d["dts"], kind=d["kind"], pair=d["pair"], mid=int(d["mid"]), vhat=float(d["vhat"]))     # the layout of the chain
        keys = ["s0", "w", "xh", "th", "t2h", "rad", "bound", "psi", "ximin", "worst", "dvec", "rL", "rE", "drop", "argc"]
        for i in range(int(d["n"])):
            p = {k: d["%s_%d" % (k, i)] for k in keys}
            p["s0"] = float(p["s0"]); p["w"] = float(p["w"]); p["psi"] = (float(p["psi"][0]), float(p["psi"][1]))
            pieces.append(p)
        prev = pieces[-1]; rad_prev = prev["rad"].copy(); rad_prev_w = prev["w"]
        prob["dvec"] = prev["dvec"].copy(); prob["argc"] = prev["argc"].copy()
        dlt = direction * (prev["w"] + w * (1 - overlap))
        xh = prev["xh"] + dlt * prev["th"] + dlt * dlt * prev["t2h"]; prob["sval"] = prev["s0"] + dlt
        N = len(xh) - 1
        log("# resumed after %d intervals" % len(pieces))
    prob["drop"] = dropped(xh, prob["kind"])
    while len(pieces) < maxp:
        t0 = time.time()
        # end nodes -> cubes for the manifold bounds (three times the present coordinates)
        prob["ends"] = cone_ends(1e-6, 1e-6)
        (uL, mL), (sE, mE) = end_coordinates(xh, np.zeros((N + 1, 6)), prob["ends"])
        prob["ends"] = cone_ends(min(max(3 * mL, 1e-9), 1e-4), min(max(3 * mE, 1e-9), 1e-4))
        prob["drop"] = dropped(xh, prob["kind"])
        try:
            xh, th, t2h, res, lay = prepare(prob, xh, hmax)
        except Exception as ex:
            log("  stop: preparation failed (%s)" % ex); break
        prob["argc"] = 0.5 * (lay[1][:, 4] + lay[1][:, 5])
        need = np.full((N + 1, 6), 1e-13)
        if prev is not None:
            # joining: the solution of the previous interval at its end lies within prev["bound"] of cA
            sA = prev["s0"] + direction * prev["w"]
            cA = prev["xh"] + (direction * prev["w"]) * prev["th"] + prev["w"] ** 2 * prev["t2h"]
            dv = prob["dvec"]; mid = prob["mid"]
            smid = float(dv @ cA[mid]); srad = float(np.abs(dv) @ prev["bound"][mid]) + 1e-13
            sig = smid - prob["sval"]
            cB = xh + sig * th + sig * sig * t2h
            slack = srad * (np.abs(th) + 2 * w * np.abs(t2h)) + 1e-13 * (1 + np.abs(cA))
            need = 1.02 * (np.abs(cA - cB) + prev["bound"] + slack) + 1e-13
            mism = float((np.abs(cA - cB) / np.maximum(prev["bound"], 1e-300)).max())
            if abs(sig) + srad > w:
                log("  joining point outside the new interval (sigma %.4f, w %.4f); shrinking is needed" % (sig, w))
        rad0 = np.maximum(20 * w ** 3 * np.abs(th), 1e-12) if rad_prev is None else rad_prev * (w / rad_prev_w) ** 3
        try:
            ok, info, rad, natt = certify(prob, xh, th, t2h, w, rad0, need, model, m, hmax, log)
        except RuntimeError as ex:
            # an enclosure inside the test could not be formed (for example "box too wide" in the regular
            # chart when the interval is too wide): treat it as a failed test, so that the interval is halved.
            log("      test could not be evaluated (%s)" % ex)
            ok, info, rad, natt = False, None, rad0, 0
        joined = prev is None or (ok and abs(sig) + srad <= w and bool(np.all(need <= rad)))
        slow = ok and slow_ok(prob, xh, th, t2h, w, rad)
        if not (ok and joined and slow):
            log("  interval at s0 = %.6f, w = %.4f not certified (test %s, joined %s, slow mode %s); halving w (%.0f s)" % (prob["sval"], w, ok, joined, slow, time.time() - t0))
            if w < 5e-4: log("  stop: w below 5e-4"); break
            wnew = 0.5 * w; model = None
            if prev is not None:      # move the centre so that the joining point stays inside
                snew = prev["s0"] + direction * (prev["w"] + wnew * (1 - overlap))
                d = snew - prob["sval"]
                xh = xh + d * th + d * d * t2h; prob["sval"] = snew
            w = wnew
            continue
        psi = info["psi"]; tl = tails(prob, info)
        plo = dn(float(np.sum(psi[:, 0])) - 1e-12 - tl); phi = up(float(np.sum(psi[:, 1])) + 1e-12 + tl)     # 1e-12: rounding of the two sums
        piece = dict(s0=prob["sval"], w=w, xh=xh.copy(), th=th.copy(), t2h=t2h.copy(), rad=rad.copy(), bound=info["tight"].copy(),
                     psi=(plo, phi), ximin=float(info["ximin"]), worst=float(info["worst"]), dvec=prob["dvec"].copy(),
                     rL=prob["ends"]["rL"], rE=prob["ends"]["rE"], drop=prob["drop"].copy(), argc=prob["argc"].copy())
        pieces.append(piece)
        log("%4d  s in [%.6f, %.6f]  rotation in [%.6f, %.6f] rad = [%.4f, %.4f] deg  |xi|^2 >= %.4f  worst %.2f  radii <= %.1e  end nodes %.1e %.1e  (%d tests, %.0f s, total %.0f min)" % (
            len(pieces), prob["sval"] - w, prob["sval"] + w, plo, phi, np.degrees(plo), np.degrees(phi), info["ximin"], info["worst"], rad.max(), mL, mE, natt, time.time() - t0, (time.time() - t_start) / 60))
        np.savez(prefix + ".tmp.npz", n=len(pieces), dts=prob["dts"], kind=prob["kind"], pair=prob["pair"], mid=prob["mid"], vhat=prob["vhat"], direction=direction,
                 **{"%s_%d" % (k, i): np.asarray(p[k]) for i, p in enumerate(pieces) for k in p})
        os.replace(prefix + ".tmp.npz", prefix + ".npz")
        model = (info["cfv"].copy(), info["Z"].copy())
        if stop is not None and len(pieces) >= 2:
            rising = pieces[-1]["psi"][0] > pieces[0]["psi"][0]
            if (rising and plo > stop) or (not rising and phi < stop):
                log("  stop: the rotation has passed %.4f rad" % stop); break
        prev = piece; rad_prev = rad.copy(); rad_prev_w = w
        # next interval
        wn = min(wmax, 1.12 * w) if natt == 1 else (0.9 * w if natt >= 3 else w)
        d = direction * (w + wn * (1 - overlap))
        xh = xh + d * th + d * d * t2h; prob["sval"] = prob["sval"] + d; w = wn
        # reparametrize when the tangent has turned away from dvec (the family is then followed in the new
        # direction; the joining test uses the new dvec and is unchanged)
        tm = th[prob["mid"]]
        if np.abs(th).max() > 3.0:
            newd = tm / np.linalg.norm(tm)
            log("  new family direction (largest |dX/ds| was %.1f)" % np.abs(th).max())
            prob["dvec"] = newd; prob["sval"] = float(newd @ xh[prob["mid"]])
    if pieces:
        a = pieces[0]["psi"]; b = pieces[-1]["psi"]
        log("# chain of %d intervals; rotation of the first in [%.6f, %.6f], of the last in [%.6f, %.6f] rad" % (len(pieces), a[0], a[1], b[0], b[1]))
        lo, hi = (a[1], b[0]) if a[1] < b[0] else (b[1], a[0])
        if lo < hi: log("# every rotation in [%.6f, %.6f] rad = [%.4f, %.4f] degrees is attained on this chain (length %.4f degrees)" % (lo, hi, np.degrees(lo), np.degrees(hi), np.degrees(hi - lo)))

if __name__ == "__main__":
    main()
