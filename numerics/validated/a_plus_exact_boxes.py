"""The node boxes blo, bhi for a_plus intervals 127 to 129, where the collision clearance comes from the replay
family.lc_clearance and not from the hull.

    python3 a_plus_exact_boxes.py [--no-replay]        writes runs/a_plus_exact_boxes.json

On these three intervals the |xi|^2 bound of the structured integration (hull xh +- (w|th| + w^2|t2h| + rad)) is not
positive; family.lc_clearance certifies |xi|^2 > 0 on every regular-chart segment from the boxes
B_j = [exact range of c_j(sigma) = xh_j + sigma th_j + sigma^2 t2h_j over the cell] +- rad_j, rounded outward. In the
RATIONAL_FRAMES run (runs/a_plus.rat_verify_0_128.out) each of the three intervals was certified with one cell, i.e. the
cell is [-w, w]. This script
  * reruns lc_clearance on the three intervals (unless --no-replay; it uses lc.gstep_r only, a few seconds) and
    records its cells and bound, so the cells used are those of the replay;
  * for every cell and every node j = 0..N (not only the regular-chart ones) writes
      E_j = [exact range of c_j over the cell] +- rad_j   exactly, as fractions "p/q" (lo, hi), and
      B_j = E_j with the endpoints rounded outward to binary64, the box lc_clearance.box computes and the replay
            integrates from, as float.hex (exact) and decimals;
  * checks in exact arithmetic that E_j lies in B_j and in the exact hull xh_j +- (w|th_j| + w^2|t2h_j| + rad_j)
    (lean_radii.hull). B_j itself can stick out of the exact hull by one rounding step where the range reaches the
    hull end (it does on most coordinates), so B_j is not the box to cite;
  * compares the data of each interval with the fingerprint recorded in runs/a_plus.rat.range_0_128.json.
With one cell [-w, w]: blo_j, bhi_j := E_j is a choice of the Lean fields blo, bhi that contains every node
c_j(sigma) +- rad_j (sigma in [-w, w]); hexL holds on it by the replay (E_j inside B_j, regular segments j with
kind[j] = 1); and E_j inside the hull, so every check made on the hull (ball/hbase, monotonicity, Jacobian
enclosures) also holds on E_j.
"""
import sys, os, json, hashlib
from fractions import Fraction as Q
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
RUNS = os.path.join(HERE, "runs")
IDX = [126, 127, 128]          # intervals 127, 128, 129

def fingerprint(d, i):
    """verify_chain.fingerprint"""
    h = hashlib.sha256()
    for k in ("s0", "w", "xh", "th", "t2h", "rad", "dvec", "rL", "rE", "drop", "argc"):
        h.update(np.ascontiguousarray(d["%s_%d" % (k, i)]).tobytes())
    return h.hexdigest()

def box(x, t, q, r, lo, hi):
    """lc_clearance.box for one coordinate: exact range of x + s t + s^2 q over [lo, hi], widened by r, rounded outward;
    also the exact endpoints"""
    x, t, q, r = Q(float(x)), Q(float(t)), Q(float(q)), Q(float(r))
    zs = [lo, hi]
    if q != 0 and lo < -t / (2 * q) < hi: zs.append(-t / (2 * q))
    v = [x + z * (t + z * q) for z in zs]
    e = (min(v) - r, max(v) + r)
    return float(np.nextafter(float(e[0]), -np.inf)), float(np.nextafter(float(e[1]), np.inf)), e

def main():
    replay = "--no-replay" not in sys.argv
    d = np.load(os.path.join(RUNS, "a_plus.npz")); kind = d["kind"]; N = len(kind) - 1
    rec = json.load(open(os.path.join(RUNS, "a_plus.rat.range_0_128.json")))
    out = dict(doc=__doc__, chain="a_plus", intervals=[])
    for i in IDX:
        g = lambda k: d["%s_%d" % (k, i)]
        xh, th, t2h, rad, w = g("xh"), g("th"), g("t2h"), g("rad"), float(g("w"))
        same = rec["prints"][i] == fingerprint(d, i)
        if replay:
            from family import lc_clearance
            r = lc_clearance(xh, th, t2h, rad, w, d["dts"], kind)
            cells = [(Q(a), Q(b)) for a, b, _ in r["cells"]]; bound = r["min_xi_squared"]; unresolved = r["unresolved"]
        else:
            W = Q(w); cells = [(-W, W)]; bound = None; unresolved = None
        W = Q(w); recs = []; inhull = True; inB = True; Bout = 0; regular = [int(j) for j in np.flatnonzero(kind[:-1] == 1)]
        for lo, hi in cells:
            nodes = []
            for j in range(N + 1):
                bl, bh, el, eh = [], [], [], []
                for c in range(6):
                    a, b, (ea, eb) = box(xh[j][c], th[j][c], t2h[j][c], rad[j][c], lo, hi)
                    hr = W * abs(Q(float(th[j][c]))) + W * W * abs(Q(float(t2h[j][c]))) + Q(float(rad[j][c]))
                    hlo, hhi = Q(float(xh[j][c])) - hr, Q(float(xh[j][c])) + hr
                    if not (hlo <= ea and eb <= hhi): inhull = False
                    if not (Q(a) <= ea and eb <= Q(b)): inB = False
                    Bout += (Q(a) < hlo) + (Q(b) > hhi)
                    bl.append(a); bh.append(b); el.append(str(ea)); eh.append(str(eb))
                nodes.append(dict(j=j, kind=int(kind[j]), regular_segment=j in regular, E_lo=el, E_hi=eh,
                                  B_lo_hex=[x.hex() for x in bl], B_hi_hex=[x.hex() for x in bh], B_lo=bl, B_hi=bh))
            recs.append(dict(cell=[str(lo), str(hi)], cell_is_whole=(lo == -W and hi == W), nodes=nodes))
        out["intervals"].append(dict(interval=i + 1, index=i, w_hex=w.hex(), fingerprint_matches_rat_record=bool(same), replay=replay,
                                     min_xi_squared=bound, unresolved=unresolved, regular_segments=regular, E_in_hull=bool(inhull), E_in_B=bool(inB),
                                     B_endpoints_outside_exact_hull=int(Bout), cells=recs))
        print("a_plus interval %d: data = rat record %s; replay %s: %d cell(s)%s, |xi|^2 >= %s on the %d regular-chart segments; all %d nodes: E inside B %s, E inside the exact hull %s (B endpoints outside it: %d)" % (
            i + 1, same, "run" if replay else "not run", len(cells), " = [-w, w]" if len(cells) == 1 and cells[0] == (-W, W) else "",
            "%.4e" % bound if bound is not None else "-", len(regular), N + 1, inB, inhull, Bout), flush=True)
    json.dump(out, open(os.path.join(RUNS, "a_plus_exact_boxes.json"), "w"), indent=0)

if __name__ == "__main__":
    main()
