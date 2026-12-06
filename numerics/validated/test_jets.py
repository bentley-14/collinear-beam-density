"""Tests of jets.py: the interval chart changes and the regular energy relation against the floating point
formulas of lc.py (values inside the enclosures, Jacobians against finite differences), on points and on boxes.
Run from this directory:  python3 test_jets.py"""
import numpy as np, math
from lc import to_lc, from_lc, G_lc, PAIRS, S3
from jets import to_lc_box, from_lc_box, G_lc_box, atan_small
from ivl import dn, up
rng = np.random.default_rng(3)
sol = np.load("bvp_fine_86.npy")
worst = dict(val=0.0, jac=0.0, wid=0.0)
def pair_enclosure(c):
    lo = c.copy(); hi = c.copy()
    for i in range(2):
        for j in range(2):
            if abs(abs(c[i, j]) - S3) < 1e-12: lo[i, j] = dn(dn(c[i, j])); hi[i, j] = up(up(c[i, j]))
    return lo, hi
nfail = 0; ntest = 0
for node in (90, 94, 96, 100, 104):
    for pair in (23, 12, 13):
        c = PAIRS[pair]; clo, chi = pair_enclosure(c)
        x0 = np.concatenate([sol[node], [0.3]])
        if pair == 13: x0[0] += 3.0          # far from zeta = 0 for the pair 13 chart
        y0 = to_lc(x0, c)
        g = complex(y0[0], y0[1]); z = complex(x0[0], x0[1]); D2 = c[1, 0] + c[1, 1] * z
        a = math.atan2(D2.imag, D2.real)
        for rad in (0.0, 1e-6):
            Xlo = x0 - rad; Xhi = x0 + rad
            Ylo = np.zeros(7); Yhi = np.zeros(7); Jlo = np.zeros((7, 7)); Jhi = np.zeros((7, 7))
            code = to_lc_box(Xlo, Xhi, clo, chi, g.real, g.imag, D2.real, D2.imag, a - 1e-15, a + 1e-15, Ylo, Yhi, Jlo, Jhi)
            ntest += 1
            if code != 0: nfail += 1; print("to_lc_box failed", node, pair, code); continue
            for t in range(20):
                x = x0 + rad * rng.uniform(-1, 1, 7); y = to_lc(x, c, sref=g)
                y[6] = x[6] + a + math.atan2((D2.conjugate() * (c[1, 0] + c[1, 1] * complex(x[0], x[1]))).imag, (D2.conjugate() * (c[1, 0] + c[1, 1] * complex(x[0], x[1]))).real)
                worst["val"] = max(worst["val"], np.maximum(Ylo - y, y - Yhi).max())
            J = np.zeros((7, 7)); e = 1e-6
            for j in range(7):
                d = np.zeros(7); d[j] = e
                J[:, j] = (to_lc(x0 + d, c, sref=g) - to_lc(x0 - d, c, sref=g)) / (2 * e)
            worst["jac"] = max(worst["jac"], np.maximum(Jlo - J, J - Jhi).max()); worst["wid"] = max(worst["wid"], (Jhi - Jlo).max() if rad == 0 else 0.0)
            # back
            E1 = c[0, 0] * g * g + c[0, 1]; aE = math.atan2(E1.imag, E1.real)
            Zlo = np.zeros(7); Zhi = np.zeros(7); Klo = np.zeros((7, 7)); Khi = np.zeros((7, 7))
            code = from_lc_box(y0 - rad, y0 + rad, clo, chi, E1.real, E1.imag, aE - 1e-15, aE + 1e-15, Zlo, Zhi, Klo, Khi)
            ntest += 1
            if code != 0: nfail += 1; print("from_lc_box failed", node, pair, code); continue
            for t in range(20):
                y = y0 + rad * rng.uniform(-1, 1, 7); x = from_lc(y, c)
                d6 = (x[6] - 0.5 * (Zlo[6] + Zhi[6]) + np.pi) % (2 * np.pi) - np.pi; x[6] = 0.5 * (Zlo[6] + Zhi[6]) + d6
                worst["val"] = max(worst["val"], np.maximum(Zlo - x, x - Zhi).max())
            J = np.zeros((7, 7))
            for j in range(7):
                d = np.zeros(7); d[j] = e
                J[:, j] = (from_lc(y0 + d, c) - from_lc(y0 - d, c)) / (2 * e)
            worst["jac"] = max(worst["jac"], np.maximum(Klo - J, J - Khi).max())
            glo = np.zeros(6); ghi = np.zeros(6)
            G0, G1, ok = G_lc_box(y0 - rad, y0 + rad, glo, ghi)
            gv = G_lc(y0); worst["val"] = max(worst["val"], max(G0 - gv, gv - G1))
            gg = np.array([(G_lc(y0 + e * np.eye(7)[j]) - G_lc(y0 - e * np.eye(7)[j])) / (2 * e) for j in range(6)])
            worst["jac"] = max(worst["jac"], np.maximum(glo - gg, gg - ghi).max())
print("%d chart-change calls, %d failures" % (ntest, nfail))
print("largest amount by which a floating point value lies outside its enclosure: %.1e (rounding level expected)" % worst["val"])
print("largest distance of a finite-difference derivative from its enclosure: %.1e (finite-difference error expected, about 1e-8)" % worst["jac"])
print("largest width of a point Jacobian enclosure: %.1e" % worst["wid"])
bad = 0
for t in np.linspace(-0.5, 0.5, 2001):
    a, b = atan_small(t, t)
    if not (a <= math.atan(t) <= b) or b - a > 0.0065: bad += 1
print("arctan enclosure on [-1/2, 1/2]: %d of 2001 points outside or wider than t^5/5 at t = 1/2" % bad)
