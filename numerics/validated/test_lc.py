"""Tests of the regular chart (lc.py):
 1. the floating point field against the chart of red.py: a state near a close approach is mapped to the
    regular chart, integrated there, mapped back, and compared with the integration in the chart of red.py
    over the same physical time (classical Runge-Kutta with small steps);
 2. the energy relation G_R vanishes where G does, and stays zero along the regular flow;
 3. the validated step: the enclosure contains a tight floating point solution, and the derivative
    enclosure contains finite differences.
Run from this directory:  python3 test_lc.py"""
import numpy as np
from red import field, Gfloat
from lc import field_lc, G_lc, to_lc, from_lc, theta_lc, PAIRS, gstep_r

def rk4(f, x, h, n):
    for _ in range(n):
        k1 = f(x); k2 = f(x + 0.5 * h * k1); k3 = f(x + 0.5 * h * k2); k4 = f(x + h * k3)
        x = x + h * (k1 + 2 * k2 + 2 * k3 + k4) / 6
    return x

sol = np.load("bvp_fine_86.npy")
x0 = np.concatenate([sol[94], [0.0]])                       # before the close approach of bodies 2 and 3
c = PAIRS[23]
y0 = to_lc(x0, c)
print("node 94: G = %.2e, G_R = %.2e, xi = (%.4f, %.4f), |xi|^2 = %.4f" % (Gfloat(x0)[0], G_lc(y0), y0[0], y0[1], y0[0] ** 2 + y0[1] ** 2))
print("round trip error: %.1e" % np.abs(from_lc(y0, c) - x0).max())
# integrate the regular field for s in [0, S] and accumulate the physical time tau
def f_aug(w): return np.concatenate([field_lc(w[:7]), [theta_lc(w[:7])]])
S = 2.0; n = 4000
w = rk4(f_aug, np.concatenate([y0, [0.0]]), S / n, n)
tau = w[7]
xa = from_lc(w[:7], c)
xb = rk4(field, x0, tau / 40000, 40000)
print("regular time %.2f = time %.6f of red.py; closest approach passed (|xi|^2 from %.3f to %.3f)" % (S, tau, y0[0] ** 2 + y0[1] ** 2, w[0] ** 2 + w[1] ** 2))
print("difference of the two integrations: %.2e (state), %.2e (angle mod 2 pi);  G_R at the end %.1e" % (
    np.abs(xa[:6] - xb[:6]).max(), abs((xa[6] - xb[6] + np.pi) % (2 * np.pi) - np.pi), G_lc(w[:7])))
# validated step in the regular chart
K = 16; h = 0.05
Ylo = np.zeros(7); Yhi = np.zeros(7); Alo = np.zeros((7, 7)); Ahi = np.zeros((7, 7)); Blo = np.zeros(7); Bhi = np.zeros(7); rem = np.zeros(2)
code = gstep_r(1, y0.copy(), y0.copy(), h, K, 7, Ylo, Yhi, Alo, Ahi, Blo, Bhi, rem)
yr = rk4(field_lc, y0, h / 2000, 2000)
inside = np.all((Ylo - 1e-12 <= yr) & (yr <= Yhi + 1e-12))
print("validated step (code %d): width %.1e, reference inside (to 1e-12): %s, remainder %.1e / %.1e" % (code, (Yhi - Ylo).max(), inside, rem[0], rem[1]))
J = np.zeros((7, 7)); e = 1e-6
for j in range(7):
    d = np.zeros(7); d[j] = e
    J[:, j] = (rk4(field_lc, y0 + d, h / 400, 400) - rk4(field_lc, y0 - d, h / 400, 400)) / (2 * e)
print("derivative enclosure against finite differences: largest distance %.1e, width %.1e" % (
    np.maximum(np.maximum(Alo - J, 0), np.maximum(J - Ahi, 0)).max(), (Ahi - Alo).max()))
