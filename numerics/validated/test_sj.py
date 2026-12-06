"""Tests of the structured jets (sj.py) and of the integrator step on them (family.gstep_j):
 1. product and powers of structured jets against finite differences of explicit functions;
 2. one and two steps of the reduced field: value, Jacobian, derivative along a direction, mixed derivative
    and half the second derivative along the direction, against finite differences of the first-order step.
Run:  python3 test_sj.py"""
import numpy as np
from sj import sprod_acc, spow
from family import gstep_j, NT
from lc import gstep_r
rng = np.random.default_rng(0)
x0 = rng.uniform(1, 2, 7); t = rng.uniform(-1, 1, 7); t2 = rng.uniform(-1, 1, 7)
def jet_of(coefs, const):        # affine function const + coefs . x on the curve x0 + sigma t + sigma^2 t2
    a = np.zeros(NT); a[0] = const + coefs @ x0; a[1:8] = coefs; a[8] = coefs @ t; a[16] = coefs @ t2
    return a
ca = rng.uniform(0.1, 1, 7); cb = rng.uniform(0.1, 1, 7)
a = jet_of(ca, 1.0); b = jet_of(cb, 2.0)
p = np.zeros(NT); q = np.zeros(NT); sprod_acc(a, a, b, b, NT, p, q, 1.0)
e = 1e-4
for alpha in (-1.5, -1.0, -0.75, -0.5, 0.5, 0.75, 1.5):
    u0 = np.zeros(NT); u1 = np.zeros(NT); i0 = np.zeros(NT); i1 = np.zeros(NT)
    spow(p, q, NT, alpha, u0, u1, i0, i1)
    f = lambda x: ((1.0 + ca @ x) * (2.0 + cb @ x)) ** alpha
    c = lambda s: x0 + s * t + s * s * t2
    grad = lambda x: np.array([(f(x + e * np.eye(7)[j]) - f(x - e * np.eye(7)[j])) / (2 * e) for j in range(7)])
    um = 0.5 * (u0 + u1)
    d1 = (f(c(e)) - f(c(-e))) / (2 * e); d2 = (f(c(e)) - 2 * f(c(0)) + f(c(-e))) / (2 * e * e)
    mixed = (grad(c(e)) - grad(c(-e))) / (2 * e)
    print("power %5.2f: value %.0e, gradient %.0e, first derivative %.0e, mixed %.0e, half second derivative %.0e" % (
        alpha, abs(um[0] - f(x0)), np.abs(um[1:8] - grad(x0)).max(), abs(um[8] - d1), np.abs(um[9:16] - mixed).max(), abs(um[16] - d2)))
sol = np.load("bvp_solution_86.npy"); y = np.concatenate([sol[20], [0.0]])
tt = np.concatenate([rng.uniform(-1, 1, 6), [0.0]]); t2 = np.concatenate([rng.uniform(-1, 1, 6), [0.0]])
J0 = np.zeros((7, NT))
for i in range(7): J0[i, 0] = y[i]; J0[i, 1 + i] = 1.0; J0[i, 8] = tt[i]; J0[i, 16] = t2[i]
O0 = np.zeros((7, NT)); O1 = np.zeros((7, NT)); rem = np.zeros(2); tub = np.zeros((2, 2))
h = 0.005
def jacstep(x, n=1):
    A = np.eye(7)
    for k in range(n):
        Ylo = np.zeros(7); Yhi = np.zeros(7); Alo = np.zeros((7, 7)); Ahi = np.zeros((7, 7)); B0 = np.zeros(7); B1 = np.zeros(7); r = np.zeros(2)
        gstep_r(0, x.copy(), x.copy(), h, 16, 7, Ylo, Yhi, Alo, Ahi, B0, B1, r)
        x = 0.5 * (Ylo + Yhi); A = 0.5 * (Alo + Ahi) @ A
    return x, A
c = lambda s: y + s * tt + s * s * t2
for nsteps in (1, 2):
    if nsteps == 1: code = gstep_j(0, J0.copy(), J0.copy(), h, 16, O0, O1, rem, tub)
    else:
        P0 = O0.copy(); P1 = O1.copy(); code = gstep_j(0, P0, P1, h, 16, O0, O1, rem, tub)
    yp, Ap = jacstep(c(e), nsteps); ym, Am = jacstep(c(-e), nsteps); yc, Ac = jacstep(y, nsteps)
    Om = 0.5 * (O0 + O1)
    print("%d step(s) of the reduced field (code %d): value %.0e, Jacobian %.0e, first derivative %.0e, mixed %.0e, half second derivative %.0e; widths up to %.0e" % (
        nsteps, code, np.abs(Om[:, 0] - yc).max(), np.abs(Om[:, 1:8] - Ac).max(), np.abs(Om[:, 8] - (yp - ym) / (2 * e)).max(),
        np.abs(Om[:, 9:16] - (Ap - Am) / (2 * e)).max(), np.abs(Om[:, 16] - (yp - 2 * yc + ym) / (2 * e * e)).max(), (O1 - O0).max()))
print("(the errors are those of the finite differences, about 1e-8 for first and 1e-6 for second differences)")
