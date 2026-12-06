"""A rigorous (validated) integrator for the collision-manifold flow of three equal masses.

    Q' = P - v Q,   P' = A(Q) + v P / 2,   v = sum_i <Q_i, P_i>,   A_i = sum_j (Q_j - Q_i) / |Q_j - Q_i|^3

Interval arithmetic in IEEE double precision: every operation is followed by an outward step to the
neighbouring floating point numbers (np.nextafter). Since +, -, *, / and sqrt are correctly rounded,
the resulting intervals contain the exact result. One time step is Moore's direct method:
  1. an a priori box B with X + [0, h] f(B) contained in B (so the solution exists on [0, h] and stays in B);
  2. Taylor coefficients c_k by automatic differentiation in interval arithmetic;
  3. X(h) is contained in sum_{k < K} c_k(X) h^k + c_K(B) h^K.
No external library.
"""
import numpy as np
from numba import njit

@njit(inline="always")
def dn(x): return np.nextafter(x, -np.inf)
@njit(inline="always")
def up(x): return np.nextafter(x, np.inf)
@njit(inline="always")
def iadd(a0, a1, b0, b1): return dn(a0 + b0), up(a1 + b1)
@njit(inline="always")
def isub(a0, a1, b0, b1): return dn(a0 - b1), up(a1 - b0)
@njit(inline="always")
def imul(a0, a1, b0, b1):
    p1 = a0 * b0; p2 = a0 * b1; p3 = a1 * b0; p4 = a1 * b1
    return dn(min(min(p1, p2), min(p3, p4))), up(max(max(p1, p2), max(p3, p4)))
@njit(inline="always")
def iinv(b0, b1):                       # requires b0 > 0
    return dn(1.0 / b1), up(1.0 / b0)

@njit(cache=True)
def taylor(Xlo, Xhi, K, Slo, Shi, W):
    """Taylor coefficients 0..K of the solution through the box X. Slo, Shi: (12, K+1).
    W: work array (2, 7, K+1): rows 0 = v, 1..3 = s for the pairs 01, 02, 12, 4..6 = u = s^(-3/2).
    Returns False if a pair distance interval contains 0."""
    for n in range(12):
        Slo[n, 0] = Xlo[n]; Shi[n, 0] = Xhi[n]
    pi = (0, 0, 1); pj = (1, 2, 2)
    for k in range(K):
        # v_k
        lo = 0.0; hi = 0.0
        for n in range(6):
            for j in range(k + 1):
                a, b = imul(Slo[n, j], Shi[n, j], Slo[6 + n, k - j], Shi[6 + n, k - j])
                lo, hi = iadd(lo, hi, a, b)
        W[0, 0, k] = lo; W[1, 0, k] = hi
        # s_k and u_k for the three pairs
        for p in range(3):
            i = pi[p]; jj = pj[p]
            lo = 0.0; hi = 0.0
            for c in range(2):
                for j in range(k + 1):
                    d0, d1 = isub(Slo[2 * jj + c, j], Shi[2 * jj + c, j], Slo[2 * i + c, j], Shi[2 * i + c, j])
                    e0, e1 = isub(Slo[2 * jj + c, k - j], Shi[2 * jj + c, k - j], Slo[2 * i + c, k - j], Shi[2 * i + c, k - j])
                    a, b = imul(d0, d1, e0, e1)
                    lo, hi = iadd(lo, hi, a, b)
            if k == 0 and lo < 0.0: lo = 0.0          # a sum of squares
            W[0, 1 + p, k] = lo; W[1, 1 + p, k] = hi
            if k == 0:
                if lo <= 0.0: return False
                r0 = dn(np.sqrt(lo)); r1 = up(np.sqrt(hi))
                a, b = imul(lo, hi, r0, r1)
                a, b = iinv(a, b)
                W[0, 4 + p, 0] = a; W[1, 4 + p, 0] = b
            else:
                lo = 0.0; hi = 0.0
                for j in range(1, k + 1):
                    cf = -0.5 * j - k
                    a, b = imul(W[0, 1 + p, j], W[1, 1 + p, j], W[0, 4 + p, k - j], W[1, 4 + p, k - j])
                    a, b = imul(a, b, cf, cf)
                    lo, hi = iadd(lo, hi, a, b)
                a, b = imul(W[0, 1 + p, 0], W[1, 1 + p, 0], float(k), float(k))
                a, b = iinv(a, b)
                lo, hi = imul(lo, hi, a, b)
                W[0, 4 + p, k] = lo; W[1, 4 + p, k] = hi
        # right-hand sides at order k, next coefficients
        inv0, inv1 = iinv(float(k + 1), float(k + 1))
        for i in range(3):
            for c in range(2):
                n = 2 * i + c
                # Q' = P - v Q
                lo = Slo[6 + n, k]; hi = Shi[6 + n, k]
                for j in range(k + 1):
                    a, b = imul(W[0, 0, j], W[1, 0, j], Slo[n, k - j], Shi[n, k - j])
                    lo, hi = isub(lo, hi, a, b)
                lo, hi = imul(lo, hi, inv0, inv1)
                Slo[n, k + 1] = lo; Shi[n, k + 1] = hi
                # P' = A + v P / 2
                lo = 0.0; hi = 0.0
                for p in range(3):
                    if pi[p] == i: o = pj[p]; sg = 1.0
                    elif pj[p] == i: o = pi[p]; sg = 1.0
                    else: continue
                    for j in range(k + 1):
                        d0, d1 = isub(Slo[2 * o + c, j], Shi[2 * o + c, j], Slo[n, j], Shi[n, j])
                        a, b = imul(d0, d1, W[0, 4 + p, k - j], W[1, 4 + p, k - j])
                        lo, hi = iadd(lo, hi, a, b)
                for j in range(k + 1):
                    a, b = imul(W[0, 0, j], W[1, 0, j], Slo[6 + n, k - j], Shi[6 + n, k - j])
                    a, b = imul(a, b, 0.5, 0.5)
                    lo, hi = iadd(lo, hi, a, b)
                lo, hi = imul(lo, hi, inv0, inv1)
                Slo[6 + n, k + 1] = lo; Shi[6 + n, k + 1] = hi
    return True

@njit(cache=True)
def step(Xlo, Xhi, h, K, Ylo, Yhi):
    """One validated step of length h. Returns 0 on success, a positive code on failure."""
    Slo = np.zeros((12, K + 1)); Shi = np.zeros((12, K + 1)); W = np.zeros((2, 7, K + 1))
    Tlo = np.zeros((12, 2)); Thi = np.zeros((12, 2)); W1 = np.zeros((2, 7, 2))
    if not taylor(Xlo, Xhi, K, Slo, Shi, W): return 1
    # a priori box
    Blo = np.empty(12); Bhi = np.empty(12)
    for n in range(12):
        a, b = imul(Slo[n, 1], Shi[n, 1], 0.0, h)
        a, b = iadd(Xlo[n], Xhi[n], a, b)
        r = 0.1 * (b - a) + 1e-13
        Blo[n] = a - r; Bhi[n] = b + r
    ok = False
    for it in range(30):
        if not taylor(Blo, Bhi, 1, Tlo, Thi, W1): return 2
        ok = True
        for n in range(12):
            a, b = imul(Tlo[n, 1], Thi[n, 1], 0.0, h)
            a, b = iadd(Xlo[n], Xhi[n], a, b)
            if a < Blo[n] or b > Bhi[n]:
                ok = False
                r = 0.2 * (b - a) + 1e-13
                Blo[n] = min(Blo[n], a) - r; Bhi[n] = max(Bhi[n], b) + r
        if ok: break
    if not ok: return 3
    Rlo = np.zeros((12, K + 1)); Rhi = np.zeros((12, K + 1))
    if not taylor(Blo, Bhi, K, Rlo, Rhi, W): return 4
    for n in range(12):
        lo = Rlo[n, K]; hi = Rhi[n, K]                 # Horner, remainder coefficient first
        for k in range(K - 1, -1, -1):
            lo, hi = imul(lo, hi, h, h)
            lo, hi = iadd(lo, hi, Slo[n, k], Shi[n, k])
        Ylo[n] = lo; Yhi[n] = hi
    return 0

@njit(cache=True)
def flow(Xlo, Xhi, h, K, nsteps, wmax):
    """Validated integration; stops when the largest width exceeds wmax. Returns (steps done, code)."""
    Ylo = np.empty(12); Yhi = np.empty(12)
    for s in range(nsteps):
        code = step(Xlo, Xhi, h, K, Ylo, Yhi)
        if code != 0: return s, code
        w = 0.0
        for n in range(12):
            Xlo[n] = Ylo[n]; Xhi[n] = Yhi[n]
            if Yhi[n] - Ylo[n] > w: w = Yhi[n] - Ylo[n]
        if w > wmax: return s + 1, -1
    return nsteps, 0
