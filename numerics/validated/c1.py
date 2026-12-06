"""Validated C^1 integrator and Lohner set propagation for the zero-energy problem of three equal masses.

Physical variables with the centre of mass eliminated (q3 = -q1 - q2, p3 = -p1 - p2), G = m = 1:
    y = (q1x, q1y, q2x, q2y, p1x, p1y, p2x, p2y),      I = |q1|^2 + |q2|^2 + |q3|^2,
    q_i' = I^(3/4) p_i,      p_i' = I^(3/4) a_i(q),      a_i = sum_j (q_j - q_i) / |q_j - q_i|^3 .
The time is McGehee's (d tau = r^(-3/2) dt, r = sqrt I). In these variables the scaling, the rotation and
the energy are exact symmetries or first integrals, so the only expanding directions are the dynamical ones.

Everything is interval arithmetic with outward rounding (see ivl.py). A "jet" is a value together with its
ND partial derivatives with respect to the initial condition; the Taylor coefficients in time are computed
by automatic differentiation on jets, which gives enclosures of the flow and of its derivative.
Series layout (index: meaning): 0-7 state; 8-13 d12, d13, d23 (x, y); 14-16 squared distances;
17-19 their powers -3/2; 20 I; 21 I^(3/4); 22-25 a1, a2.
"""
import numpy as np
from numba import njit
from ivl import dn, up, iadd, isub, imul, iinv
from dd import qstep, dadd
from sj import is_structured, sprod_acc

NS = 26

@njit(cache=True)
def conv(Slo, Shi, ia, ib, k, ND, tlo, thi):
    for d in range(ND + 1):
        tlo[d] = 0.0; thi[d] = 0.0
    if is_structured(ND):
        for j in range(k + 1):
            sprod_acc(Slo[ia, j], Shi[ia, j], Slo[ib, k - j], Shi[ib, k - j], ND + 1, tlo, thi, 1.0)
        return
    for j in range(k + 1):
        a0 = Slo[ia, j, 0]; a1 = Shi[ia, j, 0]; b0 = Slo[ib, k - j, 0]; b1 = Shi[ib, k - j, 0]
        x, y = imul(a0, a1, b0, b1)
        tlo[0], thi[0] = iadd(tlo[0], thi[0], x, y)
        for d in range(1, ND + 1):
            x, y = imul(Slo[ia, j, d], Shi[ia, j, d], b0, b1)
            tlo[d], thi[d] = iadd(tlo[d], thi[d], x, y)
            x, y = imul(a0, a1, Slo[ib, k - j, d], Shi[ib, k - j, d])
            tlo[d], thi[d] = iadd(tlo[d], thi[d], x, y)

@njit(cache=True)
def power_series(Slo, Shi, isrc, idst, k, ND, alpha, invlo, invhi, tlo, thi):
    """coefficient k of (series isrc)^alpha into series idst; alpha is -1.5 or 0.75.
    invlo, invhi: jet of 1/s_0, filled at k = 0."""
    if k == 0:
        s0 = Slo[isrc, 0, 0]; s1 = Shi[isrc, 0, 0]
        if s0 <= 0.0: return False
        r0 = dn(np.sqrt(s0)); r1 = up(np.sqrt(s1))
        i0, i1 = iinv(s0, s1)
        if alpha < 0.0:
            a, b = imul(s0, s1, r0, r1); v0, v1 = iinv(a, b)          # s^(-3/2)
        else:
            rr0 = dn(np.sqrt(r0)); rr1 = up(np.sqrt(r1)); v0, v1 = imul(r0, r1, rr0, rr1)   # s^(3/4)
        Slo[idst, 0, 0] = v0; Shi[idst, 0, 0] = v1
        f0, f1 = imul(v0, v1, i0, i1); f0, f1 = imul(f0, f1, alpha, alpha)                # alpha s^(alpha-1)
        invlo[0] = i0; invhi[0] = i1
        g0, g1 = imul(i0, i1, i0, i1)
        for d in range(1, ND + 1):
            Slo[idst, 0, d], Shi[idst, 0, d] = imul(f0, f1, Slo[isrc, 0, d], Shi[isrc, 0, d])
            a, b = imul(g0, g1, Slo[isrc, 0, d], Shi[isrc, 0, d])
            invlo[d] = -b; invhi[d] = -a
        return True
    for d in range(ND + 1):
        tlo[d] = 0.0; thi[d] = 0.0
    for j in range(1, k + 1):
        c = (alpha + 1.0) * j - k
        a0 = Slo[isrc, j, 0]; a1 = Shi[isrc, j, 0]; b0 = Slo[idst, k - j, 0]; b1 = Shi[idst, k - j, 0]
        x, y = imul(a0, a1, b0, b1); x, y = imul(x, y, c, c)
        tlo[0], thi[0] = iadd(tlo[0], thi[0], x, y)
        for d in range(1, ND + 1):
            x, y = imul(Slo[isrc, j, d], Shi[isrc, j, d], b0, b1); x, y = imul(x, y, c, c)
            tlo[d], thi[d] = iadd(tlo[d], thi[d], x, y)
            x, y = imul(a0, a1, Slo[idst, k - j, d], Shi[idst, k - j, d]); x, y = imul(x, y, c, c)
            tlo[d], thi[d] = iadd(tlo[d], thi[d], x, y)
    k0, k1 = iinv(float(k), float(k))
    # multiply the jet t by the jet inv, divide by k
    n0 = tlo[0]; n1 = thi[0]
    for d in range(ND, 0, -1):
        x, y = imul(tlo[d], thi[d], invlo[0], invhi[0])
        a, b = imul(n0, n1, invlo[d], invhi[d])
        x, y = iadd(x, y, a, b)
        Slo[idst, k, d], Shi[idst, k, d] = imul(x, y, k0, k1)
    x, y = imul(n0, n1, invlo[0], invhi[0])
    Slo[idst, k, 0], Shi[idst, k, 0] = imul(x, y, k0, k1)
    return True

@njit(cache=True)
def taylor_jets(Slo, Shi, K, ND):
    """Slo, Shi: (NS, K+1, ND+1) with the state jets filled at order 0. Fills orders 1..K of the state."""
    tlo = np.zeros(ND + 1); thi = np.zeros(ND + 1); ulo = np.zeros(ND + 1); uhi = np.zeros(ND + 1)
    inv = np.zeros((2, 4, ND + 1))
    for k in range(K):
        for d in range(ND + 1):
            for c in range(2):
                q1l = Slo[c, k, d]; q1h = Shi[c, k, d]; q2l = Slo[2 + c, k, d]; q2h = Shi[2 + c, k, d]
                Slo[8 + c, k, d], Shi[8 + c, k, d] = isub(q2l, q2h, q1l, q1h)                  # d12 = q2 - q1
                a, b = imul(q1l, q1h, 2.0, 2.0); a, b = iadd(a, b, q2l, q2h)
                Slo[10 + c, k, d] = -b; Shi[10 + c, k, d] = -a                                 # d13 = -2 q1 - q2
                a, b = imul(q2l, q2h, 2.0, 2.0); a, b = iadd(a, b, q1l, q1h)
                Slo[12 + c, k, d] = -b; Shi[12 + c, k, d] = -a                                 # d23 = -q1 - 2 q2
        for p in range(3):
            conv(Slo, Shi, 8 + 2 * p, 8 + 2 * p, k, ND, tlo, thi)
            conv(Slo, Shi, 9 + 2 * p, 9 + 2 * p, k, ND, ulo, uhi)
            for d in range(ND + 1):
                Slo[14 + p, k, d], Shi[14 + p, k, d] = iadd(tlo[d], thi[d], ulo[d], uhi[d])
            if k == 0 and Slo[14 + p, 0, 0] < 0.0: Slo[14 + p, 0, 0] = 0.0
            if not power_series(Slo, Shi, 14 + p, 17 + p, k, ND, -1.5, inv[0, p], inv[1, p], tlo, thi): return False
        # I = 2 (|q1|^2 + |q2|^2 + q1.q2)
        for d in range(ND + 1):
            Slo[20, k, d] = 0.0; Shi[20, k, d] = 0.0
        for (ia, ib) in ((0, 0), (1, 1), (2, 2), (3, 3), (0, 2), (1, 3)):
            conv(Slo, Shi, ia, ib, k, ND, tlo, thi)
            for d in range(ND + 1):
                a, b = imul(tlo[d], thi[d], 2.0, 2.0)
                Slo[20, k, d], Shi[20, k, d] = iadd(Slo[20, k, d], Shi[20, k, d], a, b)
        if k == 0 and Slo[20, 0, 0] < 0.0: Slo[20, 0, 0] = 0.0
        if not power_series(Slo, Shi, 20, 21, k, ND, 0.75, inv[0, 3], inv[1, 3], tlo, thi): return False
        # a1 = d12 u12 + d13 u13,  a2 = -d12 u12 + d23 u23
        for c in range(2):
            conv(Slo, Shi, 8 + c, 17, k, ND, tlo, thi)
            conv(Slo, Shi, 10 + c, 18, k, ND, ulo, uhi)
            for d in range(ND + 1):
                Slo[22 + c, k, d], Shi[22 + c, k, d] = iadd(tlo[d], thi[d], ulo[d], uhi[d])
            conv(Slo, Shi, 12 + c, 19, k, ND, ulo, uhi)
            for d in range(ND + 1):
                Slo[24 + c, k, d], Shi[24 + c, k, d] = isub(ulo[d], uhi[d], tlo[d], thi[d])
        f0, f1 = iinv(float(k + 1), float(k + 1))
        for n in range(4):
            conv(Slo, Shi, 21, 4 + n, k, ND, tlo, thi)
            for d in range(ND + 1):
                Slo[n, k + 1, d], Shi[n, k + 1, d] = imul(tlo[d], thi[d], f0, f1)
            conv(Slo, Shi, 21, 22 + n, k, ND, tlo, thi)
            for d in range(ND + 1):
                Slo[4 + n, k + 1, d], Shi[4 + n, k + 1, d] = imul(tlo[d], thi[d], f0, f1)
    return True

@njit(cache=True)
def step(Xlo, Xhi, h, K, ND, Ylo, Yhi, Alo, Ahi, Blo, Bhi):
    """Validated step. Y: enclosure of the flow of the box X at time h. If ND = 8, A (8, 8): enclosure of the
    derivative of the time-h map over X. B: enclosure of the solutions for all times in [0, h].
    Returns 0 on success."""
    Slo = np.zeros((NS, K + 1, ND + 1)); Shi = np.zeros((NS, K + 1, ND + 1))
    for n in range(8):
        Slo[n, 0, 0] = Xlo[n]; Shi[n, 0, 0] = Xhi[n]
        if ND > 0:
            Slo[n, 0, 1 + n] = 1.0; Shi[n, 0, 1 + n] = 1.0
    if not taylor_jets(Slo, Shi, K, ND): return 1
    # a priori enclosure of the state and of the derivative
    Tlo = np.zeros((NS, 2, ND + 1)); Thi = np.zeros((NS, 2, ND + 1))
    Wlo = np.zeros((8, ND + 1)); Whi = np.zeros((8, ND + 1))
    for n in range(8):
        a, b = imul(Slo[n, 1, 0], Shi[n, 1, 0], 0.0, h)
        a, b = iadd(Xlo[n], Xhi[n], a, b)
        r = 0.1 * (b - a) + 1e-14 * (abs(a) + abs(b)) + 1e-300
        Blo[n] = a - r; Bhi[n] = b + r
        for d in range(1, ND + 1):
            a, b = imul(Slo[n, 1, d], Shi[n, 1, d], 0.0, h)
            if d == 1 + n: a, b = iadd(a, b, 1.0, 1.0)
            r = 0.5 * (b - a) + 1e-12
            Wlo[n, d] = a - r; Whi[n, d] = b + r
    ok = False
    for it in range(40):
        for n in range(8):
            Tlo[n, 0, 0] = Blo[n]; Thi[n, 0, 0] = Bhi[n]
            for d in range(1, ND + 1):
                Tlo[n, 0, d] = Wlo[n, d]; Thi[n, 0, d] = Whi[n, d]
        if not taylor_jets(Tlo, Thi, 1, ND): return 2
        ok = True
        for n in range(8):
            a, b = imul(Tlo[n, 1, 0], Thi[n, 1, 0], 0.0, h)
            a, b = iadd(Xlo[n], Xhi[n], a, b)
            if a < Blo[n] or b > Bhi[n]:
                ok = False
                r = 0.2 * (b - a) + 1e-14 * (abs(a) + abs(b))
                Blo[n] = min(Blo[n], a) - r; Bhi[n] = max(Bhi[n], b) + r
            for d in range(1, ND + 1):
                a, b = imul(Tlo[n, 1, d], Thi[n, 1, d], 0.0, h)
                if d == 1 + n: a, b = iadd(a, b, 1.0, 1.0)
                if a < Wlo[n, d] or b > Whi[n, d]:
                    ok = False
                    r = 0.2 * (b - a) + 1e-13
                    Wlo[n, d] = min(Wlo[n, d], a) - r; Whi[n, d] = max(Whi[n, d], b) + r
        if ok: break
    if not ok: return 3
    Rlo = np.zeros((NS, K + 1, ND + 1)); Rhi = np.zeros((NS, K + 1, ND + 1))
    for n in range(8):
        Rlo[n, 0, 0] = Blo[n]; Rhi[n, 0, 0] = Bhi[n]
        for d in range(1, ND + 1):
            Rlo[n, 0, d] = Wlo[n, d]; Rhi[n, 0, d] = Whi[n, d]
    if not taylor_jets(Rlo, Rhi, K, ND): return 4
    for n in range(8):
        for d in range(ND + 1):
            lo = Rlo[n, K, d]; hi = Rhi[n, K, d]
            for k in range(K - 1, -1, -1):
                lo, hi = imul(lo, hi, h, h)
                lo, hi = iadd(lo, hi, Slo[n, k, d], Shi[n, k, d])
            if d == 0:
                Ylo[n] = lo; Yhi[n] = hi
            else:
                Alo[n, d - 1] = lo; Ahi[n, d - 1] = hi
    return 0

# ---------- interval linear algebra ----------
@njit(cache=True)
def matvec(Mlo, Mhi, vlo, vhi, olo, ohi):
    for i in range(Mlo.shape[0]):
        lo = 0.0; hi = 0.0
        for j in range(Mlo.shape[1]):
            a, b = imul(Mlo[i, j], Mhi[i, j], vlo[j], vhi[j])
            lo, hi = iadd(lo, hi, a, b)
        olo[i] = lo; ohi[i] = hi

@njit(cache=True)
def matmat(Alo, Ahi, Blo, Bhi, Clo, Chi):
    for i in range(Alo.shape[0]):
        for j in range(Blo.shape[1]):
            lo = 0.0; hi = 0.0
            for k in range(Alo.shape[1]):
                a, b = imul(Alo[i, k], Ahi[i, k], Blo[k, j], Bhi[k, j])
                lo, hi = iadd(lo, hi, a, b)
            Clo[i, j] = lo; Chi[i, j] = hi

@njit(cache=True)
def hull(c, C, r0lo, r0hi, B, rlo, rhi, Xlo, Xhi):
    """interval hull of c + C r0 + B r"""
    n0 = C.shape[1]
    for i in range(8):
        lo = c[i]; hi = c[i]
        for j in range(n0):
            a, b = imul(C[i, j], C[i, j], r0lo[j], r0hi[j]); lo, hi = iadd(lo, hi, a, b)
        for j in range(8):
            a, b = imul(B[i, j], B[i, j], rlo[j], rhi[j]); lo, hi = iadd(lo, hi, a, b)
        Xlo[i] = lo; Xhi[i] = hi

@njit(cache=True)
def lohner_step(c, C, r0lo, r0hi, B, rlo, rhi, h, K, Xlo, Xhi, Tlo, Thi):
    """One step of Lohner's algorithm for the set c + C r0 + B r (c, C, B floating point, r0, r intervals).
    Updates c, C, B, r in place. X: hull of the set before the step; T: enclosure of the whole tube over
    the step. Returns 0 on success."""
    n0 = C.shape[1]
    hull(c, C, r0lo, r0hi, B, rlo, rhi, Xlo, Xhi)
    Ylo = np.zeros(8); Yhi = np.zeros(8); Alo = np.zeros((8, 8)); Ahi = np.zeros((8, 8))
    code = step(Xlo, Xhi, h, K, 8, Ylo, Yhi, Alo, Ahi, Tlo, Thi)
    if code != 0: return code
    zlo = np.zeros(8); zhi = np.zeros(8); dA = np.zeros((1, 1)); dB = np.zeros(8); dC = np.zeros(8)
    code = step(c.copy(), c.copy(), h, K, 0, zlo, zhi, dA, dA, dB, dC)
    if code != 0: return 10 + code
    cn = np.empty(8); elo = np.empty(8); ehi = np.empty(8)
    for i in range(8):
        cn[i] = 0.5 * (zlo[i] + zhi[i])
        elo[i] = dn(zlo[i] - cn[i]); ehi[i] = up(zhi[i] - cn[i])
    # A C, its midpoint, and the defect applied to r0
    AClo = np.zeros((8, n0)); AChi = np.zeros((8, n0))
    matmat(Alo, Ahi, C, C, AClo, AChi)
    Cn = np.empty((8, n0))
    for i in range(8):
        for j in range(n0):
            Cn[i, j] = 0.5 * (AClo[i, j] + AChi[i, j])
            a, b = isub(AClo[i, j], AChi[i, j], Cn[i, j], Cn[i, j])
            a, b = imul(a, b, r0lo[j], r0hi[j])
            elo[i], ehi[i] = iadd(elo[i], ehi[i], a, b)
    ABlo = np.zeros((8, 8)); ABhi = np.zeros((8, 8))
    matmat(Alo, Ahi, B, B, ABlo, ABhi)
    # new frame: QR of the midpoint of A B, columns weighted by the size of r
    M = np.empty((8, 8))
    for j in range(8):
        wj = max(abs(rlo[j]), abs(rhi[j])) + 1e-300
        for i in range(8):
            M[i, j] = 0.5 * (ABlo[i, j] + ABhi[i, j]) * wj
    Qm, Rm = np.linalg.qr(M)
    # rigorous inverse of Qm: (Q^T Q)^(-1) Q^T with Q^T Q = I + F
    QT = Qm.T.copy()
    Glo = np.zeros((8, 8)); Ghi = np.zeros((8, 8))
    matmat(QT, QT, Qm, Qm, Glo, Ghi)
    g = 0.0
    for i in range(8):
        s = 0.0
        for j in range(8):
            e = 1.0 if i == j else 0.0
            s = up(s + max(abs(dn(Glo[i, j] - e)), abs(up(Ghi[i, j] - e))))
        if s > g: g = s
    if g > 0.25: return 20
    gam = up(g / dn(1.0 - g))
    Ilo = np.zeros((8, 8)); Ihi = np.zeros((8, 8))
    for i in range(8):
        for j in range(8):
            e = 1.0 if i == j else 0.0
            Ilo[i, j] = e - gam; Ihi[i, j] = e + gam
    Qilo = np.zeros((8, 8)); Qihi = np.zeros((8, 8))
    matmat(Ilo, Ihi, QT, QT, Qilo, Qihi)
    Mlo = np.zeros((8, 8)); Mhi = np.zeros((8, 8))
    matmat(Qilo, Qihi, ABlo, ABhi, Mlo, Mhi)
    r1lo = np.zeros(8); r1hi = np.zeros(8); r2lo = np.zeros(8); r2hi = np.zeros(8)
    matvec(Mlo, Mhi, rlo, rhi, r1lo, r1hi)
    matvec(Qilo, Qihi, elo, ehi, r2lo, r2hi)
    for i in range(8):
        c[i] = cn[i]
        rlo[i], rhi[i] = iadd(r1lo[i], r1hi[i], r2lo[i], r2hi[i])
        for j in range(n0): C[i, j] = Cn[i, j]
        for j in range(8): B[i, j] = Qm[i, j]
    return 0

@njit(cache=True)
def energy_grad(Xlo, Xhi, Glo, Ghi):
    """Interval enclosure over the box X of the energy H = |p1|^2 + |p2|^2 + p1.p2 - 1/d12 - 1/d13 - 1/d23
    (returned) and of its gradient (G)."""
    dlo = np.zeros((3, 2)); dhi = np.zeros((3, 2)); ulo = np.zeros(3); uhi = np.zeros(3)
    U0 = 0.0; U1 = 0.0
    for c in range(2):
        dlo[0, c], dhi[0, c] = isub(Xlo[2 + c], Xhi[2 + c], Xlo[c], Xhi[c])
        a, b = imul(Xlo[c], Xhi[c], 2.0, 2.0); a, b = iadd(a, b, Xlo[2 + c], Xhi[2 + c]); dlo[1, c] = -b; dhi[1, c] = -a
        a, b = imul(Xlo[2 + c], Xhi[2 + c], 2.0, 2.0); a, b = iadd(a, b, Xlo[c], Xhi[c]); dlo[2, c] = -b; dhi[2, c] = -a
    for p in range(3):
        a, b = imul(dlo[p, 0], dhi[p, 0], dlo[p, 0], dhi[p, 0]); a = max(a, 0.0)
        e, f = imul(dlo[p, 1], dhi[p, 1], dlo[p, 1], dhi[p, 1]); e = max(e, 0.0)
        s0, s1 = iadd(a, b, e, f)
        r0 = dn(np.sqrt(s0)); r1 = up(np.sqrt(s1))
        i0, i1 = iinv(r0, r1)                       # 1/d
        U0, U1 = iadd(U0, U1, i0, i1)
        a, b = imul(s0, s1, r0, r1); ulo[p], uhi[p] = iinv(a, b)
    K0 = 0.0; K1 = 0.0
    for c in range(2):
        a, b = imul(Xlo[4 + c], Xhi[4 + c], Xlo[4 + c], Xhi[4 + c]); a = max(a, 0.0); K0, K1 = iadd(K0, K1, a, b)
        a, b = imul(Xlo[6 + c], Xhi[6 + c], Xlo[6 + c], Xhi[6 + c]); a = max(a, 0.0); K0, K1 = iadd(K0, K1, a, b)
        a, b = imul(Xlo[4 + c], Xhi[4 + c], Xlo[6 + c], Xhi[6 + c]); K0, K1 = iadd(K0, K1, a, b)
        # dU/dq1 = u12 d12 + 2 u13 d13 + u23 d23 ; dU/dq2 = -u12 d12 + u13 d13 + 2 u23 d23
        t0, t1 = imul(ulo[0], uhi[0], dlo[0, c], dhi[0, c])
        v0, v1 = imul(ulo[1], uhi[1], dlo[1, c], dhi[1, c])
        w0, w1 = imul(ulo[2], uhi[2], dlo[2, c], dhi[2, c])
        a, b = imul(v0, v1, 2.0, 2.0); a, b = iadd(a, b, t0, t1); a, b = iadd(a, b, w0, w1)
        Glo[c] = -b; Ghi[c] = -a
        a, b = imul(w0, w1, 2.0, 2.0); a, b = iadd(a, b, v0, v1); a, b = isub(a, b, t0, t1)
        Glo[2 + c] = -b; Ghi[2 + c] = -a
        a, b = imul(Xlo[4 + c], Xhi[4 + c], 2.0, 2.0); Glo[4 + c], Ghi[4 + c] = iadd(a, b, Xlo[6 + c], Xhi[6 + c])
        a, b = imul(Xlo[6 + c], Xhi[6 + c], 2.0, 2.0); Glo[6 + c], Ghi[6 + c] = iadd(a, b, Xlo[4 + c], Xhi[4 + c])
    return isub(K0, K1, U0, U1)

@njit(cache=True)
def energy_contract(c, C, r0lo, r0hi, B, rlo, rhi, Hlo, Hhi, Xlo, Xhi):
    """All points x of the set have energy in [Hlo, Hhi], and H(x) = H(centre) + grad H(xi).(x - centre) for
    some xi in the hull; the centre is on the exact orbit of the initial centre, whose energy interval is
    passed in as part of [Hlo, Hhi] by the caller (see propagate_e). Tightens every coefficient r[j] for
    which the constraint gives a narrower interval. Returns True if something was tightened."""
    Glo = np.zeros(8); Ghi = np.zeros(8)
    hull(c, C, r0lo, r0hi, B, rlo, rhi, Xlo, Xhi)
    for i in range(8):
        Xlo[i] = dn(Xlo[i]); Xhi[i] = up(Xhi[i])
    energy_grad(Xlo, Xhi, Glo, Ghi)
    s0 = Hlo; s1 = Hhi
    for j in range(C.shape[1]):
        g0 = 0.0; g1 = 0.0
        for i in range(8):
            a, b = imul(Glo[i], Ghi[i], C[i, j], C[i, j]); g0, g1 = iadd(g0, g1, a, b)
        a, b = imul(g0, g1, r0lo[j], r0hi[j]); s0, s1 = isub(s0, s1, a, b)
    glo = np.zeros(8); ghi = np.zeros(8); tlo = np.zeros(8); thi = np.zeros(8)
    for j in range(8):
        g0 = 0.0; g1 = 0.0
        for i in range(8):
            a, b = imul(Glo[i], Ghi[i], B[i, j], B[i, j]); g0, g1 = iadd(g0, g1, a, b)
        glo[j] = g0; ghi[j] = g1
        tlo[j], thi[j] = imul(g0, g1, rlo[j], rhi[j])
    tight = False
    for j in range(8):
        if glo[j] <= 0.0 and ghi[j] >= 0.0: continue
        a0 = s0; a1 = s1
        for i in range(8):
            if i != j: a0, a1 = isub(a0, a1, tlo[i], thi[i])
        if glo[j] > 0.0: i0, i1 = iinv(glo[j], ghi[j])
        else:
            i1, i0 = iinv(-ghi[j], -glo[j]); i0 = -i0; i1 = -i1
        a, b = imul(a0, a1, i0, i1)
        if a > rlo[j] or b < rhi[j]:
            if a > rlo[j]: rlo[j] = min(a, rhi[j])
            if b < rhi[j]: rhi[j] = max(b, rlo[j])
            tlo[j], thi[j] = imul(glo[j], ghi[j], rlo[j], rhi[j]); tight = True
    return tight

@njit(cache=True)
def lohner_step_dd(c, cl, C, r0lo, r0hi, B, rlo, rhi, h, K, Kc, Xlo, Xhi, Tlo, Thi):
    """The same with the centre kept in double-double precision (c + cl) and advanced by dd.qstep, so that
    the rounding of the centre orbit does not enter the error part r.
    One step of Lohner's algorithm for the set c + C r0 + B r (C, B floating point, r0, r intervals).
    Updates c, C, B, r in place. X: hull of the set before the step; T: enclosure of the whole tube over
    the step. Returns 0 on success."""
    n0 = C.shape[1]
    hull(c, C, r0lo, r0hi, B, rlo, rhi, Xlo, Xhi)
    for i in range(8):                                  # the centre is c + cl with |cl| <= ulp(c)/2
        Xlo[i] = dn(Xlo[i]); Xhi[i] = up(Xhi[i])
    Ylo = np.zeros(8); Yhi = np.zeros(8); Alo = np.zeros((8, 8)); Ahi = np.zeros((8, 8))
    code = step(Xlo, Xhi, h, K, 8, Ylo, Yhi, Alo, Ahi, Tlo, Thi)
    if code != 0: return code
    Z = np.zeros((8, 4))
    code = qstep(c, cl, h, Kc, Z)
    if code != 0: return 10 + code
    cn = np.empty(8); cnl = np.empty(8); elo = np.empty(8); ehi = np.empty(8)
    for i in range(8):
        mh, ml = dadd(0.5 * Z[i, 0], 0.5 * Z[i, 1], 0.5 * Z[i, 2], 0.5 * Z[i, 3])
        cn[i] = mh; cnl[i] = ml
        dh, dl = dadd(Z[i, 0], Z[i, 1], -mh, -ml); elo[i] = dn(dn(dh + dl))
        dh, dl = dadd(Z[i, 2], Z[i, 3], -mh, -ml); ehi[i] = up(up(dh + dl))
    # A C, its midpoint, and the defect applied to r0
    AClo = np.zeros((8, n0)); AChi = np.zeros((8, n0))
    matmat(Alo, Ahi, C, C, AClo, AChi)
    Cn = np.empty((8, n0))
    for i in range(8):
        for j in range(n0):
            Cn[i, j] = 0.5 * (AClo[i, j] + AChi[i, j])
            a, b = isub(AClo[i, j], AChi[i, j], Cn[i, j], Cn[i, j])
            a, b = imul(a, b, r0lo[j], r0hi[j])
            elo[i], ehi[i] = iadd(elo[i], ehi[i], a, b)
    ABlo = np.zeros((8, 8)); ABhi = np.zeros((8, 8))
    matmat(Alo, Ahi, B, B, ABlo, ABhi)
    # new frame: QR of the midpoint of A B, columns weighted by the size of r
    M = np.empty((8, 8))
    for j in range(8):
        wj = max(abs(rlo[j]), abs(rhi[j])) + 1e-300
        for i in range(8):
            M[i, j] = 0.5 * (ABlo[i, j] + ABhi[i, j]) * wj
    Qm, Rm = np.linalg.qr(M)
    # rigorous inverse of Qm: (Q^T Q)^(-1) Q^T with Q^T Q = I + F
    QT = Qm.T.copy()
    Glo = np.zeros((8, 8)); Ghi = np.zeros((8, 8))
    matmat(QT, QT, Qm, Qm, Glo, Ghi)
    g = 0.0
    for i in range(8):
        s = 0.0
        for j in range(8):
            e = 1.0 if i == j else 0.0
            s = up(s + max(abs(dn(Glo[i, j] - e)), abs(up(Ghi[i, j] - e))))
        if s > g: g = s
    if g > 0.25: return 20
    gam = up(g / dn(1.0 - g))
    Ilo = np.zeros((8, 8)); Ihi = np.zeros((8, 8))
    for i in range(8):
        for j in range(8):
            e = 1.0 if i == j else 0.0
            Ilo[i, j] = e - gam; Ihi[i, j] = e + gam
    Qilo = np.zeros((8, 8)); Qihi = np.zeros((8, 8))
    matmat(Ilo, Ihi, QT, QT, Qilo, Qihi)
    Mlo = np.zeros((8, 8)); Mhi = np.zeros((8, 8))
    matmat(Qilo, Qihi, ABlo, ABhi, Mlo, Mhi)
    r1lo = np.zeros(8); r1hi = np.zeros(8); r2lo = np.zeros(8); r2hi = np.zeros(8)
    matvec(Mlo, Mhi, rlo, rhi, r1lo, r1hi)
    matvec(Qilo, Qihi, elo, ehi, r2lo, r2hi)
    for i in range(8):
        c[i] = cn[i]; cl[i] = cnl[i]
        rlo[i], rhi[i] = iadd(r1lo[i], r1hi[i], r2lo[i], r2hi[i])
        for j in range(n0): C[i, j] = Cn[i, j]
        for j in range(8): B[i, j] = Qm[i, j]
    return 0

@njit(cache=True)
def rescale(c, C, B):
    """Exact scaling symmetry q -> 4^k q, p -> 2^(-k) p (powers of two, no rounding), chosen so that the
    moment of inertia of the centre is of order one. The coefficients r0, r are unchanged."""
    I = 2.0 * (c[0] ** 2 + c[1] ** 2 + c[2] ** 2 + c[3] ** 2 + c[0] * c[2] + c[1] * c[3])
    k = int(np.round(-0.25 * np.log2(I)))
    if k == 0: return 0
    sq = 4.0 ** k; sp = 2.0 ** (-k)
    for i in range(4):
        c[i] *= sq; c[4 + i] *= sp
        for j in range(C.shape[1]):
            C[i, j] *= sq; C[4 + i, j] *= sp
        for j in range(8):
            B[i, j] *= sq; B[4 + i, j] *= sp
    return k

@njit(cache=True)
def suggest_h(c, K, tol, hmax):
    """Step size from the size of the last Taylor coefficients at the centre. This is a heuristic choice of h;
    it does not affect validity, because each step is checked by the step itself."""
    Slo = np.zeros((NS, K + 1, 1)); Shi = np.zeros((NS, K + 1, 1))
    for n in range(8):
        Slo[n, 0, 0] = c[n]; Shi[n, 0, 0] = c[n]
    if not taylor_jets(Slo, Shi, K, 0): return hmax * 1e-3
    sq = 0.0; sp = 0.0
    for n in range(4):
        sq = max(sq, abs(c[n])); sp = max(sp, abs(c[4 + n]))
    h = hmax
    for n in range(8):
        sc = sq if n < 4 else sp
        for k in (K - 1, K):
            a = max(abs(Slo[n, k, 0]), abs(Shi[n, k, 0]))
            if a > 0.0:
                h = min(h, 0.5 * (tol * sc / a) ** (1.0 / k))
    return h

@njit(cache=True)
def propagate(c, C, r0lo, r0hi, B, rlo, rhi, T, hmax, K, Xlo, Xhi):
    """Lohner propagation over the time T with adaptive steps (halved when the a priori enclosure fails)
    and exact rescaling. Returns (status, time reached, number of steps). X: hull at the end."""
    Tlo = np.zeros(8); Thi = np.zeros(8)
    tau = 0.0; h = hmax; good = 0; nst = 0
    while tau < T:
        hs = suggest_h(c, K, 1e-18, hmax)
        hh = min(min(h, hs), T - tau)
        code = lohner_step(c, C, r0lo, r0hi, B, rlo, rhi, hh, K, Xlo, Xhi, Tlo, Thi)
        if code == 3 or code == 13 or code == 2 or code == 12 or code == 4 or code == 14:
            h = 0.5 * hh; good = 0
            if h < 1e-6: return code, tau, nst
            continue
        if code != 0: return code, tau, nst
        tau += hh; nst += 1; good += 1
        if good >= 10 and h < hmax:
            h = min(hmax, 2.0 * h); good = 0
        if nst % 20 == 0: rescale(c, C, B)
    hull(c, C, r0lo, r0hi, B, rlo, rhi, Xlo, Xhi)
    return 0, tau, nst

@njit(cache=True)
def propagate_dd(c, cl, C, r0lo, r0hi, B, rlo, rhi, T, hmax, K, Kc, Xlo, Xhi):
    """propagate() with a double-double centre."""
    Tlo = np.zeros(8); Thi = np.zeros(8)
    tau = 0.0; h = hmax; good = 0; nst = 0
    while tau < T:
        hs = suggest_h(c, K, 1e-18, hmax)
        hh = min(min(h, hs), T - tau)
        code = lohner_step_dd(c, cl, C, r0lo, r0hi, B, rlo, rhi, hh, K, Kc, Xlo, Xhi, Tlo, Thi)
        if code == 3 or code == 13 or code == 2 or code == 12 or code == 4 or code == 14:
            h = 0.5 * hh; good = 0
            if h < 1e-6: return code, tau, nst
            continue
        if code != 0: return code, tau, nst
        tau += hh; nst += 1; good += 1
        if good >= 10 and h < hmax:
            h = min(hmax, 2.0 * h); good = 0
        if nst % 20 == 0:
            k = rescale(c, C, B)
            if k != 0:
                sq = 4.0 ** k; sp = 2.0 ** (-k)
                for i in range(4):
                    cl[i] *= sq; cl[4 + i] *= sp
    hull(c, C, r0lo, r0hi, B, rlo, rhi, Xlo, Xhi)
    for i in range(8):
        Xlo[i] = dn(Xlo[i]); Xhi[i] = up(Xhi[i])
    return 0, tau, nst

@njit(cache=True)
def propagate_e(c, cl, C, r0lo, r0hi, B, rlo, rhi, H, T, hmax, K, Kc, Xlo, Xhi):
    """propagate_dd() for a set all of whose points have energy in the interval H = [H[0], H[1]] (an array,
    updated by the exact rescaling): after every step the coefficient along the energy gradient is tightened
    by energy_contract. The interval H must contain the energies of all points of the set that the caller
    cares about; points of the initial box with other energies are discarded."""
    Tlo = np.zeros(8); Thi = np.zeros(8)
    tau = 0.0; h = hmax; good = 0; nst = 0
    while tau < T:
        hs = suggest_h(c, K, 1e-18, hmax)
        hh = min(min(h, hs), T - tau)
        code = lohner_step_dd(c, cl, C, r0lo, r0hi, B, rlo, rhi, hh, K, Kc, Xlo, Xhi, Tlo, Thi)
        if code == 3 or code == 13 or code == 2 or code == 12 or code == 4 or code == 14:
            h = 0.5 * hh; good = 0
            if h < 1e-6: return code, tau, nst
            continue
        if code != 0: return code, tau, nst
        tau += hh; nst += 1; good += 1
        energy_contract(c, C, r0lo, r0hi, B, rlo, rhi, H[0], H[1], Xlo, Xhi)
        if good >= 10 and h < hmax:
            h = min(hmax, 2.0 * h); good = 0
        if nst % 20 == 0:
            k = rescale(c, C, B)
            if k != 0:
                sq = 4.0 ** k; sp = 2.0 ** (-k)
                for i in range(4):
                    cl[i] *= sq; cl[4 + i] *= sp
                H[0] *= 4.0 ** (-k); H[1] *= 4.0 ** (-k)
    hull(c, C, r0lo, r0hi, B, rlo, rhi, Xlo, Xhi)
    for i in range(8):
        Xlo[i] = dn(Xlo[i]); Xhi[i] = up(Xhi[i])
    return 0, tau, nst
