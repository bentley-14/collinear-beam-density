"""Reduced equations of the planar three-body problem with equal masses, and their validated C^1 step.

Jacobi vectors as complex numbers: Z1 = (q3 - q1)/sqrt 2, Z2 = sqrt(3/2) q2 (centre of mass at 0), so that
|Z1|^2 + |Z2|^2 = I = r^2. With ' = d/dtau = r^(3/2) d/dt, put
    zeta = Z2 / Z1,      beta_j = Z_j' / Z1      (j = 1, 2),      psi = arg Z1.
These are invariant under scaling and rotation. With lambda_+- = a0 zeta +- b0 (a0 = sqrt(3/2), b0 = 1/sqrt 2),
w_+- = lambda_+- / |lambda_+-|^3, N = 1 + |zeta|^2:
    zeta'   = beta_2 - zeta beta_1
    beta_j' = N^(3/2) F_j + (3/2) v beta_j - beta_j beta_1,      v = (Re beta_1 + Re(conj(zeta) beta_2)) / N
    F_1 = -(b0 + b0 (w_+ - w_-)),      F_2 = -a0 (w_+ + w_-)
    psi'    = Im beta_1
Rest points: Euler E_2 at zeta = 0, beta = (v, 0) with v = +-v_E; Lagrange at zeta = +-i; collisions of body
2 with 1 or 3 at zeta = -+ 1/sqrt 3, of 1 with 3 at infinity. The energy relation (collision manifold) is
    G = (|beta_1|^2 + |beta_2|^2)/2 - N^(3/2) (b0 + 1/|lambda_+| + 1/|lambda_-|) = 0.
State order: x, y (zeta), a, b (beta_1), c, d (beta_2), psi.  Interval arithmetic as in ivl.py; jets as in c1.py.
"""
import numpy as np
from numba import njit
from ivl import dn, up, iadd, isub, imul, iinv
from c1 import conv
from sj import is_structured, sprod_acc, spow

NR = 7
NSR = 42
A0L = np.nextafter(np.sqrt(1.5), 0.0); A0H = np.nextafter(np.sqrt(1.5), 2.0)
B0L = np.nextafter(np.sqrt(0.5), 0.0); B0H = np.nextafter(np.sqrt(0.5), 2.0)

@njit(cache=True)
def gpower(Slo, Shi, isrc, idst, k, ND, alpha, invlo, invhi, tlo, thi):
    """coefficient k of (series isrc)^alpha, alpha in {-1.5, -1.0, -0.75, -0.5, 0.5, 0.75, 1.5}; invlo, invhi:
    jet of 1/s_0."""
    if is_structured(ND):
        NT = ND + 1
        if k == 0:
            return spow(Slo[isrc, 0], Shi[isrc, 0], NT, alpha, Slo[idst, 0], Shi[idst, 0], invlo, invhi)
        for d in range(NT):
            tlo[d] = 0.0; thi[d] = 0.0
        for j in range(1, k + 1):
            c = (alpha + 1.0) * j - k
            if c != 0.0: sprod_acc(Slo[isrc, j], Shi[isrc, j], Slo[idst, k - j], Shi[idst, k - j], NT, tlo, thi, c)
        ulo = np.zeros(NT); uhi = np.zeros(NT)
        sprod_acc(tlo, thi, invlo, invhi, NT, ulo, uhi, 1.0)
        k0, k1 = iinv(float(k), float(k))
        for d in range(NT):
            Slo[idst, k, d], Shi[idst, k, d] = imul(ulo[d], uhi[d], k0, k1)
        return True
    if k == 0:
        s0 = Slo[isrc, 0, 0]; s1 = Shi[isrc, 0, 0]
        if s0 <= 0.0: return False
        i0, i1 = iinv(s0, s1)
        if alpha == -1.0:
            v0 = i0; v1 = i1
        else:
            r0 = dn(np.sqrt(s0)); r1 = up(np.sqrt(s1))
            a = abs(alpha)
            if a == 1.5: v0, v1 = imul(s0, s1, r0, r1)
            elif a == 0.5: v0 = r0; v1 = r1
            elif a == 0.75:
                q0 = dn(np.sqrt(r0)); q1 = up(np.sqrt(r1)); v0, v1 = imul(r0, r1, q0, q1)
            else: return False
            if alpha < 0.0: v0, v1 = iinv(v0, v1)
        Slo[idst, 0, 0] = v0; Shi[idst, 0, 0] = v1
        f0, f1 = imul(v0, v1, i0, i1); f0, f1 = imul(f0, f1, alpha, alpha)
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
        if c == 0.0: continue
        a0 = Slo[isrc, j, 0]; a1 = Shi[isrc, j, 0]; b0 = Slo[idst, k - j, 0]; b1 = Shi[idst, k - j, 0]
        x, y = imul(a0, a1, b0, b1); x, y = imul(x, y, c, c)
        tlo[0], thi[0] = iadd(tlo[0], thi[0], x, y)
        for d in range(1, ND + 1):
            x, y = imul(Slo[isrc, j, d], Shi[isrc, j, d], b0, b1); x, y = imul(x, y, c, c)
            tlo[d], thi[d] = iadd(tlo[d], thi[d], x, y)
            x, y = imul(a0, a1, Slo[idst, k - j, d], Shi[idst, k - j, d]); x, y = imul(x, y, c, c)
            tlo[d], thi[d] = iadd(tlo[d], thi[d], x, y)
    k0, k1 = iinv(float(k), float(k))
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
def put(Slo, Shi, idst, k, ND, tlo, thi):
    for d in range(ND + 1):
        Slo[idst, k, d] = tlo[d]; Shi[idst, k, d] = thi[d]

@njit(cache=True)
def cmul(Slo, Shi, ire1, ire2, k, ND, idst, t1lo, t1hi, t2lo, t2hi):
    """complex product of the series (ire1, ire1+1) and (ire2, ire2+1) at order k into (idst, idst+1)"""
    conv(Slo, Shi, ire1, ire2, k, ND, t1lo, t1hi)
    conv(Slo, Shi, ire1 + 1, ire2 + 1, k, ND, t2lo, t2hi)
    for d in range(ND + 1):
        Slo[idst, k, d], Shi[idst, k, d] = isub(t1lo[d], t1hi[d], t2lo[d], t2hi[d])
    conv(Slo, Shi, ire1, ire2 + 1, k, ND, t1lo, t1hi)
    conv(Slo, Shi, ire1 + 1, ire2, k, ND, t2lo, t2hi)
    for d in range(ND + 1):
        Slo[idst + 1, k, d], Shi[idst + 1, k, d] = iadd(t1lo[d], t1hi[d], t2lo[d], t2hi[d])

@njit(cache=True)
def rtaylor(Slo, Shi, K, ND):
    """Slo, Shi: (NSR, K+1, ND+1), state jets (series 0..6) filled at order 0; fills orders 1..K."""
    t1lo = np.zeros(ND + 1); t1hi = np.zeros(ND + 1); t2lo = np.zeros(ND + 1); t2hi = np.zeros(ND + 1)
    inv = np.zeros((2, 4, ND + 1))
    for k in range(K):
        # N = 1 + x^2 + y^2
        conv(Slo, Shi, 0, 0, k, ND, t1lo, t1hi); conv(Slo, Shi, 1, 1, k, ND, t2lo, t2hi)
        for d in range(ND + 1):
            Slo[7, k, d], Shi[7, k, d] = iadd(t1lo[d], t1hi[d], t2lo[d], t2hi[d])
        if k == 0:
            Slo[7, 0, 0] = max(Slo[7, 0, 0], 0.0)
            Slo[7, 0, 0], Shi[7, 0, 0] = iadd(Slo[7, 0, 0], Shi[7, 0, 0], 1.0, 1.0)
        if not gpower(Slo, Shi, 7, 8, k, ND, -1.0, inv[0, 0], inv[1, 0], t1lo, t1hi): return False
        if not gpower(Slo, Shi, 7, 9, k, ND, 1.5, inv[0, 1], inv[1, 1], t1lo, t1hi): return False
        # lambda_+- = a0 zeta +- b0
        for d in range(ND + 1):
            a, b = imul(Slo[0, k, d], Shi[0, k, d], A0L, A0H)
            Slo[10, k, d] = a; Shi[10, k, d] = b; Slo[12, k, d] = a; Shi[12, k, d] = b
            a, b = imul(Slo[1, k, d], Shi[1, k, d], A0L, A0H)
            Slo[11, k, d] = a; Shi[11, k, d] = b; Slo[13, k, d] = a; Shi[13, k, d] = b
        if k == 0:
            Slo[10, 0, 0], Shi[10, 0, 0] = iadd(Slo[10, 0, 0], Shi[10, 0, 0], B0L, B0H)
            Slo[12, 0, 0], Shi[12, 0, 0] = isub(Slo[12, 0, 0], Shi[12, 0, 0], B0L, B0H)
        for p in range(2):
            conv(Slo, Shi, 10 + 2 * p, 10 + 2 * p, k, ND, t1lo, t1hi); conv(Slo, Shi, 11 + 2 * p, 11 + 2 * p, k, ND, t2lo, t2hi)
            for d in range(ND + 1):
                Slo[14 + p, k, d], Shi[14 + p, k, d] = iadd(t1lo[d], t1hi[d], t2lo[d], t2hi[d])
            if k == 0: Slo[14 + p, 0, 0] = max(Slo[14 + p, 0, 0], 0.0)
            if not gpower(Slo, Shi, 14 + p, 16 + p, k, ND, -1.5, inv[0, 2 + p], inv[1, 2 + p], t1lo, t1hi): return False
            conv(Slo, Shi, 10 + 2 * p, 16 + p, k, ND, t1lo, t1hi); put(Slo, Shi, 18 + 2 * p, k, ND, t1lo, t1hi)
            conv(Slo, Shi, 11 + 2 * p, 16 + p, k, ND, t1lo, t1hi); put(Slo, Shi, 19 + 2 * p, k, ND, t1lo, t1hi)
        # F1 = -(b0 + b0 (w+ - w-)),  F2 = -a0 (w+ + w-)
        for c in range(2):
            for d in range(ND + 1):
                a, b = isub(Slo[18 + c, k, d], Shi[18 + c, k, d], Slo[20 + c, k, d], Shi[20 + c, k, d])
                a, b = imul(a, b, B0L, B0H)
                if c == 0 and k == 0 and d == 0: a, b = iadd(a, b, B0L, B0H)
                Slo[22 + c, k, d] = -b; Shi[22 + c, k, d] = -a
                a, b = iadd(Slo[18 + c, k, d], Shi[18 + c, k, d], Slo[20 + c, k, d], Shi[20 + c, k, d])
                a, b = imul(a, b, A0L, A0H)
                Slo[24 + c, k, d] = -b; Shi[24 + c, k, d] = -a
        # v = (a + x c + y d) / N
        conv(Slo, Shi, 0, 4, k, ND, t1lo, t1hi); conv(Slo, Shi, 1, 5, k, ND, t2lo, t2hi)
        for d in range(ND + 1):
            a, b = iadd(t1lo[d], t1hi[d], t2lo[d], t2hi[d])
            Slo[26, k, d], Shi[26, k, d] = iadd(a, b, Slo[2, k, d], Shi[2, k, d])
        conv(Slo, Shi, 26, 8, k, ND, t1lo, t1hi); put(Slo, Shi, 27, k, ND, t1lo, t1hi)
        cmul(Slo, Shi, 0, 2, k, ND, 28, t1lo, t1hi, t2lo, t2hi)          # zeta beta1
        cmul(Slo, Shi, 2, 2, k, ND, 30, t1lo, t1hi, t2lo, t2hi)          # beta1 beta1
        cmul(Slo, Shi, 4, 2, k, ND, 32, t1lo, t1hi, t2lo, t2hi)          # beta2 beta1
        for c in range(2):
            conv(Slo, Shi, 9, 22 + c, k, ND, t1lo, t1hi); put(Slo, Shi, 34 + c, k, ND, t1lo, t1hi)
            conv(Slo, Shi, 9, 24 + c, k, ND, t1lo, t1hi); put(Slo, Shi, 36 + c, k, ND, t1lo, t1hi)
            conv(Slo, Shi, 27, 2 + c, k, ND, t1lo, t1hi); put(Slo, Shi, 38 + c, k, ND, t1lo, t1hi)
            conv(Slo, Shi, 27, 4 + c, k, ND, t1lo, t1hi); put(Slo, Shi, 40 + c, k, ND, t1lo, t1hi)
        f0, f1 = iinv(float(k + 1), float(k + 1))
        for d in range(ND + 1):
            for c in range(2):
                a, b = isub(Slo[4 + c, k, d], Shi[4 + c, k, d], Slo[28 + c, k, d], Shi[28 + c, k, d])
                Slo[c, k + 1, d], Shi[c, k + 1, d] = imul(a, b, f0, f1)
                a, b = imul(Slo[38 + c, k, d], Shi[38 + c, k, d], 1.5, 1.5)
                a, b = iadd(a, b, Slo[34 + c, k, d], Shi[34 + c, k, d])
                a, b = isub(a, b, Slo[30 + c, k, d], Shi[30 + c, k, d])
                Slo[2 + c, k + 1, d], Shi[2 + c, k + 1, d] = imul(a, b, f0, f1)
                a, b = imul(Slo[40 + c, k, d], Shi[40 + c, k, d], 1.5, 1.5)
                a, b = iadd(a, b, Slo[36 + c, k, d], Shi[36 + c, k, d])
                a, b = isub(a, b, Slo[32 + c, k, d], Shi[32 + c, k, d])
                Slo[4 + c, k + 1, d], Shi[4 + c, k + 1, d] = imul(a, b, f0, f1)
            Slo[6, k + 1, d], Shi[6, k + 1, d] = imul(Slo[3, k, d], Shi[3, k, d], f0, f1)
    return True

@njit(cache=True)
def rstep(Xlo, Xhi, h, K, ND, Ylo, Yhi, Alo, Ahi, Blo, Bhi):
    """Validated step of the reduced equations (7 state variables). Y: flow of the box X at time h; if
    ND = 7, A (7, 7): enclosure of the derivative of the time-h map over X; B: tube over [0, h].
    Returns 0 on success."""
    rem = np.zeros(2)
    return rstep_r(Xlo, Xhi, h, K, ND, Ylo, Yhi, Alo, Ahi, Blo, Bhi, rem)

@njit(cache=True)
def rstep_r(Xlo, Xhi, h, K, ND, Ylo, Yhi, Alo, Ahi, Blo, Bhi, rem):
    """rstep, and in addition rem[0], rem[1]: the largest magnitude of the remainder term (coefficient K on
    the tube times h^K) among the values and among the derivatives. Used for step size control."""
    Slo = np.zeros((NSR, K + 1, ND + 1)); Shi = np.zeros((NSR, K + 1, ND + 1))
    for n in range(NR):
        Slo[n, 0, 0] = Xlo[n]; Shi[n, 0, 0] = Xhi[n]
        if ND > 0:
            Slo[n, 0, 1 + n] = 1.0; Shi[n, 0, 1 + n] = 1.0
    if not rtaylor(Slo, Shi, K, ND): return 1
    Tlo = np.zeros((NSR, 2, ND + 1)); Thi = np.zeros((NSR, 2, ND + 1))
    Wlo = np.zeros((NR, ND + 1)); Whi = np.zeros((NR, ND + 1))
    for n in range(NR):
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
        for n in range(NR):
            Tlo[n, 0, 0] = Blo[n]; Thi[n, 0, 0] = Bhi[n]
            for d in range(1, ND + 1):
                Tlo[n, 0, d] = Wlo[n, d]; Thi[n, 0, d] = Whi[n, d]
        if not rtaylor(Tlo, Thi, 1, ND): return 2
        ok = True
        for n in range(NR):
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
    Rlo = np.zeros((NSR, K + 1, ND + 1)); Rhi = np.zeros((NSR, K + 1, ND + 1))
    for n in range(NR):
        Rlo[n, 0, 0] = Blo[n]; Rhi[n, 0, 0] = Bhi[n]
        for d in range(1, ND + 1):
            Rlo[n, 0, d] = Wlo[n, d]; Rhi[n, 0, d] = Whi[n, d]
    if not rtaylor(Rlo, Rhi, K, ND): return 4
    rem[0] = 0.0; rem[1] = 0.0
    hK = h ** K
    for n in range(NR):
        for d in range(ND + 1):
            lo = Rlo[n, K, d]; hi = Rhi[n, K, d]
            m = max(abs(lo), abs(hi)) * hK
            if d == 0: rem[0] = max(rem[0], m)
            else: rem[1] = max(rem[1], m)
            for k in range(K - 1, -1, -1):
                lo, hi = imul(lo, hi, h, h)
                lo, hi = iadd(lo, hi, Slo[n, k, d], Shi[n, k, d])
            if d == 0:
                Ylo[n] = lo; Yhi[n] = hi
            else:
                Alo[n, d - 1] = lo; Ahi[n, d - 1] = hi
    return 0

@njit(cache=True)
def Gjet(Xlo, Xhi, glo, ghi):
    """Interval enclosure over the box X (first six components) of the energy relation
    G = (|beta_1|^2 + |beta_2|^2)/2 - N^(3/2) (b0 + 1/|lambda_+| + 1/|lambda_-|) (returned) and of its gradient."""
    x0 = Xlo[0]; x1 = Xhi[0]; y0 = Xlo[1]; y1 = Xhi[1]
    a, b = imul(x0, x1, x0, x1); a = max(a, 0.0); c, d = imul(y0, y1, y0, y1); c = max(c, 0.0)
    N0, N1 = iadd(a, b, c, d); N0, N1 = iadd(N0, N1, 1.0, 1.0)
    r0 = dn(np.sqrt(N0)); r1 = up(np.sqrt(N1))
    M0, M1 = imul(N0, N1, r0, r1)
    U0 = B0L; U1 = B0H
    dUx0 = 0.0; dUx1 = 0.0; dUy0 = 0.0; dUy1 = 0.0
    lx0, lx1 = imul(x0, x1, A0L, A0H); ly0, ly1 = imul(y0, y1, A0L, A0H)
    for sgn in (1.0, -1.0):
        if sgn > 0: px0, px1 = iadd(lx0, lx1, B0L, B0H)
        else: px0, px1 = isub(lx0, lx1, B0L, B0H)
        a, b = imul(px0, px1, px0, px1); a = max(a, 0.0); c, d = imul(ly0, ly1, ly0, ly1); c = max(c, 0.0)
        s0, s1 = iadd(a, b, c, d)
        q0 = dn(np.sqrt(s0)); q1 = up(np.sqrt(s1))
        i0, i1 = iinv(q0, q1)                                   # 1/|lambda|
        U0, U1 = iadd(U0, U1, i0, i1)
        a, b = imul(s0, s1, q0, q1); u0, u1 = iinv(a, b)        # |lambda|^-3
        # d(1/|lambda|) = -|lambda|^-3 a0 (lambda_x, lambda_y)
        a, b = imul(u0, u1, px0, px1); a, b = imul(a, b, A0L, A0H); dUx0, dUx1 = isub(dUx0, dUx1, a, b)
        a, b = imul(u0, u1, ly0, ly1); a, b = imul(a, b, A0L, A0H); dUy0, dUy1 = isub(dUy0, dUy1, a, b)
    K0 = 0.0; K1 = 0.0
    for n in range(2, 6):
        a, b = imul(Xlo[n], Xhi[n], Xlo[n], Xhi[n]); a = max(a, 0.0); K0, K1 = iadd(K0, K1, a, b)
        glo[n] = Xlo[n]; ghi[n] = Xhi[n]
    K0, K1 = imul(K0, K1, 0.5, 0.5)
    a, b = imul(M0, M1, U0, U1)
    G0, G1 = isub(K0, K1, a, b)
    # dG/dzeta = -3 sqrt(N) zeta U - M dU
    t0, t1 = imul(r0, r1, U0, U1); t0, t1 = imul(t0, t1, 3.0, 3.0)
    a, b = imul(t0, t1, x0, x1); c, d = imul(M0, M1, dUx0, dUx1); a, b = iadd(a, b, c, d); glo[0] = -b; ghi[0] = -a
    a, b = imul(t0, t1, y0, y1); c, d = imul(M0, M1, dUy0, dUy1); a, b = iadd(a, b, c, d); glo[1] = -b; ghi[1] = -a
    return G0, G1

def Gfloat(x):
    """floating point value and gradient of the energy relation (midpoints of Gjet at a point)"""
    glo = np.zeros(6); ghi = np.zeros(6); xx = np.asarray(x[:6], dtype=np.float64).copy()
    g0, g1 = Gjet(xx, xx, glo, ghi)
    return 0.5 * (g0 + g1), 0.5 * (glo + ghi)

def to_reduced(y):
    """floating point map from the physical state of c1.py to (x, y, a, b, c, d, psi)"""
    q1 = complex(y[0], y[1]); q2 = complex(y[2], y[3]); q3 = -q1 - q2
    p1 = complex(y[4], y[5]); p2 = complex(y[6], y[7]); p3 = -p1 - p2
    I = abs(q1) ** 2 + abs(q2) ** 2 + abs(q3) ** 2; R = I ** 0.75
    Z1 = (q3 - q1) / np.sqrt(2.0); Z2 = np.sqrt(1.5) * q2
    W1 = R * (p3 - p1) / np.sqrt(2.0); W2 = R * np.sqrt(1.5) * p2
    z = Z2 / Z1; b1 = W1 / Z1; b2 = W2 / Z1
    return np.array([z.real, z.imag, b1.real, b1.imag, b2.real, b2.imag, np.angle(Z1)])

def field(x):
    """floating point reduced vector field (for tests and for Newton iterations)"""
    z = complex(x[0], x[1]); b1 = complex(x[2], x[3]); b2 = complex(x[4], x[5])
    a0 = np.sqrt(1.5); b0 = np.sqrt(0.5); N = 1 + abs(z) ** 2
    lp = a0 * z + b0; lm = a0 * z - b0; wp = lp / abs(lp) ** 3; wm = lm / abs(lm) ** 3
    F1 = -(b0 + b0 * (wp - wm)); F2 = -a0 * (wp + wm)
    v = (b1.real + (z.conjugate() * b2).real) / N
    dz = b2 - z * b1; db1 = N ** 1.5 * F1 + 1.5 * v * b1 - b1 * b1; db2 = N ** 1.5 * F2 + 1.5 * v * b2 - b2 * b1
    return np.array([dz.real, dz.imag, db1.real, db1.imag, db2.real, db2.imag, b1.imag])
