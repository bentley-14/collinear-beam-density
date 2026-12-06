"""Regularized chart for a close approach of two bodies (Levi-Civita variables in scale- and rotation-
invariant form), its validated C^1 step, and the transition maps to and from the chart of red.py.

A pair chart is given by a real orthogonal symmetric matrix c with (Z1', Z2') = c (Z1, Z2), where Z1' is the
normalized relative vector of the close pair and Z2' the normalized Jacobi vector of the third body:
    pair 13: c = identity;   pair 23: c = [[1/2, -s], [-s, -1/2]];   pair 12: c = [[1/2, s], [s, -1/2]],  s = sqrt(3)/2.
With Z1' = u^2, new time ds = dt / (|Z2'|^(3/2) |xi|^2), and D = d/ds, the variables are
    xi = u / sqrt(Z2'),      omega = Du / sqrt(Z2'),      nu = |Z2'|^(3/2) (dZ2'/dt) / Z2',      phi = arg Z2'.
They are regular at the collision of the pair (xi = 0). On the energy surface of the collision manifold,
    D xi    = omega - |xi|^2 xi nu / 2
    D omega = xi W - (i/2) |xi|^2 Im(nu) omega - (b0/2) |xi|^2 conj(xi) (L+/|L+|^3 - L-/|L-|^3)
    D nu    = |xi|^2 ( (3/2) nu Re(nu) - nu^2 - a0 (L+/|L+|^3 + L-/|L-|^3) )
    D phi   = |xi|^2 Im(nu)
    L+- = a0 +- b0 xi^2,     W = (1/|L+| + 1/|L-|)/2 - |nu|^2/4,     a0 = sqrt(3/2), b0 = 1/sqrt(2).
The energy relation is  G_R = |omega|^2 - b0/2 - |xi|^2 W = 0;  W replaces (|omega|^2 - b0/2)/|xi|^2 in the
equation for omega, so this field agrees with the true one exactly on G_R = 0 (which it leaves invariant) and
is an arbitrary smooth extension elsewhere. Test against red.py: test_lc.py.

Relation to the chart of red.py (zeta = Z2/Z1, beta_j = Z_j'/Z1 with ' = r^(3/2) d/dt, psi = arg Z1), with
D1 = c11 + c12 zeta, D2 = c21 + c22 zeta, B_j = c_j1 beta_1 + c_j2 beta_2, N = 1 + |zeta|^2, m = (|D2|^2/N)^(3/4):
    xi^2 = D1 / D2,     nu = m B2 / D2,     omega = conj(xi) m B1 / (2 D2),     phi = psi + arg D2,
and back, with E_j = c_j1 xi^2 + c_j2, m' = (1 + |xi|^4)^(3/4):
    zeta = E2 / E1,     beta_j = m' (2 c_j1 omega / conj(xi) + c_j2 nu) / E1,     psi = phi + arg E1.
State order in the regular chart: Re xi, Im xi, Re omega, Im omega, Re nu, Im nu, phi.
"""
import numpy as np
from numba import njit
from ivl import dn, up, iadd, isub, imul, iinv
from c1 import conv
from red import gpower, put, cmul, rtaylor, NSR, A0L, A0H, B0L, B0H

NSL = 49
NSMAX = max(NSR, NSL)
S3 = np.sqrt(3.0) / 2.0
PAIRS = {13: np.array([[1.0, 0.0], [0.0, 1.0]]), 23: np.array([[0.5, -S3], [-S3, -0.5]]), 12: np.array([[0.5, S3], [S3, -0.5]])}

# ---------------------------------------------------------------- floating point versions (guesses, tests)
def field_lc(x):
    xi = complex(x[0], x[1]); om = complex(x[2], x[3]); nu = complex(x[4], x[5])
    a0 = np.sqrt(1.5); b0 = np.sqrt(0.5); m2 = abs(xi) ** 2
    Lp = a0 + b0 * xi * xi; Lm = a0 - b0 * xi * xi
    W = 0.5 * (1 / abs(Lp) + 1 / abs(Lm)) - abs(nu) ** 2 / 4
    wp = Lp / abs(Lp) ** 3; wm = Lm / abs(Lm) ** 3
    dxi = om - 0.5 * m2 * xi * nu
    dom = xi * W - 0.5j * m2 * nu.imag * om - 0.5 * b0 * m2 * xi.conjugate() * (wp - wm)
    dnu = m2 * (1.5 * nu * nu.real - nu * nu - a0 * (wp + wm))
    return np.array([dxi.real, dxi.imag, dom.real, dom.imag, dnu.real, dnu.imag, m2 * nu.imag])

def G_lc(x):
    xi = complex(x[0], x[1]); om = complex(x[2], x[3]); nu = complex(x[4], x[5])
    a0 = np.sqrt(1.5); b0 = np.sqrt(0.5)
    Lp = a0 + b0 * xi * xi; Lm = a0 - b0 * xi * xi
    return abs(om) ** 2 - b0 / 2 - abs(xi) ** 2 * (0.5 * (1 / abs(Lp) + 1 / abs(Lm)) - abs(nu) ** 2 / 4)

def to_lc(x, c, sref=None):
    """red.py chart -> regular chart of the pair matrix c (floating point). sref: complex number near the
    wanted square root xi (fixes the branch); default the principal one."""
    z = complex(x[0], x[1]); b1 = complex(x[2], x[3]); b2 = complex(x[4], x[5])
    D1 = c[0, 0] + c[0, 1] * z; D2 = c[1, 0] + c[1, 1] * z
    B1 = c[0, 0] * b1 + c[0, 1] * b2; B2 = c[1, 0] * b1 + c[1, 1] * b2
    m = (abs(D2) ** 2 / (1 + abs(z) ** 2)) ** 0.75
    xi = np.sqrt(D1 / D2)
    if sref is not None and (xi * np.conj(sref)).real < 0: xi = -xi
    nu = m * B2 / D2; om = xi.conjugate() * m * B1 / (2 * D2)
    return np.array([xi.real, xi.imag, om.real, om.imag, nu.real, nu.imag, x[6] + np.angle(D2)])

def from_lc(x, c):
    xi = complex(x[0], x[1]); om = complex(x[2], x[3]); nu = complex(x[4], x[5])
    E1 = c[0, 0] * xi * xi + c[0, 1]; E2 = c[1, 0] * xi * xi + c[1, 1]
    mp = (1 + abs(xi) ** 4) ** 0.75
    b1 = mp * (2 * c[0, 0] * om / xi.conjugate() + c[0, 1] * nu) / E1
    b2 = mp * (2 * c[1, 0] * om / xi.conjugate() + c[1, 1] * nu) / E1
    z = E2 / E1
    return np.array([z.real, z.imag, b1.real, b1.imag, b2.real, b2.imag, x[6] + np.angle(E1)])

def theta_lc(x):
    """d tau / d s  (tau: the time of red.py)"""
    m2 = x[0] ** 2 + x[1] ** 2
    return m2 / (1 + m2 * m2) ** 0.75

# ---------------------------------------------------------------- validated Taylor coefficients with jets
@njit(cache=True)
def ltaylor(Slo, Shi, K, ND):
    """Slo, Shi: (NSMAX, K+1, ND+1), state jets (series 0..6) at order 0; fills orders 1..K of the regular
    chart field. Series: 7 |xi|^2; 8,9 xi^2; 10,11 L+; 12,13 L-; 14,15 |L+-|^2; 16,17 |L+-|^-1; 18,19 |L+-|^-3;
    20,21 L+/|L+|^3; 22,23 L-/|L-|^3; 24,25 sum; 26,27 difference; 28 |nu|^2; 29 W; 30,31 |xi|^2 xi;
    32,33 (|xi|^2 xi) nu; 34,35 xi W; 36 |xi|^2 Im nu; 37,38 that times omega; 39,40 conj(|xi|^2 xi) difference;
    41,42 nu Re nu; 43,44 nu^2; 45,46 bracket of D nu; 47,48 |xi|^2 bracket."""
    t1lo = np.zeros(ND + 1); t1hi = np.zeros(ND + 1); t2lo = np.zeros(ND + 1); t2hi = np.zeros(ND + 1)
    inv = np.zeros((2, 4, ND + 1))
    for k in range(K):
        conv(Slo, Shi, 0, 0, k, ND, t1lo, t1hi); conv(Slo, Shi, 1, 1, k, ND, t2lo, t2hi)
        for d in range(ND + 1):
            Slo[7, k, d], Shi[7, k, d] = iadd(t1lo[d], t1hi[d], t2lo[d], t2hi[d])
            Slo[8, k, d], Shi[8, k, d] = isub(t1lo[d], t1hi[d], t2lo[d], t2hi[d])
        if k == 0: Slo[7, 0, 0] = max(Slo[7, 0, 0], 0.0)
        conv(Slo, Shi, 0, 1, k, ND, t1lo, t1hi)
        for d in range(ND + 1):
            Slo[9, k, d], Shi[9, k, d] = imul(t1lo[d], t1hi[d], 2.0, 2.0)
        for d in range(ND + 1):
            a, b = imul(Slo[8, k, d], Shi[8, k, d], B0L, B0H)
            Slo[10, k, d] = a; Shi[10, k, d] = b; Slo[12, k, d] = -b; Shi[12, k, d] = -a
            a, b = imul(Slo[9, k, d], Shi[9, k, d], B0L, B0H)
            Slo[11, k, d] = a; Shi[11, k, d] = b; Slo[13, k, d] = -b; Shi[13, k, d] = -a
        if k == 0:
            Slo[10, 0, 0], Shi[10, 0, 0] = iadd(Slo[10, 0, 0], Shi[10, 0, 0], A0L, A0H)
            Slo[12, 0, 0], Shi[12, 0, 0] = iadd(Slo[12, 0, 0], Shi[12, 0, 0], A0L, A0H)
        for p in range(2):
            conv(Slo, Shi, 10 + 2 * p, 10 + 2 * p, k, ND, t1lo, t1hi); conv(Slo, Shi, 11 + 2 * p, 11 + 2 * p, k, ND, t2lo, t2hi)
            for d in range(ND + 1):
                Slo[14 + p, k, d], Shi[14 + p, k, d] = iadd(t1lo[d], t1hi[d], t2lo[d], t2hi[d])
            if k == 0: Slo[14 + p, 0, 0] = max(Slo[14 + p, 0, 0], 0.0)
            if not gpower(Slo, Shi, 14 + p, 16 + p, k, ND, -0.5, inv[0, p], inv[1, p], t1lo, t1hi): return False
            if not gpower(Slo, Shi, 14 + p, 18 + p, k, ND, -1.5, inv[0, 2 + p], inv[1, 2 + p], t1lo, t1hi): return False
            conv(Slo, Shi, 10 + 2 * p, 18 + p, k, ND, t1lo, t1hi); put(Slo, Shi, 20 + 2 * p, k, ND, t1lo, t1hi)
            conv(Slo, Shi, 11 + 2 * p, 18 + p, k, ND, t1lo, t1hi); put(Slo, Shi, 21 + 2 * p, k, ND, t1lo, t1hi)
        for c in range(2):
            for d in range(ND + 1):
                Slo[24 + c, k, d], Shi[24 + c, k, d] = iadd(Slo[20 + c, k, d], Shi[20 + c, k, d], Slo[22 + c, k, d], Shi[22 + c, k, d])
                Slo[26 + c, k, d], Shi[26 + c, k, d] = isub(Slo[20 + c, k, d], Shi[20 + c, k, d], Slo[22 + c, k, d], Shi[22 + c, k, d])
        conv(Slo, Shi, 4, 4, k, ND, t1lo, t1hi); conv(Slo, Shi, 5, 5, k, ND, t2lo, t2hi)
        for d in range(ND + 1):
            Slo[28, k, d], Shi[28, k, d] = iadd(t1lo[d], t1hi[d], t2lo[d], t2hi[d])
            a, b = iadd(Slo[16, k, d], Shi[16, k, d], Slo[17, k, d], Shi[17, k, d]); a, b = imul(a, b, 0.5, 0.5)
            c0, c1 = imul(Slo[28, k, d], Shi[28, k, d], 0.25, 0.25)
            Slo[29, k, d], Shi[29, k, d] = isub(a, b, c0, c1)
        if k == 0: Slo[28, 0, 0] = max(Slo[28, 0, 0], 0.0)
        for c in range(2):
            conv(Slo, Shi, 7, c, k, ND, t1lo, t1hi); put(Slo, Shi, 30 + c, k, ND, t1lo, t1hi)
        cmul(Slo, Shi, 30, 4, k, ND, 32, t1lo, t1hi, t2lo, t2hi)
        for c in range(2):
            conv(Slo, Shi, c, 29, k, ND, t1lo, t1hi); put(Slo, Shi, 34 + c, k, ND, t1lo, t1hi)
        conv(Slo, Shi, 7, 5, k, ND, t1lo, t1hi); put(Slo, Shi, 36, k, ND, t1lo, t1hi)
        conv(Slo, Shi, 36, 2, k, ND, t1lo, t1hi); put(Slo, Shi, 37, k, ND, t1lo, t1hi)
        conv(Slo, Shi, 36, 3, k, ND, t1lo, t1hi); put(Slo, Shi, 38, k, ND, t1lo, t1hi)
        # conj(a) b with a = (30, 31), b = (26, 27): (ar br + ai bi, ar bi - ai br)
        conv(Slo, Shi, 30, 26, k, ND, t1lo, t1hi); conv(Slo, Shi, 31, 27, k, ND, t2lo, t2hi)
        for d in range(ND + 1):
            Slo[39, k, d], Shi[39, k, d] = iadd(t1lo[d], t1hi[d], t2lo[d], t2hi[d])
        conv(Slo, Shi, 30, 27, k, ND, t1lo, t1hi); conv(Slo, Shi, 31, 26, k, ND, t2lo, t2hi)
        for d in range(ND + 1):
            Slo[40, k, d], Shi[40, k, d] = isub(t1lo[d], t1hi[d], t2lo[d], t2hi[d])
        conv(Slo, Shi, 4, 4, k, ND, t1lo, t1hi); put(Slo, Shi, 41, k, ND, t1lo, t1hi)
        conv(Slo, Shi, 5, 4, k, ND, t1lo, t1hi); put(Slo, Shi, 42, k, ND, t1lo, t1hi)
        cmul(Slo, Shi, 4, 4, k, ND, 43, t1lo, t1hi, t2lo, t2hi)
        for c in range(2):
            for d in range(ND + 1):
                a, b = imul(Slo[41 + c, k, d], Shi[41 + c, k, d], 1.5, 1.5)
                a, b = isub(a, b, Slo[43 + c, k, d], Shi[43 + c, k, d])
                c0, c1 = imul(Slo[24 + c, k, d], Shi[24 + c, k, d], A0L, A0H)
                Slo[45 + c, k, d], Shi[45 + c, k, d] = isub(a, b, c0, c1)
        for c in range(2):
            conv(Slo, Shi, 7, 45 + c, k, ND, t1lo, t1hi); put(Slo, Shi, 47 + c, k, ND, t1lo, t1hi)
        f0, f1 = iinv(float(k + 1), float(k + 1))
        for d in range(ND + 1):
            for c in range(2):
                a, b = imul(Slo[32 + c, k, d], Shi[32 + c, k, d], 0.5, 0.5)
                a, b = isub(Slo[2 + c, k, d], Shi[2 + c, k, d], a, b)
                Slo[c, k + 1, d], Shi[c, k + 1, d] = imul(a, b, f0, f1)
                Slo[4 + c, k + 1, d], Shi[4 + c, k + 1, d] = imul(Slo[47 + c, k, d], Shi[47 + c, k, d], f0, f1)
            # D omega = xi W - (i/2) g omega - (b0/2) conj(m2 xi) diff,   -(i/2) g omega = (g omega_i / 2, -g omega_r / 2)
            a, b = imul(Slo[38, k, d], Shi[38, k, d], 0.5, 0.5)
            a, b = iadd(Slo[34, k, d], Shi[34, k, d], a, b)
            c0, c1 = imul(Slo[39, k, d], Shi[39, k, d], B0L, B0H); c0, c1 = imul(c0, c1, 0.5, 0.5)
            a, b = isub(a, b, c0, c1)
            Slo[2, k + 1, d], Shi[2, k + 1, d] = imul(a, b, f0, f1)
            a, b = imul(Slo[37, k, d], Shi[37, k, d], 0.5, 0.5)
            a, b = isub(Slo[35, k, d], Shi[35, k, d], a, b)
            c0, c1 = imul(Slo[40, k, d], Shi[40, k, d], B0L, B0H); c0, c1 = imul(c0, c1, 0.5, 0.5)
            a, b = isub(a, b, c0, c1)
            Slo[3, k + 1, d], Shi[3, k + 1, d] = imul(a, b, f0, f1)
            Slo[6, k + 1, d], Shi[6, k + 1, d] = imul(Slo[36, k, d], Shi[36, k, d], f0, f1)
    return True

@njit(cache=True)
def taylor_any(kind, Slo, Shi, K, ND):
    if kind == 0: return rtaylor(Slo, Shi, K, ND)
    return ltaylor(Slo, Shi, K, ND)

@njit(cache=True)
def gstep_r(kind, Xlo, Xhi, h, K, ND, Ylo, Yhi, Alo, Ahi, Blo, Bhi, rem):
    """Validated step of length h > 0 in the chart of red.py (kind 0) or in the regular chart (kind 1); same
    method and outputs as red.rstep_r."""
    NR = 7
    Slo = np.zeros((NSMAX, K + 1, ND + 1)); Shi = np.zeros((NSMAX, K + 1, ND + 1))
    for n in range(NR):
        Slo[n, 0, 0] = Xlo[n]; Shi[n, 0, 0] = Xhi[n]
        if ND > 0:
            Slo[n, 0, 1 + n] = 1.0; Shi[n, 0, 1 + n] = 1.0
    if not taylor_any(kind, Slo, Shi, K, ND): return 1
    Tlo = np.zeros((NSMAX, 2, ND + 1)); Thi = np.zeros((NSMAX, 2, ND + 1))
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
        if not taylor_any(kind, Tlo, Thi, 1, ND): return 2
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
    Rlo = np.zeros((NSMAX, K + 1, ND + 1)); Rhi = np.zeros((NSMAX, K + 1, ND + 1))
    for n in range(NR):
        Rlo[n, 0, 0] = Blo[n]; Rhi[n, 0, 0] = Bhi[n]
        for d in range(1, ND + 1):
            Rlo[n, 0, d] = Wlo[n, d]; Rhi[n, 0, d] = Whi[n, d]
    if not taylor_any(kind, Rlo, Rhi, K, ND): return 4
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
