"""Double-double interval arithmetic (about 31 significant digits) for the centre orbit of the Lohner sets.

A double-double number is an unevaluated sum h + l of two doubles with |l| <= ulp(h)/2. The algorithms are
the standard error-free transformations (Knuth's TwoSum, Dekker's product with Veltkamp splitting, no FMA)
and the double-word algorithms analysed by Joldes, Muller and Popescu (ACM TOMS 44, 2017): sum with relative
error at most 3 u^2, product at most 7 u^2, quotient at most 15 u^2, with u = 2^-53; the square root used
here (one Newton correction) has error below 4 u^2. A rigorous lower (upper) bound is obtained by moving the
result down (up) by 2^-98 times its size, which is 256 u^2 and exceeds all these bounds together with the
rounding of the move itself. An interval is a quadruple (lower h, lower l, upper h, upper l).
Assumptions: IEEE round-to-nearest, no overflow or underflow, no fused multiply-add contraction (numba
compiles without fast-math).
"""
import numpy as np
from numba import njit

EPS = 2.0 ** -98
TINY = 1e-290

@njit(inline="always")
def two_sum(a, b):
    s = a + b; bb = s - a
    return s, (a - (s - bb)) + (b - bb)
@njit(inline="always")
def fast_two_sum(a, b):
    s = a + b
    return s, b - (s - a)
@njit(inline="always")
def two_prod(a, b):
    p = a * b
    t = 134217729.0 * a; ah = t - (t - a); al = a - ah
    t = 134217729.0 * b; bh = t - (t - b); bl = b - bh
    return p, ((ah * bh - p) + ah * bl + al * bh) + al * bl
@njit(inline="always")
def dadd(ah, al, bh, bl):
    sh, sl = two_sum(ah, bh); th, tl = two_sum(al, bl)
    c = sl + th; vh, vl = fast_two_sum(sh, c)
    w = tl + vl
    return fast_two_sum(vh, w)
@njit(inline="always")
def dmul(ah, al, bh, bl):
    ch, cl = two_prod(ah, bh)
    cl = cl + (ah * bl + al * bh)
    return fast_two_sum(ch, cl)
@njit(inline="always")
def ddiv(ah, al, bh, bl):
    th = ah / bh
    rh, rl = dmul(bh, bl, th, 0.0)
    dh, dl = dadd(ah, al, -rh, -rl)
    tl = dh / bh
    return fast_two_sum(th, tl)
@njit(inline="always")
def dsqrt(ah, al):
    s = np.sqrt(ah)
    ph, pl = two_prod(s, s)
    dh, dl = dadd(ah, al, -ph, -pl)
    return fast_two_sum(s, dh / (2.0 * s))
@njit(inline="always")
def down(h, l):
    return fast_two_sum(h, l - (abs(h) * EPS + TINY))
@njit(inline="always")
def upw(h, l):
    return fast_two_sum(h, l + (abs(h) * EPS + TINY))
@njit(inline="always")
def dless(ah, al, bh, bl):
    return ah < bh or (ah == bh and al < bl)

# ---- intervals: (lh, ll, uh, ul) ----
@njit(inline="always")
def qadd(a0, a1, a2, a3, b0, b1, b2, b3):
    lh, ll = dadd(a0, a1, b0, b1); lh, ll = down(lh, ll)
    uh, ul = dadd(a2, a3, b2, b3); uh, ul = upw(uh, ul)
    return lh, ll, uh, ul
@njit(inline="always")
def qsub(a0, a1, a2, a3, b0, b1, b2, b3):
    lh, ll = dadd(a0, a1, -b2, -b3); lh, ll = down(lh, ll)
    uh, ul = dadd(a2, a3, -b0, -b1); uh, ul = upw(uh, ul)
    return lh, ll, uh, ul
@njit(inline="always")
def qmul(a0, a1, a2, a3, b0, b1, b2, b3):
    p1h, p1l = dmul(a0, a1, b0, b1); p2h, p2l = dmul(a0, a1, b2, b3)
    p3h, p3l = dmul(a2, a3, b0, b1); p4h, p4l = dmul(a2, a3, b2, b3)
    lh = p1h; ll = p1l; uh = p1h; ul = p1l
    if dless(p2h, p2l, lh, ll): lh = p2h; ll = p2l
    if dless(p3h, p3l, lh, ll): lh = p3h; ll = p3l
    if dless(p4h, p4l, lh, ll): lh = p4h; ll = p4l
    if dless(uh, ul, p2h, p2l): uh = p2h; ul = p2l
    if dless(uh, ul, p3h, p3l): uh = p3h; ul = p3l
    if dless(uh, ul, p4h, p4l): uh = p4h; ul = p4l
    lh, ll = down(lh, ll); uh, ul = upw(uh, ul)
    return lh, ll, uh, ul
@njit(inline="always")
def qscale(a0, a1, a2, a3, c):
    """multiplication by a double constant c"""
    return qmul(a0, a1, a2, a3, c, 0.0, c, 0.0)
@njit(inline="always")
def qinv(b0, b1, b2, b3):
    """1 / [b], b > 0"""
    lh, ll = ddiv(1.0, 0.0, b2, b3); lh, ll = down(lh, ll)
    uh, ul = ddiv(1.0, 0.0, b0, b1); uh, ul = upw(uh, ul)
    return lh, ll, uh, ul
@njit(inline="always")
def qsqrt(b0, b1, b2, b3):
    lh, ll = dsqrt(b0, b1); lh, ll = down(lh, ll)
    uh, ul = dsqrt(b2, b3); uh, ul = upw(uh, ul)
    return lh, ll, uh, ul

# ---- validated point step for the system of c1.py ----
NSQ = 26

@njit(cache=True)
def qconv(S, ia, ib, k):
    r0 = 0.0; r1 = 0.0; r2 = 0.0; r3 = 0.0
    for j in range(k + 1):
        a = S[ia, j]; b = S[ib, k - j]
        x0, x1, x2, x3 = qmul(a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3])
        r0, r1, r2, r3 = qadd(r0, r1, r2, r3, x0, x1, x2, x3)
    return r0, r1, r2, r3

@njit(cache=True)
def qpower(S, isrc, idst, k, alpha):
    if k == 0:
        s = S[isrc, 0]
        if not (s[0] > 0.0): return False
        r0, r1, r2, r3 = qsqrt(s[0], s[1], s[2], s[3])
        if alpha < 0.0:
            x0, x1, x2, x3 = qmul(s[0], s[1], s[2], s[3], r0, r1, r2, r3)
            x0, x1, x2, x3 = qinv(x0, x1, x2, x3)
        else:
            y0, y1, y2, y3 = qsqrt(r0, r1, r2, r3)
            x0, x1, x2, x3 = qmul(r0, r1, r2, r3, y0, y1, y2, y3)
        S[idst, 0, 0] = x0; S[idst, 0, 1] = x1; S[idst, 0, 2] = x2; S[idst, 0, 3] = x3
        return True
    r0 = 0.0; r1 = 0.0; r2 = 0.0; r3 = 0.0
    for j in range(1, k + 1):
        c = (alpha + 1.0) * j - k
        a = S[isrc, j]; b = S[idst, k - j]
        x0, x1, x2, x3 = qmul(a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3])
        x0, x1, x2, x3 = qscale(x0, x1, x2, x3, c)
        r0, r1, r2, r3 = qadd(r0, r1, r2, r3, x0, x1, x2, x3)
    s = S[isrc, 0]
    d0, d1, d2, d3 = qscale(s[0], s[1], s[2], s[3], float(k))
    d0, d1, d2, d3 = qinv(d0, d1, d2, d3)
    x0, x1, x2, x3 = qmul(r0, r1, r2, r3, d0, d1, d2, d3)
    S[idst, k, 0] = x0; S[idst, k, 1] = x1; S[idst, k, 2] = x2; S[idst, k, 3] = x3
    return True

@njit(cache=True)
def qtaylor(S, K):
    """S: (NSQ, K+1, 4), state series 0..7 filled at order 0."""
    for k in range(K):
        for c in range(2):
            q1 = S[c, k]; q2 = S[2 + c, k]
            S[8 + c, k, 0], S[8 + c, k, 1], S[8 + c, k, 2], S[8 + c, k, 3] = qsub(q2[0], q2[1], q2[2], q2[3], q1[0], q1[1], q1[2], q1[3])
            x0, x1, x2, x3 = qscale(q1[0], q1[1], q1[2], q1[3], 2.0)
            x0, x1, x2, x3 = qadd(x0, x1, x2, x3, q2[0], q2[1], q2[2], q2[3])
            S[10 + c, k, 0] = -x2; S[10 + c, k, 1] = -x3; S[10 + c, k, 2] = -x0; S[10 + c, k, 3] = -x1
            x0, x1, x2, x3 = qscale(q2[0], q2[1], q2[2], q2[3], 2.0)
            x0, x1, x2, x3 = qadd(x0, x1, x2, x3, q1[0], q1[1], q1[2], q1[3])
            S[12 + c, k, 0] = -x2; S[12 + c, k, 1] = -x3; S[12 + c, k, 2] = -x0; S[12 + c, k, 3] = -x1
        for p in range(3):
            a0, a1, a2, a3 = qconv(S, 8 + 2 * p, 8 + 2 * p, k)
            b0, b1, b2, b3 = qconv(S, 9 + 2 * p, 9 + 2 * p, k)
            x0, x1, x2, x3 = qadd(a0, a1, a2, a3, b0, b1, b2, b3)
            S[14 + p, k, 0] = x0; S[14 + p, k, 1] = x1; S[14 + p, k, 2] = x2; S[14 + p, k, 3] = x3
            if not qpower(S, 14 + p, 17 + p, k, -1.5): return False
        r0 = 0.0; r1 = 0.0; r2 = 0.0; r3 = 0.0
        for (ia, ib) in ((0, 0), (1, 1), (2, 2), (3, 3), (0, 2), (1, 3)):
            a0, a1, a2, a3 = qconv(S, ia, ib, k)
            a0, a1, a2, a3 = qscale(a0, a1, a2, a3, 2.0)
            r0, r1, r2, r3 = qadd(r0, r1, r2, r3, a0, a1, a2, a3)
        S[20, k, 0] = r0; S[20, k, 1] = r1; S[20, k, 2] = r2; S[20, k, 3] = r3
        if not qpower(S, 20, 21, k, 0.75): return False
        for c in range(2):
            a0, a1, a2, a3 = qconv(S, 8 + c, 17, k)
            b0, b1, b2, b3 = qconv(S, 10 + c, 18, k)
            x0, x1, x2, x3 = qadd(a0, a1, a2, a3, b0, b1, b2, b3)
            S[22 + c, k, 0] = x0; S[22 + c, k, 1] = x1; S[22 + c, k, 2] = x2; S[22 + c, k, 3] = x3
            b0, b1, b2, b3 = qconv(S, 12 + c, 19, k)
            x0, x1, x2, x3 = qsub(b0, b1, b2, b3, a0, a1, a2, a3)
            S[24 + c, k, 0] = x0; S[24 + c, k, 1] = x1; S[24 + c, k, 2] = x2; S[24 + c, k, 3] = x3
        f0, f1, f2, f3 = qinv(float(k + 1), 0.0, float(k + 1), 0.0)
        for n in range(4):
            a0, a1, a2, a3 = qconv(S, 21, 4 + n, k)
            S[n, k + 1, 0], S[n, k + 1, 1], S[n, k + 1, 2], S[n, k + 1, 3] = qmul(a0, a1, a2, a3, f0, f1, f2, f3)
            a0, a1, a2, a3 = qconv(S, 21, 22 + n, k)
            S[4 + n, k + 1, 0], S[4 + n, k + 1, 1], S[4 + n, k + 1, 2], S[4 + n, k + 1, 3] = qmul(a0, a1, a2, a3, f0, f1, f2, f3)
    return True

@njit(cache=True)
def qstep(ch, cl, h, K, Z):
    """Validated step from the double-double point (ch + cl). Z: (8, 4) enclosure of the flow at time h.
    Returns 0 on success."""
    S = np.zeros((NSQ, K + 1, 4))
    for n in range(8):
        S[n, 0, 0] = ch[n]; S[n, 0, 1] = cl[n]; S[n, 0, 2] = ch[n]; S[n, 0, 3] = cl[n]
    if not qtaylor(S, K): return 1
    # a priori box in double-double intervals: X + [0, h] f(B)
    B = np.zeros((8, 4)); T = np.zeros((NSQ, 2, 4))
    for n in range(8):
        f = S[n, 1]
        x0, x1, x2, x3 = qmul(f[0], f[1], f[2], f[3], 0.0, 0.0, h, 0.0)
        x0, x1, x2, x3 = qadd(x0, x1, x2, x3, ch[n], cl[n], ch[n], cl[n])
        r = 0.1 * (x2 - x0) + 1e-25 * (abs(x0) + abs(x2)) + 1e-290
        B[n, 0], B[n, 1] = fast_two_sum(x0, x1 - r); B[n, 2], B[n, 3] = fast_two_sum(x2, x3 + r)
    ok = False
    for it in range(40):
        for n in range(8):
            for j in range(4): T[n, 0, j] = B[n, j]
        if not qtaylor(T, 1): return 2
        ok = True
        for n in range(8):
            f = T[n, 1]
            x0, x1, x2, x3 = qmul(f[0], f[1], f[2], f[3], 0.0, 0.0, h, 0.0)
            x0, x1, x2, x3 = qadd(x0, x1, x2, x3, ch[n], cl[n], ch[n], cl[n])
            if dless(x0, x1, B[n, 0], B[n, 1]) or dless(B[n, 2], B[n, 3], x2, x3):
                ok = False
                r = 0.2 * (x2 - x0) + 1e-25 * (abs(x0) + abs(x2)) + 1e-290
                if dless(x0, x1, B[n, 0], B[n, 1]): B[n, 0] = x0; B[n, 1] = x1
                if dless(B[n, 2], B[n, 3], x2, x3): B[n, 2] = x2; B[n, 3] = x3
                B[n, 0], B[n, 1] = fast_two_sum(B[n, 0], B[n, 1] - r); B[n, 2], B[n, 3] = fast_two_sum(B[n, 2], B[n, 3] + r)
        if ok: break
    if not ok: return 3
    R = np.zeros((NSQ, K + 1, 4))
    for n in range(8):
        for j in range(4): R[n, 0, j] = B[n, j]
    if not qtaylor(R, K): return 4
    for n in range(8):
        x0 = R[n, K, 0]; x1 = R[n, K, 1]; x2 = R[n, K, 2]; x3 = R[n, K, 3]
        for k in range(K - 1, -1, -1):
            x0, x1, x2, x3 = qmul(x0, x1, x2, x3, h, 0.0, h, 0.0)
            x0, x1, x2, x3 = qadd(x0, x1, x2, x3, S[n, k, 0], S[n, k, 1], S[n, k, 2], S[n, k, 3])
        Z[n, 0] = x0; Z[n, 1] = x1; Z[n, 2] = x2; Z[n, 3] = x3
    return 0
