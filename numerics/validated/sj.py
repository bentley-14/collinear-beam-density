"""Structured interval jets: Taylor polynomials of degree P in one parameter sigma whose coefficients are
first-order jets in 7 variables. A structured jet is a pair of arrays (lo, hi) of length NT = 8 (P + 1); block
p (entries 8p .. 8p+7) holds the coefficient of sigma^p: entry 8p its value, entry 8p + 1 + j its partial
derivative with respect to variable j. Sums and multiples act entrywise; products and powers are the ones of
the truncated algebra (Cauchy product in sigma, product rule in the variables). With P = 0 this is the
ordinary first-order jet used elsewhere in this directory.

These are used to enclose, over a whole interval of the family parameter, the derivative of the segment
maps along the family (block 1) and its derivative with respect to the node (the gradient part of block 1).
"""
import numpy as np
from numba import njit
from ivl import dn, up, iadd, isub, imul, iinv

@njit(cache=True)
def is_structured(ND):
    return ND >= 15 and (ND + 1) % 8 == 0

@njit(cache=True)
def mul8_acc(alo, ahi, ao, blo, bhi, bo, clo, chi, co, f0, f1):
    """c[co : co + 8] += f * (a[ao : ao + 8] times b[bo : bo + 8]), first-order product rule; f = [f0, f1]"""
    a0 = alo[ao]; a1 = ahi[ao]; b0 = blo[bo]; b1 = bhi[bo]
    x, y = imul(a0, a1, b0, b1); x, y = imul(x, y, f0, f1)
    clo[co], chi[co] = iadd(clo[co], chi[co], x, y)
    for d in range(1, 8):
        x, y = imul(alo[ao + d], ahi[ao + d], b0, b1); x, y = imul(x, y, f0, f1)
        clo[co + d], chi[co + d] = iadd(clo[co + d], chi[co + d], x, y)
        x, y = imul(a0, a1, blo[bo + d], bhi[bo + d]); x, y = imul(x, y, f0, f1)
        clo[co + d], chi[co + d] = iadd(clo[co + d], chi[co + d], x, y)

@njit(cache=True)
def sprod_acc(alo, ahi, blo, bhi, NT, clo, chi, f):
    """c += f * (a times b) for structured jets of length NT; f a floating point number (exact factor)"""
    P1 = NT // 8
    for p in range(P1):
        for q in range(p + 1):
            mul8_acc(alo, ahi, 8 * q, blo, bhi, 8 * (p - q), clo, chi, 8 * p, f, f)

@njit(cache=True)
def pow0(s0, s1, alpha):
    """interval s^alpha for s > 0 and alpha in {-1.5, -1, -0.75, -0.5, 0.5, 0.75, 1.5}"""
    if not s0 > 0.0: return 0.0, 0.0, False
    if alpha == -1.0:
        v0, v1 = iinv(s0, s1)
        return v0, v1, True
    r0 = dn(np.sqrt(s0)); r1 = up(np.sqrt(s1)); a = abs(alpha)
    if a == 1.5: v0, v1 = imul(s0, s1, r0, r1)
    elif a == 0.5: v0 = r0; v1 = r1
    elif a == 0.75:
        q0 = dn(np.sqrt(r0)); q1 = up(np.sqrt(r1)); v0, v1 = imul(r0, r1, q0, q1)
    else: return 0.0, 0.0, False
    if alpha < 0.0: v0, v1 = iinv(v0, v1)
    return v0, v1, True

@njit(cache=True)
def spow(slo, shi, NT, alpha, ulo, uhi, ilo, ihi):
    """u = s^alpha and i = 1/s for a structured jet s with positive value. Block 0 by the chain rule; block p
    from  p s_0 u_p = sum_{q=1..p} ((alpha + 1) q - p) s_q u_{p-q}  (the identity s u' = alpha s' u)."""
    s0 = slo[0]; s1 = shi[0]
    v0, v1, ok = pow0(s0, s1, alpha)
    if not ok: return False
    i0, i1 = iinv(s0, s1)
    for d in range(NT):
        ulo[d] = 0.0; uhi[d] = 0.0; ilo[d] = 0.0; ihi[d] = 0.0
    ulo[0] = v0; uhi[0] = v1; ilo[0] = i0; ihi[0] = i1
    f0, f1 = imul(v0, v1, i0, i1); f0, f1 = imul(f0, f1, alpha, alpha)
    g0, g1 = imul(i0, i1, i0, i1)
    for d in range(1, 8):
        ulo[d], uhi[d] = imul(f0, f1, slo[d], shi[d])
        a, b = imul(g0, g1, slo[d], shi[d]); ilo[d] = -b; ihi[d] = -a
    P1 = NT // 8
    tlo = np.zeros(8); thi = np.zeros(8)
    for p in range(1, P1):
        k0, k1 = iinv(float(p), float(p))
        # inverse: s_0 i_p = - sum_{q=1..p} s_q i_{p-q}
        for d in range(8):
            tlo[d] = 0.0; thi[d] = 0.0
        for q in range(1, p + 1):
            mul8_acc(slo, shi, 8 * q, ilo, ihi, 8 * (p - q), tlo, thi, 0, -1.0, -1.0)
        mul8_acc(tlo, thi, 0, ilo, ihi, 0, ilo, ihi, 8 * p, 1.0, 1.0)
        for d in range(8):
            tlo[d] = 0.0; thi[d] = 0.0
        for q in range(1, p + 1):
            c = (alpha + 1.0) * q - p
            if c != 0.0: mul8_acc(slo, shi, 8 * q, ulo, uhi, 8 * (p - q), tlo, thi, 0, c, c)
        mul8_acc(tlo, thi, 0, ilo, ihi, 0, ulo, uhi, 8 * p, k0, k1)
    return True
