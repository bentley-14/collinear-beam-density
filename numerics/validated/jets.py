"""Interval jets and, built on them, rigorous enclosures over a box of: the two chart changes of lc.py with
their Jacobians, the energy relations of both charts and the radial velocity v with their gradients.

A jet is a pair of arrays (lo, hi). Length 8: entry 0 encloses the value on the box, entry 1 + j the partial
derivative with respect to variable j. Length 8 (P + 1): a structured jet (sj.py), a Taylor polynomial in the
family parameter sigma whose coefficients are such first-order jets. All operations below accept both.
"""
import numpy as np
from numba import njit
from ivl import dn, up, iadd, isub, imul, iinv
from red import A0L, A0H, B0L, B0H
from sj import sprod_acc, spow, mul8_acc

NJ = 8

@njit(cache=True)
def jvar(lo, hi, j):
    a = np.zeros(NJ); b = np.zeros(NJ); a[0] = lo; b[0] = hi; a[1 + j] = 1.0; b[1 + j] = 1.0
    return a, b

@njit(cache=True)
def jconst(lo, hi):
    a = np.zeros(NJ); b = np.zeros(NJ); a[0] = lo; b[0] = hi
    return a, b

@njit(cache=True)
def jadd(alo, ahi, blo, bhi):
    n = len(alo); c = np.zeros(n); d = np.zeros(n)
    for i in range(n): c[i], d[i] = iadd(alo[i], ahi[i], blo[i], bhi[i])
    return c, d

@njit(cache=True)
def jsub(alo, ahi, blo, bhi):
    n = len(alo); c = np.zeros(n); d = np.zeros(n)
    for i in range(n): c[i], d[i] = isub(alo[i], ahi[i], blo[i], bhi[i])
    return c, d

@njit(cache=True)
def jscale(alo, ahi, klo, khi):
    n = len(alo); c = np.zeros(n); d = np.zeros(n)
    for i in range(n): c[i], d[i] = imul(alo[i], ahi[i], klo, khi)
    return c, d

@njit(cache=True)
def jshift(alo, ahi, klo, khi):
    c = alo.copy(); d = ahi.copy(); c[0], d[0] = iadd(alo[0], ahi[0], klo, khi)
    return c, d

@njit(cache=True)
def jmul(alo, ahi, blo, bhi):
    n = len(alo); c = np.zeros(n); d = np.zeros(n)
    if n > NJ:
        sprod_acc(alo, ahi, blo, bhi, n, c, d, 1.0)
        return c, d
    c[0], d[0] = imul(alo[0], ahi[0], blo[0], bhi[0])
    for i in range(1, NJ):
        x, y = imul(alo[0], ahi[0], blo[i], bhi[i]); u, v = imul(alo[i], ahi[i], blo[0], bhi[0])
        c[i], d[i] = iadd(x, y, u, v)
    return c, d

@njit(cache=True)
def jsq(alo, ahi):
    """square, with the value enclosure nonnegative"""
    c, d = jmul(alo, ahi, alo, ahi)
    if alo[0] >= 0.0 or ahi[0] <= 0.0:
        m0 = min(abs(alo[0]), abs(ahi[0])); c[0] = max(c[0], dn(m0 * m0))
    else:
        c[0] = max(c[0], 0.0)
    return c, d

@njit(cache=True)
def jpow(alo, ahi, alpha):
    """a^alpha for a > 0, alpha in {-1.5, -1, -0.75, -0.5, 0.5, 0.75, 1.5}; ok = False if a is not positive"""
    n = len(alo); c = np.zeros(n); d = np.zeros(n)
    if n > NJ:
        t0 = np.zeros(n); t1 = np.zeros(n)
        ok = spow(alo, ahi, n, alpha, c, d, t0, t1)
        return c, d, ok
    s0 = alo[0]; s1 = ahi[0]
    if not s0 > 0.0: return c, d, False
    i0, i1 = iinv(s0, s1)
    if alpha == -1.0:
        v0 = i0; v1 = i1
    else:
        r0 = dn(np.sqrt(s0)); r1 = up(np.sqrt(s1)); a = abs(alpha)
        if a == 1.5: v0, v1 = imul(s0, s1, r0, r1)
        elif a == 0.5: v0 = r0; v1 = r1
        elif a == 0.75:
            q0 = dn(np.sqrt(r0)); q1 = up(np.sqrt(r1)); v0, v1 = imul(r0, r1, q0, q1)
        else: return c, d, False
        if alpha < 0.0: v0, v1 = iinv(v0, v1)
    c[0] = v0; d[0] = v1
    f0, f1 = imul(v0, v1, i0, i1); f0, f1 = imul(f0, f1, alpha, alpha)
    for i in range(1, NJ): c[i], d[i] = imul(f0, f1, alo[i], ahi[i])
    return c, d, True

@njit(cache=True)
def cjmul(arl, arh, ail, aih, brl, brh, bil, bih):
    x0, x1 = jmul(arl, arh, brl, brh); y0, y1 = jmul(ail, aih, bil, bih); rl, rh = jsub(x0, x1, y0, y1)
    x0, x1 = jmul(arl, arh, bil, bih); y0, y1 = jmul(ail, aih, brl, brh); il, ih = jadd(x0, x1, y0, y1)
    return rl, rh, il, ih

@njit(cache=True)
def cjinv(arl, arh, ail, aih):
    """1 / a for a complex jet; ok = False if the enclosure of |a|^2 is not positive"""
    x0, x1 = jsq(arl, arh); y0, y1 = jsq(ail, aih); n0, n1 = jadd(x0, x1, y0, y1)
    i0, i1, ok = jpow(n0, n1, -1.0)
    rl, rh = jmul(arl, arh, i0, i1); x0, x1 = jmul(ail, aih, i0, i1)
    return rl, rh, -x1, -x0, ok

@njit(cache=True)
def atan_small(t0, t1):
    """enclosure of arctan on [t0, t1], |t| <= 1/2 (alternating series t - t^3/3 + [0, t^5/5])"""
    out = np.zeros(2)
    for e in range(2):
        t = t0 if e == 0 else t1
        a = abs(t)
        a3 = a * a * a
        lo = dn(a - up(up(a3) / 3.0))
        a5 = up(up(a3) * up(a * a))
        hi = up(up(a - dn(dn(dn(a * a) * a) / 3.0)) + up(a5 / 5.0))
        if t >= 0.0: v = lo if e == 0 else hi
        else: v = -hi if e == 0 else -lo
        out[e] = v
    return out[0], out[1]

@njit(cache=True)
def cjarg(zrl, zrh, zil, zih, gre, gim, alo, ahi):
    """jet of arg z for a complex jet z near the floating point number g = gre + i gim, whose argument is
    enclosed by [alo, ahi]: arg z = arg g + arctan(Im(z conj g) / Re(z conj g)). ok = False if the box is
    too wide (Re(z conj g) <= 0 or |ratio| > 1/2). For structured jets the blocks p >= 1 come from
    p L_p = sum_{q=1..p} q z_q (1/z)_{p-q}  for L = log z (arg z = Im L)."""
    n = len(zrl); c = np.zeros(n); d = np.zeros(n)
    x0, x1 = imul(zrl[0], zrh[0], gre, gre); y0, y1 = imul(zil[0], zih[0], gim, gim); hr0, hr1 = iadd(x0, x1, y0, y1)
    x0, x1 = imul(zil[0], zih[0], gre, gre); y0, y1 = imul(zrl[0], zrh[0], gim, gim); hi0, hi1 = isub(x0, x1, y0, y1)
    if not hr0 > 0.0: return c, d, False
    i0, i1 = iinv(hr0, hr1)
    t0, t1 = imul(hi0, hi1, i0, i1)
    if t0 < -0.5 or t1 > 0.5: return c, d, False
    a0, a1 = atan_small(t0, t1)
    c[0], d[0] = iadd(a0, a1, alo, ahi)
    # gradient: (x dy - y dx) / (x^2 + y^2)
    x0, x1 = imul(zrl[0], zrh[0], zrl[0], zrh[0]); x0 = max(x0, 0.0)
    y0, y1 = imul(zil[0], zih[0], zil[0], zih[0]); y0 = max(y0, 0.0)
    n0, n1 = iadd(x0, x1, y0, y1)
    if not n0 > 0.0: return c, d, False
    m0, m1 = iinv(n0, n1)
    for i in range(1, NJ):
        x0, x1 = imul(zrl[0], zrh[0], zil[i], zih[i]); y0, y1 = imul(zil[0], zih[0], zrl[i], zrh[i])
        x0, x1 = isub(x0, x1, y0, y1)
        c[i], d[i] = imul(x0, x1, m0, m1)
    if n > NJ:
        wrl, wrh, wil, wih, ok = cjinv(zrl, zrh, zil, zih)
        if not ok: return c, d, False
        for p in range(1, n // 8):
            k0, k1 = iinv(float(p), float(p))
            for q in range(1, p + 1):
                f0, f1 = imul(k0, k1, float(q), float(q))
                # imaginary part of z_q (1/z)_{p-q}:  zr wi + zi wr
                mul8_acc(zrl, zrh, 8 * q, wil, wih, 8 * (p - q), c, d, 8 * p, f0, f1)
                mul8_acc(zil, zih, 8 * q, wrl, wrh, 8 * (p - q), c, d, 8 * p, f0, f1)
    return c, d, True

@njit(cache=True)
def ident_jets(Xlo, Xhi):
    """first-order jets of the 7 coordinate functions on the box X"""
    Jl = np.zeros((7, NJ)); Jh = np.zeros((7, NJ))
    for n in range(7):
        Jl[n, 0] = Xlo[n]; Jh[n, 0] = Xhi[n]; Jl[n, 1 + n] = 1.0; Jh[n, 1 + n] = 1.0
    return Jl, Jh

@njit(cache=True)
def to_lc_jets(Jl, Jh, clo, chi, gre, gim, hre, him, alo, ahi, Ol, Oh):
    """Chart of red.py -> regular chart, applied to jets (7, NT) of the seven state functions. clo, chi:
    enclosure of the pair matrix; g: floating point number near xi (branch of the square root); h: floating
    point number near D2 with arg h in [alo, ahi]. Returns 0 on success."""
    xl = Jl[0]; xh = Jh[0]; yl = Jl[1]; yh = Jh[1]; al = Jl[2]; ah = Jh[2]; bl = Jl[3]; bh = Jh[3]
    cl = Jl[4]; ch = Jh[4]; dl = Jl[5]; dh = Jh[5]; pl = Jl[6]; ph = Jh[6]
    # D_j = c_j1 + c_j2 zeta,   B_j = c_j1 beta_1 + c_j2 beta_2
    D1rl, D1rh = jscale(xl, xh, clo[0, 1], chi[0, 1]); D1rl, D1rh = jshift(D1rl, D1rh, clo[0, 0], chi[0, 0]); D1il, D1ih = jscale(yl, yh, clo[0, 1], chi[0, 1])
    D2rl, D2rh = jscale(xl, xh, clo[1, 1], chi[1, 1]); D2rl, D2rh = jshift(D2rl, D2rh, clo[1, 0], chi[1, 0]); D2il, D2ih = jscale(yl, yh, clo[1, 1], chi[1, 1])
    u0, u1 = jscale(al, ah, clo[0, 0], chi[0, 0]); v0, v1 = jscale(cl, ch, clo[0, 1], chi[0, 1]); B1rl, B1rh = jadd(u0, u1, v0, v1)
    u0, u1 = jscale(bl, bh, clo[0, 0], chi[0, 0]); v0, v1 = jscale(dl, dh, clo[0, 1], chi[0, 1]); B1il, B1ih = jadd(u0, u1, v0, v1)
    u0, u1 = jscale(al, ah, clo[1, 0], chi[1, 0]); v0, v1 = jscale(cl, ch, clo[1, 1], chi[1, 1]); B2rl, B2rh = jadd(u0, u1, v0, v1)
    u0, u1 = jscale(bl, bh, clo[1, 0], chi[1, 0]); v0, v1 = jscale(dl, dh, clo[1, 1], chi[1, 1]); B2il, B2ih = jadd(u0, u1, v0, v1)
    Irl, Irh, Iil, Iih, ok = cjinv(D2rl, D2rh, D2il, D2ih)
    if not ok: return 1
    # m = (|D2|^2 / N)^(3/4)
    u0, u1 = jsq(xl, xh); v0, v1 = jsq(yl, yh); N0, N1 = jadd(u0, u1, v0, v1); N0, N1 = jshift(N0, N1, 1.0, 1.0)
    u0, u1 = jsq(D2rl, D2rh); v0, v1 = jsq(D2il, D2ih); q0, q1 = jadd(u0, u1, v0, v1)
    iN0, iN1, ok = jpow(N0, N1, -1.0)
    if not ok: return 1
    q0, q1 = jmul(q0, q1, iN0, iN1)
    m0, m1, ok = jpow(q0, q1, 0.75)
    if not ok: return 1
    # xi = g sqrt(w / g^2),  w = D1 / D2
    wrl, wrh, wil, wih = cjmul(D1rl, D1rh, D1il, D1ih, Irl, Irh, Iil, Iih)
    g2r0, g2r1 = imul(gre, gre, gre, gre); x0, x1 = imul(gim, gim, gim, gim); g2r0, g2r1 = isub(g2r0, g2r1, x0, x1)
    g2i0, g2i1 = imul(gre, gre, gim, gim); g2i0, g2i1 = imul(g2i0, g2i1, 2.0, 2.0)
    x0, x1 = imul(g2r0, g2r1, g2r0, g2r1); y0, y1 = imul(g2i0, g2i1, g2i0, g2i1); n0, n1 = iadd(max(x0, 0.0), x1, max(y0, 0.0), y1)
    if not n0 > 0.0: return 1
    i0, i1 = iinv(n0, n1)
    kr0, kr1 = imul(g2r0, g2r1, i0, i1); ki0, ki1 = imul(g2i0, g2i1, i0, i1); ki0, ki1 = -ki1, -ki0     # 1 / g^2
    u0, u1 = jscale(wrl, wrh, kr0, kr1); v0, v1 = jscale(wil, wih, ki0, ki1); trl, trh = jsub(u0, u1, v0, v1)
    u0, u1 = jscale(wrl, wrh, ki0, ki1); v0, v1 = jscale(wil, wih, kr0, kr1); til, tih = jadd(u0, u1, v0, v1)
    u0, u1 = jsq(trl, trh); v0, v1 = jsq(til, tih); n0_, n1_ = jadd(u0, u1, v0, v1)
    at0, at1, ok = jpow(n0_, n1_, 0.5)
    if not ok: return 1
    A0, A1 = jadd(at0, at1, trl, trh); A0, A1 = jscale(A0, A1, 0.5, 0.5)
    sr0, sr1, ok = jpow(A0, A1, 0.5)
    if not ok: return 1
    is0, is1, ok = jpow(A0, A1, -0.5)
    if not ok: return 1
    si0, si1 = jmul(til, tih, is0, is1); si0, si1 = jscale(si0, si1, 0.5, 0.5)
    u0, u1 = jscale(sr0, sr1, gre, gre); v0, v1 = jscale(si0, si1, gim, gim); xrl, xrh = jsub(u0, u1, v0, v1)
    u0, u1 = jscale(sr0, sr1, gim, gim); v0, v1 = jscale(si0, si1, gre, gre); xil, xih = jadd(u0, u1, v0, v1)
    # nu = m B2 / D2,   omega = conj(xi) m B1 / (2 D2)
    tr0, tr1, ti0, ti1 = cjmul(B2rl, B2rh, B2il, B2ih, Irl, Irh, Iil, Iih)
    nrl, nrh = jmul(tr0, tr1, m0, m1); nil, nih = jmul(ti0, ti1, m0, m1)
    tr0, tr1, ti0, ti1 = cjmul(B1rl, B1rh, B1il, B1ih, Irl, Irh, Iil, Iih)
    tr0, tr1 = jmul(tr0, tr1, m0, m1); ti0, ti1 = jmul(ti0, ti1, m0, m1)
    cx0, cx1 = jscale(xil, xih, -1.0, -1.0)
    orl, orh, oil, oih = cjmul(xrl, xrh, cx0, cx1, tr0, tr1, ti0, ti1)
    orl, orh = jscale(orl, orh, 0.5, 0.5); oil, oih = jscale(oil, oih, 0.5, 0.5)
    # phi = psi + arg D2
    ar0, ar1, ok = cjarg(D2rl, D2rh, D2il, D2ih, hre, him, alo, ahi)
    if not ok: return 2
    fl, fh = jadd(pl, ph, ar0, ar1)
    Ol[0] = xrl; Oh[0] = xrh; Ol[1] = xil; Oh[1] = xih; Ol[2] = orl; Oh[2] = orh; Ol[3] = oil; Oh[3] = oih
    Ol[4] = nrl; Oh[4] = nrh; Ol[5] = nil; Oh[5] = nih; Ol[6] = fl; Oh[6] = fh
    return 0

@njit(cache=True)
def from_lc_jets(Jl, Jh, clo, chi, hre, him, alo, ahi, Ol, Oh):
    """Regular chart -> chart of red.py, applied to jets (7, NT). h: floating point number near
    E1 = c11 xi^2 + c12 with arg h in [alo, ahi]. Returns 0 on success."""
    pl = Jl[0]; ph = Jh[0]; ql = Jl[1]; qh = Jh[1]; orl = Jl[2]; orh = Jh[2]; oil = Jl[3]; oih = Jh[3]
    nrl = Jl[4]; nrh = Jh[4]; nil = Jl[5]; nih = Jh[5]; fl = Jl[6]; fh = Jh[6]
    p20, p21 = jsq(pl, ph); q20, q21 = jsq(ql, qh)
    m20, m21 = jadd(p20, p21, q20, q21)                         # |xi|^2
    s2r0, s2r1 = jsub(p20, p21, q20, q21)                       # xi^2
    s2i0, s2i1 = jmul(pl, ph, ql, qh); s2i0, s2i1 = jscale(s2i0, s2i1, 2.0, 2.0)
    E1rl, E1rh = jscale(s2r0, s2r1, clo[0, 0], chi[0, 0]); E1rl, E1rh = jshift(E1rl, E1rh, clo[0, 1], chi[0, 1]); E1il, E1ih = jscale(s2i0, s2i1, clo[0, 0], chi[0, 0])
    E2rl, E2rh = jscale(s2r0, s2r1, clo[1, 0], chi[1, 0]); E2rl, E2rh = jshift(E2rl, E2rh, clo[1, 1], chi[1, 1]); E2il, E2ih = jscale(s2i0, s2i1, clo[1, 0], chi[1, 0])
    Irl, Irh, Iil, Iih, ok = cjinv(E1rl, E1rh, E1il, E1ih)
    if not ok: return 1
    zrl, zrh, zil, zih = cjmul(E2rl, E2rh, E2il, E2ih, Irl, Irh, Iil, Iih)
    u0, u1 = jsq(m20, m21); u0, u1 = jshift(u0, u1, 1.0, 1.0)
    mp0, mp1, ok = jpow(u0, u1, 0.75)
    if not ok: return 1
    im0, im1, ok = jpow(m20, m21, -1.0)
    if not ok: return 1
    # h = 2 omega / conj(xi) = 2 omega xi / |xi|^2
    hr0, hr1, hi0, hi1 = cjmul(orl, orh, oil, oih, pl, ph, ql, qh)
    hr0, hr1 = jmul(hr0, hr1, im0, im1); hr0, hr1 = jscale(hr0, hr1, 2.0, 2.0)
    hi0, hi1 = jmul(hi0, hi1, im0, im1); hi0, hi1 = jscale(hi0, hi1, 2.0, 2.0)
    for j in range(2):
        u0, u1 = jscale(hr0, hr1, clo[j, 0], chi[j, 0]); v0, v1 = jscale(nrl, nrh, clo[j, 1], chi[j, 1]); tr0, tr1 = jadd(u0, u1, v0, v1)
        u0, u1 = jscale(hi0, hi1, clo[j, 0], chi[j, 0]); v0, v1 = jscale(nil, nih, clo[j, 1], chi[j, 1]); ti0, ti1 = jadd(u0, u1, v0, v1)
        br0, br1, bi0, bi1 = cjmul(tr0, tr1, ti0, ti1, Irl, Irh, Iil, Iih)
        br0, br1 = jmul(br0, br1, mp0, mp1); bi0, bi1 = jmul(bi0, bi1, mp0, mp1)
        Ol[2 + 2 * j] = br0; Oh[2 + 2 * j] = br1; Ol[3 + 2 * j] = bi0; Oh[3 + 2 * j] = bi1
    ar0, ar1, ok = cjarg(E1rl, E1rh, E1il, E1ih, hre, him, alo, ahi)
    if not ok: return 2
    sl, sh = jadd(fl, fh, ar0, ar1)
    Ol[0] = zrl; Oh[0] = zrh; Ol[1] = zil; Oh[1] = zih; Ol[6] = sl; Oh[6] = sh
    return 0

@njit(cache=True)
def G_lc_jets(Jl, Jh):
    """jet of G_R = |omega|^2 - b0/2 - |xi|^2 W on jets (>= 6, NT) of the state functions. Returns (lo, hi, ok)."""
    pl = Jl[0]; ph = Jh[0]; ql = Jl[1]; qh = Jh[1]; orl = Jl[2]; orh = Jh[2]; oil = Jl[3]; oih = Jh[3]
    nrl = Jl[4]; nrh = Jh[4]; nil = Jl[5]; nih = Jh[5]
    n = Jl.shape[1]
    p20, p21 = jsq(pl, ph); q20, q21 = jsq(ql, qh)
    m20, m21 = jadd(p20, p21, q20, q21)
    s2r0, s2r1 = jsub(p20, p21, q20, q21)
    s2i0, s2i1 = jmul(pl, ph, ql, qh); s2i0, s2i1 = jscale(s2i0, s2i1, 2.0, 2.0)
    W0 = np.zeros(n); W1 = np.zeros(n)
    for sgn in (1.0, -1.0):
        Lr0, Lr1 = jscale(s2r0, s2r1, B0L, B0H); Li0, Li1 = jscale(s2i0, s2i1, B0L, B0H)
        if sgn < 0: Lr0, Lr1 = jscale(Lr0, Lr1, -1.0, -1.0); Li0, Li1 = jscale(Li0, Li1, -1.0, -1.0)
        Lr0, Lr1 = jshift(Lr0, Lr1, A0L, A0H)
        u0, u1 = jsq(Lr0, Lr1); v0, v1 = jsq(Li0, Li1); n0, n1 = jadd(u0, u1, v0, v1)
        r0, r1, ok = jpow(n0, n1, -0.5)
        if not ok: return W0, W1, False
        W0, W1 = jadd(W0, W1, r0, r1)
    W0, W1 = jscale(W0, W1, 0.5, 0.5)
    u0, u1 = jsq(nrl, nrh); v0, v1 = jsq(nil, nih); u0, u1 = jadd(u0, u1, v0, v1); u0, u1 = jscale(u0, u1, 0.25, 0.25)
    W0, W1 = jsub(W0, W1, u0, u1)
    u0, u1 = jsq(orl, orh); v0, v1 = jsq(oil, oih); G0, G1 = jadd(u0, u1, v0, v1)
    hb0, hb1 = imul(B0L, B0H, 0.5, 0.5)
    G0, G1 = jshift(G0, G1, -hb1, -hb0)
    u0, u1 = jmul(m20, m21, W0, W1)
    G0, G1 = jsub(G0, G1, u0, u1)
    return G0, G1, True

@njit(cache=True)
def G_s_jets(Jl, Jh):
    """jet of the energy relation of red.py, G = (|beta_1|^2 + |beta_2|^2)/2 - N^(3/2) (b0 + 1/|l+| + 1/|l-|),
    l+- = a0 zeta +- b0, on jets (>= 6, NT) of the state functions. Returns (lo, hi, ok)."""
    xl = Jl[0]; xh = Jh[0]; yl = Jl[1]; yh = Jh[1]
    n = Jl.shape[1]
    u0, u1 = jsq(xl, xh); v0, v1 = jsq(yl, yh); N0, N1 = jadd(u0, u1, v0, v1); N0, N1 = jshift(N0, N1, 1.0, 1.0)
    M0, M1, ok = jpow(N0, N1, 1.5)
    if not ok: return M0, M1, False
    U0 = np.zeros(n); U1 = np.zeros(n); U0[0] = B0L; U1[0] = B0H
    lx0, lx1 = jscale(xl, xh, A0L, A0H); ly0, ly1 = jscale(yl, yh, A0L, A0H)
    for sgn in (1.0, -1.0):
        if sgn > 0: px0, px1 = jshift(lx0, lx1, B0L, B0H)
        else: px0, px1 = jshift(lx0, lx1, -B0H, -B0L)
        u0, u1 = jsq(px0, px1); v0, v1 = jsq(ly0, ly1); s0, s1 = jadd(u0, u1, v0, v1)
        r0, r1, ok = jpow(s0, s1, -0.5)
        if not ok: return M0, M1, False
        U0, U1 = jadd(U0, U1, r0, r1)
    K0 = np.zeros(n); K1 = np.zeros(n)
    for c in range(2, 6):
        u0, u1 = jsq(Jl[c], Jh[c]); K0, K1 = jadd(K0, K1, u0, u1)
    K0, K1 = jscale(K0, K1, 0.5, 0.5)
    u0, u1 = jmul(M0, M1, U0, U1)
    G0, G1 = jsub(K0, K1, u0, u1)
    return G0, G1, True

@njit(cache=True)
def v_jets(Jl, Jh):
    """jet of v = (Re beta_1 + Re(conj(zeta) beta_2)) / N on jets of the state functions of red.py"""
    u0, u1 = jsq(Jl[0], Jh[0]); v0, v1 = jsq(Jl[1], Jh[1]); N0, N1 = jadd(u0, u1, v0, v1); N0, N1 = jshift(N0, N1, 1.0, 1.0)
    i0, i1, ok = jpow(N0, N1, -1.0)
    u0, u1 = jmul(Jl[0], Jh[0], Jl[4], Jh[4]); v0, v1 = jmul(Jl[1], Jh[1], Jl[5], Jh[5])
    n0, n1 = jadd(u0, u1, v0, v1); n0, n1 = jadd(n0, n1, Jl[2], Jh[2])
    r0, r1 = jmul(n0, n1, i0, i1)
    return r0, r1, ok

def _unpack(Ol, Oh, Ylo, Yhi, Jlo, Jhi):
    for k in range(7):
        Ylo[k] = Ol[k, 0]; Yhi[k] = Oh[k, 0]
        for j in range(7):
            Jlo[k, j] = Ol[k, 1 + j]; Jhi[k, j] = Oh[k, 1 + j]

_unpack = njit(cache=True)(_unpack)

@njit(cache=True)
def to_lc_box(Xlo, Xhi, clo, chi, gre, gim, hre, him, alo, ahi, Ylo, Yhi, Jlo, Jhi):
    """to_lc_jets on a box: enclosure Y of the image and J of the Jacobian. Returns 0 on success."""
    Jl, Jh = ident_jets(Xlo, Xhi); Ol = np.zeros((7, NJ)); Oh = np.zeros((7, NJ))
    code = to_lc_jets(Jl, Jh, clo, chi, gre, gim, hre, him, alo, ahi, Ol, Oh)
    if code == 0: _unpack(Ol, Oh, Ylo, Yhi, Jlo, Jhi)
    return code

@njit(cache=True)
def from_lc_box(Xlo, Xhi, clo, chi, hre, him, alo, ahi, Ylo, Yhi, Jlo, Jhi):
    """from_lc_jets on a box: enclosure Y of the image and J of the Jacobian. Returns 0 on success."""
    Jl, Jh = ident_jets(Xlo, Xhi); Ol = np.zeros((7, NJ)); Oh = np.zeros((7, NJ))
    code = from_lc_jets(Jl, Jh, clo, chi, hre, him, alo, ahi, Ol, Oh)
    if code == 0: _unpack(Ol, Oh, Ylo, Yhi, Jlo, Jhi)
    return code

@njit(cache=True)
def G_lc_box(Xlo, Xhi, glo, ghi):
    """Enclosure over the box (first six components) of G_R (returned) and of its gradient (glo, ghi)."""
    X0 = np.zeros(7); X1 = np.zeros(7)
    for j in range(6):
        X0[j] = Xlo[j]; X1[j] = Xhi[j]
    Jl, Jh = ident_jets(X0, X1)
    G0, G1, ok = G_lc_jets(Jl, Jh)
    for j in range(6):
        glo[j] = G0[1 + j]; ghi[j] = G1[1 + j]
    return G0[0], G1[0], ok
