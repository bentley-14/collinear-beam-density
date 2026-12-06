"""The compact set of the pieces: field hS of ComputedCertificate.ComputedInterval.

    KSET=1 python3 verify_chain.py runs/a_plus [FIRST LAST]     writes nothing itself but stdout; reproduce.sh keeps it
                                                                 in runs/<chain>[_F_L].kset.out, and this module writes
                                                                 runs/<chain>[_F_L].kset.json

hS says: for every sigma in [-w, w], every segment i < N and every t in [0, segDur i], the Lean piece
segPiece i t lies in Clustering.Kset n delta B = {w : N(w) <= n, delta <= P(w), delta <= M(w),
w2^2 + w3^2 + w4^2 + w5^2 <= B}, with (CollisionManifold.lean, State.ofVec w = (x, y, a, b, c, d) = (w0, ..., w5))
    N = 1 + x^2 + y^2,   P = (a0 x + b0)^2 + (a0 y)^2,   M = (a0 x - b0)^2 + (a0 y)^2,   a0 = sqrt(3/2), b0 = sqrt(1/2).

Which pieces (EndToEnd.segPiece, segDur): all segments i < N, in both charts.
  * lc i = false (chart of red.py): the piece is gammaR i, the solution of fieldVec on [0, dR i]; here directly the
    validated tube of the flow of red.py from the hull of node i.
  * lc i = true (regular chart of lc.py, pair 23): the piece is lcPiece (y i) (T i), a solution of fieldVec on
    [0, int_0^T theta] from fromLC (y 0) to fromLC (y T), collision free (LCPieceSpec). By uniqueness of solutions on
    the regular set it is t -> fromLC pair23 (y i s(t)), s(t) the inverse of the time change, so its image is
    fromLC pair23 of the image of y i on [0, T i]. The bounds are evaluated in the regular chart on the tube of y
    and mapped by the exact formulas below. (The identification of lcPiece with fromLC o y o s is the uniqueness
    argument just given, the same argument that lc_segment_angle uses; the output records it under the key
    L_claim, as an identification of a program object with a Lean object.)
The two tails (before node 0, after node N) are not pieces and are not covered by hS.

The pieces of all sigma in [-w, w] start in the hull of node i, {xh_i + sigma th_i + sigma^2 t2h_i +- rad_i}, which
contains the certified node by the Krawczyk test of the interval. The integration is that of family.seg_sig (the
structured jets over the hull, the same step sequence and acceptance rules, the mean-value intersection with the
centre), without the chart change at the end (the piece is the flow in the chart of node i only). At every
accepted step, lc.gstep_r is applied to the value box at the start of the step (an enclosure of all states of all
pieces at that time) with derivative order 0; its a-priori box B satisfies X + [0, h] f(B) in B, so every solution
from X stays in B on the whole step. If that fails, the step is cut into 2^k equal parts (k <= 8). N, P, M and the
sum of squares are evaluated on every such box in interval arithmetic with outward rounding.

Formulas in the regular chart, pair 23 (c = [[1/2, -s], [-s, -1/2]], s = sqrt(3)/2, exactly orthogonal), with
X = xi^2, m2 = |xi|^2, E1 = X/2 - s, E2 = -s X - 1/2 (CertificateChart.fromLC):
    zeta = E2 / E1, |E1|^2 + |E2|^2 = |X|^2 + 1 (c orthogonal), so N = (1 + m2^2) / |E1|^2 = 4 (1 + m2^2) / D,
    D = (Re X - sqrt 3)^2 + (Im X)^2 = 4 |E1|^2;
    a0 E2 + b0 E1 = -(b0 X + a0), a0 E2 - b0 E1 = -sqrt(2) X (coefficients computed exactly), so
    P = 4 |b0 X + a0|^2 / D,  M = 8 m2^2 / D;
    beta = (m' / E1) c (2 omega / conj xi, nu), m' = (1 + m2^2)^(3/4), so
    |beta_1|^2 + |beta_2|^2 = 4 (1 + m2^2)^(3/2) (4 |omega|^2 / m2 + |nu|^2) / D.
test(): these against lc.from_lc at random points.

Where the tube of a regular-chart segment does not exclude xi = 0 (lower bound of m2 = 0; then M >= 0 only and the
sum of squares is unbounded), the segment is redone as in family.lc_clearance: the parameter interval is cut into
cells (bisected up to FALLBACK_DEPTH times), the hull of node i over each cell is formed exactly (fractions) and
flown with lc.gstep_r (order 12, m = 2, 8, 32, 128 equal steps, m h = T checked exactly), the bounds taken on the
a-priori tubes of all steps. The same fallback is used for a segment of red.py whose bounds fail.

Choice of n, delta, B: n = the upper bound of N rounded up, delta = the lower bound of min(P, M) rounded down, B = the
upper bound of the sum of squares rounded up, each to 6 significant decimal digits, printed as exact decimal
rationals; per interval, and the global triple (largest n, smallest delta, largest B) that serves every interval
(Kset is monotone in the three numbers). The inequalities n >= bound, delta <= bound, B >= bound and delta > 0 are
checked in exact rational arithmetic (fractions.Fraction of the binary64 bounds).
"""
import os, sys, json, time, math
from fractions import Fraction as Q
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR
import numpy as np
from numba import njit, prange
from ivl import dn, up, iadd, isub, imul
from red import A0L, A0H, B0L, B0H
from lc import gstep_r
from family import gstep_j, _mean_value, NT

S3L = np.nextafter(np.sqrt(3.0), 0.0); S3H = np.nextafter(np.sqrt(3.0), 4.0)   # sqrt(3) lies between
NST = 8           # stats: 0 N_hi, 1 P_lo, 2 M_lo, 3 S_hi, 4 tube boxes, 5 substep splits, 6 min |xi|^2 lo, 7 unused
FALLBACK_DEPTH = 4

@njit(inline="always")
def isq(lo, hi):
    if lo >= 0.0: return dn(lo * lo), up(hi * hi)
    if hi <= 0.0: return dn(hi * hi), up(lo * lo)
    return 0.0, up(max(lo * lo, hi * hi))

@njit(cache=True)
def bounds_box(kind, lo, hi, st):
    """update st with N_hi, P_lo, M_lo, S_hi over the box [lo, hi] (7 components, the last the angle) of the chart
    kind (0: red.py, 1: regular chart of pair 23)"""
    if kind == 0:
        xx = isq(lo[0], hi[0]); yy = isq(lo[1], hi[1])
        Nh = up(up(1.0 + xx[1]) + yy[1])
        ax0, ax1 = imul(lo[0], hi[0], A0L, A0H); ay0, ay1 = imul(lo[1], hi[1], A0L, A0H)
        ayy = isq(ay0, ay1)
        u0, u1 = iadd(ax0, ax1, B0L, B0H); uu = isq(u0, u1)
        v0, v1 = isub(ax0, ax1, B0L, B0H); vv = isq(v0, v1)
        Pl = dn(uu[0] + ayy[0]); Ml = dn(vv[0] + ayy[0])
        Sh = 0.0
        for c in range(2, 6): Sh = up(Sh + isq(lo[c], hi[c])[1])
        m2l = np.inf
    else:
        a = isq(lo[0], hi[0]); b = isq(lo[1], hi[1])
        m20, m21 = iadd(a[0], a[1], b[0], b[1]); m20 = max(m20, 0.0)
        Xr0, Xr1 = isub(a[0], a[1], b[0], b[1])
        Xi0, Xi1 = imul(lo[0], hi[0], lo[1], hi[1]); Xi0, Xi1 = imul(Xi0, Xi1, 2.0, 2.0)
        d0, d1 = isub(Xr0, Xr1, S3L, S3H)
        p = isq(d0, d1); q = isq(Xi0, Xi1)
        D0, D1 = iadd(p[0], p[1], q[0], q[1])
        m4 = isq(m20, m21)
        if not D0 > 0.0:
            st[0] = np.inf; st[1] = 0.0; st[2] = 0.0; st[3] = np.inf; st[6] = min(st[6], m20); return
        Nh = up(up(4.0 * up(1.0 + m4[1])) / D0)
        L0, L1 = imul(Xr0, Xr1, B0L, B0H); L0, L1 = iadd(L0, L1, A0L, A0H)
        K0, K1 = imul(Xi0, Xi1, B0L, B0H)
        l2 = isq(L0, L1); k2 = isq(K0, K1)
        Pl = dn(dn(4.0 * dn(l2[0] + k2[0])) / D1)
        Ml = dn(dn(8.0 * m4[0]) / D1)
        if m20 > 0.0:
            o = up(isq(lo[2], hi[2])[1] + isq(lo[3], hi[3])[1])
            n2 = up(isq(lo[4], hi[4])[1] + isq(lo[5], hi[5])[1])
            qq = up(up(up(4.0 * o) / m20) + n2)
            t = up(1.0 + m4[1]); t32 = up(t * up(np.sqrt(t)))
            Sh = up(up(4.0 * up(t32 * qq)) / D0)
        else:
            Sh = np.inf
        m2l = m20
    st[0] = max(st[0], Nh); st[1] = min(st[1], Pl); st[2] = min(st[2], Ml); st[3] = max(st[3], Sh)
    st[6] = min(st[6], m2l); st[4] += 1.0

@njit(cache=True)
def tube_step(kind, Xlo, Xhi, h, K, st):
    """a-priori tubes of the flow for the time h from the box X, the step cut into 2^k equal parts if needed (the
    end box of each part, an enclosure of all solutions at that time, starts the next); the bounds of every tube go
    into st. Returns 0 on success."""
    n = 7
    ylo = np.zeros(n); yhi = np.zeros(n); blo = np.zeros(n); bhi = np.zeros(n)
    alo = np.zeros((1, 1)); ahi = np.zeros((1, 1)); rem = np.zeros(2)
    for k in range(9):
        parts = 1 << k
        hk = h / parts                                   # a power of two: exact, parts * hk = h
        xlo = Xlo.copy(); xhi = Xhi.copy(); ok = True
        tmp = st.copy()
        for j in range(parts):
            if gstep_r(kind, xlo, xhi, hk, K, 0, ylo, yhi, alo, ahi, blo, bhi, rem) != 0: ok = False; break
            good = True
            for c in range(n):
                if not (np.isfinite(blo[c]) and np.isfinite(bhi[c]) and blo[c] <= bhi[c] and ylo[c] <= yhi[c]): good = False
            if not good: ok = False; break
            bounds_box(kind, blo, bhi, tmp)
            for c in range(n):
                xlo[c] = ylo[c]; xhi[c] = yhi[c]
        if ok:
            for c in range(NST): st[c] = tmp[c]
            st[5] += k
            return 0
    return 1

@njit(cache=True)
def seg_kset(kind0, cin, th, t2h, w, rad, T, hmax, K, st):
    """the step loop of family.seg_sig (same jets, clock, acceptance and mean-value intersection) with the tube
    bounds of every accepted step; no chart change. Returns 0 on success, 10 + code if a tube fails."""
    n = 7
    Jlo = np.zeros((n, NT)); Jhi = np.zeros((n, NT)); Olo = np.zeros((n, NT)); Ohi = np.zeros((n, NT))
    clo = np.zeros(n); chi = np.zeros(n)
    w2 = up(w * w)
    for i in range(n):
        clo[i] = cin[i]; chi[i] = cin[i]
        a, b = imul(th[i], th[i], -w, w)
        x, y = imul(t2h[i], t2h[i], 0.0, w2); a, b = iadd(a, b, x, y)
        a, b = iadd(a, b, cin[i], cin[i])
        Jlo[i, 0] = dn(a - rad[i]); Jhi[i, 0] = up(b + rad[i])
        Jlo[i, 1 + i] = 1.0; Jhi[i, 1 + i] = 1.0
        x, y = imul(t2h[i], t2h[i], -2.0 * w, 2.0 * w)
        Jlo[i, 8], Jhi[i, 8] = iadd(x, y, th[i], th[i])
        Jlo[i, 16] = t2h[i]; Jhi[i, 16] = t2h[i]
    dlo = np.zeros(n); dhi = np.zeros(n); elo = np.zeros((1, 1)); ehi = np.zeros((1, 1)); blo = np.zeros(n); bhi = np.zeros(n)
    rem = np.zeros(2); tub = np.zeros((2, 2)); vlo = np.zeros(n); vhi = np.zeros(n)
    total_ticks = 1 << 40
    tick_cap = total_ticks
    while tick_cap > 1 and T * (tick_cap / total_ticks) > hmax:
        tick_cap //= 2
    if not (T >= 1e-200 and T * (tick_cap / total_ticks) <= hmax): return 1
    used_ticks = 0
    step_ticks = tick_cap
    while used_ticks < total_ticks:
        while step_ticks > total_ticks - used_ticks:
            step_ticks //= 2
        hh = T * (step_ticks / total_ticks)
        code = gstep_j(kind0, Jlo, Jhi, hh, K, Olo, Ohi, rem, tub)
        bad = code != 0 or rem[0] > 1e-13 or rem[1] > 1e-11
        if not bad:
            w0 = 0.0; w1 = 0.0
            for i in range(6):
                w0 = max(w0, Jhi[i, 0] - Jlo[i, 0]); w1 = max(w1, Ohi[i, 0] - Olo[i, 0])
            if w1 > 1.5 * w0 + 1e-10: bad = True
        if not bad:
            if gstep_r(kind0, clo, chi, hh, K, 0, dlo, dhi, elo, ehi, blo, bhi, rem) != 0 or rem[0] > 1e-16: bad = True
        if bad:
            if step_ticks == 1 or 0.5 * hh < 1e-8: return 1
            step_ticks //= 2
            continue
        # the tube of this step, from the value box at its start
        for i in range(n):
            vlo[i] = Jlo[i, 0]; vhi[i] = Jhi[i, 0]
        tc = tube_step(kind0, vlo, vhi, hh, 12, st)
        if tc != 0: return 10 + tc
        for i in range(n):
            clo[i] = dlo[i]; chi[i] = dhi[i]
        _mean_value(Olo, Ohi, clo, chi, rad, w)
        for i in range(n):
            if Olo[i, 0] > Ohi[i, 0]: return 7
            for d in range(NT):
                Jlo[i, d] = Olo[i, d]; Jhi[i, d] = Ohi[i, d]
        used_ticks += step_ticks
        step_ticks = min(tick_cap, 2 * step_ticks)
    return 0

@njit(parallel=True, cache=True)
def all_kset(xh, th, t2h, w, rad, dts, kind, hmax, K):
    N = xh.shape[0] - 1
    S = np.zeros((N, NST)); code = np.zeros(N, np.int64)
    for i in prange(N):
        cin = np.zeros(7); t7 = np.zeros(7); u7 = np.zeros(7); r7 = np.zeros(7)
        for c in range(6):
            cin[c] = xh[i, c]; t7[c] = th[i, c]; u7[c] = t2h[i, c]; r7[c] = rad[i, c]
        st = np.zeros(NST); st[0] = 0.0; st[1] = np.inf; st[2] = np.inf; st[3] = 0.0; st[6] = np.inf
        code[i] = seg_kset(kind[i], cin, t7, u7, w, r7, dts[i], hmax, K, st)
        for c in range(NST): S[i, c] = st[c]
    return S, code

@njit(cache=True)
def replay(kind, lo, hi, h, m, order, st):
    """m steps of lc.gstep_r (order `order`, no derivatives) from the box [lo, hi], bounds on every a-priori tube"""
    n = 7
    xlo = lo.copy(); xhi = hi.copy()
    ylo = np.zeros(n); yhi = np.zeros(n); blo = np.zeros(n); bhi = np.zeros(n)
    alo = np.zeros((1, 1)); ahi = np.zeros((1, 1)); rem = np.zeros(2)
    for j in range(m):
        if gstep_r(kind, xlo, xhi, h, order, 0, ylo, yhi, alo, ahi, blo, bhi, rem) != 0: return 1
        for c in range(n):
            if not (np.isfinite(blo[c]) and np.isfinite(bhi[c]) and blo[c] <= bhi[c] and ylo[c] <= yhi[c]): return 2
        bounds_box(kind, blo, bhi, st)
        for c in range(n):
            xlo[c] = ylo[c]; xhi[c] = yhi[c]
    return 0

def fresh():
    st = np.zeros(NST); st[1] = np.inf; st[2] = np.inf; st[6] = np.inf; return st

def good(st):
    return st[0] < np.inf and st[1] > 0 and st[2] > 0 and st[3] < np.inf

def fallback(xh, th, t2h, rad, w, T, kind, steps=(2, 8, 32, 128), order=12, depth=FALLBACK_DEPTH):
    """the clearance-replay method (family.lc_clearance) for one segment: cells of [-w, w], exact hull of the node
    over each cell, plain validated steps; returns (stats, cells, unresolved)"""
    def box(lo, hi):
        B = np.zeros((7, 2))
        for c in range(6):
            x, t, q, r = Q(float(xh[c])), Q(float(th[c])), Q(float(t2h[c])), Q(float(rad[c]))
            zs = [lo, hi]
            if q != 0 and lo < -t / (2 * q) < hi: zs.append(-t / (2 * q))
            v = [x + z * (t + z * q) for z in zs]
            B[c, 0] = np.nextafter(float(min(v) - r), -np.inf); B[c, 1] = np.nextafter(float(max(v) + r), np.inf)
        return B
    tot = fresh(); cells = 0; unresolved = []
    def visit(lo, hi, dep):
        nonlocal cells
        B = box(lo, hi)
        for m in steps:
            h = T / m
            if not (h > 0 and Q(h) * m == Q(T)): continue
            st = fresh()
            if replay(kind, np.ascontiguousarray(B[:, 0]), np.ascontiguousarray(B[:, 1]), h, m, order, st) == 0 and good(st):
                tot[0] = max(tot[0], st[0]); tot[1] = min(tot[1], st[1]); tot[2] = min(tot[2], st[2]); tot[3] = max(tot[3], st[3])
                tot[4] += st[4]; tot[6] = min(tot[6], st[6]); cells += 1
                return
        if dep: mid = (lo + hi) / 2; visit(lo, mid, dep - 1); visit(mid, hi, dep - 1)
        else: unresolved.append((str(lo), str(hi)))
    W = Q(float(w)); visit(-W, W, depth)
    return tot, cells, unresolved

def interval_bounds(xh, th, t2h, rad, w, dts, kind, hmax=0.05, K=16):
    """per segment stats (N, 8) and a list of the fallback records"""
    S, code = all_kset(np.ascontiguousarray(xh, dtype=np.float64), np.ascontiguousarray(th, dtype=np.float64),
                       np.ascontiguousarray(t2h, dtype=np.float64), float(w), np.ascontiguousarray(rad, dtype=np.float64),
                       np.ascontiguousarray(dts, dtype=np.float64), np.asarray(kind, dtype=np.int64), hmax, K)
    fb = []
    for i in range(len(S)):
        if code[i] != 0 or not good(S[i]):
            st, cells, unres = fallback(xh[i], th[i], t2h[i], rad[i], w, float(dts[i]), int(kind[i]))
            fb.append(dict(segment=i, chart=int(kind[i]), code=int(code[i]), cells=cells, unresolved=unres, ok=not unres))
            if unres: st[:] = fresh(); st[0] = np.inf; st[1] = 0.0; st[2] = 0.0; st[3] = np.inf
            S[i] = st
    return S, fb

def dec_up(x, digits=6):
    """an exact decimal rational >= x (float), 6 significant digits"""
    d = Decimal(repr(float(x))); e = d.adjusted() - digits + 1
    return d.quantize(Decimal(1).scaleb(e), rounding=ROUND_CEILING)

def dec_dn(x, digits=6):
    d = Decimal(repr(float(x))); e = d.adjusted() - digits + 1
    return d.quantize(Decimal(1).scaleb(e), rounding=ROUND_FLOOR)

def choose(Nh, Pl, Ml, Sh):
    """(n, delta, B) as exact decimals with the checks in Fractions; None if a bound is not finite / positive"""
    lowPM = min(Pl, Ml)
    if not (np.isfinite(Nh) and np.isfinite(Sh) and lowPM > 0): return None
    n, dl, B = dec_up(Nh), dec_dn(lowPM), dec_up(Sh)
    qn, qd, qB = Q(str(n)), Q(str(dl)), Q(str(B))
    assert qn >= Q(float(Nh)) and qd <= Q(float(Pl)) and qd <= Q(float(Ml)) and qB >= Q(float(Sh)) and qd > 0
    return format(n, "f"), format(dl, "f"), format(B, "f")      # plain decimals, exact

def check(prefix, first=None, last=None):
    t0 = time.time()
    d = np.load(prefix + ".npz"); n = int(d["n"])
    first = 0 if first is None else first; last = n - 1 if last is None else last
    dts, kind, pair = d["dts"], d["kind"], d["pair"]
    if not all(int(p) == 1 for p in pair[kind == 1]): raise RuntimeError("a regular-chart node of a pair other than 23")
    print("mode KSET: field hS (pieces in Clustering.Kset n delta B), tubes of the structured integration of family.seg_sig; no Krawczyk test")
    print("pieces covered: all %d segments (%d in the chart of red.py, %d regular-chart segments of pair 23 mapped by fromLC)" % (
        len(dts), int((kind[:-1] == 0).sum()), int((kind[:-1] == 1).sum())))
    rows = []; G = dict(N=0.0, P=np.inf, M=np.inf, S=0.0); fails = []
    for i in range(first, last + 1):
        g = lambda k: d["%s_%d" % (k, i)]
        ti = time.time()
        S, fb = interval_bounds(g("xh"), g("th"), g("t2h"), g("rad"), float(g("w")), dts, kind)
        red = kind[:-1] == 0; lcs = ~red
        Nh, Pl, Ml, Sh = float(S[:, 0].max()), float(S[:, 1].min()), float(S[:, 2].min()), float(S[:, 3].max())
        part = lambda msk: dict(N=float(S[msk, 0].max()), P=float(S[msk, 1].min()), M=float(S[msk, 2].min()), S=float(S[msk, 3].max()),
                                xi2=float(S[msk, 6].min()))
        trip = choose(Nh, Pl, Ml, Sh)
        if trip is None: fails.append(i + 1)
        else: G = dict(N=max(G["N"], Nh), P=min(G["P"], Pl), M=min(G["M"], Ml), S=max(G["S"], Sh))
        r = dict(interval=i + 1, ok=trip is not None, n=trip[0] if trip else None, delta=trip[1] if trip else None, B=trip[2] if trip else None,
                 N_hi=Nh, P_lo=Pl, M_lo=Ml, S_hi=Sh, red=part(red), lc=part(lcs), boxes=int(S[:, 4].sum()), splits=int(S[:, 5].sum()),
                 fallback=fb, seconds=time.time() - ti)
        rows.append(r)
        print("interval %3d: %s  N <= %.6g, P >= %.4e, M >= %.4e, |beta|^2 <= %.6g  (red.py: N %.4g P %.3e M %.3e S %.4g; regular: N %.4g P %.3e M %.3e S %.4g, |xi|^2 >= %.3e)"
              "  n = %s, delta = %s, B = %s  [%d tubes, %d splits%s, %.1f s]" % (
              i + 1, "ok  " if trip else "FAIL", Nh, Pl, Ml, Sh, r["red"]["N"], r["red"]["P"], r["red"]["M"], r["red"]["S"],
              r["lc"]["N"], r["lc"]["P"], r["lc"]["M"], r["lc"]["S"], r["lc"]["xi2"], r["n"], r["delta"], r["B"], r["boxes"], r["splits"],
              ("" if not fb else ", fallback on segments %s" % [(f["segment"], f["ok"]) for f in fb]), r["seconds"]), flush=True)
    glob = choose(G["N"], G["P"], G["M"], G["S"]) if not fails else None
    summ = dict(chain=os.path.basename(prefix), first=first + 1, last=last + 1, intervals=len(rows), passed=len(rows) - len(fails), failed=fails,
                bounds=G, triple=dict(n=glob[0], delta=glob[1], B=glob[2]) if glob else None, seconds=time.time() - t0,
                L_claim="lcPiece (y i) (T i) = fromLC pair23 o y i o s (uniqueness on the regular set); the bounds of regular-chart segments use it")
    print("\n%s intervals %d to %d: %d of %d have every piece in an explicit Kset%s" % (prefix, first + 1, last + 1, summ["passed"], len(rows),
          "" if not fails else "; FAIL on %s" % fails))
    if glob: print("   one triple for all of them: n = %s, delta = %s, B = %s  (N <= %.6g, min(P, M) >= %.6e, |beta|^2 <= %.6g)" % (
        glob[0], glob[1], glob[2], G["N"], min(G["P"], G["M"]), G["S"]))
    print("   (%.1f s, %.1f s per interval)" % (summ["seconds"], summ["seconds"] / max(1, len(rows))))
    tag = "" if (first == 0 and last == n - 1) else "_%d_%d" % (first, last)
    out = "%s%s.kset.json" % (prefix, tag)
    if os.path.exists(out): out = out[:-5] + ".%s.json" % time.strftime("%Y%m%d%H%M%S")      # never overwrite a record
    json.dump(dict(summary=summ, intervals=rows), open(out, "w"), indent=0)
    print("   record: %s" % out)
    return summ

def test(npts=2000, seed=1):
    """the formulas of bounds_box (regular chart) against lc.from_lc at random points (degenerate boxes), and the
    red.py formulas against the definitions"""
    from lc import from_lc, PAIRS
    rng = np.random.default_rng(seed); c = PAIRS[23]; a0 = np.sqrt(1.5); b0 = np.sqrt(0.5); worst = 0.0
    for _ in range(npts):
        x = np.concatenate([rng.normal(size=6) * np.array([0.7, 0.7, 1, 1, 1, 1]), [0.0]])
        z = from_lc(x, c)
        N = 1 + z[0] ** 2 + z[1] ** 2; P = (a0 * z[0] + b0) ** 2 + (a0 * z[1]) ** 2; M = (a0 * z[0] - b0) ** 2 + (a0 * z[1]) ** 2
        S = float(np.sum(z[2:6] ** 2))
        for kind, v in ((1, x), (0, z)):
            st = fresh(); bounds_box(kind, v.copy(), v.copy(), st)
            for got, ref in ((st[0], N), (st[1], P), (st[2], M), (st[3], S)):
                worst = max(worst, abs(got - ref) / max(1.0, abs(ref)))
    print("kset.test: largest relative difference of N, P, M, |beta|^2 (box formulas at points vs from_lc and the definitions) over %d points: %.2e" % (npts, worst))
    return worst

if __name__ == "__main__":
    if sys.argv[1:] == ["--test"]: test()
