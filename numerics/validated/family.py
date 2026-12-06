"""Krawczyk test for a whole interval of the family parameter, with the first two derivatives along the family
carried through the validated integrator (structured jets, sj.py).

Setting of krawczyk.py: system F(X, s) = 0 for the nodes X of a connecting orbit, s the family parameter;
xh an approximate solution at s0, th and th2 approximations of dX/ds and d^2X/ds^2. For |sigma| <= w put
c(sigma) = xh + sigma th + sigma^2 th2 / 2. For every such sigma the test is applied on the box
c(sigma) +- rad with one matrix C:
    | C F(c(sigma), s0 + sigma) | + | I - C [DF](c(sigma) +- rad) | rad < rad.
Both terms are bounded by Taylor's formula in sigma:
    F(c(sigma), s0 + sigma)  in  F(xh, s0) + sigma (DF(xh) th - e) + sigma^2 F2,
    DF(c(sigma) + y)         in  DF(xh + y) + sigma J1,
where e is the unit vector of the family equation, F2 encloses half the second derivative of
sigma -> F(c(sigma), s0 + sigma) and J1 the first derivative of sigma -> DF(c(sigma) + y), over all
|sigma| <= w, |y| <= rad. F(xh, s0) and DF(xh +- rad) come from krawczyk.assemble (first-order jets, small
boxes). F2 and J1 come from one pass of the integrator with structured jets over the hulls of the tubes:
block 1 of the jets is the derivative along the family with its gradient, block 2 half the second derivative.
J1 is split into midpoint and radius, so that the product C mid(J1) keeps its cancellations.

If the test passes: for every s in [s0 - w, s0 + w] the system has exactly one solution in c(s - s0) +- rad,
depending continuously on s. Any th, th2 give a valid test; good ones make it pass.
"""
import numpy as np
from numba import njit, prange
from ivl import dn, up, iadd, isub, imul
from lc import taylor_any, gstep_r, NSMAX
from jets import to_lc_jets, from_lc_jets, to_lc_box, from_lc_box, G_s_jets, G_lc_jets, v_jets
from krawczyk import assemble, residual_pt, layout, end_coordinates, iv_matvec, frame_coords
from manifolds import PL, PE

NT = 24

@njit(cache=True)
def gstep_j(kind, Jlo, Jhi, h, K, Olo, Ohi, rem, tub):
    """Validated step of length h > 0 for jets (7, NT) of the state (any seeds): Moore's method applied to the
    values and all jet components together. rem as in red.rstep_r; tub (2, 2): the enclosure of the first two
    state components over the whole step. Returns 0 on success."""
    NR = 7; nt = Jlo.shape[1]; ND = nt - 1
    Slo = np.zeros((NSMAX, K + 1, nt)); Shi = np.zeros((NSMAX, K + 1, nt))
    for n in range(NR):
        for d in range(nt):
            Slo[n, 0, d] = Jlo[n, d]; Shi[n, 0, d] = Jhi[n, d]
    if not taylor_any(kind, Slo, Shi, K, ND): return 1
    Tlo = np.zeros((NSMAX, 2, nt)); Thi = np.zeros((NSMAX, 2, nt))
    Wlo = np.zeros((NR, nt)); Whi = np.zeros((NR, nt))
    for n in range(NR):
        for d in range(nt):
            a, b = imul(Slo[n, 1, d], Shi[n, 1, d], 0.0, h)
            a, b = iadd(Jlo[n, d], Jhi[n, d], a, b)
            r = 0.1 * (b - a) + 1e-14 * (abs(a) + abs(b)) + (1e-300 if d == 0 else 1e-12)
            Wlo[n, d] = a - r; Whi[n, d] = b + r
    ok = False
    for it in range(40):
        for n in range(NR):
            for d in range(nt):
                Tlo[n, 0, d] = Wlo[n, d]; Thi[n, 0, d] = Whi[n, d]
        if not taylor_any(kind, Tlo, Thi, 1, ND): return 2
        ok = True
        for n in range(NR):
            for d in range(nt):
                a, b = imul(Tlo[n, 1, d], Thi[n, 1, d], 0.0, h)
                a, b = iadd(Jlo[n, d], Jhi[n, d], a, b)
                if a < Wlo[n, d] or b > Whi[n, d]:
                    ok = False
                    r = 0.2 * (b - a) + 1e-14 * (abs(a) + abs(b)) + (0.0 if d == 0 else 1e-13)
                    Wlo[n, d] = min(Wlo[n, d], a) - r; Whi[n, d] = max(Whi[n, d], b) + r
        if ok: break
    if not ok: return 3
    for c in range(2):
        tub[c, 0] = Wlo[c, 0]; tub[c, 1] = Whi[c, 0]
    Rlo = np.zeros((NSMAX, K + 1, nt)); Rhi = np.zeros((NSMAX, K + 1, nt))
    for n in range(NR):
        for d in range(nt):
            Rlo[n, 0, d] = Wlo[n, d]; Rhi[n, 0, d] = Whi[n, d]
    if not taylor_any(kind, Rlo, Rhi, K, ND): return 4
    rem[0] = 0.0; rem[1] = 0.0
    hK = h ** K
    for n in range(NR):
        for d in range(nt):
            lo = Rlo[n, K, d]; hi = Rhi[n, K, d]
            m = max(abs(lo), abs(hi)) * hK
            if d == 0: rem[0] = max(rem[0], m)
            else: rem[1] = max(rem[1], m)
            for k in range(K - 1, -1, -1):
                lo, hi = imul(lo, hi, h, h)
                lo, hi = iadd(lo, hi, Slo[n, k, d], Shi[n, k, d])
            Olo[n, d] = lo; Ohi[n, d] = hi
    return 0

@njit(cache=True)
def _mean_value(Olo, Ohi, clo, chi, rad, w):
    """intersects the value enclosures with  map(c, 0) + [gradient] [-rad, rad] + [d/dsigma] [-w, w]"""
    for n in range(7):
        a = clo[n]; b = chi[n]
        for j in range(6):
            x, y = imul(Olo[n, 1 + j], Ohi[n, 1 + j], -rad[j], rad[j]); a, b = iadd(a, b, x, y)
        x, y = imul(Olo[n, 8], Ohi[n, 8], -w, w); a, b = iadd(a, b, x, y)
        Olo[n, 0] = max(Olo[n, 0], a); Ohi[n, 0] = min(Ohi[n, 0], b)

@njit(cache=True)
def seg_sig(kind0, kind1, clo_, chi_, refs, cin, th, t2h, w, rad, T, hmax, K, Olo, Ohi, aux):
    """Segment map (flow for the time T in the chart kind0, then the chart change if kind1 differs) on the
    hull of  { cin + sigma th + sigma^2 t2h + y : |sigma| <= w, |y| <= rad }  with structured jets: on return
    O (7, 24) holds, for each component of the image, block 0 (value, gradient with respect to y), block 1
    (derivative with respect to sigma and its gradient), block 2 (half the second derivative with respect to
    sigma), all enclosed over the hull. aux[0]: a lower bound of |xi|^2 along the segment (regular chart
    only). Returns 0 on success."""
    n = 7
    Jlo = np.zeros((n, NT)); Jhi = np.zeros((n, NT))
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
    aux[0] = np.inf
    dlo = np.zeros(n); dhi = np.zeros(n); elo = np.zeros((1, 1)); ehi = np.zeros((1, 1)); blo = np.zeros(n); bhi = np.zeros(n)
    rem = np.zeros(2); tub = np.zeros((2, 2))
    # Exact clock. Every accepted step lasts T * 2**(-k) (a product with a power of two, hence exact) and
    # the steps are counted in integer ticks, so the durations of the steps of a segment add up to T
    # exactly. With the time accumulated in floating point the flow time would differ from T by rounding,
    # possibly differently in the residual and in the slope enclosure of the same segment.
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
        for i in range(n):
            clo[i] = dlo[i]; chi[i] = dhi[i]
        if kind0 == 1:                        # |xi|^2 on the tube of this step
            m = 0.0
            for c in range(2):
                if tub[c, 0] > 0.0: m += dn(tub[c, 0] * tub[c, 0])
                elif tub[c, 1] < 0.0: m += dn(tub[c, 1] * tub[c, 1])
            aux[0] = min(aux[0], dn(m))
        _mean_value(Olo, Ohi, clo, chi, rad, w)
        for i in range(n):
            if Olo[i, 0] > Ohi[i, 0]: return 7
            for d in range(NT):
                Jlo[i, d] = Olo[i, d]; Jhi[i, d] = Ohi[i, d]
        used_ticks += step_ticks
        step_ticks = min(tick_cap, 2 * step_ticks)
    if kind1 != kind0:
        jlo = np.zeros((n, n)); jhi = np.zeros((n, n))
        if kind1 == 1:
            if to_lc_box(clo, chi, clo_, chi_, refs[0], refs[1], refs[2], refs[3], refs[4], refs[5], dlo, dhi, jlo, jhi) != 0: return 5
            if to_lc_jets(Jlo, Jhi, clo_, chi_, refs[0], refs[1], refs[2], refs[3], refs[4], refs[5], Olo, Ohi) != 0: return 6
        else:
            if from_lc_box(clo, chi, clo_, chi_, refs[2], refs[3], refs[4], refs[5], dlo, dhi, jlo, jhi) != 0: return 5
            if from_lc_jets(Jlo, Jhi, clo_, chi_, refs[2], refs[3], refs[4], refs[5], Olo, Ohi) != 0: return 6
        for i in range(n):
            clo[i] = dlo[i]; chi[i] = dhi[i]
        _mean_value(Olo, Ohi, clo, chi, rad, w)
    else:
        for i in range(n):
            for d in range(NT):
                Olo[i, d] = Jlo[i, d]; Ohi[i, d] = Jhi[i, d]
    return 0

@njit(parallel=True, cache=True)
def all_sig(xh, th, t2h, w, rad, dts, kind, cmat, refs, hmax, K):
    N = xh.shape[0] - 1
    O = np.zeros((N, 7, NT, 2)); code = np.zeros(N, np.int64); ximin = np.zeros(N)
    for i in prange(N):
        cin = np.zeros(7); t7 = np.zeros(7); u7 = np.zeros(7); r7 = np.zeros(7); aux = np.zeros(1)
        for c in range(6):
            cin[c] = xh[i, c]; t7[c] = th[i, c]; u7[c] = t2h[i, c]; r7[c] = rad[i, c]
        Olo = np.zeros((7, NT)); Ohi = np.zeros((7, NT))
        code[i] = seg_sig(kind[i], kind[i + 1], np.ascontiguousarray(cmat[i, :, :, 0]), np.ascontiguousarray(cmat[i, :, :, 1]), refs[i],
                          cin, t7, u7, w, r7, dts[i], hmax, K, Olo, Ohi, aux)
        ximin[i] = aux[0]
        for c in range(7):
            for d in range(NT):
                O[i, c, d, 0] = Olo[c, d]; O[i, c, d, 1] = Ohi[c, d]
    return O, code, ximin

@njit(cache=True)
def node_jets(x, t, t2h, w, r):
    """structured jets of the six coordinate functions on the hull of x + sigma t + sigma^2 t2h +- r"""
    Jl = np.zeros((7, NT)); Jh = np.zeros((7, NT))
    w2 = up(w * w)
    for i in range(6):
        a, b = imul(t[i], t[i], -w, w); c, d = imul(t2h[i], t2h[i], 0.0, w2); a, b = iadd(a, b, c, d); a, b = iadd(a, b, x[i], x[i])
        Jl[i, 0] = dn(a - r[i]); Jh[i, 0] = up(b + r[i])
        Jl[i, 1 + i] = 1.0; Jh[i, 1 + i] = 1.0
        c, d = imul(t2h[i], t2h[i], -2.0 * w, 2.0 * w)
        Jl[i, 8], Jh[i, 8] = iadd(c, d, t[i], t[i])
        Jl[i, 16] = t2h[i]; Jh[i, 16] = t2h[i]
    return Jl, Jh

def G_node(kind, x, t, t2h, w, r):
    Jl, Jh = node_jets(x, t, t2h, w, r)
    g0, g1, ok = G_s_jets(Jl, Jh) if kind == 0 else G_lc_jets(Jl, Jh)
    if not ok: raise RuntimeError("energy relation: hull too wide")
    return g0, g1

def assemble_sig(prob, xh, th, t2h, w, rad, hmax=0.01, K=16):
    """Enclosures over the hulls of F2 = half the second derivative of sigma -> F(c(sigma), s0 + sigma)
    (lo, hi) and of J1 = d/dsigma DF(c(sigma) + y) (midpoint M1 and radius R1); the angle increments psi over
    the hulls; the monotonicity flag of krawczyk.assemble evaluated on the hulls; a lower bound of |xi|^2
    over all segments in the regular chart. Returns (data, message)."""
    xh = np.ascontiguousarray(xh, dtype=np.float64); th = np.ascontiguousarray(th, dtype=np.float64)
    t2h = np.ascontiguousarray(t2h, dtype=np.float64); rad = np.ascontiguousarray(rad, dtype=np.float64)
    ends = prob["ends"]; kind = prob["kind"]; drop = prob["drop"]; mid = prob["mid"]; dvec = prob["dvec"]
    N = len(xh) - 1; n = 6 * (N + 1)
    cmat, refs = layout(xh, kind, prob["pair"], prob.get("argc"))
    O, code, ximin = all_sig(xh, th, t2h, w, rad, np.ascontiguousarray(prob["dts"], dtype=np.float64), kind, cmat, refs, hmax, K)
    if code.max() != 0: return None, "segment %d: structured integration failed (code %d)" % (int(np.argmax(code != 0)), int(code[np.argmax(code != 0)]))
    F2lo = np.zeros(n); F2hi = np.zeros(n); M1 = np.zeros((n, n)); R1 = np.zeros((n, n)); mono = True
    def setrow(row, col, lo, hi):
        m = 0.5 * (lo + hi)
        M1[row, col:col + len(lo)] = m
        R1[row, col:col + len(lo)] = np.nextafter(np.maximum(hi - m, m - lo), np.inf)
    for i in range(N):
        keep = [c for c in range(6) if c != drop[i + 1]]
        for q, c in enumerate(keep):
            F2lo[6 * i + q] = dn(O[i, c, 16, 0] - t2h[i + 1][c]); F2hi[6 * i + q] = up(O[i, c, 16, 1] - t2h[i + 1][c])
            setrow(6 * i + q, 6 * i, O[i, c, 9:15, 0], O[i, c, 9:15, 1])
        Jl, Jh = node_jets(xh[i + 1], th[i + 1], t2h[i + 1], w, rad[i + 1])
        g0, g1, ok = G_s_jets(Jl, Jh) if kind[i + 1] == 0 else G_lc_jets(Jl, Jh)
        if not ok: return None, "energy relation at node %d: hull too wide" % (i + 1)
        F2lo[6 * i + 5] = g0[16]; F2hi[6 * i + 5] = g1[16]
        setrow(6 * i + 5, 6 * i + 6, g0[9:15].copy(), g1[9:15].copy())
        # monotonicity of the energy relation in the dropped coordinate on the hull of node i + 1 and the image
        for c in range(6):
            Jl[c, 0] = min(Jl[c, 0], O[i, c, 0, 0]); Jh[c, 0] = max(Jh[c, 0], O[i, c, 0, 1])
        h0, h1, ok = G_s_jets(Jl, Jh) if kind[i + 1] == 0 else G_lc_jets(Jl, Jh)
        if (not ok) or h0[1 + drop[i + 1]] <= 0.0 <= h1[1 + drop[i + 1]]: mono = False
    psi = np.ascontiguousarray(O[:, 6, 0, :])
    r = 6 * N
    u0 = t2h[0].copy(); uN = t2h[N].copy(); um = t2h[mid].copy()
    a, b = frame_coords(ends, "L", u0, u0)         # W t2h_0 (interval frame W' in RATIONAL_FRAMES mode)
    F2lo[r:r + 2] = a[3:5]; F2hi[r:r + 2] = b[3:5]
    g0, g1 = G_node(0, xh[0], th[0], t2h[0], w, rad[0])
    F2lo[r + 2] = g0[16]; F2hi[r + 2] = g1[16]; setrow(r + 2, 0, g0[9:15].copy(), g1[9:15].copy())
    Jl, Jh = node_jets(xh[mid], th[mid], t2h[mid], w, rad[mid])
    v0, v1, ok = v_jets(Jl, Jh)
    F2lo[r + 3] = v0[16]; F2hi[r + 3] = v1[16]; setrow(r + 3, 6 * mid, v0[9:15].copy(), v1[9:15].copy())
    a, b = iv_matvec(dvec.reshape(1, 6), um, um)
    F2lo[r + 4] = a[0]; F2hi[r + 4] = b[0]
    a, b = frame_coords(ends, "E", uN, uN)
    F2lo[r + 5] = a[0]; F2hi[r + 5] = b[0]
    xm = float(ximin[kind[:-1] == 1].min()) if (kind[:-1] == 1).any() else np.inf
    return (F2lo, F2hi, M1, R1, psi, mono, xm), ""

def krawczyk_fam(prob, xh, th, t2h, w, rad, m=0, hmax=0.01, K=16, tolw=1e-10):
    """The test of the module docstring (t2h = th2 / 2). Returns (ok, info).
    m = 0: the residual on the curve is bounded by Taylor's formula at sigma = 0.
    m > 0: [-w, w] is cut into m equal parts with midpoints sigma_k, and on each part
        |F(c(sigma), s0 + sigma)| <= |F(c(sigma_k), s0 + sigma_k)| + (w / m) sup |d/dsigma F(c(sigma), s0 + sigma)|,
    the supremum bounded by |DF(xh) th - e| + 2 w |F2|. The points c(sigma_k) are evaluated in floating point;
    the difference to the exact point is bounded with the Jacobian enclosure."""
    xh = np.asarray(xh, dtype=np.float64); rad = np.asarray(rad, dtype=np.float64); th = np.asarray(th, dtype=np.float64); t2h = np.asarray(t2h, dtype=np.float64)
    N = len(xh) - 1; n = 6 * (N + 1); ends = prob["ends"]
    outP, msg = assemble(prob, xh, np.zeros((N + 1, 6)), hmax, K, 1e-13)       # point: residual and DF(xh)
    if outP is None: return False, msg
    outA, msg = assemble(prob, xh, rad, hmax, K, tolw)
    if outA is None: return False, msg
    outB, msg = assemble_sig(prob, xh, th, t2h, w, rad, hmax, K)
    if outB is None: return False, msg
    Flo, Fhi, Mp, Rp = outP[0], outP[1], outP[2], outP[3]
    M, R, monoA = outA[2], outA[3], outA[5]
    F2lo, F2hi, M1, R1, psi, mono, ximin = outB
    big = np.nextafter(w * np.abs(th) * (1 + 1e-15) + w * w * np.abs(t2h) * (1 + 1e-15) + rad, np.inf)
    (uL, mL), (sE, mE) = end_coordinates(xh, big, ends)
    inside = (ends["LL"] == 0 or (mL <= ends["rL"] and uL <= ends["rL"])) and (ends["LE"] == 0 or (mE <= ends["rE"] and sE <= ends["rE"]))
    base = None
    if "ellL" in ends:
        # LEAN_SLOPE mode (verify_chain.ends_for): the end conditions hbase1, hbase2 of
        # the Lean theorem,  |u_1(0)| + l rho / a <= rho  at L^-  and  |s_2(0)| + l rho / b <= rho  at E^+, over the
        # hulls of the end nodes (same bounds as lean_constants.check_chain)
        bL = up(uL + up(up(ends["ellL"] * ends["rL"]) / ends["aL"])); bE = up(sE + up(up(ends["ellE"] * ends["rE"]) / ends["bE"]))
        base = (bL / ends["rL"], bE / ends["rE"])
        inside = inside and bL <= ends["rL"] and bE <= ends["rE"]
    gam = (n + 3) * 2.0 ** -53 / (1 - (n + 3) * 2.0 ** -53)
    tv = th.reshape(n); e = np.zeros(n); e[6 * N + 4] = 1.0
    F1 = np.abs(Mp @ tv - e) + gam * (np.abs(Mp) @ np.abs(tv) + 1.0) + (Rp @ np.abs(tv)) * (1 + 4 * gam)   # |DF(xh) th - e|
    F2 = np.maximum(np.abs(F2lo), np.abs(F2hi))
    if m == 0:
        fmag = np.maximum(np.abs(Flo), np.abs(Fhi)) + np.nextafter(w * F1 * (1 + 1e-15), np.inf) + np.nextafter(w * w * F2 * (1 + 1e-15), np.inf)
    else:
        lay = layout(xh, prob["kind"], prob["pair"], prob.get("argc"))
        fmag = np.zeros(n)
        for k in range(m):
            sk = -w + (2 * k + 1) * w / m
            ck = xh + sk * th + sk * sk * t2h
            outk, msg = residual_pt(prob, ck, prob["sval"] + sk, hmax, K, lay)
            if outk is None: return False, msg
            fmag = np.maximum(fmag, np.maximum(np.abs(outk[0]), np.abs(outk[1])))
        # the floating point c_k and s0 + sigma_k against the exact ones: at most 8 units in the last place of each term
        delta = 8 * 2.0 ** -52 * (np.abs(xh) + w * np.abs(th) + w * w * np.abs(t2h)).reshape(n)
        slip = (np.abs(M) + R + w * (np.abs(M1) + R1)) @ delta * (1 + 4 * gam) + 8 * 2.0 ** -52 * (abs(prob["sval"]) + w)
        eta = up(w / m)
        fmag = fmag + np.nextafter(slip, np.inf) + np.nextafter(eta * (F1 + 2 * w * F2) * (1 + 1e-15), np.inf)
    r = 6 * N
    fmag[r:r + 2] += up(ends["LL"] * uL); fmag[r + 5] += up(ends["LE"] * sE)       # manifold functions on the hulls of the end nodes
    C = np.linalg.inv(M)
    aC = np.abs(C)
    cf = (aC @ fmag) * (1 + 4 * gam) + 1e-300
    Z = np.abs(np.eye(n) - C @ M) + gam * (aC @ np.abs(M)) * (1 + 4 * gam) + gam + (aC @ R) * (1 + 4 * gam)
    Z1 = np.abs(C @ M1) + gam * (aC @ np.abs(M1)) * (1 + 4 * gam) + (aC @ R1) * (1 + 4 * gam)
    Z = Z + np.nextafter(w * Z1 * (1 + 1e-15), np.inf)
    radv = np.nextafter(rad.reshape(n) * (1 + 4e-16), np.inf) + 1e-300
    bound = cf + (Z @ radv) * (1 + 4 * gam)
    ok = bool(np.all(bound < rad.reshape(n)))
    info = dict(cf=cf.max(), worst=(bound / rad.reshape(n)).max(), bound=bound.reshape(N + 1, 6), inside=inside, mono=mono and monoA,
                psi=psi, uL=uL, sE=sE, Z=Z, cfv=cf, ximin=ximin, Z1=Z1, base=base)
    return ok and inside and mono and monoA, info

def lc_clearance(xh, th, t2h, rad, w, dts, kind, order=12, steps=(2, 8, 32, 128), depth=2):
    """Collision clearance of the regularized pair on the segments in the regular (Levi-Civita) chart, for a whole
    interval of the family parameter.

    For a cell [lo, hi] of [-w, w] and each node j with kind[j] = 1 (segment j is flown in the regular chart):
    the box B_j is the exact range of c_j(sigma) = xh_j + sigma th_j + sigma^2 t2h_j over sigma in [lo, hi]
    (rational arithmetic, endpoints rounded outward), widened by rad_j, with the angle component 0. The segment
    time dts[j] is cut into m equal steps (m = 2, 8, 32, 128 tried in turn; m h = dts[j] is checked exactly) and
    lc.gstep_r (order `order`, kind 1) gives for each step a validated enclosure of all solutions over the whole
    step (its a-priori tube) and of their end points; the end box is the start of the next step. The bound is
    d^2 with d the smallest, over the steps, of the largest distance of the tube from 0 in one of the two
    components of xi; d > 0 is required on every step. A cell that fails is bisected, at most `depth` times.

    What it certifies: for every sigma in a certified cell, every solution of the regular-chart field that starts
    in the box c_j(sigma) +- rad_j has |xi(t)|^2 >= the printed bound for 0 <= t <= dts[j] (regular-chart time),
    for every regular-chart segment j. With the Krawczyk test of the interval (the node j of the orbit with
    parameter s0 + sigma lies in c_j(sigma) +- rad_j), the regularized pair of that orbit does not collide on
    these segments, which is the statement printed as |xi|^2 >= ... by verify_chain.py. Segments in the chart of
    red.py are not covered (there regularity is implicit in the evaluation of the field).

    Returns dict(min_xi_squared, cells, unresolved); min_xi_squared is 0.0 unless every cell of [-w, w] is
    certified."""
    from fractions import Fraction as Q
    from lc import gstep_r
    js = [int(j) for j in np.flatnonzero(np.asarray(kind)[:-1] == 1)]
    def box(j, lo, hi):
        B = np.zeros((7, 2))
        for c in range(6):
            x, t, q, r = Q(float(xh[j][c])), Q(float(th[j][c])), Q(float(t2h[j][c])), Q(float(rad[j][c]))
            zs = [lo, hi]
            if q != 0 and lo < -t / (2 * q) < hi: zs.append(-t / (2 * q))
            v = [x + z * (t + z * q) for z in zs]
            B[c, 0] = np.nextafter(float(min(v) - r), -np.inf); B[c, 1] = np.nextafter(float(max(v) + r), np.inf)
        return B
    def tube(B, T, m):
        h = T / m
        if not (h > 0 and Q(h) * m == Q(T)): return 0.0
        lower = B[:, 0].copy(); upper = B[:, 1].copy()
        ylo, yhi, blo, bhi = (np.zeros(7) for _ in range(4)); alo, ahi, rem = np.zeros((1, 1)), np.zeros((1, 1)), np.zeros(2)
        dmin = np.inf
        for _ in range(m):
            code = gstep_r(1, lower, upper, h, order, 0, ylo, yhi, alo, ahi, blo, bhi, rem)
            if code or not (np.all(np.isfinite(ylo)) and np.all(np.isfinite(yhi)) and np.all(ylo <= yhi) and np.all(blo <= bhi)): return 0.0
            dist = max(0.0, blo[0], -bhi[0], blo[1], -bhi[1])   # exact comparisons of binary64 endpoints
            if not dist > 0: return 0.0
            dmin = min(dmin, dist); lower[:] = ylo; upper[:] = yhi
        return float(np.nextafter(float(Q(float(dmin)) ** 2), -np.inf))
    def cell(lo, hi):
        out = np.inf
        for j in js:
            B = box(j, lo, hi); b = 0.0
            for m in steps:
                b = tube(B, float(dts[j]), m)
                if b > 0: break
            if not b > 0: return None
            out = min(out, b)
        return out
    cells, unresolved = [], []
    def visit(lo, hi, dep):
        b = cell(lo, hi)
        if b is not None: cells.append((lo, hi, b))
        elif dep: mid = (lo + hi) / 2; visit(lo, mid, dep - 1); visit(mid, hi, dep - 1)
        else: unresolved.append((lo, hi))
    W = Q(float(w)); visit(-W, W, depth)
    mn = min(c[2] for c in cells) if (cells and not unresolved) else 0.0
    return dict(min_xi_squared=mn, cells=[(str(a), str(b), c) for a, b, c in cells], unresolved=[(str(a), str(b)) for a, b in unresolved])
