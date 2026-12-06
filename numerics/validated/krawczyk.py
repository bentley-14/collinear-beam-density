"""Rigorous existence and local uniqueness of a connecting orbit near a floating-point solution of the
multiple-shooting system, by the Krawczyk (interval Newton) test.

Unknowns x_0..x_N in R^6 (reduced variables of red.py). System (6 N + 6 equations):
    P_i (flow_{dt_i}(x_i) - x_{i+1}) = 0      5 per segment; the rows of P_i are orthonormal and orthogonal
                                              to the gradient of G at the approximate node i + 1
    G(x_{i+1}) = 0                            1 per segment (energy relation)
    s_c(x_0) - Phi^-_c(u(x_0)) = 0            c = 1, 2: the two stable shape coordinates at L^-; Phi^- is the
                                              function whose graph is the local unstable manifold
    G(x_0) = 0
    v(x_mid) - vhat = 0                       phase condition at the middle node
    dvec . x_mid - sval = 0                   family parameter
    k(x_N) - Phi^+(s(x_N)) = 0                unstable shape coordinate at E_2^+; Phi^+ gives the local stable
                                              manifold
The functions Phi^-, Phi^+ are not known; manifolds.py proves |Phi(w)| <= L |w| and Lipschitz constant <= L.
They enter the test through these two bounds only: an interval of half-width L |w| in the residual and a slope
interval [-L, L] in the Jacobian enclosure (the test needs slopes, not derivatives). With L = 0 the end
conditions are the tangent planes.

Test: with C an approximate inverse of the midpoint Jacobian at the approximate solution xh, and X the box
xh +- rad, if   |C F(xh)| + |I - C [DF](X)| rad < rad   componentwise, then the system has exactly one
solution in X. All quantities are bounded rigorously: the segment maps and their derivatives by the validated
integrator red.rstep, the large matrix products by floating point with explicit a priori rounding bounds
(Higham, Accuracy and Stability of Numerical Algorithms, section 3.5).
"""
import numpy as np
from numba import njit, prange
from ivl import dn, up, iadd, isub, imul
from red import Gjet, Gfloat
from lc import gstep_r, PAIRS, S3
from jets import to_lc_box, from_lc_box, G_lc_box
from manifolds import rest_frames, cone_constants, slow_cone, PL, PE
from c1 import matmat

@njit(cache=True)
def seg_box(kind0, kind1, clo_, chi_, refs, Cin, Xlo, Xhi, T, hmax, K, tolw, Ylo, Yhi, Alo, Ahi, Clo, Chi):
    """Segment map on the box X (7 components, the last is the angle): flow for the time T in the chart
    kind0 (0: chart of red.py, 1: regular chart of lc.py), followed, if kind1 differs from kind0, by the
    chart change. Outputs: Y, enclosure of the image of X; A, enclosure of the derivative of the map over X;
    C, enclosure of the image of the centre Cin (a point of X).
    The centre is carried along as a point; at every step the box enclosure is intersected with the mean
    value form  map(c) + [D map(X)] (X - c), so that the set on which the derivative is evaluated does not
    grow by wrapping. Steps are halved until the remainder terms are below 1e-16 (values) and 1e-14
    (derivatives) and the direct enclosure of the step grows by at most 50 percent plus tolw.
    clo_, chi_: enclosure of the pair matrix of the regular chart; refs = (g_re, g_im, h_re, h_im, a_lo, a_hi):
    reference numbers of the chart change (jets.py). Returns 0 on success."""
    n = 7
    xlo = Xlo.copy(); xhi = Xhi.copy()
    clo = np.zeros(n); chi = np.zeros(n); rlo = np.zeros(n); rhi = np.zeros(n)
    for i in range(n):
        c = Cin[i]; clo[i] = c; chi[i] = c
        rlo[i] = dn(Xlo[i] - c); rhi[i] = up(Xhi[i] - c)
    point = True
    for i in range(n):
        if Xhi[i] > Xlo[i]: point = False
        for j in range(n):
            Alo[i, j] = 1.0 if i == j else 0.0; Ahi[i, j] = Alo[i, j]
    ylo = np.zeros(n); yhi = np.zeros(n); alo = np.zeros((n, n)); ahi = np.zeros((n, n)); blo = np.zeros(n); bhi = np.zeros(n)
    dlo = np.zeros(n); dhi = np.zeros(n); elo = np.zeros((1, 1)); ehi = np.zeros((1, 1)); rem = np.zeros(2)
    plo = np.zeros((n, n)); phi = np.zeros((n, n))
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
        code = gstep_r(kind0, xlo, xhi, hh, K, 7, ylo, yhi, alo, ahi, blo, bhi, rem)
        bad = code != 0 or rem[0] > 1e-16 or rem[1] > 1e-14
        if not bad:
            w0 = 0.0; w1 = 0.0
            for i in range(6):
                w0 = max(w0, xhi[i] - xlo[i]); w1 = max(w1, yhi[i] - ylo[i])
            if w1 > 1.5 * w0 + tolw: bad = True
        if not bad and not point:
            if gstep_r(kind0, clo, chi, hh, K, 0, dlo, dhi, elo, ehi, blo, bhi, rem) != 0 or rem[0] > 1e-16: bad = True
        if bad:
            if step_ticks == 1 or 0.5 * hh < 1e-8: return 1
            step_ticks //= 2
            continue
        matmat(alo, ahi, Alo, Ahi, plo, phi)
        for i in range(n):
            for j in range(n):
                Alo[i, j] = plo[i, j]; Ahi[i, j] = phi[i, j]
        if not point:
            for i in range(n):
                clo[i] = dlo[i]; chi[i] = dhi[i]
                a = clo[i]; b = chi[i]
                for j in range(n):
                    x, y = imul(Alo[i, j], Ahi[i, j], rlo[j], rhi[j]); a, b = iadd(a, b, x, y)
                ylo[i] = max(ylo[i], a); yhi[i] = min(yhi[i], b)
        for i in range(n):
            xlo[i] = ylo[i]; xhi[i] = yhi[i]
        used_ticks += step_ticks
        step_ticks = min(tick_cap, 2 * step_ticks)
    if point:
        for i in range(n):
            clo[i] = xlo[i]; chi[i] = xhi[i]
    if kind1 != kind0:
        jlo = np.zeros((n, n)); jhi = np.zeros((n, n))
        if kind1 == 1:
            if to_lc_box(clo, chi, clo_, chi_, refs[0], refs[1], refs[2], refs[3], refs[4], refs[5], dlo, dhi, jlo, jhi) != 0: return 5
            if to_lc_box(xlo, xhi, clo_, chi_, refs[0], refs[1], refs[2], refs[3], refs[4], refs[5], ylo, yhi, jlo, jhi) != 0: return 6
        else:
            if from_lc_box(clo, chi, clo_, chi_, refs[2], refs[3], refs[4], refs[5], dlo, dhi, jlo, jhi) != 0: return 5
            if from_lc_box(xlo, xhi, clo_, chi_, refs[2], refs[3], refs[4], refs[5], ylo, yhi, jlo, jhi) != 0: return 6
        matmat(jlo, jhi, Alo, Ahi, plo, phi)
        for i in range(n):
            clo[i] = dlo[i]; chi[i] = dhi[i]
            a = clo[i]; b = chi[i]
            for j in range(n):
                Alo[i, j] = plo[i, j]; Ahi[i, j] = phi[i, j]
                x, y = imul(Alo[i, j], Ahi[i, j], rlo[j], rhi[j]); a, b = iadd(a, b, x, y)
            if point:
                xlo[i] = ylo[i]; xhi[i] = yhi[i]
            else:
                xlo[i] = max(ylo[i], a); xhi[i] = min(yhi[i], b)
        if point:
            for i in range(n):
                clo[i] = xlo[i]; chi[i] = xhi[i]
    for i in range(n):
        Ylo[i] = xlo[i]; Yhi[i] = xhi[i]; Clo[i] = clo[i]; Chi[i] = chi[i]
    return 0

@njit(parallel=True, cache=True)
def all_segments(xh, rad, dts, kind, cmat, refs, hmax, K, tolw):
    """seg_box for every segment (in parallel): centre images C (N, 7, 2), box images Y (N, 7, 2), derivative
    enclosures A (N, 7, 7, 2) over the boxes xh[i] +- rad[i], return codes. kind (N+1): chart of each node;
    cmat (N, 2, 2, 2): pair matrix enclosures; refs (N, 6): reference numbers of the chart changes."""
    N = xh.shape[0] - 1
    C = np.zeros((N, 7, 2)); Y = np.zeros((N, 7, 2)); A = np.zeros((N, 7, 7, 2)); code = np.zeros(N, np.int64)
    for i in prange(N):
        cin = np.zeros(7); Xlo = np.zeros(7); Xhi = np.zeros(7)
        for c in range(6):
            cin[c] = xh[i, c]
            if rad[i, c] > 0.0:
                Xlo[c] = dn(xh[i, c] - rad[i, c]); Xhi[c] = up(xh[i, c] + rad[i, c])
            else:
                Xlo[c] = xh[i, c]; Xhi[c] = xh[i, c]
        Ylo = np.zeros(7); Yhi = np.zeros(7); Alo = np.zeros((7, 7)); Ahi = np.zeros((7, 7)); Clo = np.zeros(7); Chi = np.zeros(7)
        code[i] = seg_box(kind[i], kind[i + 1], np.ascontiguousarray(cmat[i, :, :, 0]), np.ascontiguousarray(cmat[i, :, :, 1]), refs[i],
                          cin, Xlo, Xhi, dts[i], hmax, K, tolw, Ylo, Yhi, Alo, Ahi, Clo, Chi)
        for c in range(7):
            C[i, c, 0] = Clo[c]; C[i, c, 1] = Chi[c]; Y[i, c, 0] = Ylo[c]; Y[i, c, 1] = Yhi[c]
            for d in range(7):
                A[i, c, d, 0] = Alo[c, d]; A[i, c, d, 1] = Ahi[c, d]
    return C, Y, A, code

@njit(cache=True)
def seg_point(kind0, kind1, clo_, chi_, refs, cin, T, hmax, K, Clo, Chi):
    """enclosure C of the image of the point cin under the segment map (no derivatives); 0 on success"""
    n = 7
    clo = cin.copy(); chi = cin.copy()
    dlo = np.zeros(n); dhi = np.zeros(n); elo = np.zeros((1, 1)); ehi = np.zeros((1, 1)); blo = np.zeros(n); bhi = np.zeros(n); rem = np.zeros(2)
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
        if gstep_r(kind0, clo, chi, hh, K, 0, dlo, dhi, elo, ehi, blo, bhi, rem) != 0 or rem[0] > 1e-16:
            if step_ticks == 1 or 0.5 * hh < 1e-8: return 1
            step_ticks //= 2
            continue
        for i in range(n):
            clo[i] = dlo[i]; chi[i] = dhi[i]
        used_ticks += step_ticks
        step_ticks = min(tick_cap, 2 * step_ticks)
    if kind1 != kind0:
        jlo = np.zeros((n, n)); jhi = np.zeros((n, n))
        if kind1 == 1:
            if to_lc_box(clo, chi, clo_, chi_, refs[0], refs[1], refs[2], refs[3], refs[4], refs[5], dlo, dhi, jlo, jhi) != 0: return 5
        else:
            if from_lc_box(clo, chi, clo_, chi_, refs[2], refs[3], refs[4], refs[5], dlo, dhi, jlo, jhi) != 0: return 5
        for i in range(n):
            clo[i] = dlo[i]; chi[i] = dhi[i]
    for i in range(n):
        Clo[i] = clo[i]; Chi[i] = chi[i]
    return 0

@njit(parallel=True, cache=True)
def all_points(xh, dts, kind, cmat, refs, hmax, K):
    N = xh.shape[0] - 1
    C = np.zeros((N, 7, 2)); code = np.zeros(N, np.int64)
    for i in prange(N):
        cin = np.zeros(7)
        for c in range(6): cin[c] = xh[i, c]
        Clo = np.zeros(7); Chi = np.zeros(7)
        code[i] = seg_point(kind[i], kind[i + 1], np.ascontiguousarray(cmat[i, :, :, 0]), np.ascontiguousarray(cmat[i, :, :, 1]), refs[i], cin, dts[i], hmax, K, Clo, Chi)
        for c in range(7):
            C[i, c, 0] = Clo[c]; C[i, c, 1] = Chi[c]
    return C, code

def iv_matvec(M, vlo, vhi):
    """rigorous enclosure of the float matrix M times the interval vector v (small sizes)"""
    lo = np.zeros(M.shape[0]); hi = np.zeros(M.shape[0])
    for i in range(M.shape[0]):
        a = 0.0; b = 0.0
        for j in range(M.shape[1]):
            x, y = imul(M[i, j], M[i, j], vlo[j], vhi[j]); a, b = iadd(a, b, x, y)
        lo[i] = a; hi[i] = b
    return lo, hi

def frame_coords(ends, which, vlo, vhi):
    """enclosure of W v for the frame W at L^- (which = "L") or E^+ ("E") of the end conditions `ends`. In
    RATIONAL_FRAMES mode (lean_radii.rational_ends) the frame is the frozen rational frame W', carried
    as the interval matrix ends["WLiv"] (or "WEiv") that encloses it entrywise; otherwise the float frame."""
    key = "WLiv" if which == "L" else "WEiv"
    if key not in ends: return iv_matvec(ends["WL" if which == "L" else "WE"], vlo, vhi)
    Wlo, Whi = ends[key]
    lo = np.zeros(6); hi = np.zeros(6)
    for i in range(6):
        a = 0.0; b = 0.0
        for j in range(6):
            x, y = imul(Wlo[i, j], Whi[i, j], vlo[j], vhi[j]); a, b = iadd(a, b, x, y)
        lo[i] = a; hi[i] = b
    return lo, hi

def end_row_radius(ends, which, row, mani, L):
    """radius of the slope enclosure of the end row W[row] - DPhi W[mani] (|DPhi| entries <= L), around the
    midpoint ends["WL"][row] (ends["WE"][row]); with an interval frame the deviation of W'[row] from that midpoint
    is added. Returns None when the radius is zero (float frame and L = 0)."""
    key = "WLiv" if which == "L" else "WEiv"
    W = ends["WL" if which == "L" else "WE"]
    if key not in ends:
        return np.nextafter(L * np.abs(W[mani]).sum(axis=0) * (1 + 1e-15), np.inf) if L > 0 else None
    Wlo, Whi = ends[key]
    absW = np.maximum(np.abs(Wlo), np.abs(Whi))
    dev = np.maximum(Whi[row] - W[row], W[row] - Wlo[row])        # differences of floats within one ulp: exact
    return np.nextafter((L * absW[mani].sum(axis=0) * (1 + 1e-15) + dev) * (1 + 1e-15), np.inf) + 1e-300

def v_jet(Xlo, Xhi):
    """interval enclosure over the box X of v = (a + x c + y d) / (1 + x^2 + y^2) and of its gradient"""
    x0, x1, y0, y1 = Xlo[0], Xhi[0], Xlo[1], Xhi[1]
    a, b = imul(x0, x1, x0, x1); a = max(a, 0.0); c, d = imul(y0, y1, y0, y1); c = max(c, 0.0)
    N0, N1 = iadd(a, b, c, d); N0, N1 = iadd(N0, N1, 1.0, 1.0)
    i0, i1 = dn(1.0 / N1), up(1.0 / N0)
    a, b = imul(x0, x1, Xlo[4], Xhi[4]); c, d = imul(y0, y1, Xlo[5], Xhi[5])
    n0, n1 = iadd(a, b, c, d); n0, n1 = iadd(n0, n1, Xlo[2], Xhi[2])
    v0, v1 = imul(n0, n1, i0, i1)
    glo = np.zeros(6); ghi = np.zeros(6)
    for (j, q0, q1, z0, z1) in ((0, Xlo[4], Xhi[4], x0, x1), (1, Xlo[5], Xhi[5], y0, y1)):
        a, b = imul(z0, z1, v0, v1); a, b = imul(a, b, 2.0, 2.0)
        a, b = isub(q0, q1, a, b); glo[j], ghi[j] = imul(a, b, i0, i1)
    glo[2] = i0; ghi[2] = i1
    glo[4], ghi[4] = imul(x0, x1, i0, i1); glo[5], ghi[5] = imul(y0, y1, i0, i1)
    return v0, v1, glo, ghi

PAIR_IDS = (13, 23, 12)

def pair_enclosure(pid):
    """enclosure (2, 2, 2) of the pair matrix number pid (index into PAIR_IDS)"""
    c = PAIRS[PAIR_IDS[pid]]; out = np.zeros((2, 2, 2))
    for i in range(2):
        for j in range(2):
            if abs(abs(c[i, j]) - S3) < 1e-12: out[i, j, 0] = dn(dn(c[i, j])); out[i, j, 1] = up(up(c[i, j]))
            else: out[i, j, 0] = c[i, j]; out[i, j, 1] = c[i, j]
    return out

def arg_enclosure(g):
    """rigorous enclosure of the argument of the floating point complex number g (interval sine and cosine
    of mpmath at 100 bits, then arctan of the small remaining angle)"""
    import math
    from mpmath import iv
    iv.prec = 100
    a = math.atan2(g.imag, g.real)
    c = iv.cos(iv.mpf(a)); sn = iv.sin(iv.mpf(a))
    dot = iv.mpf(g.real) * c + iv.mpf(g.imag) * sn; cross = iv.mpf(g.imag) * c - iv.mpf(g.real) * sn
    if not dot.a > 0: raise RuntimeError("argument enclosure failed")
    t = cross / dot; m = max(abs(t.a), abs(t.b)); e = m ** 3 + 1e-30
    lo = iv.mpf(a) + t - e; hi = iv.mpf(a) + t + e
    return np.nextafter(float(lo.a), -np.inf), np.nextafter(float(hi.b), np.inf)

TWOPI = (6.283185307179586, np.nextafter(6.283185307179586, 7.0))        # 2 pi lies between these two numbers

def layout(xh, kind, pair, argc=None):
    """per-segment data of the chart changes for the node values xh (floating point; any reference numbers
    give valid enclosures as long as the boxes stay near them). argc (N,): if given, the argument of each
    reference number is taken on the branch closest to argc[i] (a multiple of 2 pi is added), so that the
    angle is continuous from one piece of a family to the next."""
    N = len(xh) - 1
    cmat = np.zeros((N, 2, 2, 2)); refs = np.zeros((N, 6))
    for i in range(N):
        if kind[i] == kind[i + 1]:
            if kind[i] == 1 and pair[i] != pair[i + 1]: raise RuntimeError("two regular charts must be separated by a node in the chart of red.py")
            continue
        if kind[i + 1] == 1:           # into the regular chart: g near xi, h near D2 = 1 / E1(xi)
            ce = pair_enclosure(pair[i + 1]); c = PAIRS[PAIR_IDS[pair[i + 1]]]
            xi = complex(xh[i + 1][0], xh[i + 1][1]); h = 1.0 / (c[0, 0] * xi * xi + c[0, 1])
            refs[i, 0] = xi.real; refs[i, 1] = xi.imag
        else:                          # out of it: h near E1 = 1 / D2(zeta)
            ce = pair_enclosure(pair[i]); c = PAIRS[PAIR_IDS[pair[i]]]
            z = complex(xh[i + 1][0], xh[i + 1][1]); h = 1.0 / (c[1, 0] + c[1, 1] * z)
        cmat[i] = ce; refs[i, 2] = h.real; refs[i, 3] = h.imag
        lo, hi = arg_enclosure(h)
        if argc is not None:
            k = float(np.round((argc[i] - 0.5 * (lo + hi)) / TWOPI[0]))
            if k > 0: lo = dn(lo + dn(k * TWOPI[0])); hi = up(hi + up(k * TWOPI[1]))
            elif k < 0: lo = dn(lo + dn(k * TWOPI[1])); hi = up(hi + up(k * TWOPI[0]))
        refs[i, 4] = lo; refs[i, 5] = hi
    return cmat, refs

def G_any(kind, xlo, xhi, glo, ghi):
    if kind == 0: return Gjet(xlo, xhi, glo, ghi)
    g0, g1, ok = G_lc_box(xlo, xhi, glo, ghi)
    if not ok: raise RuntimeError("energy relation of the regular chart: box too wide")
    return g0, g1

def dropped(xh, kind):
    """for each node i >= 1 the coordinate with the largest derivative of the energy relation; the flow
    equations of segment i - 1 are imposed in the other five coordinates"""
    out = np.zeros(len(xh), np.int64); glo = np.zeros(6); ghi = np.zeros(6)
    for i in range(1, len(xh)):
        G_any(kind[i], xh[i].copy(), xh[i].copy(), glo, ghi)
        out[i] = int(np.argmax(np.abs(0.5 * (glo + ghi))))
    return out

def linear_ends():
    """end conditions given by the tangent planes of the two manifolds (no manifold bounds)"""
    fr = rest_frames()
    return dict(WL=fr["WL"], WE=fr["WE"], LL=0.0, LE=0.0, rL=np.inf, rE=np.inf)

def cone_ends(rL, rE):
    """end conditions with the manifold bounds of manifolds.py proved on the cubes of half-widths rL, rE"""
    fr = rest_frames()
    cL = cone_constants("L", rL, fr["WL"]); cE = cone_constants("E", rE, fr["WE"])
    if not (cL["ok"] and cE["ok"]): raise RuntimeError("cone condition fails")
    return dict(WL=fr["WL"], WE=fr["WE"], LL=cL["L"], LE=cE["L"], rL=rL, rE=rE, rateL=cL["rate"], rateE=cE["rate"],
                slow=slow_cone(rE, fr["WE"]), tailL=cL["brow"], tailE=cE["brow"])

def assemble(prob, xh, rad, hmax=0.01, K=16, tolw=1e-10):
    """Residual enclosure at xh and Jacobian (slope) enclosure M +- R over the boxes xh +- rad of the system
    in the module docstring; rad = 0 gives the point Jacobian. prob: dict with dts, kind, pair, drop, ends,
    mid, vhat, dvec, sval. Returns ((Flo, Fhi, M, R, psi, mono), message): psi[i] encloses the increment of
    the angle on segment i over the box of node i; mono is True if on every segment the derivative of the
    energy relation in the dropped coordinate has no zero on the hull of the box of node i + 1 and the image
    of the box of node i (then a zero of the system consists of consecutive points of one orbit)."""
    xh = np.ascontiguousarray(xh, dtype=np.float64); rad = np.ascontiguousarray(rad, dtype=np.float64)
    ends = prob["ends"]; WL = ends["WL"]; WE = ends["WE"]; LL = ends["LL"]; LE = ends["LE"]
    kind = prob["kind"]; drop = prob["drop"]; mid = prob["mid"]; dvec = prob["dvec"]
    N = len(xh) - 1; n = 6 * (N + 1)
    cmat, refs = layout(xh, kind, prob["pair"], prob.get("argc"))
    Cs, Ys, As, code = all_segments(xh, rad, np.ascontiguousarray(prob["dts"], dtype=np.float64), kind, cmat, refs, hmax, K, tolw)
    if code.max() != 0: return None, "segment %d: integration failed (code %d)" % (int(np.argmax(code != 0)), int(code[np.argmax(code != 0)]))
    Flo = np.zeros(n); Fhi = np.zeros(n); M = np.zeros((n, n)); R = np.zeros((n, n))
    glo = np.zeros(6); ghi = np.zeros(6); mono = True
    def setrow(row, col, lo, hi):
        m = 0.5 * (lo + hi)
        M[row, col:col + len(lo)] = m
        R[row, col:col + len(lo)] = np.nextafter(np.maximum(hi - m, m - lo), np.inf) + 1e-300
    def box(i):
        if not rad[i].any(): return xh[i].copy(), xh[i].copy()
        return np.nextafter(xh[i] - rad[i], -np.inf), np.nextafter(xh[i] + rad[i], np.inf)
    for i in range(N):
        keep = [c for c in range(6) if c != drop[i + 1]]
        for q, c in enumerate(keep):
            Flo[6 * i + q] = dn(Cs[i, c, 0] - xh[i + 1][c]); Fhi[6 * i + q] = up(Cs[i, c, 1] - xh[i + 1][c])
            setrow(6 * i + q, 6 * i, As[i, c, :6, 0], As[i, c, :6, 1])
            M[6 * i + q, 6 * i + 6 + c] = -1.0
        g0, g1 = G_any(kind[i + 1], xh[i + 1].copy(), xh[i + 1].copy(), glo, ghi)
        Flo[6 * i + 5] = g0; Fhi[6 * i + 5] = g1
        blo, bhi = box(i + 1); G_any(kind[i + 1], blo, bhi, glo, ghi)
        setrow(6 * i + 5, 6 * i + 6, glo.copy(), ghi.copy())
        hlo = np.minimum(blo, Ys[i, :6, 0]); hhi = np.maximum(bhi, Ys[i, :6, 1])
        G_any(kind[i + 1], hlo, hhi, glo, ghi)
        if glo[drop[i + 1]] <= 0.0 <= ghi[drop[i + 1]]: mono = False
    psi = np.ascontiguousarray(Ys[:, 6, :])
    r = 6 * N
    # Lagrange end: coordinates w = WL (x_0 - p); rows 3, 4 are the stable shape coordinates, 0..2 the unstable ones
    d0lo = np.array([dn(xh[0][c] - PL[1][c]) for c in range(6)]); d0hi = np.array([up(xh[0][c] - PL[0][c]) for c in range(6)])
    wlo, whi = frame_coords(ends, "L", d0lo, d0hi)
    un = up(np.sqrt(sum(up(max(abs(wlo[k]), abs(whi[k])) ** 2) for k in range(3))))        # |u(xh_0)|
    for c in range(2):
        Flo[r + c] = dn(wlo[3 + c] - up(LL * un)); Fhi[r + c] = up(whi[3 + c] + up(LL * un))
        M[r + c, 0:6] = WL[3 + c]
        rr = end_row_radius(ends, "L", 3 + c, slice(0, 3), LL)
        if rr is not None: R[r + c, 0:6] = rr
    g0, g1 = Gjet(xh[0].copy(), xh[0].copy(), glo, ghi)
    Flo[r + 2] = g0; Fhi[r + 2] = g1
    blo, bhi = box(0); Gjet(blo, bhi, glo, ghi)
    setrow(r + 2, 0, glo.copy(), ghi.copy())
    xm = xh[mid].copy()
    v0, v1, _, _ = v_jet(xm, xm)
    Flo[r + 3] = dn(v0 - prob["vhat"]); Fhi[r + 3] = up(v1 - prob["vhat"])
    blo, bhi = box(mid); _, _, vglo, vghi = v_jet(blo, bhi)
    setrow(r + 3, 6 * mid, vglo, vghi)
    a, b = iv_matvec(dvec.reshape(1, 6), xm, xm)
    Flo[r + 4] = dn(a[0] - prob["sval"]); Fhi[r + 4] = up(b[0] - prob["sval"])
    M[r + 4, 6 * mid:6 * mid + 6] = dvec
    # Euler end: coordinates w = WE (x_N - p); row 0 is k, rows 2..5 the stable coordinates
    dNlo = np.array([dn(xh[N][c] - PE[1][c]) for c in range(6)]); dNhi = np.array([up(xh[N][c] - PE[0][c]) for c in range(6)])
    wlo, whi = frame_coords(ends, "E", dNlo, dNhi)
    sn = up(np.sqrt(sum(up(max(abs(wlo[k]), abs(whi[k])) ** 2) for k in range(2, 6))))     # |s(xh_N)|
    Flo[r + 5] = dn(wlo[0] - up(LE * sn)); Fhi[r + 5] = up(whi[0] + up(LE * sn))
    M[r + 5, 6 * N:6 * N + 6] = WE[0]
    rr = end_row_radius(ends, "E", 0, slice(2, 6), LE)
    if rr is not None: R[r + 5, 6 * N:6 * N + 6] = rr
    return (Flo, Fhi, M, R, psi, mono), ""

def residual_pt(prob, xh, sval=None, hmax=0.01, K=16, lay=None):
    """enclosure (Flo, Fhi) of the residual of the system at the point xh and the parameter sval (default
    prob["sval"]); same equations as assemble, without the Jacobian. lay: the chart-change data (default:
    computed from xh)."""
    xh = np.ascontiguousarray(xh, dtype=np.float64)
    ends = prob["ends"]; WL = ends["WL"]; WE = ends["WE"]; LL = ends["LL"]; LE = ends["LE"]
    kind = prob["kind"]; drop = prob["drop"]; mid = prob["mid"]; dvec = prob["dvec"]
    if sval is None: sval = prob["sval"]
    N = len(xh) - 1; n = 6 * (N + 1)
    cmat, refs = layout(xh, kind, prob["pair"], prob.get("argc")) if lay is None else lay
    Cs, code = all_points(xh, np.ascontiguousarray(prob["dts"], dtype=np.float64), kind, cmat, refs, hmax, K)
    if code.max() != 0: return None, "segment %d: integration failed (code %d)" % (int(np.argmax(code != 0)), int(code[np.argmax(code != 0)]))
    Flo = np.zeros(n); Fhi = np.zeros(n); glo = np.zeros(6); ghi = np.zeros(6)
    for i in range(N):
        q = 0
        for c in range(6):
            if c == drop[i + 1]: continue
            Flo[6 * i + q] = dn(Cs[i, c, 0] - xh[i + 1][c]); Fhi[6 * i + q] = up(Cs[i, c, 1] - xh[i + 1][c]); q += 1
        Flo[6 * i + 5], Fhi[6 * i + 5] = G_any(kind[i + 1], xh[i + 1].copy(), xh[i + 1].copy(), glo, ghi)
    r = 6 * N
    d0lo = np.array([dn(xh[0][c] - PL[1][c]) for c in range(6)]); d0hi = np.array([up(xh[0][c] - PL[0][c]) for c in range(6)])
    wlo, whi = frame_coords(ends, "L", d0lo, d0hi)
    un = up(np.sqrt(sum(up(max(abs(wlo[k]), abs(whi[k])) ** 2) for k in range(3))))
    for c in range(2):
        Flo[r + c] = dn(wlo[3 + c] - up(LL * un)); Fhi[r + c] = up(whi[3 + c] + up(LL * un))
    Flo[r + 2], Fhi[r + 2] = Gjet(xh[0].copy(), xh[0].copy(), glo, ghi)
    xm = xh[mid].copy()
    v0, v1, _, _ = v_jet(xm, xm)
    Flo[r + 3] = dn(v0 - prob["vhat"]); Fhi[r + 3] = up(v1 - prob["vhat"])
    a, b = iv_matvec(dvec.reshape(1, 6), xm, xm)
    Flo[r + 4] = dn(a[0] - sval); Fhi[r + 4] = up(b[0] - sval)
    dNlo = np.array([dn(xh[N][c] - PE[1][c]) for c in range(6)]); dNhi = np.array([up(xh[N][c] - PE[0][c]) for c in range(6)])
    wlo, whi = frame_coords(ends, "E", dNlo, dNhi)
    sn = up(np.sqrt(sum(up(max(abs(wlo[k]), abs(whi[k])) ** 2) for k in range(2, 6))))
    Flo[r + 5] = dn(wlo[0] - up(LE * sn)); Fhi[r + 5] = up(whi[0] + up(LE * sn))
    return (Flo, Fhi), ""

def end_coordinates(xh, rad, ends):
    """upper bounds for |u(x_0)| over the box of node 0 (three unstable coordinates at L^-) and for
    |s(x_N)| over the box of node N (four stable coordinates at E^+), and for the largest coordinate at all.
    In RATIONAL_FRAMES mode (interval frames W' in ends) the second number is instead the Euclidean norm of the
    other block (stable z3..z5 at L^-, unstable z0, z1 at E^+), so that `<= rho` for both numbers says that the
    box lies in the ball of the Lean theorems (maximum of the two block norms)."""
    out = []
    for (which, p, x, rd, idx, oth) in (("L", PL, xh[0], rad[0], range(0, 3), range(3, 6)), ("E", PE, xh[-1], rad[-1], range(2, 6), range(0, 2))):
        lo = np.array([dn(dn(x[c] - rd[c]) - p[1][c]) for c in range(6)]); hi = np.array([up(up(x[c] + rd[c]) - p[0][c]) for c in range(6)])
        wlo, whi = frame_coords(ends, which, lo, hi)
        m = np.maximum(np.abs(wlo), np.abs(whi))
        second = up(np.sqrt(sum(up(m[k] ** 2) for k in oth))) if ("WLiv" in ends) else float(m.max())
        out.append((up(np.sqrt(sum(up(m[k] ** 2) for k in idx))), second))
    return out

def refine(prob, xh, iters=4):
    """floating point Newton iteration on the system of assemble (midpoints)."""
    xh = np.array(xh, dtype=np.float64); N = len(xh) - 1; zero = np.zeros((N + 1, 6)); res = np.inf
    for it in range(iters):
        out, msg = assemble(prob, xh, zero, tolw=1e-13)
        if out is None: raise RuntimeError(msg)
        Flo, Fhi, M, R, psi, mono = out
        F = 0.5 * (Flo + Fhi); res = np.abs(F).max()
        xh = xh + np.linalg.solve(M, -F).reshape(N + 1, 6)
    return xh, res

def tangent(prob, xh):
    """floating point tangent of the family: derivative of the solution with respect to sval"""
    N = len(xh) - 1
    out, msg = assemble(prob, xh, np.zeros((N + 1, 6)), tolw=1e-13)
    if out is None: raise RuntimeError(msg)
    e = np.zeros(6 * (N + 1)); e[6 * N + 4] = 1.0
    return np.linalg.solve(out[2], e).reshape(N + 1, 6)

def krawczyk(prob, xh, rad, th=None, w=0.0, hmax=0.01, K=16, tolw=1e-10):
    """Krawczyk test.
    w = 0: for the system at the parameter sval on the box xh +- rad.
    w > 0 (th: an approximate tangent of the family): for every sigma in [-w, w], for the system at the
    parameter sval + sigma on the box  xh + sigma th +- rad.  The Jacobian is enclosed over the boxes
    xh +- (w |th| + rad), which contain all of these; the residual at the moving centre is bounded by the mean
    value form  F(xh + sigma th, sval + sigma) in F(xh, sval) + sigma ([DF] th - e), e the unit vector of the
    family equation.
    If the test passes, then for each parameter in the range the system has exactly one solution in the
    box, and it depends continuously on the parameter. Returns (ok, info); ok also requires the monotonicity
    flag of assemble and, when manifold bounds are used, that the boxes of the two end nodes lie in the
    cubes on which they were proved."""
    xh = np.asarray(xh, dtype=np.float64); rad = np.asarray(rad, dtype=np.float64)
    N = len(xh) - 1; n = 6 * (N + 1)
    big = rad if w == 0.0 else np.nextafter(w * np.abs(th) * (1 + 1e-15) + rad, np.inf)
    out, msg = assemble(prob, xh, big, hmax, K, tolw)
    if out is None: return False, msg
    Flo, Fhi, M, R, psi, mono = out
    C = np.linalg.inv(M)
    gam = (n + 3) * 2.0 ** -53 / (1 - (n + 3) * 2.0 ** -53)
    aC = np.abs(C)
    fmag = np.maximum(np.abs(Flo), np.abs(Fhi))
    if w > 0.0:
        tv = th.reshape(n); e = np.zeros(n); e[6 * N + 4] = 1.0
        drift = np.abs(M @ tv - e) + gam * (np.abs(M) @ np.abs(tv) + 1.0) + (R @ np.abs(tv)) * (1 + 4 * gam)
        fmag = fmag + np.nextafter(w * drift * (1 + 1e-15), np.inf)
    cf = (aC @ fmag) * (1 + 4 * gam) + 1e-300
    Z = np.abs(np.eye(n) - C @ M) + gam * (aC @ np.abs(M)) * (1 + 4 * gam) + gam + (aC @ R) * (1 + 4 * gam)
    radv = np.nextafter(rad.reshape(n) * (1 + 4e-16), np.inf) + 1e-300      # half-widths of the outward rounded boxes
    bound = cf + (Z @ radv) * (1 + 4 * gam)
    ok = bool(np.all(bound < rad.reshape(n)))
    ends = prob["ends"]
    (uL, mL), (sE, mE) = end_coordinates(xh, big, ends)
    # the manifold functions are defined for |u| <= rL (Euclidean norm) resp. |s| <= rE, and the passage from
    # "G = 0 and the shape conditions" to "on the manifold" uses the cube of half-width rL resp. rE
    inside = (ends["LL"] == 0 or (mL <= ends["rL"] and uL <= ends["rL"])) and (ends["LE"] == 0 or (mE <= ends["rE"] and sE <= ends["rE"]))
    info = dict(residual=fmag.max(), cf=cf.max(), normZ=Z.sum(axis=1).max(), worst=(bound / rad.reshape(n)).max(), normC=aC.sum(axis=1).max(),
                psi=psi, bound=bound.reshape(N + 1, 6), inside=inside, mono=mono, uL=uL, sE=sE, Z=Z, cfv=cf, C=C, M=M, R=R)
    return ok and inside and mono, info
