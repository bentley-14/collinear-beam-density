"""Rigorous Lipschitz-graph bounds for the local unstable manifold of the Lagrange collision point L^- and the
local stable manifold of the Euler ejection point E_2^+, in the reduced variables of red.py.

Lemma (cone condition). Let z' = g(z) be C^1
near the closed set B = {|u| <= r, |s| <= L r} of R^nu x R^ns (Euclidean norms), g(0) = 0, and let the blocks
of A(z) = Dg(z) satisfy, for all z in B:
    <xi, A_uu xi> >= a |xi|^2,   <eta, A_ss eta> <= -b |eta|^2,   |A_us| <= e_us,   |A_su| <= e_su,
with a, b > 0. If  e_su < b L  and  e_us L < a,  then the set of points of B whose backward orbit stays in B
is the graph of a function Phi: {|u| <= r} -> {|s| <= L r} with Phi(0) = 0 and Lipschitz constant at most L,
and all these backward orbits tend to 0. By reversing time: if  e_us < a L  and  e_su L < b,  the set of
points of {|s| <= r, |u| <= L r} whose forward orbit stays there is the graph of Phi: {|s| <= r} -> {|u| <= L r}
with the same properties.

Here z = W (x - p), with p the rest point and W a floating point matrix whose rows are (approximately) left
eigenvectors, so the coordinates are exactly the ones used in the boundary conditions of krawczyk.py. The
quantities a, b, e_us, e_su are bounded with interval arithmetic over the cube |z_i| <= r (which contains B
when L <= 1): the Jacobian of the reduced field over the image box comes from the first Taylor coefficient
with jets (red.rtaylor), the inverse of W is enclosed rigorously, the quadratic forms are bounded by
Gershgorin's theorem on the symmetric part and the norms by the Frobenius norm.

Two further facts are checked on the same cube and used to pass from "G = 0 and the shape conditions" to
"on the manifold": the sign of c = 3 v - 2 Re beta_1, for which G' = c G along the flow, and
that the derivative of G in the direction of the energy coordinate does not vanish.
"""
import numpy as np
from ivl import dn, up, iadd, isub, imul
from red import rtaylor, Gjet, field, NSR
from c1 import matmat

S6 = np.sqrt(6.0); VE = np.sqrt(5.0 * np.sqrt(2.0))
PL = (np.array([0.0, -1.0, -up(S6), 0.0, 0.0, dn(S6)]), np.array([0.0, -1.0, -dn(S6), 0.0, 0.0, up(S6)]))
PE = (np.array([0.0, 0.0, dn(dn(VE)), 0.0, 0.0, 0.0]), np.array([0.0, 0.0, up(up(VE)), 0.0, 0.0, 0.0]))

def jac_float(y):
    J = np.zeros((6, 6)); e = 1e-6
    for j in range(6):
        d = np.zeros(7); d[j] = e
        yy = np.concatenate([y, [0.0]])
        J[:, j] = (field(yy + d)[:6] - field(yy - d)[:6]) / (2 * e)
    return J

def rest_frames():
    """Floating point coordinate matrices at the two rest points (rows are approximate left eigenvectors).
    L^-: rows [angular momentum, two unstable shape, two stable shape, energy]   (unstable: 0..2)
    E^+: rows [k, energy, bending (real part), bending (imaginary part), angular momentum, strong stable]
         (unstable: 0, 1; stable: 2..5)."""
    pl = 0.5 * (PL[0] + PL[1]); pe = 0.5 * (PE[0] + PE[1])
    lam, V = np.linalg.eig(jac_float(pl)); lam = lam.real; V = V.real
    order = np.argsort(-lam)                      # 2.82, 2.82, 1.22, -1.60, -1.60, -2.45
    idx = [order[2], order[0], order[1], order[3], order[4], order[5]]
    WL = np.linalg.inv(V[:, idx])
    lamE, VE_ = np.linalg.eig(jac_float(pe)); W = np.linalg.inv(VE_)
    re = [i for i in range(6) if abs(lamE[i].imag) < 1e-9]
    cx = [i for i in range(6) if lamE[i].imag > 1e-9][0]
    pos = sorted([i for i in re if lamE[i].real > 0], key=lambda i: -lamE[i].real)      # 3.91 (k), 2.66 (energy)
    neg = sorted([i for i in re if lamE[i].real < 0], key=lambda i: -lamE[i].real)      # -1.33 (l), -5.24
    WE = np.array([W[pos[0]].real, W[pos[1]].real, W[cx].real, W[cx].imag, W[neg[0]].real, W[neg[1]].real])
    for i in range(6): WL[i] /= np.linalg.norm(WL[i])
    for i in (0, 1, 4, 5): WE[i] /= np.linalg.norm(WE[i])
    nb = np.sqrt(0.5 * (WE[2] @ WE[2] + WE[3] @ WE[3])); WE[2] /= nb; WE[3] /= nb     # one factor for the complex pair
    return dict(WL=np.ascontiguousarray(WL), WE=np.ascontiguousarray(WE), lamL=lam[idx],
                lamE=np.array([lamE[pos[0]].real, lamE[pos[1]].real, lamE[cx].real, lamE[cx].imag, lamE[neg[0]].real, lamE[neg[1]].real]))

def inverse_enclosure(W):
    """interval enclosure of the inverse of the floating point matrix W"""
    n = W.shape[0]; S = np.linalg.inv(W)
    Dlo = np.zeros((n, n)); Dhi = np.zeros((n, n))
    matmat(S, S, W, W, Dlo, Dhi)                   # S W, enclosed
    delta = 0.0
    for i in range(n):
        row = 0.0
        for j in range(n):
            lo, hi = isub(1.0 if i == j else 0.0, 1.0 if i == j else 0.0, Dlo[i, j], Dhi[i, j])
            row = up(row + max(abs(lo), abs(hi)))
        delta = max(delta, row)
    if not delta < 0.5: raise RuntimeError("inverse enclosure failed")
    nS = max(up(np.abs(S[i]).sum() * (1 + 1e-15)) for i in range(n))
    e = up(up(delta / dn(1.0 - delta)) * nS)       # |W^-1 - S| <= delta / (1 - delta) |S| in the row-sum norm
    return np.nextafter(S - e, -np.inf), np.nextafter(S + e, np.inf)

def field_jacobian(xlo, xhi):
    """interval enclosure over the box of the reduced vector field (6) and its Jacobian (6 x 6)"""
    Slo = np.zeros((NSR, 2, 8)); Shi = np.zeros((NSR, 2, 8))
    for n in range(6):
        Slo[n, 0, 0] = xlo[n]; Shi[n, 0, 0] = xhi[n]; Slo[n, 0, 1 + n] = 1.0; Shi[n, 0, 1 + n] = 1.0
    Slo[6, 0, 7] = 1.0; Shi[6, 0, 7] = 1.0
    if not rtaylor(Slo, Shi, 1, 7): raise RuntimeError("field evaluation failed")
    return Slo[:6, 1, 0].copy(), Shi[:6, 1, 0].copy(), np.ascontiguousarray(Slo[:6, 1, 1:7]), np.ascontiguousarray(Shi[:6, 1, 1:7])

def cone_constants(which, r, W=None):
    """Constants of the lemma on the cube |z_i| <= r around L^- (which = 'L') or E_2^+ (which = 'E').
    Returns a dict with a, b, e_us, e_su, the smallest admissible slope L (with a 1 percent margin), a flag
    ok, the sign bound of c = 3 v - 2 Re beta_1 and of dG/d(energy coordinate) on the cube."""
    fr = rest_frames() if W is None else None
    if W is None: W = fr["WL"] if which == "L" else fr["WE"]
    p = PL if which == "L" else PE
    iu = [0, 1, 2] if which == "L" else [0, 1]; istab = [3, 4, 5] if which == "L" else [2, 3, 4, 5]
    ie = 5 if which == "L" else 1
    Tlo, Thi = inverse_enclosure(W)
    xlo = np.zeros(6); xhi = np.zeros(6)
    for i in range(6):
        lo = p[0][i]; hi = p[1][i]
        for j in range(6):
            a, b = imul(Tlo[i, j], Thi[i, j], -r, r); lo, hi = iadd(lo, hi, a, b)
        xlo[i] = lo; xhi[i] = hi
    flo, fhi, Jlo, Jhi = field_jacobian(xlo, xhi)
    t1lo = np.zeros((6, 6)); t1hi = np.zeros((6, 6)); Alo = np.zeros((6, 6)); Ahi = np.zeros((6, 6))
    matmat(W, W, Jlo, Jhi, t1lo, t1hi); matmat(t1lo, t1hi, Tlo, Thi, Alo, Ahi)
    def sym_abs(i, j):
        lo, hi = iadd(Alo[i, j], Ahi[i, j], Alo[j, i], Ahi[j, i]); return up(0.5 * max(abs(lo), abs(hi)))
    a = np.inf
    for i in iu:
        s = Alo[i, i]
        for j in iu:
            if j != i: s = dn(s - sym_abs(i, j))
        a = min(a, s)
    b = np.inf
    for i in istab:
        s = Ahi[i, i]
        for j in istab:
            if j != i: s = up(s + sym_abs(i, j))
        b = min(b, -s)
    def frob(rows, cols):
        s = 0.0
        for i in rows:
            for j in cols:
                m = max(abs(Alo[i, j]), abs(Ahi[i, j])); s = up(s + up(m * m))
        return up(np.sqrt(s))
    e_us = frob(iu, istab); e_su = frob(istab, iu)
    out = dict(a=a, b=b, e_us=e_us, e_su=e_su, r=r, which=which)
    if not (a > 0 and b > 0): out["ok"] = False; return out
    if which == "L":        # unstable manifold: e_su < b L, e_us L < a
        L = up(1.01 * up(e_su / b)) + 1e-300; ok = e_su < dn(b * L) and up(e_us * L) < a
        out["rate"] = dn(a - up(e_us * L))          # |u| grows at least at this rate on the manifold
    else:                   # stable manifold: e_us < a L, e_su L < b
        L = up(1.01 * up(e_us / a)) + 1e-300; ok = e_us < dn(a * L) and up(e_su * L) < b
        out["rate"] = dn(b - up(e_su * L))          # |s| decays at least at this rate on the manifold
    # c = 3 v - 2 a (state component 2 is Re beta_1), v from its interval enclosure
    from krawczyk import v_jet
    v0, v1, _, _ = v_jet(xlo, xhi)
    c0, c1 = isub(dn(3 * v0) if v0 > 0 else dn(3 * v0), up(3 * v1), dn(2 * xlo[2]), up(2 * xhi[2]))
    glo = np.zeros(6); ghi = np.zeros(6); Gjet(xlo, xhi, glo, ghi)
    d0 = 0.0; d1 = 0.0
    for i in range(6):
        x, y = imul(glo[i], ghi[i], Tlo[i, ie], Thi[i, ie]); d0, d1 = iadd(d0, d1, x, y)
    ok = ok and L <= 1.0 and ((c1 < 0) if which == "L" else (c0 > 0)) and (d0 > 0 or d1 < 0)
    brow = 0.0                    # |Im beta_1 (x)| <= brow |z|_infinity  (row 3 of the inverse of W; Im beta_1 = 0 at the rest point)
    for j in range(6): brow = up(brow + max(abs(Tlo[3, j]), abs(Thi[3, j])))
    out.update(L=L, ok=bool(ok), c=(c0, c1), dGde=(d0, d1), W=W, xbox=(xlo, xhi), brow=brow, A=(Alo, Ahi))
    return out

def slow_cone(r, W=None):
    """At E_2^+ on the cube |z_i| <= r, with u' = (k, energy, bending pair) and s' = (angular momentum,
    strong stable): True if  a' + b' > e_u's' + e_s'u',  where <xi, A_u'u' xi> >= a' |xi|^2 and
    <eta, A_s's' eta> <= -b' |eta|^2. Then { |u'| > |s'| } is forward invariant for differences of orbits in
    the cube, and an orbit that tends to the rest point inside it has |u'(t)| >= |u'(0)| exp((a' - e_u's') t):
    it is not asymptotic to the strong stable directions (its slow bending coefficient is not zero)."""
    o = cone_constants("E", r, W)
    Alo, Ahi = o["A"]
    iu = [0, 1, 2, 3]; istab = [4, 5]
    def sym_abs(i, j):
        lo, hi = iadd(Alo[i, j], Ahi[i, j], Alo[j, i], Ahi[j, i]); return up(0.5 * max(abs(lo), abs(hi)))
    a = np.inf
    for i in iu:
        s = Alo[i, i]
        for j in iu:
            if j != i: s = dn(s - sym_abs(i, j))
        a = min(a, s)
    b = np.inf
    for i in istab:
        s = Ahi[i, i]
        for j in istab:
            if j != i: s = up(s + sym_abs(i, j))
        b = min(b, -s)
    def frob(rows, cols):
        s = 0.0
        for i in rows:
            for j in cols:
                m = max(abs(Alo[i, j]), abs(Ahi[i, j])); s = up(s + up(m * m))
        return up(np.sqrt(s))
    return bool(dn(a + b) > up(frob(iu, istab) + frob(istab, iu)))

if __name__ == "__main__":
    fr = rest_frames()
    print("eigenvalues at L^-:", np.round(fr["lamL"], 6)); print("eigenvalues at E^+:", np.round(fr["lamE"], 6))
    for which in ("L", "E"):
        for r in (1e-2, 1e-3, 1e-4, 1e-5, 1e-6, 1e-7):
            o = cone_constants(which, r)
            if "L" not in o: print(which, "r = %.0e: a = %.4f, b = %.4f: no cone" % (r, o["a"], o["b"])); continue
            print("%s  r = %.0e: a >= %.5f, b >= %.5f, |A_us| <= %.2e, |A_su| <= %.2e, slope L = %.3e, L r = %.2e, rate %.4f, c in [%.4f, %.4f], dG/de in [%.3f, %.3f], %s" % (
                which, r, o["a"], o["b"], o["e_us"], o["e_su"], o["L"], o["L"] * r, o["rate"], o["c"][0], o["c"][1], o["dGde"][0], o["dGde"][1], "ok" if o["ok"] else "FAILS"))
