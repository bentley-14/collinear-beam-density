"""Exact symbolic comparison of the regularized (Levi-Civita) field, its energy relation and its time change in
the code with the Lean definitions. Identification claims (ComputedCertificate.lean header):
`field_lc`, `G_lc`, `theta_lc` of lc.py are `fieldLC`, `GLC`, `thetaLC`.

Transcriptions, all by hand, term by term:
  LEAN   : CertificateChart.lean (Lp, Lm, Wlc, wp, wm, fieldLC, GLC, thetaLC),
           BranchInteger.lean (codeIntegrand, the code's angle rate D phi);
  FLOAT  : lc.py `field_lc`, `G_lc`, `theta_lc`;
  JET    : lc.py `ltaylor` at order k = 0: the order-1 coefficient it writes is
           (1/(k+1)) * (order-k coefficient of the right-hand side) = the right-hand side itself; this is the field
           the validated integrator `gstep_r` (kind 1) encloses. Its gradient part (the jets, ND = 7) is compared in
           compare_variational.py;
  GJET   : jets.py `G_lc_jets`, used by krawczyk.G_any / G_lc_box and family.G_node, value
           and gradient (the gradient against the derivative of the Lean GLC).

Variables: xi = p + i q, omega = wr + i wi, nu = nr + i ni (lc.field_lc, CertificateChart.lean).
Root symbols (fc_common): sLp = |L+|, sLm = |L-| (squares = |L+-|^2), r4 = (1 + |xi|^4)^(1/4).
Constants exact: a0 = sqrt(3/2), b0 = sqrt(1/2) (CollisionManifold.lean). The interval constants
A0L, A0H, B0L, B0H of red.py are checked to enclose them (exact rational test).
Output: compare_lc.out (this directory).
"""
import os, sys
from fractions import Fraction
import sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from fc_common import Rels, check_zero, total_diff, reim, Jet, jadd, jsub, jscale, jshift, jmul, jsq, jpow, cjmul

I = sp.I
p, q, wr, wi, nr, ni, ph = sp.symbols('p q wr wi nr ni phi', real=True)
V6 = [p, q, wr, wi, nr, ni]
a0 = sp.sqrt(sp.Rational(3, 2)); b0 = sp.sqrt(sp.Rational(1, 2))
m2 = p**2 + q**2
X = sp.expand((p + I * q)**2)
Xr, Xi = sp.re(X), sp.im(X)
R = Rels()
sLp = R.add(sp.Symbol('sLp', positive=True), 2, (a0 + b0 * Xr)**2 + (b0 * Xi)**2)    # |L+|^2
sLm = R.add(sp.Symbol('sLm', positive=True), 2, (a0 - b0 * Xr)**2 + (b0 * Xi)**2)    # |L-|^2
r4 = R.add(sp.Symbol('r4', positive=True), 4, 1 + m2**2)                              # (1 + |xi|^4)^(1/4)

# ---------------------------------------------------------------- LEAN
def lean():
    xi = p + I * q; om = wr + I * wi; nu = nr + I * ni                         # xi, om, nu
    Lp = a0 + b0 * xi**2                                                     # Lp
    Lm = a0 - b0 * xi**2                                                     # Lm
    nsq = lambda z: sp.expand(z * sp.conjugate(z))                           # normSq
    W = (1 / sLp + 1 / sLm) / 2 - nsq(nu) / 4                                # Wlc (Complex.abs Lp = sLp)
    wp = Lp / sLp**3                                                         # wp
    wm = Lm / sLm**3                                                         # wm
    dxi = om - sp.Rational(1, 2) * nsq(xi) * xi * nu
    dom = (xi * W - (I / 2) * nsq(xi) * sp.im(nu) * om
           - (b0 / 2) * nsq(xi) * sp.conjugate(xi) * (wp - wm))
    dnu = nsq(xi) * (sp.Rational(3, 2) * nu * sp.re(nu) - nu**2 - a0 * (wp + wm))
    out = []
    for z in (dxi, dom, dnu):                                                # vecC
        out += list(reim(z))
    G = nsq(om) - b0 / 2 - nsq(xi) * W                                       # GLC
    theta = nsq(xi) / r4**3                                                  # thetaLC, (1+normSq^2)^(3/4) = r4^3
    code_int = nsq(xi) * sp.im(nu)                                           # BranchInteger.lean codeIntegrand
    return out, G, theta, code_int

# ---------------------------------------------------------------- FLOAT (lc.py)
def flt():
    xi = p + I * q; om = wr + I * wi; nu = nr + I * ni
    A0 = a0; B0 = b0; M2 = m2                                                # abs(xi)**2 = p^2 + q^2
    Lp = A0 + B0 * xi * xi; Lm = A0 - B0 * xi * xi
    W = sp.Rational(1, 2) * (1 / sLp + 1 / sLm) - (nr**2 + ni**2) / 4        # abs(Lp) = sLp
    wp = Lp / sLp**3; wm = Lm / sLm**3
    dxi = om - sp.Rational(1, 2) * M2 * xi * nu
    dom = xi * W - (I / 2) * M2 * ni * om - sp.Rational(1, 2) * B0 * M2 * sp.conjugate(xi) * (wp - wm)
    dnu = M2 * (sp.Rational(3, 2) * nu * nr - nu * nu - A0 * (wp + wm))
    out = []
    for z in (dxi, dom, dnu):
        out += list(reim(z))
    G = (wr**2 + wi**2) - B0 / 2 - M2 * (sp.Rational(1, 2) * (1 / sLp + 1 / sLm) - (nr**2 + ni**2) / 4)
    theta = M2 / r4**3                                                       # m2 / (1 + m2 m2)^0.75
    return out, M2 * ni, G, theta                                            # 7th component m2 * nu.imag

# ---------------------------------------------------------------- JET (lc.ltaylor, order 0)
def jet_ltaylor():
    n = 7
    S = {k: Jet.var(v, k, n) for k, v in enumerate([p, q, wr, wi, nr, ni, ph])}   # seeding of lc.gstep_r
    S[7] = jadd(jmul(S[0], S[0]), jmul(S[1], S[1]))                          # |xi|^2
    S[8] = jsub(jmul(S[0], S[0]), jmul(S[1], S[1]))                          # Re xi^2
    S[9] = jscale(jmul(S[0], S[1]), 2)                                       # Im xi^2
    S[10] = jscale(S[8], b0); S[12] = jscale(S[8], -b0)
    S[11] = jscale(S[9], b0); S[13] = jscale(S[9], -b0)
    S[10] = jshift(S[10], a0); S[12] = jshift(S[12], a0)                     # (k == 0)
    root = {0: sLp, 1: sLm}
    for pp in range(2):
        S[14 + pp] = jadd(jmul(S[10 + 2 * pp], S[10 + 2 * pp]), jmul(S[11 + 2 * pp], S[11 + 2 * pp]))
        S[16 + pp] = jpow(S[14 + pp], -0.5, root[pp], 2, R)                  # gpower -0.5
        S[18 + pp] = jpow(S[14 + pp], -1.5, root[pp], 2, R)                  # gpower -1.5
        S[20 + 2 * pp] = jmul(S[10 + 2 * pp], S[18 + pp])
        S[21 + 2 * pp] = jmul(S[11 + 2 * pp], S[18 + pp])
    for c in range(2):
        S[24 + c] = jadd(S[20 + c], S[22 + c])
        S[26 + c] = jsub(S[20 + c], S[22 + c])
    S[28] = jadd(jmul(S[4], S[4]), jmul(S[5], S[5]))
    S[29] = jsub(jscale(jadd(S[16], S[17]), sp.Rational(1, 2)), jscale(S[28], sp.Rational(1, 4)))
    for c in range(2):
        S[30 + c] = jmul(S[7], S[c])
    S[32], S[33] = cjmul(S[30], S[31], S[4], S[5])                           # red.cmul
    for c in range(2):
        S[34 + c] = jmul(S[c], S[29])
    S[36] = jmul(S[7], S[5])
    S[37] = jmul(S[36], S[2])
    S[38] = jmul(S[36], S[3])
    S[39] = jadd(jmul(S[30], S[26]), jmul(S[31], S[27]))
    S[40] = jsub(jmul(S[30], S[27]), jmul(S[31], S[26]))
    S[41] = jmul(S[4], S[4])
    S[42] = jmul(S[5], S[4])
    S[43], S[44] = cjmul(S[4], S[5], S[4], S[5])
    for c in range(2):
        S[45 + c] = jsub(jsub(jscale(S[41 + c], sp.Rational(3, 2)), S[43 + c]), jscale(S[24 + c], a0))
    for c in range(2):
        S[47 + c] = jmul(S[7], S[45 + c])
    out = [None] * 7                                                         # f0 = f1 = 1/(k+1) = 1
    for c in range(2):
        out[c] = jsub(S[2 + c], jscale(S[32 + c], sp.Rational(1, 2)))
        out[4 + c] = S[47 + c]
    out[2] = jsub(jadd(S[34], jscale(S[38], sp.Rational(1, 2))), jscale(jscale(S[39], b0), sp.Rational(1, 2)))
    out[3] = jsub(jsub(S[35], jscale(S[37], sp.Rational(1, 2))), jscale(jscale(S[40], b0), sp.Rational(1, 2)))
    out[6] = S[36]
    return out

# ---------------------------------------------------------------- GJET (jets.G_lc_jets)
def jet_G():
    n = 7
    J = [Jet.var(v, k, n) for k, v in enumerate([p, q, wr, wi, nr, ni, ph])]  # jets.ident_jets
    pj, qj, orj, oij, nrj, nij = J[:6]
    m2j = jadd(jsq(pj), jsq(qj))
    s2r = jsub(jsq(pj), jsq(qj))
    s2i = jscale(jmul(pj, qj), 2)
    W = Jet.const(0, n)
    for sgn, rt in ((1, sLp), (-1, sLm)):
        Lr = jscale(s2r, b0); Li = jscale(s2i, b0)
        if sgn < 0: Lr = jscale(Lr, -1); Li = jscale(Li, -1)
        Lr = jshift(Lr, a0)
        nn = jadd(jsq(Lr), jsq(Li))
        W = jadd(W, jpow(nn, -0.5, rt, 2, R))
    W = jscale(W, sp.Rational(1, 2))
    u = jscale(jadd(jsq(nrj), jsq(nij)), sp.Rational(1, 4))
    W = jsub(W, u)
    G = jadd(jsq(orj), jsq(oij))
    G = jshift(G, -b0 / 2)                                                   # (hb = b0 * 0.5)
    G = jsub(G, jmul(m2j, W))
    return G

def main():
    lines = [__doc__.strip(), '']
    ok = True
    # constants of red.py enclose the exact constants
    sys.path.insert(0, os.path.join(HERE, '..', 'validated'))
    import red
    F = Fraction
    c_ok = (F(red.A0L)**2 < F(3, 2) < F(red.A0H)**2 and F(red.B0L)**2 < F(1, 2) < F(red.B0H)**2
            and red.A0L > 0 and red.B0L > 0)
    lines.append(f'Interval constants red.A0L <= sqrt(3/2) <= red.A0H and red.B0L <= sqrt(1/2) <= red.B0H (exact squares): {c_ok}')
    ok = ok and c_ok
    lines.append('')
    L, LG, Lth, Lci = lean()
    Fl, F7, FG, Fth = flt()
    Jt = jet_ltaylor()
    names = ['Re xi', 'Im xi', 'Re omega', 'Im omega', 'Re nu', 'Im nu']
    for label, other in (('LEAN fieldLC - FLOAT field_lc (lc.py)', Fl),
                         ('LEAN fieldLC - JET ltaylor k=0 (lc.py)', [j.v for j in Jt[:6]])):
        lines.append(label)
        for i in range(6):
            z, num, pr = check_zero(L[i] - other[i], R, V6)
            ok = ok and z
            lines.append(f'  component {i} ({names[i]}): reduced numerator {num if not z else 0}' + ('' if z else f'  (numeric probe {pr:.3e})'))
        lines.append('')
    for label, a, b in (('7th component (angle rate D phi): LEAN codeIntegrand - FLOAT m2 * nu.imag (lc.py field_lc)', Lci, F7),
                        ('7th component (angle rate D phi): LEAN codeIntegrand - JET series 36 (lc.py ltaylor)', Lci, Jt[6].v),
                        ('energy: LEAN GLC - FLOAT G_lc (lc.py)', LG, FG),
                        ('energy: LEAN GLC - GJET G_lc_jets value (jets.py)', LG, None),
                        ('time change: LEAN thetaLC - FLOAT theta_lc (lc.py)', Lth, Fth)):
        if b is None: b = jet_G().v
        z, num, pr = check_zero(a - b, R, V6)
        ok = ok and z
        lines.append(f'{label}: reduced numerator {num if not z else 0}' + ('' if z else f'  (numeric probe {pr:.3e})'))
    lines.append('')
    Gj = jet_G()
    lines.append('energy gradient: GJET G_lc_jets gradient entries - derivative of LEAN GLC (roots differentiated through their relations)')
    for j in range(6):
        z, num, pr = check_zero(Gj.g[j] - total_diff(LG, V6[j], R), R, V6)
        ok = ok and z
        lines.append(f'  d/d{V6[j]}: reduced numerator {num if not z else 0}' + ('' if z else f'  (numeric probe {pr:.3e})'))
    lines.append(f'  d/dphi: GJET gives {Gj.g[6]} (GLC does not depend on the angle)')
    ok = ok and Gj.g[6] == 0
    lines.append('')
    z, _, _ = check_zero(L[3] - Jt[3].v + sp.Rational(1, 10**12) * p, R, V6)
    lines.append(f'Negative control (component Im omega perturbed by 1e-12 p): difference reduces to 0: {z} (must be False)')
    z2, _, _ = check_zero(LG - FG + sp.Rational(1, 10**12) * nr * ni, R, V6)
    lines.append(f'Negative control (GLC perturbed by 1e-12 nr ni): difference reduces to 0: {z2} (must be False)')
    ok = ok and not z and not z2
    lines.append('')
    lines.append('RESULT: ' + ('IDENTICAL: fieldLC = field_lc = ltaylor (k=0) in all 6 components; codeIntegrand = their 7th component; '
                               'GLC = G_lc = G_lc_jets (value and gradient); thetaLC = theta_lc.' if ok else 'DIFFERENT: see above.'))
    text = '\n'.join(lines) + '\n'
    print(text)
    with open(os.path.join(HERE, 'compare_lc.out'), 'w') as f:
        f.write(text)

if __name__ == '__main__':
    main()
