"""Exact symbolic comparison of the chart maps between the regular chart (pair 23) and the chart of red.py in the
code with the Lean definitions. Identification claims (ComputedCertificate.lean header): `from_lc` is
`fromLC pair23` (inside `hxLC`), and "`fromLC q = z` implies `to_lc z = q` on the box, the branch being fixed by
the reference number" (inside `huniq`).

Transcriptions, all by hand, term by term:
  LEAN    : CertificateChart.lean (PairMatrix, S3, pair23, E1, E2, mPrime, fromLC);
            BranchInteger.lean (D2, codeArg);
  PAIRS   : lc.py (PAIRS[23]) and krawczyk.pair_enclosure, checked to enclose pair23;
  FROM    : lc.py `from_lc`, floating point;
  FROMJ   : jets.py `from_lc_jets`, the validated map used by krawczyk.seg_box / family.seg_sig,
            values and the 6 x 6 Jacobian (against the derivative of the Lean fromLC);
  TO      : lc.py `to_lc`, floating point, applied to fromLC(y);
  TOJ     : jets.py `to_lc_jets`, the validated map, applied to fromLC(y) (values).
  CJARG   : jets.py `cjarg`, the angle part of both validated maps, against Lean codeArg.

Variables: y = (p, q, wr, wi, nr, ni, phi) in the regular chart (xi = p + i q, omega = wr + i wi, nu = nr + i ni).
Root symbols: r4 = (1 + |xi|^4)^(1/4) (so mPrime = r4^3), sE1 = |E1| (square |E1|^2).
Branches. The square root of to_lc is taken (TO) as the root closest to the reference sref and (TOJ) as
g sqrt(w / g^2) with the principal square root (half-angle formula). Here this is encoded by the branch
condition Re(xi / g) > 0 (resp. Re(xi conj sref) > 0): the positive square root of TOJ's radicand A is written as
Re(xi / g), and the transcription asserts exactly that A = Re(xi / g)^2; then the root returned is xi. That the
reference number lies on this side on the whole box is verified by the interval computation, not here.
Output: compare_charts.out (this directory).
"""
import os, sys
from fractions import Fraction
import sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from fc_common import (Rels, check_zero, total_diff, reim, Jet, jadd, jsub, jscale, jshift, jmul, jsq, jpow,
                       cjmul, cjinv)

I = sp.I
p, q, wr, wi, nr, ni, ph = sp.symbols('p q wr wi nr ni phi', real=True)
gr, gi, hr_, hi_, Ah = sp.symbols('g_re g_im h_re h_im A_h', real=True)
V6 = [p, q, wr, wi, nr, ni]
BASE = V6 + [gr, gi]
S3 = sp.sqrt(3) / 2
C = sp.Matrix([[sp.Rational(1, 2), -S3], [-S3, -sp.Rational(1, 2)]])         # pair23 = <1/2, -S3, -S3, -1/2>
c11, c12, c21, c22 = C[0, 0], C[0, 1], C[1, 0], C[1, 1]
xi = p + I * q; om = wr + I * wi; nu = nr + I * ni
m2 = p**2 + q**2
X = sp.expand(xi**2)
R = Rels()
r4 = R.add(sp.Symbol('r4', positive=True), 4, 1 + m2**2)
E1L = c11 * X + c12                                                          # E1
E2L = c21 * X + c22                                                          # E2
sE1 = R.add(sp.Symbol('sE1', positive=True), 2, sp.expand(E1L * sp.conjugate(E1L)))

def lean_fromLC():
    E1 = c11 * xi**2 + c12
    E2 = c21 * xi**2 + c22
    mP = r4**3                                                               # mPrime = (1 + normSq^2)^(3/4)
    z = E2 / E1
    b1 = mP * (2 * c11 * om / sp.conjugate(xi) + c12 * nu) / E1
    b2 = mP * (2 * c21 * om / sp.conjugate(xi) + c22 * nu) / E1
    return z, b1, b2

def flt_from():
    E1 = c11 * xi * xi + c12; E2 = c21 * xi * xi + c22
    mp = r4**3                                                               # (1 + abs(xi)**4)**0.75, abs(xi)**4 = m2^2
    b1 = mp * (2 * c11 * om / sp.conjugate(xi) + c12 * nu) / E1
    b2 = mp * (2 * c21 * om / sp.conjugate(xi) + c22 * nu) / E1
    z = E2 / E1
    return z, b1, b2, E1                                                     # psi = phi + angle(E1)

def jets_from():
    n = 7
    J = [Jet.var(v, k, n) for k, v in enumerate([p, q, wr, wi, nr, ni, ph])]   # ident_jets
    pj, qj, orj, oij, nrj, nij, fj = J
    p2 = jsq(pj); q2 = jsq(qj)
    m2j = jadd(p2, q2)
    s2r = jsub(p2, q2)
    s2i = jscale(jmul(pj, qj), 2)
    E1r = jshift(jscale(s2r, c11), c12); E1i = jscale(s2i, c11)
    E2r = jshift(jscale(s2r, c21), c22); E2i = jscale(s2i, c21)
    Ir, Ii = cjinv(E1r, E1i, sE1, R)
    zr, zi = cjmul(E2r, E2i, Ir, Ii)
    u = jshift(jsq(m2j), 1)
    mp = jpow(u, 0.75, r4, 4, R)
    im = jpow(m2j, -1.0, m2j.v, 1, R)
    hr, hi = cjmul(orj, oij, pj, qj)                                         # omega xi
    hr = jscale(jmul(hr, im), 2); hi = jscale(jmul(hi, im), 2)
    out = [zr, zi]
    for j in range(2):
        tr = jadd(jscale(hr, C[j, 0]), jscale(nrj, C[j, 1]))
        ti = jadd(jscale(hi, C[j, 0]), jscale(nij, C[j, 1]))
        br, bi = cjmul(tr, ti, Ir, Ii)
        out += [jmul(br, mp), jmul(bi, mp)]
    return out, (E1r, E1i)

def cjarg_value_grad(zr, zi, gre, gim, Aref):
    """jets.cjarg: value arg g + 2 pi k + arctan(Im(z conj g)/Re(z conj g)), gradient
    (x dy - y dx)/(x^2 + y^2)"""
    hr = zr.v * gre + zi.v * gim
    hi = zi.v * gre - zr.v * gim
    val = Aref + sp.atan(hi / hr)                                            # ([alo, ahi] = arg g + 2 pi k)
    nn = zr.v**2 + zi.v**2
    g = [(zr.v * b_ - zi.v * a_) / nn for a_, b_ in zip(zr.g, zi.g)]
    return val, g

def lean_codeArg(z, gre, gim, Aref):
    gc = gre + I * gim
    w = sp.expand(z * sp.conjugate(gc))
    return Aref + sp.atan(sp.im(w) / sp.re(w))

def flt_to(zeta, b1, b2):
    """lc.to_lc on the branch Re(xi conj sref) > 0"""
    D1 = c11 + c12 * zeta; D2 = c21 + c22 * zeta
    B1 = c11 * b1 + c12 * b2; B2 = c21 * b1 + c22 * b2
    base_m = D2 * sp.conjugate(D2) / (1 + zeta * sp.conjugate(zeta))        # abs(D2)**2 / (1 + abs(z)**2)
    root_m = 1 / r4                                                          # its positive 4th root, asserted below
    m = root_m**3                                                            # ** 0.75
    xi_c = xi                                                                # a square root of D1/D2 (asserted), the branch of sref
    nu_c = m * B2 / D2
    om_c = sp.conjugate(xi_c) * m * B1 / (2 * D2)
    return xi_c, om_c, nu_c, D1, D2, base_m, root_m

def jets_to(zr, zi, b1r, b1i, b2r, b2i):
    """jets.to_lc_jets on values (gradients not carried: n = 0)"""
    n = 0
    K = lambda v: Jet.const(v, n)
    xl, yl, al, bl, cl, dl = [K(v) for v in (zr, zi, b1r, b1i, b2r, b2i)]
    D1r = jshift(jscale(xl, c12), c11); D1i = jscale(yl, c12)
    D2r = jshift(jscale(xl, c22), c21); D2i = jscale(yl, c22)
    B1r = jadd(jscale(al, c11), jscale(cl, c12))
    B1i = jadd(jscale(bl, c11), jscale(dl, c12))
    B2r = jadd(jscale(al, c21), jscale(cl, c22))
    B2i = jadd(jscale(bl, c21), jscale(dl, c22))
    Ir, Ii = cjinv(D2r, D2i, 1 / sE1, R)                                     # (|D2| = 1/|E1| on fromLC, asserted inside)
    N0 = jshift(jadd(jsq(xl), jsq(yl)), 1)
    qq = jadd(jsq(D2r), jsq(D2i))
    iN = jpow(N0, -1.0, N0.v, 1, R)
    qq = jmul(qq, iN)
    mj = jpow(qq, 0.75, 1 / r4, 4, R)                                        # (root asserted: (|D2|^2/N) = r4^-4)
    wr_, wi_ = cjmul(D1r, D1i, Ir, Ii)                                       # w = D1 / D2
    g2r = gr * gr - gi * gi; g2i = 2 * gr * gi
    nn = g2r**2 + g2i**2
    kr = g2r / nn; ki = -g2i / nn                                            # 1/g^2
    tr = jsub(jscale(wr_, kr), jscale(wi_, ki))
    ti = jadd(jscale(wr_, ki), jscale(wi_, kr))
    n_ = jadd(jsq(tr), jsq(ti))
    at = jpow(n_, 0.5, m2 / (gr**2 + gi**2), 2, R)                           # |t| = |xi|^2/|g|^2 (asserted)
    A = jscale(jadd(at, tr), sp.Rational(1, 2))
    re_u = sp.re(sp.expand_complex(xi / (gr + I * gi)))                      # Re(xi/g) > 0: the branch
    sr = jpow(A, 0.5, re_u, 2, R)                                            # (asserted: A = Re(xi/g)^2)
    is_ = jpow(A, -0.5, re_u, 2, R)
    si = jscale(jmul(ti, is_), sp.Rational(1, 2))
    xr = jsub(jscale(sr, gr), jscale(si, gi))
    xii = jadd(jscale(sr, gi), jscale(si, gr))
    t_r, t_i = cjmul(B2r, B2i, Ir, Ii)
    nrj = jmul(t_r, mj); nij = jmul(t_i, mj)
    t_r, t_i = cjmul(B1r, B1i, Ir, Ii)
    t_r = jmul(t_r, mj); t_i = jmul(t_i, mj)
    cx = jscale(xii, -1)
    orj, oij = cjmul(xr, cx, t_r, t_i)
    orj = jscale(orj, sp.Rational(1, 2)); oij = jscale(oij, sp.Rational(1, 2))
    return [xr.v, xii.v, orj.v, oij.v, nrj.v, nij.v], (D2r, D2i)

def main():
    lines = [__doc__.strip(), '']
    ok = True
    def cmp(label, e, base=V6):
        nonlocal ok
        z, num, pr = check_zero(e, R, base)
        ok = ok and z
        lines.append(f'{label}: reduced numerator {num if not z else 0}' + ('' if z else f'  (numeric probe {pr:.3e})'))
        return z
    # ------------------------------------------------ the pair matrix
    sys.path.insert(0, os.path.join(HERE, '..', 'validated'))
    import lc, krawczyk
    F = Fraction
    P = lc.PAIRS[23]; enc = krawczyk.pair_enclosure(krawczyk.PAIR_IDS.index(23))
    pm_ok = P[0, 0] == 0.5 and P[1, 1] == -0.5 and enc[0, 0, 0] == enc[0, 0, 1] == 0.5 and enc[1, 1, 0] == enc[1, 1, 1] == -0.5
    for (i, j) in ((0, 1), (1, 0)):          # -S3: lo^2 >= 3/4 >= hi^2 for negative lo <= hi
        lo, hi = F(enc[i, j, 0]), F(enc[i, j, 1])
        pm_ok = pm_ok and lo < 0 and hi < 0 and lo * lo > F(3, 4) > hi * hi and abs(F(P[i, j]) ** 2 - F(3, 4)) < F(1, 10**15)
    lines.append(f'pair matrix: lc.PAIRS[23] = [[1/2, -S3], [-S3, -1/2]] in the layout c[0,0]=c11, c[0,1]=c12, c[1,0]=c21, '
                 f'c[1,1]=c22, and krawczyk.pair_enclosure encloses Lean pair23 exactly (rational test): {pm_ok}')
    ok = ok and pm_ok
    lines.append('')
    # ------------------------------------------------ fromLC
    Lz, Lb1, Lb2 = lean_fromLC()
    Lv = [*reim(Lz), *reim(Lb1), *reim(Lb2)]
    fz, fb1, fb2, fE1 = flt_from()
    names = ['x (Re zeta)', 'y (Im zeta)', 'a (Re beta1)', 'b (Im beta1)', 'c (Re beta2)', 'd (Im beta2)']
    lines.append('LEAN fromLC pair23 - FROM from_lc (lc.py), complex components')
    for nm, a_, b_ in (('zeta', Lz, fz), ('beta1', Lb1, fb1), ('beta2', Lb2, fb2)):
        cmp(f'  {nm}', a_ - b_)
    Jout, (E1r, E1i) = jets_from()
    lines.append('LEAN fromLC pair23 - FROMJ from_lc_jets values (jets.py)')
    for i in range(6):
        cmp(f'  component {i} ({names[i]})', Lv[i] - Jout[i].v)
    lines.append('FROMJ Jacobian entries - derivative of LEAN fromLC (36 entries; roots differentiated through their relations)')
    bad = []
    for i in range(6):
        for j in range(6):
            z, num, pr = check_zero(Jout[i].g[j] - total_diff(Lv[i], V6[j], R), R, V6)
            if not z: bad.append((i, j, pr))
        if Jout[i].g[6] != 0: bad.append((i, 6, 'angle column nonzero'))
    lines.append(f'  all 36 entries reduce to 0, angle column 0: {not bad}' + ('' if not bad else f'  failures {bad}'))
    ok = ok and not bad
    lines.append('')
    # ------------------------------------------------ angle of the chart change (from_lc)
    va, ga = cjarg_value_grad(E1r, E1i, hr_, hi_, Ah)
    cmp('CJARG value on E1 - LEAN codeArg(h, k, E1 pair23 y) (arg h + 2 pi k = A_h)',
        sp.tan(va - Ah) - sp.tan(lean_codeArg(E1L, hr_, hi_, Ah) - Ah), BASE + [hr_, hi_])
    lines.append('  (arctan is injective, so equal tangents of the two arctan terms give equal values)')
    gl = [total_diff(lean_codeArg(E1L, hr_, hi_, Ah), v, R) for v in V6]
    bad = [j for j in range(6) if not check_zero(ga[j] - gl[j], R, V6 + [hr_, hi_])[0]]
    lines.append(f'CJARG gradient on E1 - derivative of LEAN codeArg(h, k, E1 pair23 y): all 6 entries reduce to 0: {not bad}')
    ok = ok and not bad
    lines.append('')
    # ------------------------------------------------ to_lc o fromLC = id
    lines.append('TO to_lc (lc.py) applied to LEAN fromLC pair23 y, on the branch of the reference:')
    xc, oc, nc, D1, D2, base_m, root_m = flt_to(Lz, Lb1, Lb2)
    cmp('  radicand of m: |D2|^2/N - (1/r4)^4 (so m = r4^-3, the positive root)', base_m - root_m**4)
    cmp('  square root: D1/D2 - xi^2 (so the square root of lc.to_lc is +-xi; the sign of sref picks xi)', D1 / D2 - xi**2)
    cmp('  nu:    m B2/D2 - nu', nc - nu)
    cmp('  omega: conj(xi) m B1/(2 D2) - omega', oc - om)
    cmp('  angle: D2(fromLC y) * E1(y) - 1 (so arg D2 = -arg E1 mod 2 pi and phi + arg E1 + arg D2 = phi mod 2 pi)', D2 * E1L - 1)
    cmp('  Lean D2 (BranchInteger.lean) - code D2 (lc.to_lc, jets.to_lc_jets) at zeta', (c21 + c22 * Lz) - D2)
    lines.append('TOJ to_lc_jets (jets.py) applied to LEAN fromLC pair23 y, branch Re(xi/g) > 0 (radicands asserted exactly inside):')
    Tv, (D2r, D2i) = jets_to(*Lv)
    target = [p, q, wr, wi, nr, ni]
    for i in range(6):
        cmp(f'  component {i}: TOJ - y', Tv[i] - target[i], BASE)
    lines.append('')
    # ------------------------------------------------ negative controls
    z1, _, _ = check_zero(Lv[3] - Jout[3].v + sp.Rational(1, 10**12) * p, R, V6)
    z2, _, _ = check_zero(Tv[4] - nr + sp.Rational(1, 10**12) * q, R, BASE)
    lines.append(f'Negative control (component b of FROMJ perturbed by 1e-12 p): reduces to 0: {z1} (must be False)')
    lines.append(f'Negative control (TOJ nu perturbed by 1e-12 q): reduces to 0: {z2} (must be False)')
    ok = ok and not z1 and not z2
    lines.append('')
    lines.append('RESULT: ' + ('IDENTICAL: from_lc = from_lc_jets = Lean fromLC pair23 (values; the validated Jacobian equals the '
                               'derivative of fromLC); to_lc and to_lc_jets invert fromLC exactly on the branch of the reference '
                               'number; cjarg is Lean codeArg (value and gradient); D2 E1 = 1 on the chart.' if ok else 'DIFFERENT: see above.'))
    text = '\n'.join(lines) + '\n'
    print(text)
    with open(os.path.join(HERE, 'compare_charts.out'), 'w') as f:
        f.write(text)

if __name__ == '__main__':
    main()
