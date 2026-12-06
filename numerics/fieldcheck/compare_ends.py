"""Exact comparison of the algebraic parts of the end rows of the Krawczyk system (RATIONAL_FRAMES mode) with the
Lean end conditions EndL / EndE (EndToEndContinuity.lean) and the end fields of ComputedInterval
(ComputedCertificate.lean: o1 hbase1 hx0, o2 hbase2 hxN, hL1lo .. hL2hi). Identification claim: "the code's end
rows with the manifold parametrization Phi describe the Lean local unstable / stable manifold".

Compared exactly (rational arithmetic, fractions.Fraction; square roots by exact squaring):
  1. frames: Lean RadiusLminus.frame / RadiusEplus.frame (frame_apply_0..5, RadiusLminus.lean,
     RadiusEplus.lean, parsed from the Lean source) against the frozen frame W' that the code uses
     (numerics/radius/gen/frame_*.json "W", read by lean_radii.lean_side), and the
     Lean inverse (frame_symm_apply, RadiusLminus.lean, RadiusEplus.lean) against "Wi" (the code's tail factor
     brow' = sum_j |Wi_3j|); W Wi = I; the float enclosures (WLiv, WEiv) of lean_radii._rat_setup contain W';
  2. blocks: the code's unstable / stable index sets (lean_radii.lean_side) against the Lean product types
     E3 x E3 (L^-) and E2 x E4 (E^+);
  3. rest points: Lean Lminus = <0, -1, -sqrt 6, 0, 0, sqrt 6>, Eplus = <0, 0, sqrt(5 sqrt 2), 0, 0, 0>
     (CollisionManifold.lean) inside the code's enclosures PL, PE (manifolds.py);
  4. constants: aL, bL, ell0, ellK (RadiusLminus.lean), aE, bE, ell0, ellK (RadiusEplus.lean)
     against frame_*.json "lean_constants" (lean_radii.lean_side), and the forms
     ellL rho = ell0 + ellK rho, ellE (CertificateExplicit.lean) against lean_radii.rest_checks;
  5. base conditions: Lean hbase1 ||u1 0|| + ellL rho1 * rho1 / aL <= rho1, hbase2 ||s2 0|| + ellE rho2 * rho2 / bE
     <= rho2 (ComputedCertificate.lean) against lean_radii.check and family.krawczyk_fam (same inequality
     divided by rho > 0);
  6. slope ranges: (63/100) ellL rho1 <= L1 <= 1, (377/1000) ellE rho2 <= L2 <= 1 (ComputedCertificate.lean) against
     lean_radii.SLOPE_LOW and lean_radii.rational_ends.
NOT COMPARABLE (not algebraic; see compare_ends.out): that a point satisfying the code's end rows (two stable
shape rows at L^- with the slope bound, the energy relation G(x_0) = 0 in place of the third stable row; one
unstable row at E^+ with the energy relation of the last node in place of the second) lies on the Lean local
manifold, i.e. that G = 0 determines the dropped coordinate on the ball (the manifold lies in G = 0 and the
dropped direction is transverse to it). As supporting information (not a proof) the script prints the gradient
of G at the rest points in the Lean frame coordinates.
Output: compare_ends.out (this directory).
"""
import os, sys, re, json
from fractions import Fraction as Q
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..'))
LEAN = os.path.join(ROOT, 'lean', 'CollinearScattering')
GEN = os.path.join(ROOT, 'numerics', 'radius', 'gen')
sys.path.insert(0, os.path.join(HERE, '..', 'validated'))

COEF = re.compile(r'\((-?[0-9.]+(?: / [0-9]+)?) : ℝ\) \* (w (\d)|z\.([12]) (\d))')

def q_of(s):
    return Q(s.replace(' ', ''))

def lean_line(fname, prefix):
    for line in open(os.path.join(LEAN, fname)):
        if line.startswith(prefix): return line
    raise RuntimeError('not found: %s in %s' % (prefix, fname))

def lean_frame(fname, nu):
    """the 6 x 6 matrix of frame (rows: (frame w).1 0 .., (frame w).2 ..), from frame_apply_k"""
    W = [[Q(0)] * 6 for _ in range(6)]
    for k in range(6):
        line = lean_line(fname, 'lemma frame_apply_%d ' % k)
        lhs, rhs = line.split(' = ', 1)
        m = re.search(r'\(frame w\)\.([12]) (\d)', lhs)
        row = int(m.group(2)) + (0 if m.group(1) == '1' else nu)
        assert row == k
        for mm in COEF.finditer(rhs.split(':= rfl')[0]):
            W[row][int(mm.group(3))] += q_of(mm.group(1))
    return W

def lean_inverse(fname, nu):
    line = lean_line(fname, 'lemma frame_symm_apply')
    body = line.split('= ![', 1)[1].rsplit('] := ', 1)[0]
    parts = body.split(', ')
    assert len(parts) == 6
    Wi = [[Q(0)] * 6 for _ in range(6)]
    for i, part in enumerate(parts):
        for mm in COEF.finditer(part):
            j = int(mm.group(5)) + (0 if mm.group(4) == '1' else nu)
            Wi[i][j] += q_of(mm.group(1))
    return Wi

def lean_const(fname, name):
    line = lean_line(fname, 'def %s : ℝ := ' % name)
    return q_of(re.search(r':= \((-?[0-9.]+(?: / [0-9]+)?) : ℝ\)', line).group(1))

def main():
    import lean_radii, manifolds, family, inspect
    lines = [__doc__.strip(), '']
    ok = True
    def rep(label, val):
        nonlocal ok
        ok = ok and bool(val)
        lines.append(f'{label}: {bool(val)}')
    for which, fname, nu, jf in (('L', 'RadiusLminus.lean', 3, 'frame_Lminus.json'), ('E', 'RadiusEplus.lean', 2, 'frame_Eplus.json')):
        lines.append(f'--- end {"L^-" if which == "L" else "E^+"} ({fname}, {jf})')
        W = lean_frame(fname, nu); Wi = lean_inverse(fname, nu)
        side = lean_radii.lean_side(which)
        rep('1. Lean frame (frame_apply_0..5) = code W\' (36 entries, exact)', W == side['W'])
        diffs = [(i, j) for i in range(6) for j in range(6) if W[i][j] != side['W'][i][j]]
        if diffs: lines.append(f'   differing entries: {diffs}')
        rep('   Lean frame.symm (frame_symm_apply) = code Wi (exact)', Wi == side['Wi'])
        rep('   W Wi = I (exact)', all(sum(W[i][k] * Wi[k][j] for k in range(6)) == (1 if i == j else 0) for i in range(6) for j in range(6)))
        S = lean_radii._rat_setup()[which]
        rep('   float enclosures of the code (WLiv / WEiv) contain W\' entrywise',
            all(Q(float(S['lo'][i, j])) <= W[i][j] <= Q(float(S['hi'][i, j])) for i in range(6) for j in range(6)))
        rep(f'2. blocks: code unstable rows {side["iu"]}, stable rows {side["ist"]} = Lean {"E3 x E3" if nu == 3 else "E2 x E4"} '
            f'(rows 0..{nu - 1} | {nu}..5)', side['iu'] == list(range(nu)) and side['ist'] == list(range(nu, 6)))
        # constants
        c = json.load(open(os.path.join(GEN, jf)))['lean_constants']
        if which == 'L':
            a_l, b_l = lean_const(fname, 'aL'), lean_const(fname, 'bL')
            a_c, b_c = Q(c['aL']), Q(c['bL'])
        else:
            a_l, b_l = lean_const(fname, 'aE'), lean_const(fname, 'bE')
            a_c, b_c = Q(c['aE']), Q(c['bE'])
        e0, K = lean_const(fname, 'ell0'), lean_const(fname, 'ellK')
        rep(f'4. constants: Lean a = {a_l}, b = {b_l}, ell0 = {e0}, ellK = {K} equal the code\'s (frame json lean_constants)',
            a_l == a_c and b_l == b_c and e0 == Q(c['e0']) and K == Q(c['K0']) and side['a'] == a_l and side['b'] == b_l
            and side['e0'] == e0 and side['K'] == K and Q(c['R']) == Q(1, 10**6))
        lines.append('')
    # 3. rest points
    PL, PE = manifolds.PL, manifolds.PE
    F = lambda v: Q(float(v))
    okL = (all(F(PL[0][i]) == F(PL[1][i]) == v for i, v in ((0, 0), (1, -1), (3, 0), (4, 0)))
           and F(PL[0][2]) <= F(PL[1][2]) < 0 and F(PL[1][2])**2 <= 6 <= F(PL[0][2])**2         # -sqrt 6 in [lo, hi]
           and 0 < F(PL[0][5]) and F(PL[0][5])**2 <= 6 <= F(PL[1][5])**2)                        # sqrt 6 in [lo, hi]
    okE = (all(F(PE[0][i]) == F(PE[1][i]) == 0 for i in (0, 1, 3, 4, 5))
           and 0 < F(PE[0][2]) and F(PE[0][2])**4 <= 50 <= F(PE[1][2])**4)                        # sqrt(5 sqrt 2)^4 = 50
    rep('3. rest points: Lean Lminus <0, -1, -sqrt 6, 0, 0, sqrt 6> lies in the code\'s box PL (exact squares)', okL)
    rep('   Lean Eplus <0, 0, sqrt(5 sqrt 2), 0, 0, 0> lies in the code\'s box PE (exact fourth powers)', okE)
    lines.append('')
    # 4b, 5, 6: the forms of the inequalities (source text of the code read and compared with the Lean statements)
    src_rc = inspect.getsource(lean_radii.rest_checks)
    src_ch = inspect.getsource(lean_radii.check)
    src_kf = inspect.getsource(family.krawczyk_fam)
    rep('4b. ell(rho) = ell0 + ellK rho (CertificateExplicit.lean) is lean_radii.rest_checks `l = lean["e0"] + lean["K"] * rho`',
        'l = lean["e0"] + lean["K"] * rho' in src_rc)
    rep('5. hbase1 ||u|| + ellL(rho) rho / aL <= rho: lean_radii.check `hbL = (uLp + kL["ell"] * rhoL / LS["L"]["a"]) / rhoL` (<= 1)',
        'hbL = (uLp + kL["ell"] * rhoL / LS["L"]["a"]) / rhoL' in src_ch and 'hbL <= 1' in src_ch)
    rep('   hbase2 ||s|| + ellE(rho) rho / bE <= rho: lean_radii.check `hbE = (sEp + kE["ell"] * rhoE / LS["E"]["b"]) / rhoE` (<= 1)',
        'hbE = (sEp + kE["ell"] * rhoE / LS["E"]["b"]) / rhoE' in src_ch and 'hbE <= 1' in src_ch)
    rep('   family.krawczyk_fam: bL = uL + ellL rL / aL <= rL and bE = sE + ellE rE / bE <= rE (the same inequalities, outward rounded)',
        'bL = up(uL + up(up(ends["ellL"] * ends["rL"]) / ends["aL"]))' in src_kf and
        'bE = up(sE + up(up(ends["ellE"] * ends["rE"]) / ends["bE"]))' in src_kf and 'bL <= ends["rL"] and bE <= ends["rE"]' in src_kf)
    cc = open(os.path.join(LEAN, 'ComputedCertificate.lean')).read()
    rep('6. slope ranges: Lean hL1lo (63/100) ellL rho1 <= L1, hL2lo (377/1000) ellE rho2 <= L2, hL1hi hL2hi <= 1 vs lean_radii.SLOPE_LOW and `L <= 1.0`',
        '(63 / 100) * CertificateExplicit.ellL ρ₁ ≤ L₁' in cc and '(377 / 1000) * CertificateExplicit.ellE ρ₂ ≤ L₂' in cc
        and 'L₁ ≤ 1' in cc and 'L₂ ≤ 1' in cc and lean_radii.SLOPE_LOW == dict(L=Q(63, 100), E=Q(377, 1000))
        and 'if not L <= 1.0' in inspect.getsource(lean_radii.rational_ends))
    rep('   Lean hbase forms in ComputedCertificate.lean (the statements compared in 5)',
        '‖u₁ σ 0‖ + CertificateExplicit.ellL ρ₁ * ρ₁ / RadiusLminus.aL ≤ ρ₁' in cc and
        '‖s₂ σ 0‖ + CertificateExplicit.ellE ρ₂ * ρ₂ / RadiusEplus.bE ≤ ρ₂' in cc)
    lines.append('')
    # negative control: one changed frame entry must be detected
    Wbad = lean_frame('RadiusLminus.lean', 3); Wbad[3][1] += Q(1, 10**15)
    ctrl = Wbad == lean_radii.lean_side('L')['W']
    lines.append(f'Negative control (Lean L^- frame entry (3, 1) changed by 1e-15): compares equal: {ctrl} (must be False)')
    ok = ok and not ctrl
    lines.append('')
    # supporting information (not a proof): gradient of G at the rest points in frame coordinates
    import sympy as sp
    a0 = sp.sqrt(sp.Rational(3, 2)); b0 = sp.sqrt(sp.Rational(1, 2))
    X = sp.symbols('x y a b c d', real=True)
    x, y, a, b, c_, d = X
    N = 1 + x**2 + y**2
    G = (a**2 + b**2 + c_**2 + d**2) / 2 - N * sp.sqrt(N) * (b0 + 1 / sp.sqrt((a0 * x + b0)**2 + (a0 * y)**2)
                                                         + 1 / sp.sqrt((a0 * x - b0)**2 + (a0 * y)**2))   # State.G (CollisionManifold.lean)
    for nm, pt, fname, nu in (('L^-', [0, -1, -sp.sqrt(6), 0, 0, sp.sqrt(6)], 'RadiusLminus.lean', 3),
                              ('E^+', [0, 0, sp.sqrt(5 * sp.sqrt(2)), 0, 0, 0], 'RadiusEplus.lean', 2)):
        grad = [sp.nsimplify(sp.simplify(sp.diff(G, v).subs(dict(zip(X, pt))))) for v in X]
        Wi = lean_inverse(fname, nu)
        gz = [sp.N(sum(grad[k] * sp.Rational(Wi[k][j].numerator, Wi[k][j].denominator) for k in range(6)), 12) for j in range(6)]
        lines.append(f'supporting: dG at {nm} in the coordinates z of the Lean frame (dG . W\'^-1 e_j): ' + ', '.join(f'{float(v):.6g}' for v in gz))
    lines.append('  (the energy relation G = 0 replaces the row whose coefficient is not small: row 5 at L^-, row 1 at E^+, the rows the'
                 ' code does not impose; that G = 0 and the imposed rows put the point on the Lean manifold is the NOT COMPARABLE part)')
    lines.append('')
    lines.append('RESULT: ' + ('IDENTICAL (algebraic parts): frames and inverses, block splits, rest points, constants, ell(rho), base and '
                               'slope conditions of the code equal those of the Lean end conditions. NOT COMPARABLE: the replacement of '
                               'one manifold row by the energy relation at each end (analytic).' if ok else 'DIFFERENT: see above.'))
    text = '\n'.join(lines) + '\n'
    print(text)
    with open(os.path.join(HERE, 'compare_ends.out'), 'w') as f:
        f.write(text)

if __name__ == '__main__':
    main()
