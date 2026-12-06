"""Exact symbolic comparison of the linearized (variational) equations used by the code with the Lean derivative.
Identification claim (ComputedCertificate.lean header, `hnd`): "the code's linearized system is the Lean variational
system". Here the pointwise part: the derivative jets that the validated integrator carries (ND = 7, seeded with the
identity, red.rstep_r / lc.gstep_r) are, at order 0, the Jacobian of the field, and that Jacobian is the Lean one.

Transcriptions, all by hand, term by term:
  LEAN    : RadiusEplusJac.lean (`dN dP dM dNrN diP3 diM3 dF1r dF1i dF2r dF2i dv jac`), the explicit derivative
            of State.field; `fderiv_fieldVec_apply` (RadiusEplusJac.lean) proves fderiv fieldVec w u =
            (jac (ofVec w) (ofVec u)).toVec at regular states. With State.N .. State.v of CollisionManifold.lean.
  RJET    : red.py `rtaylor` at order k = 0 with first-order jets (c1.conv: product rule;
            red.gpower at k = 0: d(s^alpha) = alpha s^alpha (1/s) ds). Entry (i, j) of the
            Jacobian is the jet entry 1 + j of the order-1 coefficient of series i.
  LJET    : lc.py `ltaylor` the same way, against the derivative of the Lean fieldLC
            (CertificateChart.lean; Lean has no explicit Jacobian of fieldLC, so the comparison is with the
            symbolic derivative of the transcribed Lean definition, roots differentiated through their relations),
            and the angle row against the derivative of codeIntegrand (BranchInteger.lean).
Not compared here: the structured jets of family.py (sj.py, blocks p >= 1 = derivatives along the family
parameter); their block 0 uses the same two rules (sj.mul8_acc, sj.spow). The full `hnd` claim (a solution
of the Lean variational problem gives a solution of the code's linear system, delta X_i = w(t_i) + c_i f(x_i)) is
an argument about solutions, not an algebraic identity: NOT COMPARABLE here.
Output: compare_variational.out (this directory).
"""
import os, sys
import sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from fc_common import Rels, check_zero, total_diff, Jet, jadd, jsub, jscale, jshift, jmul, jpow, cjmul
import compare_lc

x, y, a, b, c, d, psi = sp.symbols('x y a b c d psi', real=True)
ux, uy, ua, ub, uc, ud = sp.symbols('u_x u_y u_a u_b u_c u_d', real=True)
V6 = [x, y, a, b, c, d]; U6 = [ux, uy, ua, ub, uc, ud]
a0 = sp.sqrt(sp.Rational(3, 2)); b0 = sp.sqrt(sp.Rational(1, 2))
R = Rels()
sN = R.add(sp.Symbol('sN', positive=True), 2, 1 + x**2 + y**2)
sP = R.add(sp.Symbol('sP', positive=True), 2, (a0 * x + b0)**2 + (a0 * y)**2)
sM = R.add(sp.Symbol('sM', positive=True), 2, (a0 * x - b0)**2 + (a0 * y)**2)

def lean_jac():
    """jac s v with s = ofVec (x..d), v = ofVec (u_x..u_d); returns the 6 components (linear in u)"""
    N = 1 + x**2 + y**2; iP = 1 / sP; iM = 1 / sM; rN = sN
    vv = (a + x * c + y * d) / N                                             # State.v
    F1r = -b0 - b0 * ((a0 * x + b0) * iP**3 - (a0 * x - b0) * iM**3)
    F1i = -b0 * (a0 * y * iP**3 - a0 * y * iM**3)
    F2r = -a0 * ((a0 * x + b0) * iP**3 + (a0 * x - b0) * iM**3)
    F2i = -a0 * (a0 * y * iP**3 + a0 * y * iM**3)
    dN = 2 * x * ux + 2 * y * uy
    dP = 2 * (a0 * x + b0) * (a0 * ux) + 2 * (a0 * y) * (a0 * uy)
    dM = 2 * (a0 * x - b0) * (a0 * ux) + 2 * (a0 * y) * (a0 * uy)
    dNrN = sp.Rational(3, 2) * rN * dN
    diP3 = -sp.Rational(3, 2) * dP * iP**5
    diM3 = -sp.Rational(3, 2) * dM * iM**5
    dF1r = -b0 * ((a0 * ux) * iP**3 + (a0 * x + b0) * diP3 - ((a0 * ux) * iM**3 + (a0 * x - b0) * diM3))
    dF1i = -b0 * ((a0 * uy) * iP**3 + (a0 * y) * diP3 - ((a0 * uy) * iM**3 + (a0 * y) * diM3))
    dF2r = -a0 * ((a0 * ux) * iP**3 + (a0 * x + b0) * diP3 + ((a0 * ux) * iM**3 + (a0 * x - b0) * diM3))
    dF2i = -a0 * ((a0 * uy) * iP**3 + (a0 * y) * diP3 + ((a0 * uy) * iM**3 + (a0 * y) * diM3))
    dv = ((ua + (ux * c + x * uc) + (uy * d + y * ud)) * N - (a + x * c + y * d) * dN) * (1 / N)**2
    return [
        uc - ((ux * a + x * ua) - (uy * b + y * ub)),
        ud - ((ux * b + x * ub) + (uy * a + y * ua)),
        dNrN * F1r + N * rN * dF1r + sp.Rational(3, 2) * (dv * a + vv * ua) - (2 * a * ua - 2 * b * ub),
        dNrN * F1i + N * rN * dF1i + sp.Rational(3, 2) * (dv * b + vv * ub) - 2 * (ua * b + a * ub),
        dNrN * F2r + N * rN * dF2r + sp.Rational(3, 2) * (dv * c + vv * uc)
            - ((uc * a + c * ua) - (ud * b + d * ub)),
        dNrN * F2i + N * rN * dF2i + sp.Rational(3, 2) * (dv * d + vv * ud)
            - ((uc * b + c * ub) + (ud * a + d * ua)),
    ]

def rjet():
    """red.rtaylor, k = 0, first-order jets (ND = 7)"""
    n = 7
    S = {k: Jet.var(v, k, n) for k, v in enumerate([x, y, a, b, c, d, psi])}   # seeding of red.rstep_r
    S[7] = jshift(jadd(jmul(S[0], S[0]), jmul(S[1], S[1])), 1)
    S[8] = jpow(S[7], -1.0, S[7].v, 1, R)                                    # gpower -1
    S[9] = jpow(S[7], 1.5, sN, 2, R)                                         # gpower 1.5
    S[10] = jshift(jscale(S[0], a0), b0); S[12] = jshift(jscale(S[0], a0), -b0)
    S[11] = jscale(S[1], a0); S[13] = jscale(S[1], a0)
    root = {0: sP, 1: sM}
    for pp in range(2):
        S[14 + pp] = jadd(jmul(S[10 + 2 * pp], S[10 + 2 * pp]), jmul(S[11 + 2 * pp], S[11 + 2 * pp]))
        S[16 + pp] = jpow(S[14 + pp], -1.5, root[pp], 2, R)
        S[18 + 2 * pp] = jmul(S[10 + 2 * pp], S[16 + pp])
        S[19 + 2 * pp] = jmul(S[11 + 2 * pp], S[16 + pp])
    for cc in range(2):
        t = jscale(jsub(S[18 + cc], S[20 + cc]), b0)
        if cc == 0: t = jshift(t, b0)                                        # (k == 0 and d == 0: value only)
        S[22 + cc] = jscale(t, -1)
        S[24 + cc] = jscale(jadd(S[18 + cc], S[20 + cc]), -a0)
    S[26] = jadd(jadd(jmul(S[0], S[4]), jmul(S[1], S[5])), S[2])
    S[27] = jmul(S[26], S[8])
    S[28], S[29] = cjmul(S[0], S[1], S[2], S[3])
    S[30], S[31] = cjmul(S[2], S[3], S[2], S[3])
    S[32], S[33] = cjmul(S[4], S[5], S[2], S[3])
    for cc in range(2):
        S[34 + cc] = jmul(S[9], S[22 + cc]); S[36 + cc] = jmul(S[9], S[24 + cc])
        S[38 + cc] = jmul(S[27], S[2 + cc]); S[40 + cc] = jmul(S[27], S[4 + cc])
    out = [None] * 7
    for cc in range(2):
        out[cc] = jsub(S[4 + cc], S[28 + cc])
        out[2 + cc] = jsub(jadd(jscale(S[38 + cc], sp.Rational(3, 2)), S[34 + cc]), S[30 + cc])
        out[4 + cc] = jsub(jadd(jscale(S[40 + cc], sp.Rational(3, 2)), S[36 + cc]), S[32 + cc])
    out[6] = S[3]
    return out

def main():
    lines = [__doc__.strip(), '']
    ok = True
    # ------------------------------------------------ chart of red.py
    LJ = lean_jac()
    RJ = rjet()
    lines.append('RJET (red.rtaylor jets, k = 0) Jacobian entry (i, j) - coefficient of u_j in LEAN jac component i')
    bad = []
    for i in range(6):
        for j in range(6):
            lean_ij = sp.diff(LJ[i], U6[j])                                  # jac is linear in u
            z, num, pr = check_zero(RJ[i].g[j] - lean_ij, R, V6)
            if not z: bad.append((i, j, pr))
        if RJ[i].g[6] != 0: bad.append((i, 6, 'psi column nonzero'))
    lines.append(f'  all 36 entries reduce to 0, psi column 0: {not bad}' + ('' if not bad else f'  failures {bad}'))
    ok = ok and not bad
    lin = all(check_zero(LJ[i] - sum(sp.diff(LJ[i], u) * u for u in U6), R, V6)[0] for i in range(6))
    lines.append(f'  (LEAN jac is linear in the direction u: {lin})')
    ok = ok and lin
    ang = [RJ[6].g[j] for j in range(7)]
    lines.append(f'  angle row (psi\' = b): jet entries {ang} (= e_b: {ang == [0, 0, 0, 1, 0, 0, 0]})')
    ok = ok and ang == [0, 0, 0, 1, 0, 0, 0]
    # the value part is the field (compare_red_field.py)
    lines.append('')
    # ------------------------------------------------ regular chart
    CL = compare_lc
    Lf, _, _, Lci = CL.lean()
    LT = CL.jet_ltaylor()
    lines.append('LJET (lc.ltaylor jets, k = 0) Jacobian entry (i, j) - derivative of LEAN fieldLC component i in coordinate j')
    bad = []
    for i in range(6):
        for j in range(6):
            z, num, pr = check_zero(LT[i].g[j] - total_diff(Lf[i], CL.V6[j], CL.R), CL.R, CL.V6)
            if not z: bad.append((i, j, pr))
        if LT[i].g[6] != 0: bad.append((i, 6, 'phi column nonzero'))
    lines.append(f'  all 36 entries reduce to 0, phi column 0: {not bad}' + ('' if not bad else f'  failures {bad}'))
    ok = ok and not bad
    bad = [j for j in range(6) if not check_zero(LT[6].g[j] - total_diff(Lci, CL.V6[j], CL.R), CL.R, CL.V6)[0]]
    lines.append(f'  angle row (D phi = |xi|^2 Im nu) against the derivative of LEAN codeIntegrand: all 6 entries reduce to 0: {not bad}')
    ok = ok and not bad
    lines.append('')
    z1, _, _ = check_zero(RJ[2].g[0] - sp.diff(LJ[2], ux) + sp.Rational(1, 10**12) * y, R, V6)
    z2, _, _ = check_zero(LT[3].g[4] - total_diff(Lf[3], CL.V6[4], CL.R) + sp.Rational(1, 10**12) * CL.p, CL.R, CL.V6)
    lines.append(f'Negative control (RJET entry (a, x) perturbed by 1e-12 y): reduces to 0: {z1} (must be False)')
    lines.append(f'Negative control (LJET entry (Im omega, Re nu) perturbed by 1e-12 p): reduces to 0: {z2} (must be False)')
    ok = ok and not z1 and not z2
    lines.append('')
    lines.append('RESULT: ' + ('IDENTICAL: the derivative jets of rtaylor are the Lean jac (= fderiv fieldVec by fderiv_fieldVec_apply), '
                               'all 36 entries; the derivative jets of ltaylor are the derivative of the Lean fieldLC, all 36 entries, '
                               'and of codeIntegrand in the angle row.' if ok else 'DIFFERENT: see above.'))
    text = '\n'.join(lines) + '\n'
    print(text)
    with open(os.path.join(HERE, 'compare_variational.out'), 'w') as f:
        f.write(text)

if __name__ == '__main__':
    main()
