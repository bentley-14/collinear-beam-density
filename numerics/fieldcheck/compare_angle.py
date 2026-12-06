"""The angle integrands of the code against Lean (ComputedCertificate.lean fields `code hRR hRL hLL hLR`).

What the fields state and where each piece is compared:
  hRR, hRL : the code's increment on a segment of red.py is the integral of coordinate 3 (b = Im beta_1) of the
             Lean solution. The code integrates the 7th series of rtaylor, psi' = b (red.rtaylor), and red.field
             returns b1.imag: compared exactly in compare_red_field.py ("7th component").
  hLL, hLR : on a regular segment the code integrates D phi = |xi|^2 Im nu (lc.field_lc; lc.ltaylor,
             series 36) = Lean `codeIntegrand` (BranchInteger.lean): compare_lc.py. The time change
             theta_lc = `thetaLC`: compare_lc.py.
  hRL, hLR : the chart-change terms are `codeArg g k (D2 ..)` / `codeArg g k (E1 ..)`, computed by jets.cjarg:
             compare_charts.py (value and gradient, and D2(fromLC y) E1(y) = 1).
This script adds one cross-check (not an identification claim; Lean proves the corresponding statement,
BranchInteger.lc_angle): the Lean regular-chart integrand `leanIntegrand` = thetaLC * (fromLC pair23 y) 3
(BranchInteger.lean, the integrand of coordinate 3 in reduced time) differs from `codeIntegrand` exactly by
the rate of arg E1 along fieldLC:
    thetaLC(y) Im beta_1(fromLC y) - |xi|^2 Im nu = Im( (dE1 . fieldLC(y)) / E1 ),   dE1 . F = 2 c11 xi (D xi),
an identity in y (it does not need GLC = 0). Lean expressions from compare_lc.lean and compare_charts.lean_fromLC.
Output: compare_angle.out (this directory).
"""
import os, sys
import sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from fc_common import Rels, check_zero
import compare_lc as CL
import compare_charts as CC

def main():
    lines = [__doc__.strip(), '']
    R = Rels()
    for rr in (CL.R, CC.R):
        for it in rr.items:
            if it[0] not in [s for s, _, _ in R.items]: R.items.append(it)
    Lf, _, theta, code_int = CL.lean()
    _, b1, _ = CC.lean_fromLC()
    lean_int = theta * sp.im(sp.expand_complex(b1))                          # BranchInteger.lean leanIntegrand
    dxi = Lf[0] + sp.I * Lf[1]                                               # D xi (fieldLC components 0, 1)
    xi = CC.xi
    rate = sp.im(sp.expand_complex(2 * CC.c11 * xi * dxi / CC.E1L))          # Im(E1'/E1), E1 = c11 xi^2 + c12
    z, num, pr = check_zero(lean_int - code_int - rate, R, CC.V6)
    lines.append(f'leanIntegrand - codeIntegrand - Im(dE1 . fieldLC / E1): reduced numerator {num if not z else 0}')
    z2, _, _ = check_zero(lean_int - code_int - rate + sp.Rational(1, 10**12) * CC.p, R, CC.V6)
    lines.append(f'Negative control (perturbed by 1e-12 p): reduces to 0: {z2} (must be False)')
    lines.append('')
    lines.append('RESULT: ' + ('IDENTICAL: the code integrand differs from the Lean one by exactly the rate of arg E1 (the chart change '
                               'of the angle, added back by codeArg at the end of the excursion).' if z and not z2 else 'DIFFERENT: see above.'))
    text = '\n'.join(lines) + '\n'
    print(text)
    with open(os.path.join(HERE, 'compare_angle.out'), 'w') as f:
        f.write(text)

if __name__ == '__main__':
    main()
