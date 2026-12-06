"""Exact symbolic comparison of the reduced field of the code (numerics/validated/red.py) with
Lean's `fieldVec` (lean/CollinearScattering/CollisionManifold.lean `State.field`, and
lean/CollinearScattering/DensityStatement.lean `fieldVec`).

Three transcriptions, all by hand, term by term:
  LEAN  : State.field (CollisionManifold.lean) through fieldVec (DensityStatement.lean);
  FLOAT : red.py `field`, the floating point field used for Newton and tests;
  JET   : red.py `rtaylor` at order k = 0: the order-1 Taylor coefficient it writes,
          (1/(k+1)) * (order-k coefficient of the right-hand side) = the right-hand side itself. This is the
          field that the validated integrator actually encloses.

Square roots are symbols with their defining relations:
  sP = sqrt(P), sM = sqrt(M), sN = sqrt(N)   (positive symbols),
  P = (a0 x + b0)^2 + (a0 y)^2,  M = (a0 x - b0)^2 + (a0 y)^2,  N = 1 + x^2 + y^2,
  a0 = sqrt(3/2), b0 = sqrt(1/2)  (exact sympy surds).
Each difference is put over a common denominator, and its numerator is reduced modulo
sP^2 - P, sM^2 - M, sN^2 - N (polynomial remainder in sP, sM, sN); the field components are compared
exactly, component by component.
Output: compare_red_field.out (this directory).
"""
import os
import sympy as sp

x, y, a, b, c, d = sp.symbols('x y a b c d', real=True)
sP, sM, sN = sp.symbols('sP sM sN', positive=True)
a0 = sp.sqrt(sp.Rational(3, 2))      # CollisionManifold.lean `a0 = √(3/2)`; red.py `a0 = np.sqrt(1.5)`
b0 = sp.sqrt(sp.Rational(1, 2))      # CollisionManifold.lean `b0 = √(1/2)`; red.py `b0 = np.sqrt(0.5)`

Nexpr = 1 + x**2 + y**2                          # CollisionManifold.lean; red.py
Pexpr = (a0 * x + b0)**2 + (a0 * y)**2           # CollisionManifold.lean; |lambda_+|^2, red.py
Mexpr = (a0 * x - b0)**2 + (a0 * y)**2           # CollisionManifold.lean; |lambda_-|^2
RELS = {sP: Pexpr, sM: Mexpr, sN: Nexpr}

# ---------------------------------------------------------------- LEAN
# DensityStatement.lean State.ofVec w = <w 0, w 1, w 2, w 3, w 4, w 5> (x, y, a, b, c, d)
# DensityStatement.lean State.toVec s = ![s.x, s.y, s.a, s.b, s.c, s.d]
# DensityStatement.lean fieldVec w = (State.ofVec w).field.toVec
def lean_field():
    N = Nexpr                                                   # N = 1 + x^2 + y^2
    iP = 1 / sP                                                 # iP = (√P)⁻¹
    iM = 1 / sM                                                 # iM = (√M)⁻¹
    rN = sN                                                     # rN = √N
    v = (a + x * c + y * d) / N                                 # v = (a + x c + y d) / N
    F1r = -b0 - b0 * ((a0 * x + b0) * iP**3 - (a0 * x - b0) * iM**3)
    F1i = -b0 * (a0 * y * iP**3 - a0 * y * iM**3)
    F2r = -a0 * ((a0 * x + b0) * iP**3 + (a0 * x - b0) * iM**3)
    F2i = -a0 * (a0 * y * iP**3 + a0 * y * iM**3)
    return [
        c - (x * a - y * b),                                    # x := c - (x a - y b)
        d - (x * b + y * a),                                    # y := d - (x b + y a)
        N * rN * F1r + sp.Rational(3, 2) * v * a - (a**2 - b**2),
        N * rN * F1i + sp.Rational(3, 2) * v * b - 2 * a * b,
        N * rN * F2r + sp.Rational(3, 2) * v * c - (c * a - d * b),
        N * rN * F2i + sp.Rational(3, 2) * v * d - (c * b + d * a),
    ]

# ---------------------------------------------------------------- FLOAT (red.py `field`)
def float_field():
    I = sp.I
    z = x + I * y; b1 = a + I * b; b2 = c + I * d
    N = Nexpr                                                   # N = 1 + abs(z)**2
    lp = a0 * z + b0; lm = a0 * z - b0
    abs_lp, abs_lm = sP, sM                                     # abs(lp) = sqrt(|lp|^2) = sqrt(P), abs(lm) = sqrt(M)
    wp = lp / abs_lp**3; wm = lm / abs_lm**3
    F1 = -(b0 + b0 * (wp - wm)); F2 = -a0 * (wp + wm)
    v = (sp.re(b1) + sp.re(sp.conjugate(z) * b2)) / N
    N15 = N * sN                                                # N ** 1.5 = N sqrt(N)
    dz = b2 - z * b1
    db1 = N15 * F1 + sp.Rational(3, 2) * v * b1 - b1 * b1
    db2 = N15 * F2 + sp.Rational(3, 2) * v * b2 - b2 * b1
    out = []
    for w in (dz, db1, db2):                                    # [dz.real, dz.imag, ...]
        w = sp.expand(w)
        out += [sp.re(w), sp.im(w)]
    return out, b                                               # 7th component b1.imag (psi' = Im beta_1)

# ---------------------------------------------------------------- JET (red.py `rtaylor`, order k = 0)
def jet_field():
    S = {0: x, 1: y, 2: a, 3: b, 4: c, 5: d}                   # state series 0..5 (red.py)
    S[7] = x * x + y * y + 1                                    # N = 1 + x^2 + y^2
    S[8] = 1 / S[7]                                             # gpower alpha = -1: 1/N
    S[9] = S[7] * sN                                            # gpower alpha = 1.5: s * sqrt(s)
    S[10] = a0 * x + b0; S[11] = a0 * y                         # lambda_+
    S[12] = a0 * x - b0; S[13] = a0 * y                         # lambda_-
    root = {14: sP, 15: sM}
    for p in range(2):
        S[14 + p] = S[10 + 2 * p]**2 + S[11 + 2 * p]**2         # |lambda|^2
        S[16 + p] = 1 / (S[14 + p] * root[14 + p])              # gpower alpha = -1.5: 1/(s sqrt s)
        S[18 + 2 * p] = S[10 + 2 * p] * S[16 + p]               # Re w
        S[19 + 2 * p] = S[11 + 2 * p] * S[16 + p]               # Im w
    for cc in range(2):
        t = b0 * (S[18 + cc] - S[20 + cc])
        if cc == 0: t = t + b0                                  # (k == 0, d == 0)
        S[22 + cc] = -t                                         # F1
        S[24 + cc] = -(a0 * (S[18 + cc] + S[20 + cc]))          # F2
    S[26] = x * S[4] + y * S[5] + S[2]                          # a + x c + y d
    S[27] = S[26] * S[8]                                        # v
    def cmul(i1, i2):
        return (S[i1] * S[i2] - S[i1 + 1] * S[i2 + 1], S[i1] * S[i2 + 1] + S[i1 + 1] * S[i2])
    S[28], S[29] = cmul(0, 2)                                   # zeta beta1
    S[30], S[31] = cmul(2, 2)                                   # beta1 beta1
    S[32], S[33] = cmul(4, 2)                                   # beta2 beta1
    for cc in range(2):
        S[34 + cc] = S[9] * S[22 + cc]
        S[36 + cc] = S[9] * S[24 + cc]
        S[38 + cc] = S[27] * S[2 + cc]
        S[40 + cc] = S[27] * S[4 + cc]
    out = [None] * 6
    for cc in range(2):                                         # f0 = f1 = 1/(k+1) = 1
        out[cc] = S[4 + cc] - S[28 + cc]
        out[2 + cc] = sp.Rational(3, 2) * S[38 + cc] + S[34 + cc] - S[30 + cc]
        out[4 + cc] = sp.Rational(3, 2) * S[40 + cc] + S[36 + cc] - S[32 + cc]
    return out, S[3]                                            # psi' = b

def reduce_rel(expr):
    """Exact normal form: common denominator; numerator reduced modulo sP^2-P, sM^2-M, sN^2-N."""
    num, den = sp.fraction(sp.together(sp.expand(expr)))
    num = sp.expand(num)
    for r, val in RELS.items():
        q = sp.Poly(num, r)
        num = sp.expand(sp.rem(q, sp.Poly(r**2 - val, r)).as_expr())
    return sp.simplify(num), den

def main():
    names = ['x', 'y', 'a', 'b', 'c', 'd']
    L = lean_field()
    Fl, Fl7 = float_field()
    Jt, Jt7 = jet_field()
    lines = [__doc__.strip(), '']
    ok = True
    for label, other in (('LEAN - FLOAT (red.py field)', Fl), ('LEAN - JET (red.py rtaylor, k=0)', Jt),
                         ('FLOAT - JET', None)):
        lines.append(label)
        for i in range(6):
            lhs = L[i] if other is not None else Fl[i]
            rhs = other[i] if other is not None else Jt[i]
            diff = sp.expand(lhs - rhs)
            raw_zero = sp.simplify(diff) == 0
            num, den = reduce_rel(diff)
            zero = (num == 0)
            ok = ok and zero
            lines.append(f'  component {i} ({names[i]}): difference identically 0 without relations: {raw_zero}; '
                         f'numerator mod relations: {num}')
        lines.append('')
    lines.append(f'7th component (psi): FLOAT gives {Fl7}, JET gives {Jt7}; Lean fieldVec has 6 components '
                 f'(the angle is coordinate 3 = b integrated separately, CertificateRanges/BranchInteger).')
    lines.append('')
    ctrl, _ = reduce_rel(L[3] - Jt[3] + sp.Rational(1, 10**12) * x)
    lines.append(f'Negative control (component b perturbed by 1e-12 x): numerator mod relations is nonzero: {ctrl != 0}')
    lines.append('')
    lines.append('RESULT: ' + ('IDENTICAL: all 18 component differences are exactly 0.' if ok
                                else 'DIFFERENT: see the nonzero numerators above.'))
    text = '\n'.join(lines) + '\n'
    print(text)
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'compare_red_field.out'), 'w') as f:
        f.write(text)

if __name__ == '__main__':
    main()
