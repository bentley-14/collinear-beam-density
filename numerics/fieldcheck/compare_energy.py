"""Exact symbolic comparison of the energy relation of the chart of red.py and of the phase condition in the code
with the Lean definitions (identification claims: "the code's G is Gvec"; the energy and phase rows of the
Krawczyk system are the equations `Gvec (ξ j) = 0`, `phaseV (ξ mid) = vhat` of EndToEndContinuity.Sys).
The regular-chart energy GLC is compared in compare_lc.py.

Transcriptions, all by hand, term by term:
  LEAN   : State.G (CollisionManifold.lean, with State.N, P, M, iP, iM, rN), Gvec (EnergyTangency.lean,
           through State.ofVec, DensityStatement.lean); phaseV (EndToEndContinuity.lean);
           State.v (CollisionManifold.lean);
  GJET   : red.py `Gjet`: value and gradient (krawczyk.assemble energy rows, red nodes and the
           row G(x_0) = 0 of the Lagrange end); `Gfloat` is its midpoint at a point;
  GS     : jets.py `G_s_jets`: value and gradient (family.G_node, family.assemble_sig);
  VJET   : krawczyk.py `v_jet` and jets.py `v_jets`: phase row;
  DOC    : the formula of the red.py docstring.
Gradients are compared with the derivative of the Lean expression (the root symbols differentiated through
their relations; this is fderiv of Gvec / phaseV written out, at regular states).

Root symbols: sN = sqrt(N), sP = sqrt(P), sM = sqrt(M) (squares N = 1 + x^2 + y^2, P = (a0 x + b0)^2 + (a0 y)^2,
M = (a0 x - b0)^2 + (a0 y)^2). Output: compare_energy.out (this directory).
"""
import os, sys
import sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from fc_common import Rels, check_zero, total_diff, Jet, jadd, jsub, jscale, jshift, jmul, jsq, jpow

x, y, a, b, c, d, psi = sp.symbols('x y a b c d psi', real=True)
V6 = [x, y, a, b, c, d]
a0 = sp.sqrt(sp.Rational(3, 2)); b0 = sp.sqrt(sp.Rational(1, 2))
R = Rels()
sN = R.add(sp.Symbol('sN', positive=True), 2, 1 + x**2 + y**2)
sP = R.add(sp.Symbol('sP', positive=True), 2, (a0 * x + b0)**2 + (a0 * y)**2)
sM = R.add(sp.Symbol('sM', positive=True), 2, (a0 * x - b0)**2 + (a0 * y)**2)

def lean():
    N = 1 + x**2 + y**2
    iP = 1 / sP; iM = 1 / sM; rN = sN
    G = (a**2 + b**2 + c**2 + d**2) / 2 - N * rN * (b0 + iP + iM)            # State.G
    v = (a + x * c + y * d) / N                                              # State.v
    phase = (a + x * c + y * d) / (1 + x**2 + y**2)                          # EndToEndContinuity.lean phaseV (z 2 + z 0 z 4 + z 1 z 5)
    return G, v, phase

def doc():
    N = 1 + x**2 + y**2
    return (a**2 + b**2 + c**2 + d**2) / 2 - N * sN * (b0 + 1 / sP + 1 / sM)   # (|beta|^2 = sums of squares, N^(3/2) = N sqrt N)

def gjet():
    """red.Gjet at a point (Xlo = Xhi = X): value and gradient"""
    N = x * x + y * y + 1
    r = sN                                                                   # sqrt(N)
    M = N * r
    U = b0; dUx = 0; dUy = 0
    lx = x * a0; ly = y * a0
    for sgn, q in ((1, sP), (-1, sM)):
        px = lx + b0 if sgn > 0 else lx - b0
        s = px * px + ly * ly
        # q = sqrt(s): the root symbol of s (sP for +, sM for -)
        assert sp.expand(s - dict((sy, v) for sy, _, v in R.items)[q]) == 0  # q is the root of this s
        i = 1 / q
        U = U + i
        u = 1 / (s * q)
        dUx = dUx - u * px * a0
        dUy = dUy - u * ly * a0
    K = sum(v * v for v in (a, b, c, d)) / 2
    g = [None] * 6
    for n_, v in zip(range(2, 6), (a, b, c, d)): g[n_] = v
    G = K - M * U
    t = 3 * r * U
    g[0] = -(t * x + M * dUx)
    g[1] = -(t * y + M * dUy)
    return G, g

def gs_jets():
    """jets.G_s_jets"""
    n = 7
    J = [Jet.var(v, k, n) for k, v in enumerate([x, y, a, b, c, d, psi])]    # ident_jets
    xj, yj = J[0], J[1]
    N = jshift(jadd(jsq(xj), jsq(yj)), 1)
    M = jpow(N, 1.5, sN, 2, R)
    U = Jet.const(b0, n)
    lx = jscale(xj, a0); ly = jscale(yj, a0)
    for sgn, rt in ((1, sP), (-1, sM)):
        px = jshift(lx, b0) if sgn > 0 else jshift(lx, -b0)
        s = jadd(jsq(px), jsq(ly))
        U = jadd(U, jpow(s, -0.5, rt, 2, R))
    K = Jet.const(0, n)
    for k in range(2, 6):
        K = jadd(K, jsq(J[k]))
    K = jscale(K, sp.Rational(1, 2))
    return jsub(K, jmul(M, U))

def v_jet():
    """krawczyk.v_jet at a point"""
    N = x * x + y * y + 1
    i = 1 / N
    nn = x * c + y * d + a
    v = nn * i
    g = [0] * 6
    for j, qv, z in ((0, c, x), (1, d, y)):
        g[j] = (qv - 2 * z * v) * i
    g[2] = i
    g[4] = x * i; g[5] = y * i
    return v, g

def v_jets():
    """jets.v_jets"""
    n = 7
    J = [Jet.var(v, k, n) for k, v in enumerate([x, y, a, b, c, d, psi])]
    N = jshift(jadd(jsq(J[0]), jsq(J[1])), 1)
    i = Jet(1 / N.v, [-1 / N.v**2 * gg for gg in N.g])                       # (red.gpower / jets.jpow, alpha = -1: f = (1/s)(1/s)(-1))
    nn = jadd(jadd(jmul(J[0], J[4]), jmul(J[1], J[5])), J[2])
    return jmul(nn, i)

def main():
    lines = [__doc__.strip(), '']
    ok = True
    LG, Lv, Lph = lean()
    def cmp(label, e):
        nonlocal ok
        z, num, pr = check_zero(e, R, V6)
        ok = ok and z
        lines.append(f'{label}: reduced numerator {num if not z else 0}' + ('' if z else f'  (numeric probe {pr:.3e})'))
    cmp('LEAN State.G - DOC (red.py docstring)', LG - doc())
    G1, g1 = gjet()
    cmp('LEAN State.G - GJET value (red.py)', LG - G1)
    GS = gs_jets()
    cmp('LEAN State.G - GS value (jets.py)', LG - GS.v)
    lines.append('')
    lines.append('gradients against the derivative of LEAN State.G:')
    for j in range(6):
        dL = total_diff(LG, V6[j], R)
        cmp(f'  GJET d/d{V6[j]}', g1[j] - dL)
        cmp(f'  GS   d/d{V6[j]}', GS.g[j] - dL)
    lines.append(f'  GS d/dpsi = {GS.g[6]}')
    ok = ok and GS.g[6] == 0
    lines.append('')
    cmp('LEAN phaseV - LEAN State.v (the phase coordinate is the radial velocity v)', Lph - Lv)
    v1, gv1 = v_jet()
    cmp('LEAN phaseV - VJET v_jet value (krawczyk.py)', Lph - v1)
    VJ = v_jets()
    cmp('LEAN phaseV - VJET v_jets value (jets.py)', Lph - VJ.v)
    for j in range(6):
        dL = total_diff(Lph, V6[j], R)
        cmp(f'  v_jet  d/d{V6[j]} - d phaseV', gv1[j] - dL)
        cmp(f'  v_jets d/d{V6[j]} - d phaseV', VJ.g[j] - dL)
    lines.append('')
    z, _, _ = check_zero(LG - G1 + sp.Rational(1, 10**12) * x * a, R, V6)
    z2, _, _ = check_zero(g1[0] - total_diff(LG, x, R) + sp.Rational(1, 10**12) * y, R, V6)
    lines.append(f'Negative control (G perturbed by 1e-12 x a): reduces to 0: {z} (must be False)')
    lines.append(f'Negative control (dG/dx perturbed by 1e-12 y): reduces to 0: {z2} (must be False)')
    ok = ok and not z and not z2
    lines.append('')
    lines.append('RESULT: ' + ('IDENTICAL: State.G (= Gvec through ofVec) = red.py docstring = Gjet = G_s_jets, values and all six '
                               'gradient entries; phaseV = State.v = v_jet = v_jets, values and gradients.' if ok else 'DIFFERENT: see above.'))
    text = '\n'.join(lines) + '\n'
    print(text)
    with open(os.path.join(HERE, 'compare_energy.out'), 'w') as f:
        f.write(text)

if __name__ == '__main__':
    main()
