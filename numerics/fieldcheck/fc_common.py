"""Shared tools of the exact comparisons in this directory (compare_*.py).

* Root symbols: a positive symbol r with a defining relation r**n = value (value a polynomial in the
  state variables). `reduce_rel` puts an expression over a common denominator and reduces the numerator
  modulo every relation (polynomial remainder in each root symbol), exactly as compare_red_field.py does.
  A difference whose reduced numerator is 0 is identically zero wherever the roots are the positive roots
  and the denominators do not vanish.
* `Jet`: a value with its gradient with respect to the state variables, combined by the first-order rules
  that the code's jets use (c1.conv and jets.jmul: product rule; red.gpower at order 0 and jets.jpow:
  d(s^alpha) = alpha s^alpha (1/s) ds). The code's jets hold the same numbers as intervals; here they are
  exact symbolic expressions.
"""
import random
import sympy as sp

class Rels:
    def __init__(self):
        self.items = []                      # (symbol, n, value)

    def add(self, sym, n, value):
        self.items.append((sym, n, sp.expand(value)))
        return sym

    def subs_numeric(self, base):
        """numeric values of the root symbols for numeric values `base` of the base variables"""
        out = {}
        for sym, n, val in self.items:
            v = sp.N(val.subs(base), 50)
            if v <= 0: return None
            out[sym] = v ** sp.Rational(1, n)
        return out

def reduce_rel(expr, rels):
    """(numerator reduced modulo the relations, denominator)"""
    num, den = sp.fraction(sp.together(expr))
    num = sp.expand(num)
    for sym, n, val in rels.items:
        if not num.has(sym): continue
        q = sp.Poly(num, sym)
        num = sp.expand(sp.rem(q, sp.Poly(sym ** n - val, sym)).as_expr())
    return num, den

def numeric_probe(expr, rels, base_syms, trials=3, seed=1):
    """largest |expr| at a few random rational points (roots by their defining relations); a numerical check of a
    nonzero reduced numerator (distinguishes a true difference from an unsimplified zero)"""
    rnd = random.Random(seed); worst = 0
    for _ in range(trials):
        for _ in range(20):
            base = {s: sp.Rational(rnd.randint(-900, 900), 1000) for s in base_syms}
            roots = rels.subs_numeric(base)
            if roots is not None: break
        v = sp.N(expr.subs(base).subs(roots), 30)
        worst = max(worst, abs(complex(v)))
    return worst

def check_zero(expr, rels, base_syms):
    """(is exactly zero, reduced numerator, numeric probe of the reduced numerator)"""
    num, den = reduce_rel(expr, rels)
    if num == 0: return True, num, 0.0
    num2 = sp.simplify(num) if sp.count_ops(num) < 400 else num
    if num2 == 0: return True, num2, 0.0
    return False, num2, numeric_probe(num2, rels, base_syms)

def total_diff(expr, var, rels):
    """derivative of expr with respect to the base variable var, the root symbols differentiated through their
    relations: d r = d(value) / (n r^(n-1))"""
    out = sp.diff(expr, var)
    for sym, n, val in rels.items:
        if expr.has(sym):
            out += sp.diff(expr, sym) * sp.diff(val, var) / (n * sym ** (n - 1))
    return out

def reim(z):
    """real and imaginary parts of a complex sympy expression in real symbols"""
    return sp.expand_complex(z).as_real_imag()

# ---------------------------------------------------------------- jets (value and gradient)
class Jet:
    def __init__(self, v, g):
        self.v = v; self.g = list(g)

    @staticmethod
    def var(v, j, n):                       # jets.ident_jets / red.rstep_r seeding: Slo[n, 0, 1 + n] = 1
        return Jet(v, [1 if k == j else 0 for k in range(n)])

    @staticmethod
    def const(v, n):                         # jets.jconst
        return Jet(v, [0] * n)

def jadd(a, b): return Jet(a.v + b.v, [x + y for x, y in zip(a.g, b.g)])
def jsub(a, b): return Jet(a.v - b.v, [x - y for x, y in zip(a.g, b.g)])
def jscale(a, k): return Jet(k * a.v, [k * x for x in a.g])
def jshift(a, k): return Jet(a.v + k, a.g)
def jmul(a, b): return Jet(a.v * b.v, [a.v * y + x * b.v for x, y in zip(a.g, b.g)])   # jets.jmul, c1.conv (k = 0)
def jsq(a): return jmul(a, a)

def jpow(s, alpha, root, n, rels):
    """jets.jpow / red.gpower (k = 0): value s^alpha written with the root symbol `root` (root**n = s, checked
    exactly here), gradient alpha * value * (1/s) * ds."""
    a = sp.nsimplify(alpha); k = a * n
    assert k.is_integer, "jpow: alpha * n must be an integer"
    chk, _ = reduce_rel(s.v - root ** n, rels) if n > 1 else (sp.expand(s.v - root), None)
    assert chk == 0, "jpow: the root symbol does not match the radicand"
    val = root ** int(k)
    f = a * val / s.v                        # red.gpower / jets.jpow: f = v * (1/s) * alpha
    return Jet(val, [f * x for x in s.g])

def cjmul(ar, ai, br, bi):                   # jets.cjmul
    return jsub(jmul(ar, br), jmul(ai, bi)), jadd(jmul(ar, bi), jmul(ai, br))

def cjinv(ar, ai, normroot, rels):
    """jets.cjinv: 1/a = conj(a) / |a|^2; |a|^2 = normroot**2 (normroot the modulus symbol)"""
    n = jadd(jsq(ar), jsq(ai))
    i = jpow(n, -1.0, normroot, 2, rels)
    return jmul(ar, i), jscale(jmul(ai, i), -1)
