"""The tail constants of the code against the Lean constants of ComputedCertificate.ComputedInterval.tail.

    python3 tail_constants.py > runs/tail_constants.out

henc of ComputedChain is stated with the Lean tail
    K1 (1 + L1) |u1(0)| / (aL - ellL(rho1) - ellL(rho1) L1) + K2 (1 + L2) |s2(0)| / (bE - ellE(rho2) - ellE(rho2) L2),
K1 = 11161/5000, K2 = 1 (EndToEndAnalytic.K1, K2), while run_family.tails prints
    tailL (1 + LL) uL / rateL + tailE (1 + LE) sE / rateE   (each term rounded up as described in (3)).
In RATIONAL_FRAMES mode (lean_radii.rational_ends, the mode of runs/*.rat*) tailL, tailE are brow' = sum_j |W'^{-1}_{3j}|
rounded up, rateL = a - l - l L rounded down with a = aL, l = (e0 + K rho) rounded up, L the slope L1 itself, and uL, sE
the Euclidean block norms in the frame W' over the hull of the end node (>= |u1(0)|, |s2(0)|, E3, E4 Euclidean). So
the printed enclosure implies henc termwise if
    (1) tailL >= K1 and tailE >= K2,
    (2) the constants a, b, e0, K of lean_radii (numerics/radius/gen/frame_*.json) are those of the Lean files
        (RadiusLminus.aL, ell0, ellK; RadiusEplus.bE, ell0, ellK),
and (3) rounding: l up and rate down (lean_radii.rational_ends); in run_family.tails (1 + LL) uL is rounded up, the
product with tailL and the quotient by rateL are rounded to nearest and the result is then rounded up by one unit in
the last place, so each term is at most 2^-52 times its value below the exact one; verify_chain.py checks that the
printed enclosures contain the directed sums with a margin of at least 8.9e-13 rad ("Angle sums" in
runs/*.rat_verify*.out), which covers this. This script checks (1) and (2) in exact rational arithmetic (fractions.Fraction of the binary64
numbers the code uses and of the decimal or fraction literals of the Lean files), and for comparison (1) also for the
factor brow of manifolds.cone_constants (float frames, the non-rational modes; about 3.0468 at L^-).
That the frozen frames of frame_*.json are RadiusLminus.frame, RadiusEplus.frame is checked in
numerics/fieldcheck/compare_ends.py, not here.
"""
import os, re
from fractions import Fraction as Q
from lean_radii import _rat_setup, lean_side
from manifolds import rest_frames, cone_constants

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(HERE, "..", "..", "lean", "CollinearScattering")

def lean_const(fn, name):
    """the literal of `def name : ℝ := ...` in a Lean file, as a Fraction"""
    txt = open(os.path.join(LEAN, fn), encoding="utf-8").read()
    m = re.search(r"^def %s : ℝ := \(?([0-9./ ]+?)(?: : ℝ\))?\s*$" % re.escape(name), txt, re.M)
    if not m: raise RuntimeError("%s not found in %s" % (name, fn))
    return Q(m.group(1).replace(" ", ""))

def main():
    ok = True
    K1 = lean_const("EndToEndAnalytic.lean", "K₁"); K2 = lean_const("EndToEndAnalytic.lean", "K₂")
    print("Lean: K1 = %s, K2 = %s (EndToEndAnalytic.lean)" % (K1, K2))
    S = _rat_setup()
    for which, K, nm in (("L", K1, "K1"), ("E", K2, "K2")):
        b = Q(S[which]["brow"]); exact = S[which]["lean"]["brow"]
        r = b >= exact and b >= K
        ok = ok and r
        print("RATIONAL_FRAMES tail factor at %s: brow' = %r (float used), exact sum |W'^-1_3j| = %.17g; float >= exact: %s; >= %s = %s: %s  (ratio %.6f)" % (
            "L^-" if which == "L" else "E^+", float(b), float(exact), b >= exact, nm, K, r, float(b / K)))
    fr = rest_frames()
    for which, k, K, nm in (("L", "WL", K1, "K1"), ("E", "WE", K2, "K2")):
        for r in (1e-9, 1e-6, 1e-4):
            b = Q(float(cone_constants(which, r, fr[k])["brow"]))
            ok = ok and b >= K
            print("float-frame tail factor (manifolds.cone_constants, r = %g) at %s: brow = %r >= %s: %s" % (r, which, float(b), nm, b >= K))
    pairs = [("RadiusLminus.lean", "aL", lean_side("L")["a"]), ("RadiusLminus.lean", "ell0", lean_side("L")["e0"]), ("RadiusLminus.lean", "ellK", lean_side("L")["K"]),
             ("RadiusEplus.lean", "bE", lean_side("E")["b"]), ("RadiusEplus.lean", "ell0", lean_side("E")["e0"]), ("RadiusEplus.lean", "ellK", lean_side("E")["K"])]
    for fn, name, code in pairs:
        v = lean_const(fn, name); same = v == code; ok = ok and same
        print("%s %s = %s; constant of lean_radii (frame_*.json) = %s: %s" % (fn, name, v, code, "equal" if same else "DIFFERENT"))
    print("\nALL HOLD: the printed rotation enclosures (run_family.tails in RATIONAL_FRAMES mode) imply henc with K1 = %s, K2 = %s" % (K1, K2) if ok
          else "\nSOME FAIL")

if __name__ == "__main__":
    main()
