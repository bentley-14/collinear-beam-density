"""Do the verified intervals of rotations, together with their reflections, cover the circle?

    python3 circle_cover.py runs/a_plus runs/a_minus ...        (reads PREFIX.verified.json written by verify_chain.py)
    python3 circle_cover.py --intervals LO HI [LO HI ...]       (radians)

For three equal masses the set of rotations of connecting orbits is invariant under Delta -> -Delta
(Lemma "Symmetry of the admissible rotations", section 4 of the paper). Each interval [lo, hi] therefore also gives [-hi, -lo].
The test maps all of these into [0, 2 pi) and looks for a gap. It is decided on the end points and their
reflected values, not on lengths: the interval [-pi/2, pi/2] has length pi and covers only half the circle.
End points are moved inward by 1e-9 before the comparison (they are rigorous bounds; 2 pi is enclosed by two
adjacent floating point numbers), so "covered" is a safe conclusion and "gap" may be pessimistic by 1e-9.
Exit status 0 if covered, 1 if there is a gap.
"""
import sys, json, math
TWOPI_LO = 6.283185307179586; TWOPI_HI = math.nextafter(TWOPI_LO, 7.0)

def arcs(lo, hi):
    """the image of [lo, hi] in [0, 2 pi) as a list of closed arcs, shrunk by 1e-9 at each end"""
    lo += 1e-9; hi -= 1e-9
    if hi <= lo: return []
    if hi - lo >= TWOPI_HI: return [(0.0, TWOPI_HI)]
    k = math.floor(lo / TWOPI_LO)
    a = lo - k * (TWOPI_HI if k >= 0 else TWOPI_LO)          # rounded so that the arc is not enlarged
    b = hi - k * (TWOPI_LO if k >= 0 else TWOPI_HI)
    a += 1e-12 * (1 + abs(k)); b -= 1e-12 * (1 + abs(k))
    if a < 0: a += TWOPI_HI; b += TWOPI_LO
    if b <= TWOPI_LO: return [(a, b)]
    return [(a, TWOPI_HI), (0.0, b - TWOPI_HI)]

def gaps(intervals):
    A = []
    for lo, hi in intervals:
        A += arcs(lo, hi) + arcs(-hi, -lo)
    A.sort(); out = []; reach = 0.0
    for a, b in A:
        if a > reach: out.append((reach, a))
        reach = max(reach, b)
    if reach < TWOPI_HI: out.append((reach, TWOPI_HI))
    return out

if __name__ == "__main__":
    if sys.argv[1] == "--intervals":
        v = [float(x) for x in sys.argv[2:]]; iv = list(zip(v[0::2], v[1::2]))
        for lo, hi in iv: print("interval [%r, %r] rad = [%.3f, %.3f] degrees" % (lo, hi, math.degrees(lo), math.degrees(hi)))
    else:
        iv = []
        for p in sys.argv[1:]:
            d = json.load(open(p + ".verified.json")); iv.append((d["lo"], d["hi"]))
            print("%s: %d intervals, rotations [%.6f, %.6f] rad = [%.3f, %.3f] degrees" % (p, d["intervals"], d["lo"], d["hi"], math.degrees(d["lo"]), math.degrees(d["hi"])))
    g = gaps(iv)
    if not g: print("COVERED: every angle is congruent modulo 2 pi to a verified rotation or to its negative.")
    else:
        print("NOT covered. Gaps (degrees, in [0, 360)): " + ", ".join("[%.3f, %.3f]" % (math.degrees(a), math.degrees(b)) for a, b in g))
        print("total length of the gaps: %.3f degrees" % sum(math.degrees(b - a) for a, b in g))
        sys.exit(1)
