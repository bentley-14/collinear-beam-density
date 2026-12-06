"""Two verified chains that start with the same first interval and run in opposite directions form one
continuous family, so the rotation takes every value between the two far ends.

    python3 combine_chains.py runs/a_minus runs/a_bridge runs/a_minus_bridge

Checks that the data of the first interval of the two chains are identical (same layout, same centre,
derivative vectors, half-width, radii, family direction, end cubes) and that both chains have been through
verify_chain.py; then writes OUT.verified.json with the union of the two ranges. The first interval was
tested in both verifications, and each chain is joined to it, so the union of the two families is connected
and the intermediate value theorem applies to the rotation on it.

Why this is needed: verify_chain.py states, for one chain, the values between the upper end of the first
enclosure and the lower end of the last one. For two chains that leave the same orbit in opposite directions
these two statements leave out the enclosure of the common first interval.

If the data of the two first intervals are not identical bit for bit (two runs of the driver can differ in
the last digits of the derivative vectors and of the radii; as for f1_up and f1_dn), the two
families are joined at the centre s0 of the common parameter interval. Required: everything that defines the
system at s0 and the centre of the boxes is identical in the two files (layout, s0, centre xh, parameter
vector, end cubes, chart data); only the derivative vectors and the radii may differ. The family parameter is
one of the equations of the system, so at s0 both interval tests concern the same system F(X, s0) = 0 with
boxes around the same centre: the test of the first chain gives a solution within `tight` of xh (the
Krawczyk enclosure, as in verify_chain.py), the test of the second chain gives exactly one solution in
xh +- rad of the second chain. If tight <= rad componentwise, the two solutions are the same orbit, and it
belongs to both families. The interval test is run again on the first interval of each chain for this. The
two enclosures of the angle at that orbit must also have a union shorter than 2 pi (same multiple of 2 pi in
both chains).
"""
import sys, os, json
import numpy as np

# With LEAN_SLOPE=1 the records of the LEAN_SLOPE passes (PREFIX.lean.verified.json)
# are read, the join test runs with the Lean slopes and rates (verify_chain.ends_for), and OUT.lean.verified.json
# is written. VERIFY_TAG is appended to the name of the file written, as in verify_chain.py.
# RATIONAL_FRAMES=1: records PREFIX.rat.verified.json, join test in the frozen rational frames
# (verify_chain.ends_for), output OUT.rat.verified.json.
RAT = os.environ.get("RATIONAL_FRAMES") == "1"
LEAN = os.environ.get("LEAN_SLOPE") == "1" or RAT
tag = ".rat" if RAT else ".lean" if LEAN else ""
a, b, out = sys.argv[1], sys.argv[2], sys.argv[3]
A = np.load(a + ".npz"); B = np.load(b + ".npz")
ja = json.load(open(a + tag + ".verified.json")); jb = json.load(open(b + tag + ".verified.json"))
if RAT: print("mode RATIONAL_FRAMES: records %s%s.verified.json and %s%s.verified.json; join test in the frozen rational frames" % (a, tag, b, tag))
elif LEAN: print("mode LEAN_SLOPE: records %s%s.verified.json and %s%s.verified.json; join test with the slopes and rates of the Lean manifold theorem" % (a, tag, b, tag))
same = all(np.array_equal(A[k], B[k]) for k in ("dts", "kind", "pair")) and int(A["mid"]) == int(B["mid"]) and float(A["vhat"]) == float(B["vhat"])
same = same and all(np.array_equal(A[k + "_0"], B[k + "_0"]) for k in ("s0", "w", "xh", "th", "t2h", "rad", "dvec", "rL", "rE", "drop", "argc"))
opposite = int(A["direction"]) == -int(B["direction"])
how = "share their first interval"
if opposite and not same:
    from ivl import dn, up
    from family import krawczyk_fam
    from run_family import tails
    from verify_chain import ends_for
    frame = all(np.array_equal(A[k], B[k]) for k in ("dts", "kind", "pair")) and int(A["mid"]) == int(B["mid"]) and float(A["vhat"]) == float(B["vhat"])
    def first(d):
        """the interval test on the first interval: enclosure of the orbits (tight) and of the angle"""
        g = lambda k: d["%s_0" % k]
        prob = dict(dts=d["dts"], kind=d["kind"], pair=d["pair"], mid=int(d["mid"]), vhat=float(d["vhat"]), dvec=g("dvec"),
                    sval=float(g("s0")), drop=g("drop"), argc=g("argc"), ends=ends_for(float(g("rL")), float(g("rE"))))
        ok, info = krawczyk_fam(prob, g("xh"), g("th"), g("t2h"), float(g("w")), g("rad"), m=64, hmax=0.05)
        if isinstance(info, str) or not ok: return None
        b = info["bound"].reshape(-1).copy()
        for k in range(60):
            b = np.minimum(b, np.nextafter((info["cfv"] + info["Z"] @ b) * (1 + 1e-11), np.inf))
        tl = tails(prob, info); psi = info["psi"]
        return dict(tight=b.reshape(len(g("xh")), 6), plo=dn(float(np.sum(psi[:, 0])) - 1e-12 - tl), phi=up(float(np.sum(psi[:, 1])) + 1e-12 + tl))
    frame = frame and all(np.array_equal(A[k + "_0"], B[k + "_0"]) for k in ("s0", "w", "xh", "dvec", "rL", "rE", "drop", "argc"))
    fa = first(A) if frame else None; fb = first(B) if frame else None
    if fa is not None and fb is not None:
        margin = float(np.max(fa["tight"] / B["rad_0"]))
        inside = bool(np.all(fa["tight"] <= B["rad_0"]))
        branch = max(fa["phi"], fb["phi"]) - min(fa["plo"], fb["plo"]) < 6.0
        print("first intervals not identical bit for bit (same system and same centre at s0; derivative vectors or radii differ).")
        print("   solution of the first interval of %s at s0 inside the uniqueness box of the first interval of %s: %s (largest enclosure / radius %.3f)" % (a, b, inside, margin))
        print("   same branch of the angle: %s (enclosures [%.6f, %.6f] and [%.6f, %.6f] rad)" % (branch, fa["plo"], fa["phi"], fb["plo"], fb["phi"]))
        same = inside and branch
        how = "have a common orbit at the centre of their first intervals (join test)"
    elif not frame:
        print("the two first intervals do not define the same system at the same centre")
if not (same and opposite):
    print("NOT combined: first intervals identical or joined %s, directions opposite %s" % (same, opposite)); sys.exit(1)
lo = min(ja["lo"], jb["lo"]); hi = max(ja["hi"], jb["hi"])
res = dict(intervals=ja["intervals"] + jb["intervals"] - 1, lo=lo, hi=hi, ximin=min(ja["ximin"], jb["ximin"]))
outp = out + tag + os.environ.get("VERIFY_TAG", "") + ".verified.json"
if os.path.exists(outp): print("%s exists, not overwritten; set VERIFY_TAG" % outp); sys.exit(1)
json.dump(res, open(outp, "w"))
print("%s (%d verified intervals) and %s (%d verified intervals) %s and run in opposite directions." % (a, ja["intervals"], b, jb["intervals"], how))
print("Together they are one continuous family of transversal connecting orbits on which the rotation takes every value in")
print("[%.6f, %.6f] rad = [%.4f, %.4f] degrees. Lower bound of |xi|^2: %.4f." % (lo, hi, np.degrees(lo), np.degrees(hi), res["ximin"]))
