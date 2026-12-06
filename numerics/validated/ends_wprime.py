"""The two conditions that turn "two rows of the manifold function plus G = 0" into "on the Lean manifold", rechecked in
the frozen rational frames W' on the Lean balls.

    python3 ends_wprime.py [CHAIN ...]          default: the ten chains; no integration

At L^- the RATIONAL_FRAMES test imposes the stable rows 3, 4 of W' (x_0 - p) and G = 0 in place of row 5 (energy); at
E^+ the unstable row 0 and G = 0 in place of row 1. The step to "x_0 (x_N) lies on the local manifold" needs, on the
region where the end node lies (the Lean ball of radius rho in frame W', both block norms <= rho):
  (i)  dG/de > 0, e the energy coordinate of W' (z_5 at L^-, z_1 at E^+), i.e. grad G . (W'^{-1} column e) > 0
       (the sign the Lean hypotheses DGcubeL, DGcubeE require);
  (ii) the sign of c = 3 v - 2 Re beta_1 (G' = c G along the flow): c < 0 at L^-, c > 0 at E^+.
manifolds.cone_constants checks both in the float frame W on the cube |W (x - p)|_inf <= r. Here: the cube
|z_i| <= rho of frame W' (it contains the Lean ball), mapped to x = p + W'^{-1} z with the exact rational inverse of
the frozen frame (numerics/radius/gen/frame_*.json; W' W'^{-1} = I is checked exactly), the rest points by the
enclosures PL, PE, the x box rounded outward; then grad G (red.Gjet) and v (krawczyk.v_jet) in outward-rounded interval
arithmetic, the column of W'^{-1} enclosed entrywise by floats.

rho per interval is that of the RATIONAL_FRAMES test (lean_radii.rational_ends: (rho / r) r rounded up, r = rL, rE of the
.npz). The boxes grow with rho, so the check at the largest rho of a chain covers all its intervals; it is also done at
rho = 1e-6 (the bound R of the Lean theorems), which covers every rho the RATIONAL_FRAMES mode accepts.
Writes runs/ends_wprime.json; prints a summary (runs/ends_wprime.out through reproduce.sh).
"""
import sys, os, json, time
from fractions import Fraction as Q
import numpy as np
from lean_radii import lean_side, _rat_setup, _q_up, _q_dn
from manifolds import PL, PE
from red import Gjet
from krawczyk import v_jet
from ivl import dn, up, iadd, isub, imul

HERE = os.path.dirname(os.path.abspath(__file__))
RUNS = os.path.join(HERE, "runs")
CHAINS = ["a_plus", "a_minus", "a_bridge", "f0_up", "f0_dn", "f1_up", "f1_dn", "f2_up", "f2_dn", "f3u"]

def conditions(which, rho):
    """c and dG/de enclosures on the cube |z_i| <= rho of frame W' at L^- or E^+; rho a Fraction"""
    lean = lean_side(which); Wi = lean["Wi"]; p = PL if which == "L" else PE
    ie = 5 if which == "L" else 1
    xlo = np.zeros(6); xhi = np.zeros(6)
    for i in range(6):
        s = sum(abs(Wi[i][j]) for j in range(6)) * rho
        xlo[i] = _q_dn(Q(float(p[0][i])) - s); xhi[i] = _q_up(Q(float(p[1][i])) + s)
    v0, v1, _, _ = v_jet(xlo, xhi)
    c0, c1 = isub(dn(3 * v0), up(3 * v1), dn(2 * xlo[2]), up(2 * xhi[2]))
    glo = np.zeros(6); ghi = np.zeros(6); Gjet(xlo, xhi, glo, ghi)
    d0 = 0.0; d1 = 0.0
    for i in range(6):
        x, y = imul(glo[i], ghi[i], _q_dn(Wi[i][ie]), _q_up(Wi[i][ie])); d0, d1 = iadd(d0, d1, x, y)
    sign_ok = (c1 < 0) if which == "L" else (c0 > 0)
    return dict(rho=float(rho), c=[c0, c1], dGde=[d0, d1], c_ok=bool(sign_ok), dGde_ok=bool(d0 > 0), xbox=[xlo.tolist(), xhi.tolist()])

def main():
    chains = sys.argv[1:] or CHAINS; t0 = time.time()
    inv = {}
    for which in ("L", "E"):
        lean = lean_side(which)
        inv[which] = all(sum(lean["W"][i][k] * lean["Wi"][k][j] for k in range(6)) == (1 if i == j else 0) for i in range(6) for j in range(6))
    S = _rat_setup()
    print("ends_wprime.py: dG/de > 0 and the sign of c = 3 v - 2 Re beta_1 in the frozen frames W' on the Lean balls (no integration)")
    print("W' W'^-1 = I exactly: %s (L^-), %s (E^+); rho / r = %.15f (L^-), %.15f (E^+)" % (inv["L"], inv["E"], S["L"]["per"], S["E"]["per"]))
    res = dict(inverse_exact=inv, rho_per_r=[float(S["L"]["per"]), float(S["E"]["per"])], chains=[])
    allok = inv["L"] and inv["E"]
    for c in chains:
        d = np.load(os.path.join(RUNS, c + ".npz")); n = int(d["n"])
        rL = max(_q_up(S["L"]["per"] * Q(float(d["rL_%d" % i]))) for i in range(n))
        rE = max(_q_up(S["E"]["per"] * Q(float(d["rE_%d" % i]))) for i in range(n))
        kL = conditions("L", Q(rL)); kE = conditions("E", Q(rE))
        ok = kL["c_ok"] and kL["dGde_ok"] and kE["c_ok"] and kE["dGde_ok"]; allok = allok and ok
        res["chains"].append(dict(chain=c, intervals=n, rho_max=[rL, rE], L=kL, E=kE, ok=bool(ok)))
        print("%-9s %3d intervals, largest rho %.4e (L^-), %.4e (E^+): L^- c in [%.6f, %.6f], dG/de in [%.6f, %.6f]; E^+ c in [%.6f, %.6f], dG/de in [%.6f, %.6f]: %s" % (
            c, n, rL, rE, kL["c"][0], kL["c"][1], kL["dGde"][0], kL["dGde"][1], kE["c"][0], kE["c"][1], kE["dGde"][0], kE["dGde"][1], "ok" if ok else "FAIL"), flush=True)
    R = lean_side("L")["R"]; assert R == lean_side("E")["R"]
    kL = conditions("L", R); kE = conditions("E", R)
    okR = kL["c_ok"] and kL["dGde_ok"] and kE["c_ok"] and kE["dGde_ok"]
    allok = allok and okR
    res["at_R"] = dict(rho=float(R), L=kL, E=kE, ok=bool(okR)); res["all_ok"] = bool(allok)
    print("at rho = R = %s (every rho the RATIONAL_FRAMES mode accepts): L^- c in [%.6f, %.6f], dG/de in [%.6f, %.6f]; E^+ c in [%.6f, %.6f], dG/de in [%.6f, %.6f]: %s" % (
        R, kL["c"][0], kL["c"][1], kL["dGde"][0], kL["dGde"][1], kE["c"][0], kE["c"][1], kE["dGde"][0], kE["dGde"][1], "ok" if okR else "FAIL"))
    print("all chains: %s (%.1f s)" % ("ok" if allok else "FAIL", time.time() - t0))
    out = os.path.join(RUNS, "ends_wprime.json" if not sys.argv[1:] else "ends_wprime_%s.json" % "_".join(chains))
    json.dump(res, open(out, "w"), indent=0)
    sys.exit(0 if allok else 1)

if __name__ == "__main__":
    main()
