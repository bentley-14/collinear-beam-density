"""Second certificate, with a wider margin, for the intervals whose RATIONAL_FRAMES Krawczyk test passed closest to
the threshold (the three smallest margins fail at Taylor order 18 with 64 slabs and pass with
128). The test is that of rat_tight.py (verify_chain.ends_for in RATIONAL_FRAMES mode, family.krawczyk_fam, Taylor
order K = 16, hmax = 0.05) on the same stored interval data, with m = 128 slabs of the parameter interval instead of
64. A pass at either setting is a sufficient condition for the same statement (the Krawczyk operator maps the stored
box into its interior for every parameter), so a pass here is a second, independent certificate of that statement;
it does not change the interval data, the radii, or anything the joins and the Lean hypotheses use.

    python3 margin_recheck.py [THRESHOLD]       default 0.98: every interval whose stored ratio (worst_i of
                                                runs/<chain>.rat.tight*.npz, m = 64) exceeds THRESHOLD

Writes runs/margin_recheck_m128.json (per interval: stored ratio at m = 64, ratio at m = 128, pass, fingerprint) and
prints one line per interval; exit status 1 unless every interval passes at m = 128.
"""
import os, sys, glob, json, time
os.environ["RATIONAL_FRAMES"] = "1"
import numpy as np
import verify_chain as vc
from family import krawczyk_fam
import rat_tight

M = 128; HMAX = 0.05
HERE = os.path.dirname(os.path.abspath(__file__))

def main():
    th = float(sys.argv[1]) if len(sys.argv) > 1 else 0.98
    todo = []
    for f in sorted(glob.glob(os.path.join(HERE, "runs", "*.rat.tight*.npz"))):
        c = os.path.basename(f).split(".")[0]; t = np.load(f)
        for k in t.files:
            if k.startswith("worst_") and float(t[k]) > th: todo.append((float(t[k]), c, int(k[6:])))
    todo.sort(reverse=True)
    print("margin_recheck.py: %d intervals with stored ratio (m = 64) above %g; RATIONAL_FRAMES test with m = %d, K = 16, hmax = %g"
          % (len(todo), th, M, HMAX), flush=True)
    rows = []; t0 = time.time(); data = {}
    for w64, c, i in todo:
        if c not in data: data[c] = np.load(os.path.join(HERE, "runs", c + ".npz"))
        d = data[c]; g = lambda k: d["%s_%d" % (k, i)]
        base = dict(dts=d["dts"], kind=d["kind"], pair=d["pair"], mid=int(d["mid"]), vhat=float(d["vhat"]))
        prob = dict(base, dvec=g("dvec"), sval=float(g("s0")), drop=g("drop"), argc=g("argc"), ends=vc.ends_for(float(g("rL")), float(g("rE"))))
        ok, info = krawczyk_fam(prob, g("xh"), g("th"), g("t2h"), float(g("w")), g("rad"), m=M, hmax=HMAX)
        ok = bool(ok) and not isinstance(info, str)
        w = float(info["worst"]) if ok else None
        rows.append(dict(chain=c, interval=i + 1, ratio_m64=w64, ratio_m128=w, ok=ok, print=vc.fingerprint(d, i)))
        print("%-8s interval %3d: stored ratio (m = 64) %.10f, m = %d: %s (%.0f s)" % (
            c, i + 1, w64, M, "%.10f, passes" % w if ok else "FAILS (%s)" % (info if isinstance(info, str) else "ratio >= 1"),
            time.time() - t0), flush=True)
    allok = all(r["ok"] for r in rows)
    worst = max((r["ratio_m128"] for r in rows if r["ok"]), default=None)
    json.dump(dict(threshold=th, m=M, K=16, hmax=HMAX, settings="RATIONAL_FRAMES=1 krawczyk_fam m=%d hmax=%g" % (M, HMAX),
                   code=rat_tight.code_print(), intervals=rows, all_pass=allok, largest_ratio_m128=worst, doc=__doc__),
              open(os.path.join(HERE, "runs", "margin_recheck_m128.json"), "w"), indent=1)
    print("%s: %d of %d pass at m = %d; largest ratio %s" % ("ALL PASS" if allok else "NOT ALL PASS", sum(r["ok"] for r in rows),
          len(rows), M, "%.10f" % worst if worst is not None else "-"))
    sys.exit(0 if allok else 1)

if __name__ == "__main__":
    main()
