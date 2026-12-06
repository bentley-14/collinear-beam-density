"""The Krawczyk enclosure `tight` of the RATIONAL_FRAMES interval test, stored per interval, for join_recheck.py
--tight rat. Needs the full integration of every interval (the cost of a RATIONAL_FRAMES verification, 10 to 90 s
per interval); step 4 of reproduce.sh.

    python3 rat_tight.py runs/f1_dn [FIRST LAST]        writes runs/f1_dn.rat.tight[_FIRST_LAST].npz

For each interval: the test of verify_chain.py in RATIONAL_FRAMES mode (verify_chain.ends_for, family.krawczyk_fam with
m = 64, hmax = 0.05, the same call), and if it passes the same refinement b <- min(b, (cfv + Z b)(1 + 1e-11)) of the
bound as verify_chain.py. Stored: tight_i, ok_i, worst_i and print_i = verify_chain.fingerprint of the interval data.
The file is rewritten after every interval and a restart continues after the last stored interval. Nothing else is
written. The RATIONAL_FRAMES variable is set here, before verify_chain is imported.

The file also stores, once, `layout` = verify_chain.frame_print of the chain (node
layout, charts, middle node, phase target, direction), `settings` (the test's mode and parameters) and `code` (SHA-256
of the verifier modules loaded from this directory). A restart reuses the stored intervals only if all three agree
with the current run, and then only intervals with ok_i true; failed or mismatched intervals are recomputed. The exit
status is 1 unless every interval FIRST..LAST is stored with ok_i true, so a resumed run is checked as a whole.
"""
import os, sys, time, hashlib
os.environ["RATIONAL_FRAMES"] = "1"
import numpy as np
import verify_chain as vc
from family import krawczyk_fam
import lean_constants, lean_radii      # loaded by verify_chain.ends_for; imported here so that code_print covers them

SETTINGS = "RATIONAL_FRAMES=1 krawczyk_fam m=64 hmax=0.05 refine 60 x (1+1e-11)"
HERE = os.path.dirname(os.path.abspath(__file__))

def code_print():
    """SHA-256 of the source of every verifier module loaded from this directory (not this script), in name order"""
    h = hashlib.sha256()
    for name in sorted(m for m, mod in sys.modules.items() if getattr(mod, "__file__", None)
                       and os.path.dirname(os.path.abspath(mod.__file__)) == HERE and m not in ("__main__", "rat_tight", "tight_backfill")):
        h.update(name.encode() + b"\0" + open(sys.modules[name].__file__, "rb").read())
    return h.hexdigest()

def main():
    prefix = sys.argv[1]
    d = np.load(prefix + ".npz"); n = int(d["n"])
    first = int(sys.argv[2]) if len(sys.argv) > 3 else 0; last = int(sys.argv[3]) if len(sys.argv) > 3 else n - 1
    out = prefix + ".rat.tight" + ("" if len(sys.argv) <= 3 else "_%d_%d" % (first, last)) + ".npz"
    head = dict(layout=vc.frame_print(d), settings=SETTINGS, code=code_print())
    store = dict(np.load(out)) if os.path.exists(out) else {}
    if any(str(store.get(k, "")) != v for k, v in head.items()):
        if store: print("stored file %s is for another layout, setting or verifier revision: starting afresh" % out, flush=True)
        store = {}
    store.update(head)
    base = dict(dts=d["dts"], kind=d["kind"], pair=d["pair"], mid=int(d["mid"]), vhat=float(d["vhat"]))
    N = len(d["xh_0"]) - 1; t0 = time.time()
    for i in range(first, last + 1):
        if "tight_%d" % i in store and bool(store["ok_%d" % i]) and str(store["print_%d" % i]) == vc.fingerprint(d, i): continue
        g = lambda k: d["%s_%d" % (k, i)]
        prob = dict(base, dvec=g("dvec"), sval=float(g("s0")), drop=g("drop"), argc=g("argc"), ends=vc.ends_for(float(g("rL")), float(g("rE"))))
        ok, info = krawczyk_fam(prob, g("xh"), g("th"), g("t2h"), float(g("w")), g("rad"), m=64, hmax=0.05)
        if isinstance(info, str) or not ok:
            store.update({"tight_%d" % i: np.full((N + 1, 6), np.inf), "ok_%d" % i: False, "worst_%d" % i: np.inf, "print_%d" % i: vc.fingerprint(d, i)})
            print("interval %3d: TEST FAILS" % (i + 1), flush=True)
        else:
            b = info["bound"].reshape(-1).copy()
            for k in range(60):
                b = np.minimum(b, np.nextafter((info["cfv"] + info["Z"] @ b) * (1 + 1e-11), np.inf))
            tight = b.reshape(N + 1, 6)
            store.update({"tight_%d" % i: tight, "ok_%d" % i: True, "worst_%d" % i: float(info["worst"]), "print_%d" % i: vc.fingerprint(d, i)})
            print("interval %3d: test passed (largest bound/radius %.3f), largest tight/rad %.3f (%.0f s)" % (
                i + 1, info["worst"], float((tight / g("rad")).max()), time.time() - t0), flush=True)
        np.savez(out + ".tmp.npz", **store); os.replace(out + ".tmp.npz", out)
    ok = all("tight_%d" % i in store and bool(store["ok_%d" % i]) and str(store["print_%d" % i]) == vc.fingerprint(d, i)
             for i in range(first, last + 1))
    sys.exit(0 if ok else 1)

if __name__ == "__main__":
    main()
