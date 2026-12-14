"""Compare the outputs of reproduce.sh with the stored ones, and check the verdict line of each output.

    python3 compare_outputs.py OUT [--quick]        compare OUT/runs/* with numerics/validated/runs/*,
                                                    OUT/fieldcheck/*.out with numerics/fieldcheck/*.out
                                                    (--quick: only the outputs of reproduce.sh --quick)
    python3 compare_outputs.py --list [--with-pending]
                                                    print the stored final outputs (repo-relative paths); used by
                                                    make_checksums.sh

Per file: IDENTICAL (after the normalization below), DIFFERENT (first differing line or key), MISSING (not produced
yet) or NO REFERENCE. Normalization: wall times ("12 s", "18.7 s") in text outputs and "seconds" keys in json records
are ignored; everything else, every digit included, must agree. .npz files are compared array by array, exactly.
Independently of the comparison, VERDICT checks the line that states the result (e.g. "CHAIN VERIFIED", "COVERED",
"RESULT: IDENTICAL") in the reproduced file. A DIFFERENT file with a passing verdict means the computation passed with
different last digits (other hardware, BLAS or thread count); a failing verdict is a failure.

Every listed output is required (all of them, or with --quick the outputs of the
quick steps). The exit status is 1 if a required output is MISSING or has NO REFERENCE, or a verdict fails; a DIFFERENT
file with a passing verdict does not fail. The verdict of the join rechecks is taken from the indexed records
OUT/runs/<chain>[.rat].joins_rigorous.json and combine[.rat].joins_rigorous.json, not from the text: each of the ten
chains must have every join of its coverage range (n - 1 joins, 128 for a_plus) checked and passing, 1268 in all,
and the four pairs must pass. Joins outside the coverage range (a_plus beyond interval 129) are not required.
"""
import json, os, re, sys
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
RUNS = os.path.join(ROOT, "numerics", "validated", "runs")
FC = os.path.join(ROOT, "numerics", "fieldcheck")
CH = ["a_minus", "a_bridge", "f0_up", "f0_dn", "f1_up", "f1_dn", "f2_up", "f2_dn", "f3u"]
ALL = ["a_plus"] + CH
FIELD = ["compare_red_field", "compare_lc", "compare_energy", "compare_charts", "compare_angle", "compare_variational", "compare_ends"]

def expected():
    """(name relative to runs/ or fieldcheck/, kind, pending): the final outputs, in pipeline order"""
    r = [("a_plus.rat.range_0_128.json", "runs", 0), ("a_plus.rat_verify_0_128.out", "runs", 0)]
    for c in CH: r += [(c + ".rat.verified.json", "runs", 0), (c + ".rat_verify.out", "runs", 0)]
    for p in ("a_minus_bridge", "f0", "f1", "f2"): r += [(p + ".rat.verified.json", "runs", 0), (p + ".combine.rat.out", "runs", 0)]
    r += [("coverage.rat.out", "runs", 0)]
    for c in ["a_plus_0_128"] + CH: r += [(c + ".kset.json", "runs", 0), (c + ".kset.out", "runs", 0)]
    r += [("kset_summary.out", "runs", 0)]
    r += [("a_plus.rat.tight_0_128.npz", "runs", 1), ("a_plus.rat.tight_0_128.out", "runs", 1)]
    for c in CH: r += [(c + ".rat.tight.npz", "runs", 1), (c + ".rat.tight.out", "runs", 1)]
    r += [("joins_rigorous.out", "runs", 0), ("combine.joins_rigorous.json", "runs", 0)] + [(c + ".joins_rigorous.json", "runs", 0) for c in ALL]
    r += [("joins_rigorous.rat.out", "runs", 1), ("combine.rat.joins_rigorous.json", "runs", 1)] + [(c + ".rat.joins_rigorous.json", "runs", 1) for c in ALL]
    r += [("sigma_cover_check.out", "runs", 0), ("hrange_check.out", "runs", 0)]
    r += [("ends_wprime.out", "runs", 0), ("ends_wprime.json", "runs", 0), ("a_plus_exact_boxes.out", "runs", 0), ("a_plus_exact_boxes.json", "runs", 0),
          ("tail_constants.out", "runs", 0)]
    r += [("full_box_replay.jsonl", "runs", 0), ("full_box_replay.out", "runs", 0), ("branch_sheet_check.out", "runs", 0)]
    r += [(f + ".out", "fieldcheck", 0) for f in FIELD]
    return r

QUICK = lambda name: (name.startswith(("joins_rigorous.out", "combine.joins_rigorous")) or name.endswith(".joins_rigorous.json")
                      and ".rat." not in name or name.startswith(("ends_wprime", "tail_constants", "compare_", "full_box_replay", "branch_sheet_check")))

def joins_verdict(runs, tag):
    """(ok, what) from the indexed join records in the directory runs"""
    total = 0
    for c in ALL:
        try:
            s = json.load(open(os.path.join(runs, c + tag + ".joins_rigorous.json")))["summary"]
            n = int(np.load(os.path.join(runs, c + ".npz"))["n"])
        except (OSError, KeyError, ValueError): return False, "record of %s missing or unreadable" % c
        want = 128 if c == "a_plus" else n - 1
        if not (s["joins_in_coverage"] == s["checked_in_coverage"] == s["passed_in_coverage"] == want): return False, "%s: not all %d joins checked and passed" % (c, want)
        total += want
    try: pairs = json.load(open(os.path.join(runs, "combine" + tag + ".joins_rigorous.json")))["pairs"]
    except (OSError, KeyError, ValueError): return False, "combine record missing or unreadable"
    if not (len(pairs) == 4 and all(p.get("ok") is True for p in pairs)): return False, "the four pairs do not all pass"
    return total == 1268, "1268 joins in the coverage ranges and four pairs pass (json records)"

def verdict(name, text, runs=None):
    """None if no verdict applies, else (ok, what)"""
    has = lambda pat: re.search(pat, text, re.M) is not None
    if ".rat_verify" in name: return has(r"CHAIN VERIFIED"), "CHAIN VERIFIED"
    if name.endswith(".combine.rat.out"): return has(r"one continuous family"), "one continuous family"
    if name == "coverage.rat.out": return has(r"^COVERED"), "COVERED"
    if name.endswith(".kset.out"):
        m = re.search(r"(\d+) of (\d+) have every piece", text); return bool(m and m.group(1) == m.group(2)), "N of N have every piece in an explicit Kset"
    if name == "kset_summary.out": return has(r"^ALL 1278 intervals"), "ALL 1278 intervals"
    if ".rat.tight" in name: return (not has(r"FAILS")) and has(r"test passed"), "no FAILS"
    if name.startswith("joins_rigorous"): return joins_verdict(runs, ".rat" if ".rat." in name else "")
    if name == "sigma_cover_check.out": return has(r"^ALL PASS: 1278 intervals"), "ALL PASS: 1278 intervals"
    if name == "hrange_check.out": return has(r"^ALL HOLD: 6 ranges"), "ALL HOLD: 6 ranges"
    if name == "ends_wprime.out": return has(r"^all chains: ok"), "all chains: ok"
    if name == "a_plus_exact_boxes.out": return len(re.findall(r"E inside B True, E inside the exact hull True", text)) == 3, "3 x E inside B and hull"
    if name == "tail_constants.out": return has(r"^ALL HOLD"), "ALL HOLD"
    if name == "full_box_replay.out": return has(r"^ALL PASS: 407682 pairs"), "ALL PASS: 407682 pairs"
    if name == "branch_sheet_check.out": return has(r"^ALL PASS: 1278 entering nodes"), "ALL PASS: 1278 entering nodes"
    if name.startswith("compare_"): return has(r"^RESULT: IDENTICAL"), "RESULT: IDENTICAL"
    return None

TIME = re.compile(r"\b\d+(?:\.\d+)? s\b")

def strip_seconds(x):
    if isinstance(x, dict): return {k: strip_seconds(v) for k, v in x.items() if k != "seconds"}
    if isinstance(x, list): return [strip_seconds(v) for v in x]
    return x

def first_diff(a, b, path=""):
    if type(a) != type(b): return "%s: type %s vs %s" % (path, type(a).__name__, type(b).__name__)
    if isinstance(a, dict):
        for k in sorted(set(a) | set(b)):
            if k not in a or k not in b: return "%s/%s: key only in %s" % (path, k, "reference" if k in b else "output")
            d = first_diff(a[k], b[k], path + "/" + k)
            if d: return d
        return None
    if isinstance(a, list):
        if len(a) != len(b): return "%s: length %d vs %d" % (path, len(a), len(b))
        for i, (x, y) in enumerate(zip(a, b)):
            d = first_diff(x, y, "%s[%d]" % (path, i))
            if d: return d
        return None
    return None if a == b else "%s: %r vs %r" % (path, a, b)

def compare(out, ref):
    if out.endswith(".json"):
        return first_diff(strip_seconds(json.load(open(out))), strip_seconds(json.load(open(ref))))
    if out.endswith(".npz"):
        a, b = np.load(out), np.load(ref)
        if sorted(a.files) != sorted(b.files): return "different keys (%d vs %d)" % (len(a.files), len(b.files))
        for k in sorted(a.files):
            x, y = a[k], b[k]
            if x.shape != y.shape or not (np.array_equal(x, y, equal_nan=True) if x.dtype.kind == "f" else np.array_equal(x, y)): return "array %s differs" % k
        return None
    la = [TIME.sub("N s", l) for l in open(out).read().splitlines()]
    lb = [TIME.sub("N s", l) for l in open(ref).read().splitlines()]
    for i, (x, y) in enumerate(zip(la, lb)):
        if x != y: return "line %d:\n      output:    %s\n      reference: %s" % (i + 1, x[:200], y[:200])
    return None if len(la) == len(lb) else "%d lines vs %d lines" % (len(la), len(lb))

def main():
    if sys.argv[1:2] == ["--list"]:
        pend = "--with-pending" in sys.argv
        for name, kind, p in expected():
            path = os.path.join(RUNS if kind == "runs" else FC, name)
            if (pend or not p) and os.path.exists(path): print(os.path.relpath(path, ROOT))
        return
    OUT = os.path.abspath(sys.argv[1]); quick = "--quick" in sys.argv[2:]; counts = {}; bad = []; absent = []
    for name, kind, p in expected():
        if quick and not QUICK(name): continue
        out = os.path.join(OUT, kind, name); ref = os.path.join(RUNS if kind == "runs" else FC, name)
        if not os.path.exists(out): st = "MISSING"; msg = ""
        elif not os.path.exists(ref): st = "NO REFERENCE"; msg = ""
        else:
            d = compare(out, ref); st = "IDENTICAL" if d is None else "DIFFERENT"; msg = d or ""
        if st in ("MISSING", "NO REFERENCE"): absent.append(name)
        v = verdict(name, open(out).read(), os.path.join(OUT, "runs")) if os.path.exists(out) and not out.endswith((".json", ".npz")) else None
        vs = "" if v is None else ("verdict ok" if v[0] else "VERDICT FAILS (%s)" % v[1])
        if v is not None and not v[0]: bad.append(name)
        counts[st] = counts.get(st, 0) + 1
        print("%-13s %-45s %s %s" % (st, kind + "/" + name, vs, msg))
    ok = not bad and not absent
    print("\nsummary (%s): " % ("quick" if quick else "full") + ", ".join("%s %d" % kv for kv in sorted(counts.items()))
          + "; verdict failures: %s; required outputs missing or without reference: %d; %s" % (bad or "none", len(absent), "PASS" if ok else "FAIL"))
    sys.exit(0 if ok else 1)

if __name__ == "__main__":
    main()
