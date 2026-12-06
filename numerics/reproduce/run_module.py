"""Run an unchanged module of numerics/validated or numerics/fieldcheck with its output directory
redirected. Used by reproduce.sh; the module file is imported from its own place, nothing is copied or edited.

    python3 run_module.py runs DIR  path/to/join_recheck.py [ARGS...]     sets module.RUNS = DIR, then main()
    python3 run_module.py here DIR  path/to/compare_lc.py                 sets module.HERE and module.__file__ into DIR, then main()

Why: join_recheck.py, ends_wprime.py and a_plus_exact_boxes.py read and write `RUNS = <their dir>/runs`, and the
fieldcheck scripts write their `*.out` next to themselves (`HERE`, or `__file__` in compare_red_field.py). Both names
are module globals read inside main(), so setting them after the import (all import-time path setup, such as
sys.path entries and the Lean and radius/gen directories, has already used the real location) moves every write into
DIR and changes nothing else.
"""
import importlib, os, sys

def main():
    mode, target, path, args = sys.argv[1], os.path.abspath(sys.argv[2]), os.path.abspath(sys.argv[3]), sys.argv[4:]
    here = os.path.dirname(path)
    validated = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "validated")
    sys.path[:0] = [here, os.path.abspath(validated)]
    sys.argv = [path] + args
    mod = importlib.import_module(os.path.splitext(os.path.basename(path))[0])
    if mode == "runs":
        if not hasattr(mod, "RUNS"): raise SystemExit("%s has no RUNS" % path)
        mod.RUNS = target
    elif mode == "here":
        mod.HERE = target
        mod.__file__ = os.path.join(target, os.path.basename(path))
    else:
        raise SystemExit("mode must be runs or here")
    os.makedirs(target, exist_ok=True)
    mod.main()

if __name__ == "__main__":
    main()
