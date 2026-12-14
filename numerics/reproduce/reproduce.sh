#!/bin/bash
# Reproduce the computation behind the main theorem (README.md in this directory).
#
# usage: bash reproduce.sh [--out DIR] [--lanes N] [--dry-run] [--quick] [--smoke] [--ignore-busy]
#
#   --out DIR      output directory (default: numerics/reproduce/out). Created if needed; the stored runs in
#                  numerics/validated/runs are only read. Rerun with the same DIR to resume: a finished step
#                  (stamp in DIR/stamps) is skipped.
#   --lanes N      run the heavy steps of a phase in N parallel lanes, each with NUMBA_NUM_THREADS = cores / N and
#                  OPENBLAS_NUM_THREADS = 1 (default 1: one heavy job at a time, with the thread settings of the
#                  stored runs).
#   --dry-run      print the commands, run nothing, create nothing.
#   --quick        only the short steps (minutes): tail constants, end rows, joins with the stored plain
#                  enclosures, the full-box replay, the sheet check, the symbolic field checks, and the comparison.
#   --smoke        one interval (interval 1 of a_bridge) of the RATIONAL_FRAMES test into a fresh scratch directory
#                  (or --out), compared with the stored output.
#   --ignore-busy  start even if a verify_chain.py or rat_tight.py process is running (the default refuses).
#
# Every step calls an unchanged module of numerics/validated or numerics/fieldcheck. The modes are set by
# environment variables (RATIONAL_FRAMES, CLEARANCE, KSET); the three checks that hard-code their run directory and the
# field checks that write next to themselves are run through run_module.py, which only redirects that directory.
# Python bytecode and the numba cache go to DIR/cache (PYTHONPYCACHEPREFIX, NUMBA_CACHE_DIR), so nothing is written
# next to the modules.

set -u
REV="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$REV/../.." && pwd)"
VAL="$ROOT/numerics/validated"
FC="$ROOT/numerics/fieldcheck"
PY="${PYTHON:-python3}"
OUT=""; LANES=1; DRY=0; QUICK=0; SMOKE=0; BUSYOK=0
while [ $# -gt 0 ]; do
    case "$1" in
        --out) OUT="$2"; shift ;;
        --lanes) LANES="$2"; shift ;;
        --dry-run) DRY=1 ;;
        --quick) QUICK=1 ;;
        --smoke) SMOKE=1 ;;
        --ignore-busy) BUSYOK=1 ;;
        -h|--help) sed -n 2,23p "$0"; exit 0 ;;
        *) echo "unknown option $1"; exit 2 ;;
    esac
    shift
done
if [ -z "$OUT" ]; then
    if [ $SMOKE = 1 ]; then
        if [ $DRY = 1 ]; then OUT="<scratch dir from mktemp>"; else OUT="$(mktemp -d "${TMPDIR:-/tmp}/reproduce-smoke.XXXXXX")"; fi
    else OUT="$REV/out"; fi
fi
case "$OUT" in "$VAL"*|"$FC"*) echo "refusing to write into $OUT (stored runs)"; exit 2 ;; esac
[ $DRY = 1 ] || { mkdir -p "$OUT" && OUT="$(cd "$OUT" && pwd)"; }
NCPU="$(sysctl -n hw.ncpu 2>/dev/null || nproc)"
T=$(( NCPU / LANES )); [ $T -ge 1 ] || T=1
CHAINS="a_minus a_bridge f0_up f0_dn f1_up f1_dn f2_up f2_dn f3u"     # plus a_plus, intervals 1 to 129 (indices 0 to 128)
export PYTHONPYCACHEPREFIX="$OUT/cache/pyc" NUMBA_CACHE_DIR="$OUT/cache/numba"

stamp() { date "+%Y-%m-%d %H:%M:%S"; }

# step NAME RECORD COMMAND: run COMMAND (a string, evaluated in $OUT); done when it exits 0 and RECORD ("-" for none)
# exists. Skipped only if its stamp shows it done earlier (an existing record alone is not accepted). The contents of every record are checked by the comparison in phase 7.
step() {
    local name="$1" rec="$2" cmd="$3" st
    if [ $DRY = 1 ]; then printf '[%s]  done when: %s\n    %s\n' "$name" "$rec" "${cmd//$ROOT/\$ROOT}"; return; fi
    if [ -e "$OUT/stamps/$name.done" ]; then
        echo "$(stamp) $name: done earlier, skipped"; return; fi
    rm -f "$OUT/stamps/$name.done"
    echo "$(stamp) $name: start"
    (cd "$OUT" && eval "$cmd"); st=$?
    if [ $st -eq 0 ] && { [ "$rec" = - ] || [ -e "$OUT/$rec" ]; }; then
        rm -f "$OUT/stamps/$name.failed"; touch "$OUT/stamps/$name.done"; echo "$(stamp) $name: done"
    else
        touch "$OUT/stamps/$name.failed"; echo "$(stamp) $name: FAILED (exit $st, record $rec); see its output"
    fi
}

# heavy SPEC...: each SPEC is "NAME|RECORD|ENV|COMMAND". One at a time with ENV (the settings of the stored run), or in
# $LANES lanes (round robin) with the thread share instead.
heavy() {
    local lane i spec n r e c
    if [ $LANES -le 1 ]; then
        for spec in "$@"; do IFS='|' read -r n r e c <<< "$spec"; step "$n" "$r" "${e:+$e }$c"; done
        return
    fi
    for lane in $(seq 0 $(( LANES - 1 ))); do
        [ $DRY = 1 ] && echo "--- lane $lane (background) ---"
        (
            i=0
            for spec in "$@"; do
                if [ $(( i % LANES )) -eq $lane ]; then
                    IFS='|' read -r n r e c <<< "$spec"
                    step "$n" "$r" "NUMBA_NUM_THREADS=$T OPENBLAS_NUM_THREADS=1 $(echo "$e" | sed 's/OPENBLAS_NUM_THREADS=1 *//')${e:+ }$c"
                fi
                i=$(( i + 1 ))
            done
        ) &
        [ $DRY = 1 ] && wait
    done
    wait
    [ $DRY = 1 ] && echo "--- end of lanes ---"
}

phase() { echo; echo "==== $1"; }

# ---------------------------------------------------------------------------------------------------- preflight
phase "0. preflight: input checksums, busy check, output directory $OUT"
[ $DRY = 1 ] && echo "    (dry run; ROOT = $ROOT; every command below runs in the output directory, with PYTHONPYCACHEPREFIX=\$OUT/cache/pyc NUMBA_CACHE_DIR=\$OUT/cache/numba)"
if [ $DRY = 1 ]; then
    echo "    bash $REV/verify_checksums.sh --inputs"
    echo "    mkdir -p $OUT/{runs,fieldcheck,stamps,cache}; ln -s $VAL/runs/<chain>.npz $OUT/runs/  (the ten chains)"
else
    bash "$REV/verify_checksums.sh" --inputs || { echo "input data or code differ from checksums.sha256; stop"; exit 1; }
    if [ $QUICK = 0 ] && [ $BUSYOK = 0 ] && pgrep -f "verify_chain.py|rat_tight.py" > /dev/null; then
        echo "a verify_chain.py or rat_tight.py process is running (pgrep -fl 'verify_chain.py|rat_tight.py'); start later or pass --ignore-busy"
        exit 1
    fi
    mkdir -p "$OUT/runs" "$OUT/fieldcheck" "$OUT/stamps" "$OUT/cache"
    for c in a_plus $CHAINS; do ln -sfn "$VAL/runs/$c.npz" "$OUT/runs/$c.npz"; done
fi

# ---------------------------------------------------------------------------------------------------- smoke test
if [ $SMOKE = 1 ]; then
    phase "smoke: RATIONAL_FRAMES + CLEARANCE test of interval 1 of a_bridge"
    step smoke runs/a_bridge.rat.range_0_0.json \
        "RATIONAL_FRAMES=1 CLEARANCE=1 \"$PY\" \"$VAL/verify_chain.py\" runs/a_bridge 0 0 > runs/a_bridge.rat_verify_0_0.out 2>&1"
    CMP="import re,sys; n=lambda f: [re.sub(r'\\b\\d+(?:\\.\\d+)? s\\b','N s',l) for l in open(f) if l.startswith('interval   1:')]; a=n(sys.argv[1]); b=n(sys.argv[2]); print('smoke: interval 1 line', 'IDENTICAL to the stored run' if a and a==b else 'DIFFERENT:\\n  %s\\n  %s' % (a, b)); sys.exit(0 if a and a==b else 1)"
    if [ $DRY = 1 ]; then echo "    compare the 'interval   1:' line of runs/a_bridge.rat_verify_0_0.out with $VAL/runs/a_bridge.rat_verify.out (wall time ignored)"
    else (cd "$OUT" && "$PY" -c "$CMP" runs/a_bridge.rat_verify_0_0.out "$VAL/runs/a_bridge.rat_verify.out"); SMST=$?; fi
    echo "output directory: $OUT"
    exit ${SMST:-0}
fi

if [ $QUICK = 0 ]; then
# ---------------------------------------------------------------------------------------------------- 1. RATIONAL_FRAMES
phase "1. interval tests in the frozen rational frames with the collision clearance replay (RATIONAL_FRAMES=1 CLEARANCE=1), heavy"
S=("rat_a_plus|runs/a_plus.rat.range_0_128.json|RATIONAL_FRAMES=1 CLEARANCE=1|\"$PY\" \"$VAL/verify_chain.py\" runs/a_plus 0 128 > runs/a_plus.rat_verify_0_128.out 2>&1")
for c in $CHAINS; do
    S+=("rat_$c|runs/$c.rat.verified.json|RATIONAL_FRAMES=1 CLEARANCE=1|\"$PY\" \"$VAL/verify_chain.py\" runs/$c > runs/$c.rat_verify.out 2>&1")
done
heavy "${S[@]}"

# ---------------------------------------------------------------------------------------------------- 2. joins of pairs, coverage
phase "2. the four pairs of chains joined, and the coverage of the circle"
for p in "a_minus a_bridge a_minus_bridge" "f0_up f0_dn f0" "f1_up f1_dn f1" "f2_up f2_dn f2"; do
    set -- $p
    step "combine_$3" "runs/$3.rat.verified.json" "RATIONAL_FRAMES=1 \"$PY\" \"$VAL/combine_chains.py\" runs/$1 runs/$2 runs/$3 > runs/$3.combine.rat.out 2>&1"
done
step coverage - "\"$PY\" \"$REV/summaries.py\" coverage > runs/coverage.rat.out 2>&1"

# ---------------------------------------------------------------------------------------------------- 3. compact set
phase "3. the compact set of the pieces, field hS (KSET=1), heavy"
S=("kset_a_plus|runs/a_plus_0_128.kset.json|KSET=1 OPENBLAS_NUM_THREADS=1|\"$PY\" \"$VAL/verify_chain.py\" runs/a_plus 0 128 > runs/a_plus_0_128.kset.out 2>&1")
for c in $CHAINS; do
    S+=("kset_$c|runs/$c.kset.json|KSET=1 OPENBLAS_NUM_THREADS=1|\"$PY\" \"$VAL/verify_chain.py\" runs/$c > runs/$c.kset.out 2>&1")
done
heavy "${S[@]}"
step kset_summary - "\"$PY\" \"$REV/summaries.py\" kset > runs/kset_summary.out 2>&1"

# ---------------------------------------------------------------------------------------------------- 4. RATIONAL_FRAMES enclosures
phase "4. Krawczyk enclosures of the RATIONAL_FRAMES tests for the join recheck (rat_tight.py; resumes inside a chain), heavy"
S=("tight_a_plus|-|OPENBLAS_NUM_THREADS=1|\"$PY\" \"$VAL/rat_tight.py\" runs/a_plus 0 128 >> runs/a_plus.rat.tight_0_128.out 2>&1")
for c in $CHAINS; do
    S+=("tight_$c|-|OPENBLAS_NUM_THREADS=1|\"$PY\" \"$VAL/rat_tight.py\" runs/$c >> runs/$c.rat.tight.out 2>&1")
done
heavy "${S[@]}"
fi

# ---------------------------------------------------------------------------------------------------- 5. rechecks
phase "5. rechecks (a_plus_exact_boxes replays three intervals): joins, sigma cover, ranges, end rows, exact boxes, tail constants, full-box replay, sheet check"
L="NUMBA_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1"
step joins_plain - "$L \"$PY\" \"$REV/run_module.py\" runs \"$OUT/runs\" \"$VAL/join_recheck.py\" > runs/joins_rigorous.out 2>&1"
if [ $QUICK = 0 ]; then
step joins_rat - "$L \"$PY\" \"$REV/run_module.py\" runs \"$OUT/runs\" \"$VAL/join_recheck.py\" --tight rat > runs/joins_rigorous.rat.out 2>&1"
step sigma_cover_check - "$L \"$PY\" \"$REV/run_module.py\" runs \"$OUT/runs\" \"$VAL/sigma_cover_check.py\" > runs/sigma_cover_check.out 2>&1"
step hrange_check - "\"$PY\" \"$REV/run_module.py\" runs \"$OUT/runs\" \"$VAL/hrange_check.py\" > runs/hrange_check.out 2>&1"
fi
step ends_wprime - "$L \"$PY\" \"$REV/run_module.py\" runs \"$OUT/runs\" \"$VAL/ends_wprime.py\" > runs/ends_wprime.out 2>&1"
if [ $QUICK = 0 ]; then
step a_plus_exact_boxes - "$L \"$PY\" \"$REV/run_module.py\" runs \"$OUT/runs\" \"$VAL/a_plus_exact_boxes.py\" > runs/a_plus_exact_boxes.out 2>&1"
fi
step tail_constants - "\"$PY\" \"$VAL/tail_constants.py\" > runs/tail_constants.out 2>&1"
step full_box_replay runs/full_box_replay.jsonl "$L \"$PY\" \"$VAL/full_box_replay.py\" > runs/full_box_replay.jsonl 2> runs/full_box_replay.out"
step branch_sheet_check - "\"$PY\" \"$VAL/branch_sheet_check.py\" > runs/branch_sheet_check.out 2>&1"

# ---------------------------------------------------------------------------------------------------- 6. symbolic field checks
phase "6. exact symbolic comparison of the code with the Lean definitions (numerics/fieldcheck, sympy)"
for f in compare_red_field compare_lc compare_energy compare_charts compare_angle compare_variational compare_ends; do
    step "field_$f" "fieldcheck/$f.out" "\"$PY\" \"$REV/run_module.py\" here \"$OUT/fieldcheck\" \"$FC/$f.py\" > fieldcheck/$f.log 2>&1"
done

# ---------------------------------------------------------------------------------------------------- 7. comparison
phase "7. comparison with the stored outputs"
QF=""; [ $QUICK = 1 ] && QF=" --quick"
CMPST=0
if [ $DRY = 1 ]; then echo "    cd $OUT && \"$PY\" \"$REV/compare_outputs.py\" \"$OUT\"$QF > compare.out"
else (cd "$OUT" && "$PY" "$REV/compare_outputs.py" "$OUT"$QF > compare.out 2>&1); CMPST=$?; tail -1 "$OUT/compare.out"; echo "details: $OUT/compare.out"; fi
FAILED=0
if [ $DRY = 0 ] && ls "$OUT"/stamps/*.failed > /dev/null 2>&1; then
    echo "failed steps: $(cd "$OUT/stamps" && ls *.failed | sed 's/\.failed$//' | tr '\n' ' ')"; FAILED=1
fi
[ $CMPST -eq 0 ] || echo "comparison FAILED (exit $CMPST): a required output is missing or a verdict fails"
[ $FAILED -eq 0 ] && [ $CMPST -eq 0 ] || exit 1
