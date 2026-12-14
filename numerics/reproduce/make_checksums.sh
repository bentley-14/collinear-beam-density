#!/bin/bash
# usage: bash make_checksums.sh [--with-pending]
#
# Writes checksums.sha256 (SHA-256, paths relative to the repository root) for
#   1. the input data: the ten chain files runs/*.npz, the frozen frames radius/gen/frame_{Lminus,Eplus}.json, and the
#      Lean files that tail_constants.py, hrange_check.py and fieldcheck/compare_ends.py parse;
#   2. the code of the pipeline (every module it imports from numerics/validated and fieldcheck);
#   3. the stored final outputs (list: compare_outputs.py --list). The RATIONAL_FRAMES enclosures runs/*.rat.tight*
#      and the joins with them (runs/*joins_rigorous.rat*, runs/combine.rat.*) are included only with --with-pending
#      (README, section 5).
# Reads only; writes only checksums.sha256 in this directory.
set -e
REV="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$REV/../.." && pwd)"
PY="${PYTHON:-python3}"
cd "$ROOT"
V=numerics/validated
F=numerics/fieldcheck
L=lean/CollinearScattering
{
    for c in a_plus a_minus a_bridge f0_up f0_dn f1_up f1_dn f2_up f2_dn f3u; do echo "$V/runs/$c.npz"; done
    echo numerics/radius/gen/frame_Lminus.json
    echo numerics/radius/gen/frame_Eplus.json
    for f in EndToEndAnalytic RadiusLminus RadiusEplus ComputedCertificate EndRowsManifold JoinAndPieces FinalCertificate HndCore HndDefs HndChain CircleCover; do echo "$L/$f.lean"; done
    for m in verify_chain combine_chains circle_cover rat_tight kset join_recheck ends_wprime a_plus_exact_boxes tail_constants \
             family krawczyk run_family manifolds lean_constants lean_radii red lc jets sj ivl c1 dd \
             full_box_replay branch_sheet_check margin_recheck sigma_cover_check hrange_check; do echo "$V/$m.py"; done
    for m in fc_common compare_red_field compare_lc compare_energy compare_charts compare_angle compare_variational compare_ends; do echo "$F/$m.py"; done
    PYTHONDONTWRITEBYTECODE=1 "$PY" "$REV/compare_outputs.py" --list $1
    echo "$V/runs/margin_recheck_m128.out"
    echo "$V/runs/margin_recheck_m128.json"
} | while read -r f; do
    if command -v shasum > /dev/null; then shasum -a 256 "$f"; else sha256sum "$f"; fi
done > "$REV/checksums.sha256"
echo "wrote $REV/checksums.sha256: $(wc -l < "$REV/checksums.sha256") files"
