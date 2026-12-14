# The computation: reproduction and checks

This directory reproduces and checks the computation that Theorems B and D use. It contains no numerical code of its own: every step calls an unchanged module of
`numerics/validated` (interval verifier) or `numerics/fieldcheck` (symbolic checks).

| file | purpose |
| --- | --- |
| `reproduce.sh` | the whole pipeline, one entry point, into a fresh output directory (section 3) |
| `compare_outputs.py` | compares a reproduction with the stored outputs and checks each verdict line (section 4) |
| `checksums.sha256`, `verify_checksums.sh`, `make_checksums.sh` | SHA-256 of inputs, code and stored outputs (section 6) |
| `environment.txt` | Python and library versions, OS and CPU of the stored runs |
| `run_module.py` | redirects the output directory of the modules that hard-code it (section 3) |
| `summaries.py` | the coverage and compact-set summaries (steps 2 and 3) |

Paths below without a directory are in `numerics/validated`; `runs/` is `numerics/validated/runs`.

## 1. What the theorems need from the computation

Theorems B and D take the computation as one hypothesis, given to Lean as three arguments: the Lean structure `ShootChain A B`
(`lean/CollinearScattering/HndChain.lean`), once for each of the six rotation ranges of Table 1 of the
paper, and the two sign conditions `DGcubeL`, `DGcubeE` (`EndRowsManifold.lean`). Appendix B of the paper states the
content of `ShootChain` as (C1) to (C5). Its intervals are `ShootInterval` (the fields of `FinalCore`,
`HndCore.lean`, and `hshoot`). The header of `FinalCertificate.lean` lists every field with its source. `FinalCore`
is `ComputedInterval` (`ComputedCertificate.lean`) with the end fields, the pieces and the joins in the form the
program computes: the end rows `hball₁ hrow₁ hball₂ hrow₂` with the base conditions `hB₁ hB₂` in place of
`u₁ s₁ o₁ hbase₁ hx₀`, `u₂ s₂ o₂ hbase₂ hxN`; `hSR hSL` in place of `hS`; `hred` in place of `hjoin`. Lean proves
the forms of `ComputedInterval` from these (`EndRowsManifold`, `JoinAndPieces`). The fields and where they are produced:

| Lean field (paper) | content | produced by | stored output |
| --- | --- | --- | --- |
| `ρ₁ ρ₂ hR₁ hR₂`, `L₁ L₂ hL..` (C1) | radii of the balls at L^- and E^+ in the frozen rational frames W' (<= 1e-6), slopes in the ranges of `admissible_of_certificate_explicit` | `RATIONAL_FRAMES=1 verify_chain.py` (`lean_radii.rational_ends`) | line "Frozen rational frames W'" of `runs/*.rat_verify*.out` |
| `x ynode hin hGR hph hfam huniq` (C1, C3) | nodes in the boxes `xh + σ th + σ² t2h ± rad`, unique zero of the shooting system; the cells of the residual bound cover [-w, w] (exact cell size, and the evaluated cell centres inside the boxes); the square-root sheet of the inverse chart at the nodes entering Levi-Civita coordinates | same run, Krawczyk test (`family.krawczyk_fam`); `sigma_cover_check.py` (exact); `branch_sheet_check.py` (exact) | "test passed" per interval; `runs/sigma_cover_check.out`: "ALL PASS: 1278 intervals"; `runs/branch_sheet_check.out`: "ALL PASS: 1278 entering nodes" |
| `γR hsegR hregR`, `y J hLC hG0 hLp hxLC` (C2, C3) | solution pieces of the reduced field and of its Levi-Civita form, collision free | same run, validated Taylor integration (`red.py`, `lc.py`, `family.seg_sig`) | "test passed", "\|xi\|^2 >=" |
| `hexR hexL` (C3) | the flow from every point of the box of the first node of each segment, for the duration of the segment, inside the regular set | `full_box_replay.py` (the integrator of `kset.py` from the Cartesian hulls of the boxes, never narrowed with the family parameter) | `runs/full_box_replay.{jsonl,out}`: "ALL PASS: 407682 pairs of an interval and a segment" |
| `hBR hBL`, `hLp` on a_plus intervals 127 to 129 | collision clearance where the integration bound alone is not positive | `CLEARANCE=1` (time-tube replay `family.lc_clearance`) | "Collision clearance", "Intervals 1 to 129 have positive clearance" in `runs/a_plus.rat_verify_0_128.out` |
| `blo bhi` on a_plus intervals 127 to 129 | exact-range boxes of the replay | `a_plus_exact_boxes.py` | `runs/a_plus_exact_boxes.{out,json}` |
| `hball₁ hrow₁ hB₁`, `hball₂ hrow₂ hB₂` (C2) | end rows in W', ball test, base conditions | `RATIONAL_FRAMES=1 verify_chain.py` | "hbase ratios" per interval |
| `DGcubeL`, `DGcubeE` | dG/de > 0 on the cubes of half-width 1e-6 | `ends_wprime.py` | `runs/ends_wprime.{out,json}` |
| `hslow hp0` (C2) | slow cone at the last node | `run_family.slow_ok` in the same run | "slow mode: True" |
| `hshoot` (`HndDefs.ShootHyp`) (C2) | transversality: the homogeneous shooting system has only the zero solution; nonsingularity half of the Krawczyk test (Lean derives `hnd` from it, `HndFinal.hnd_of_shoot`) | same run | "test passed" |
| `n δ B hδ hSR hSL` (C2) | every piece lies in `Clustering.Kset n δ B` | `KSET=1 verify_chain.py` (`kset.py`) | `runs/*.kset.{out,json}`, `runs/kset_summary.out` |
| `code hRR hRL hLL hLR` (C5) | angle increments and the branch conditions `0 < Re(D2 conj g)`, `0 < Re(E1 conj g)` at the chart changes | `RATIONAL_FRAMES=1 verify_chain.py` (`jets.cjarg` in `family.seg_sig`, `krawczyk.arg_enclosure`) | "test passed" per interval |
| `hred` (C4) | node vector of interval k inside the boxes of interval k+1, zero of its system | `verify_chain.py` (round to nearest) and `combine_chains.py` (pairs); exact rational recheck `join_recheck.py` with T from the stored plain test (`--tight plain`) and from the RATIONAL_FRAMES test itself (`rat_tight.py`, then `--tight rat`) | "joined to the previous one: True"; `runs/*.combine.rat.out`; `runs/joins_rigorous[.rat].out`, `runs/*joins_rigorous.json` |
| `plo phi henc` (C5) | rotation enclosures with tail bounds; tail factors of the code >= the Lean constants K₁ = 11161/5000, K₂ = 1 | `verify_chain.py` (directed angle sums), `tail_constants.py` | "rotation in [..]" per interval in `runs/*.rat_verify*.out` (six decimals); at full precision the a_plus enclosures in `runs/a_plus.rat.range_0_128.json` (`psis`) and the end values of each chain in `runs/*.rat.verified.json`; "Angle sums"; `runs/tail_constants.out` |
| `hwin hrange`, the six ranges | consecutive enclosures span < 2π; the end enclosures of each chain against `chainLo`, `chainHi` of `CircleCover.lean` (twelve inequalities); the ranges with their reflections cover the circle | `verify_chain.py`, `combine_chains.py`; `hrange_check.py` (exact); `circle_cover.py` | `runs/*.rat.verified.json`, `runs/a_plus.rat.range_0_128.json`; `runs/hrange_check.out`: "ALL HOLD: 6 ranges, 12 inequalities"; `runs/coverage.rat.out` |

The layout numbers (`N lc T g kb dR mid vhat sval dvec`) and the family boxes (`xh th t2h rad`) are data of the
input files `runs/<chain>.npz`. The correspondence between the program's objects and the Lean objects is described
in the header of `FinalCertificate.lean` and in paper Appendix B; its algebraic parts are checked in section 7.

Two points of the correspondence use a short argument beyond the program's tests; each rests on a Lean theorem. (1) The joins of `ShootChain`
run along one linear order of each range. In ranges 1 to 4 the two stored chains leave a common first interval in
opposite directions, so along one arm the order of `ShootChain` is the reverse of the stored one. The program checks
that the node vector of interval k, at a parameter σ, lies in the boxes of interval k+1 and solves its system at the
parameter σ'. By uniqueness (`huniq`) it is the node vector of interval k+1 at σ'. Hence the node vector of interval
k+1 at σ' lies in the boxes of interval k (`hin`) and solves its system at σ, which is the join in the reverse
direction (proved in Lean: `FinalInterval.exists_reducedJoin_reverse`, `JoinReverse.lean`). (2) The end rows of the program use the bound |Φ(u)| <= L |u| with the slope L of the run, and the Lean
rows `hrow₁ hrow₂` are equalities with the graphs `PhiL`, `PsiE`. The slopes L lie in the range for which the local
theorem holds (`compare_ends.py`, item 6), so the local manifold is a graph of slope L, and it agrees with `PhiL`,
`PsiE` on the admissible base points (`graphL_unique`, `graphE_unique`).

The six ranges come from ten chains: `a_plus` (129 intervals; range 0, which overlaps range 1 by 0.0067; the stored
family has three further intervals that the chain does not use), the pairs `a_minus`+`a_bridge`,
`f0_up`+`f0_dn`, `f1_up`+`f1_dn`, `f2_up`+`f2_dn` (ranges 1 to 4; the two chains of a pair leave the same first
interval in opposite directions and are joined by `combine_chains.py`), and `f3u` (range 5). 1278 = the sum of the ten
chain lengths as used (the four shared first intervals counted twice).

## 2. The pipeline

All steps read `runs/<chain>.npz` (the ten chains), the frozen frames `numerics/radius/gen/frame_{Lminus,Eplus}.json`
and, for the constant, end and range checks, Lean files (section 6); they run in this order.

| # | step | command (in the output directory) | outputs |
| --- | --- | --- | --- |
| 1 | interval tests in W' with clearance replay, heavy | `RATIONAL_FRAMES=1 CLEARANCE=1 python3 verify_chain.py runs/a_plus 0 128`, and `runs/<c>` for the other nine | `runs/a_plus.rat.range_0_128.json`, `runs/<c>.rat.verified.json`, `runs/*.rat_verify*.out` |
| 2 | pairs and coverage | `RATIONAL_FRAMES=1 python3 combine_chains.py runs/A runs/B runs/AB` (4 pairs); `summaries.py coverage` (calls `circle_cover.py --intervals`) | `runs/{a_minus_bridge,f0,f1,f2}.rat.verified.json`, `runs/*.combine.rat.out`, `runs/coverage.rat.out` |
| 3 | compact set, heavy | `KSET=1 python3 verify_chain.py runs/a_plus 0 128`, and the other nine; `summaries.py kset` | `runs/*.kset.{json,out}`, `runs/kset_summary.out` |
| 4 | enclosures of the W' tests, heavy | `python3 rat_tight.py runs/a_plus 0 128`, and the other nine | `runs/*.rat.tight*.{npz,out}` |
| 5 | rechecks | `join_recheck.py` (plain), `join_recheck.py --tight rat`, `sigma_cover_check.py`, `hrange_check.py`, `ends_wprime.py`, `a_plus_exact_boxes.py`, `tail_constants.py`, `full_box_replay.py`, `branch_sheet_check.py` | `runs/joins_rigorous[.rat].out` and json, `runs/sigma_cover_check.out`, `runs/hrange_check.out`, `runs/ends_wprime.*`, `runs/a_plus_exact_boxes.*`, `runs/tail_constants.out`, `runs/full_box_replay.*`, `runs/branch_sheet_check.out` |
| 6 | symbolic field checks | the seven `numerics/fieldcheck/compare_*.py` | `fieldcheck/compare_*.out` |
| 7 | comparison | `compare_outputs.py OUT` | `OUT/compare.out` |

Exact commands, with the environment of each step: `bash reproduce.sh --dry-run`.

## 3. Running it

    bash reproduce.sh --dry-run                     # print every command; runs nothing
    bash reproduce.sh --smoke                       # interval 1 of a_bridge into a scratch directory, compared with the stored line
    bash reproduce.sh --quick                       # the short steps (no interval tests of the chains; 5 except the rat joins, the exact boxes, the sigma cover and the range check, 6, 7): minutes
    bash reproduce.sh 2>&1 | tee -a reproduce.log   # everything, one heavy job at a time, into numerics/reproduce/out
    bash reproduce.sh --lanes 4                     # heavy steps in 4 lanes, NUMBA_NUM_THREADS = cores / 4
    bash reproduce.sh --out DIR                     # another output directory

* Fresh directory, nothing else written: inputs are linked into `OUT/runs`, all outputs go to `OUT`, bytecode and the
  numba cache to `OUT/cache` (`PYTHONPYCACHEPREFIX`, `NUMBA_CACHE_DIR`). No `rm -rf __pycache__` is needed.
* Resumable: rerun the same command. A step is skipped only when `OUT/stamps/<step>.done` exists (written after the
  step exited 0 and wrote its record); a record file without that stamp is not trusted and the step runs again.
  `rat_tight.py` also resumes inside a chain (its log is appended): it reuses a stored interval only if the interval
  passed, its fingerprint matches, and the file's `layout`, `settings` and `code` stamps match the current chain,
  settings and verifier modules; it exits 1 unless every interval of its range is stored as passed. A failed step
  leaves `OUT/stamps/<step>.failed` and is retried on the next run.
* Exit status: `reproduce.sh` exits 1 if a step failed or the comparison fails. `compare_outputs.py` exits 1 if a required output is missing or a verdict fails (`--quick` checks
  the outputs of the quick steps only); the join verdict is read from the indexed json records (all 1268 joins of the
  coverage ranges and the four pairs). `summaries.py coverage` checks the records (129 a_plus intervals with finite
  angles and positive clearance, interval counts of the combined chains) before the circle cover and exits 1 on any
  failure or gap; `circle_cover.py` and `join_recheck.py` exit 1 on a gap or a missing or failed join. The stored enclosures carry
  `layout`, `settings` and `code` stamps written by `rat_tight.py`. The `code` stamp is the SHA-256 of the verifier
  sources at the time of the stored run; a fresh run writes the hash of the present sources.
* Before starting, the input data and the code are checked against `checksums.sha256`; the run refuses to start
  while a `verify_chain.py` or `rat_tight.py` process is running (`--ignore-busy` overrides).
* `join_recheck.py`, `sigma_cover_check.py`, `hrange_check.py`, `ends_wprime.py` and `a_plus_exact_boxes.py` hard-code `RUNS = <their dir>/runs`, and the
  field checks write their `.out` next to themselves. `run_module.py` imports them from their own place, sets that one
  global to `OUT/runs` (resp. `OUT/fieldcheck`) and calls `main()`. Do not run the modules inside
  `numerics/validated` against `runs/`: `verify_chain.py` and the checks overwrite the stored records there.
* The verdict of `verify_chain.py` is the line "CHAIN VERIFIED" and the record file, which is written only on
  success; `reproduce.sh` requires the record, and `summaries.py coverage` checks the clearance of every interval.

## 4. Expected outputs and how to compare

`compare_outputs.py OUT` (run as step 7) compares every output with the stored file of the same name: text with wall
times ("12 s") ignored, json with the "seconds" keys ignored, `.npz` array by array; every other character and digit
must agree. Independently it checks the verdict line of each reproduced text file. The stored results:

| output | verdict line, key numbers |
| --- | --- |
| `runs/*.rat_verify*.out` | "CHAIN VERIFIED", all tests passed and joined, in all ten (129 + 173 + 4 + 105 + 68 + 89 + 109 + 136 + 300 + 165 = 1278 intervals) |
| `runs/*.combine.rat.out` | four pairs, "one continuous family"; f1 and f2 joined by the test at the centre (first intervals not bitwise identical) |
| `runs/coverage.rat.out` | "COVERED"; ranges in degrees [-106.274, 1.170], [-143.634, -105.891], [-157.290, -143.168], [-166.739, -156.690], [-178.703, -165.971], [178.570, 181.676] (paper, Table 1) |
| `runs/kset_summary.out` | "ALL 1278 intervals ... n = 50.8631, delta = 0.000000000000361820, B = 5143660" |
| `runs/joins_rigorous.out` | 1271 joins inside the ten chains (1268 inside the used ranges, plus 3 of a_plus beyond interval 129) and 4 pair joins, all pass; worst ratio 0.980392 |
| `runs/joins_rigorous.rat.out` | the 1268 joins inside the used ranges and the 4 pair joins with the RATIONAL_FRAMES enclosures, all pass; worst ratio 0.980672 |
| `runs/sigma_cover_check.out` | "ALL PASS: 1278 intervals certified with the exact cell size"; largest (g - eta)/eta 1.366e-14, smallest remaining margin 1.141e-04, largest delta/rad 0.0472; 1268 joins and 4 pairs with the scaled enclosures |
| `runs/hrange_check.out` | "ALL HOLD: 6 ranges, 12 inequalities", smallest margin 5.375e-07 rad |
| `runs/ends_wprime.out` | "all chains: ok", also at rho = 1e-6 |
| `runs/a_plus_exact_boxes.out` | three intervals, "E inside B True, E inside the exact hull True" |
| `runs/full_box_replay.out`, `runs/full_box_replay.jsonl` | "ALL PASS: 407682 pairs of an interval and a segment" (1278 x 319), no unresolved box |
| `runs/branch_sheet_check.out` | "ALL PASS: 1278 entering nodes, Re(xi conj g)/\|g\|^2 >= 0.9958419198" |
| `runs/tail_constants.out` | "ALL HOLD"; brow' = 3.0468 >= K₁ = 2.2322 at L^-, 1 >= K₂ = 1 at E^+; the six radius constants equal the Lean literals |
| `fieldcheck/compare_*.out` | "RESULT: IDENTICAL" in all seven, negative controls detected |

DIFFERENT with a passing verdict means the computation passed with other last digits (other machine, BLAS or thread
count). With `--quick` the join records differ from the stored ones in the field `rat_record`, because a quick
output directory holds no RATIONAL_FRAMES enclosures. The smoke test compares the line of interval 1 with
`runs/a_bridge.rat_verify.out`.

Every interval passes the Krawczyk test of step 1 (m = 64) with contraction ratio at most 0.99989; 1237 of them with
ratio at most 0.98. The other 41 are also tested at a finer subdivision, `margin_recheck.py`, stored in
`runs/margin_recheck_m128.{out,json}` ("ALL PASS: 41 of 41 pass at m = 128; largest ratio 0.9778323352"). A pass at
either setting certifies the same statement. `margin_recheck.py` is not part of `reproduce.sh`.

## 5. Runtime and hardware

Stored runs: Apple M4 (10 cores: 4 performance, 6 efficiency), 16 GB, macOS 15.6.1, Python 3.13.9, numpy 2.3.5
(OpenBLAS), numba 0.62.1; full list in `environment.txt`. Wall times as run (f1_dn, f2_up, f2_dn, f3u ran beside
other jobs):

| step | wall time |
| --- | --- |
| 1, per chain (s) | a_plus 1805, a_minus 2592, a_bridge 159, f0_up 2653, f0_dn 1202, f1_up 1603, f1_dn 9307, f2_up 7246, f2_dn 10044, f3u 7708; 12.3 h summed. Alone on the machine: 10 to 30 s per interval |
| 2 | about 2 min (each pair repeats one interval test) |
| 3 (min) | a_plus 16, a_minus 84, a_bridge 5, f0_up 31, f0_dn 22, f1_up 24, f1_dn 26, f2_up 42, f2_dn 83, f3u 42; 6.2 h summed |
| 4 | the cost of step 1 (same test); stored run in 4 lanes: a_plus 77 min, f0_up 76 min |
| 5, 6 | join_recheck 1 min, sigma_cover_check 2 min, hrange_check < 1 s, ends_wprime < 1 s, tail_constants seconds, a_plus_exact_boxes minutes, full_box_replay and branch_sheet_check seconds; each field check seconds to 1.5 min |

Total one job at a time: roughly a day. The first run in a fresh directory also compiles the numba functions.

`runs/*.rat.tight*` hold the RATIONAL_FRAMES enclosures of all 1278 intervals and `runs/joins_rigorous.rat.out` the
joins rechecked with them. Both are in `checksums.sha256` (`bash make_checksums.sh --with-pending`).

## 6. Checksums

`checksums.sha256` holds SHA-256 (paths relative to the repository root) of: the ten input chains `runs/*.npz`; the
frozen frames; the Lean files read by `tail_constants.py`, `hrange_check.py` and `compare_ends.py` and the files that state the
computed hypothesis (`EndRowsManifold`, `JoinAndPieces`, `FinalCertificate`, `HndCore`, `HndDefs`, `HndChain`); the
modules of `numerics/validated` and `numerics/fieldcheck` that the pipeline runs or imports, and `margin_recheck.py`; and every stored final
output listed in section 4. The driver scripts of this directory (`reproduce.sh`, `run_module.py`, `summaries.py`,
`compare_outputs.py`) are not listed. `bash verify_checksums.sh` checks every listed file,
`bash verify_checksums.sh --inputs` only inputs and code (done by `reproduce.sh` before it starts).
`bash make_checksums.sh --with-pending` regenerates the file, 171 entries (the output list is
`compare_outputs.py --list --with-pending`).

## 7. How to check the code against the Lean definitions

The algebraic identifications of program objects with Lean objects are checked exactly in `numerics/fieldcheck` (sympy; each
script transcribes the code and the Lean definition with source line references, reduces the difference exactly, and
has a negative control, a perturbation of size 1e-12 that must be detected). Its `README.md` states the scope of each
comparison. Step 6 reruns them; stored results (`numerics/fieldcheck/*.out`):

| claim | script | result |
| --- | --- | --- |
| red.py field and its order-0 Taylor jet = `fieldVec`; angle integrand = coordinate 3 | `compare_red_field.py` | IDENTICAL (18 components) |
| `field_lc`, `ltaylor` = `fieldLC`; `G_lc` = `GLC`; `theta_lc` = `thetaLC`; angle row = `codeIntegrand` | `compare_lc.py` | IDENTICAL |
| energy `G` and phase `v` with gradients = `Gvec`, `phaseV` | `compare_energy.py` | IDENTICAL |
| `from_lc`, `to_lc` (values, Jacobian, branch) = `fromLC pair23` and its inverse; `pair23`, `D2`, `codeArg` | `compare_charts.py` | IDENTICAL |
| code angle integrand against the Lean one on regular segments (`hLL`, `hLR`) | `compare_angle.py` | IDENTICAL |
| derivative jets = `fderiv fieldVec` (Lean `jac`) and derivative of `fieldLC` (linearized equations, `hnd`) | `compare_variational.py` | IDENTICAL |
| frames W' and inverses, rest points, constants, `ell(rho)`, `hbase`, slope ranges = Lean end conditions | `compare_ends.py` | IDENTICAL (algebraic parts) |

Proved in Lean and therefore not part of these comparisons: the end rows place the end nodes on the Lean local
manifolds (`EndRowsManifold`), the solution piece on a regular segment is the chart image of the regularized solution
and the joins follow from the computed checks (`JoinAndPieces`), and transversality follows from the shooting
statement (`HndFinal.hnd_of_shoot`).
