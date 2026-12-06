import CollinearScattering.ComputedCertificate
import CollinearScattering.EndRowsManifold
import CollinearScattering.JoinAndPieces

/-!
# The main theorem with a computational hypothesis of computed claims and layout data only

`FinalInterval I` and `FinalChain A B` are `ComputedCertificate.ComputedInterval I` and
`ComputedCertificate.ComputedChain A B` with the identification (L) claims about the end rows,
the regularized pieces and the joins replaced by the Lean theorems that prove them:

* ends: the fields `u₁ s₁ o₁ hbase₁ hx₀` and `u₂ s₂ o₂ hbase₂ hxN` are replaced by the code's end
  rows (`hball₁ hrow₁`, `hball₂ hrow₂`) and the base conditions over the end boxes (`hB₁ hB₂`);
  `EndRowsManifold.data_of_rows_L`, `data_of_rows_E` (with the energy equation from `hGR` and the
  computed inequalities `DGcubeL`, `DGcubeE`) give those fields. The graphs `Φ₁`, `Ψ₂` of the
  rows are the Perron parametrizations `PhiL`, `PsiE` chosen by `graphL_exists`, `graphE_exists`;
  by `graphL_unique`, `graphE_unique` any parametrization of the Lean local manifold has the same
  values on the admissible base points, so the rows have one meaning. The base conditions at the
  end nodes (`hbase₁ hbase₂`) are not fields: they follow from `hB₁ hB₂` and `hin`
  (`FinalInterval.hbase₁`, `hbase₂`).
* pieces: `hS` is replaced by `hSR` (red pieces) and `hSL` (chart images of the regularized
  solutions); `JoinAndPieces.hS_of_chart` gives `hS`.
* joins: `hjoin` is replaced by `hred` (`FinalInterval.ReducedJoin`: same layout, previous nodes
  in the next stored boxes and in the next family boxes at `joinParam`);
  `JoinAndPieces.hjoin_of_reduced` (with `hB₁ hB₂` of the next interval) gives `hjoin`.

`FinalInterval.toComputed` and `FinalChain.toComputed` take the two computed inequalities
`hdGL : EndRowsManifold.DGcubeL`, `hdGE : EndRowsManifold.DGcubeE` as arguments; they are
hypotheses of the theorem `collinearDensityEqualMasses_of_MV_and_final` of this file.

The final forms of the main theorems are `collinearDensityEqualMasses_of_shoot` (`HndChain.lean`)
and `FullImage.collinearFullImageEqualMasses` (`FullImageEqualMasses.lean`). There the hypothesis
`hMV` is proved (`MVBridge.mvTheorem11`, `MVFromLeanEval.lean`), and the field `hnd` is derived
from the computed shooting statement `HndDefs.ShootHyp` (`HndFinal.hnd_of_shoot`); the computed
hypotheses are `FinalCore` (`HndCore.lean`, the fields below without `Λ₁ Λ₂ hnd`), `ShootHyp`,
the joins and rotation enclosures of `ShootChain` (`HndChain.lean`), and `DGcubeL`, `DGcubeE`.

Paths of code below are in `numerics/validated`, outputs in `numerics/validated/runs`.
Every algebraic identification of a code function with a Lean definition (fields, charts and their
inverses, energy and phase functions, angle integrands, linearized equations, frames, rest points,
end-row constants) is checked symbolically, exactly, with negative controls:
`numerics/fieldcheck/README.md` (scripts `compare_*.py`, outputs `compare_*.out`).

## The fields of `FinalInterval I` and their tags

V: computed by the verifier (file, function; the output that certifies it). layout: data of the run.

The RATIONAL_FRAMES pass (`verify_chain.py` with `RATIONAL_FRAMES=1`,
`CLEARANCE=1`) certifies the family/Krawczyk fields; its outputs are `runs/*.rat_verify.out`
(`runs/a_plus.rat_verify_0_128.out` for `a_plus`) with records `runs/*.rat.verified.json`.
Below "rat_verify" means these outputs.

Radii and slopes:
* `ρ₁ ρ₂ hρ₁ hR₁ hρ₂ hR₂` (V): `lean_radii.py`, `rest_checks`, `rational_ends`; `verify_chain.py`,
  `ends_for`; rat_verify.
* `L₁ L₂ hL₁lo hL₁hi hL₂lo hL₂hi` (V): `manifolds.py`, `cone_constants`, `slow_cone`;
  `krawczyk.py`, `cone_ends`; `lean_radii.py`, `rest_checks`; rat_verify.

Layout:
* `N lc h0 hN T g kb` (layout): segments, charts, regularized durations `dts`, reference numbers
  and branch integers (`krawczyk.py`, `layout`, `dropped`, `pair_enclosure`; the run's `.npz`).
* `dR` (layout): the ticks of red.py.
* `mid vhat sval dvec` (layout): middle node, phase value, family offset and direction
  (`krawczyk.py`, `v_jet`, `assemble`, `tangent`; `family.py`, `assemble_sig`).
* `n δ B` (layout): the numbers of the compact set (`kset.py`, `choose`; `runs/*.kset.json`).
* `code` (layout): the exact value enclosed by `psi[i]` (`krawczyk.py`, `arg_enclosure`).
* `Λ₁ Λ₂` (layout): the two linear conditions of the code's linear system (`family.py`,
  `krawczyk_fam`).
* `blo bhi xh th t2h rad` (layout, with V content in the fields below): the stored hulls and family
  boxes (`family.py`, `krawczyk_fam`, `big`; `lean_radii.py`, `hull`; `run_family.py`, `prepare`,
  `certify`); on intervals 127 to 129 of `a_plus` the exact-range boxes of
  `a_plus_exact_boxes.py`.

Nodes and segments:
* `x ynode` (V): the certified node tuples (`krawczyk.py`, `krawczyk`; `family.py`,
  `krawczyk_fam`; rat_verify).
* `γR hsegR hregR` (V): solution pieces of `fieldVec` in the chart of red.py, collision free
  (`red.py`, `rstep_r`; `krawczyk.py`, `seg_box`, `seg_point`; rat_verify).
* `y J hLC hG0 hLp hxLC` (V): the regularized segments, their energy, `L⁺ ≠ 0`, the chart
  equations at their ends (`lc.py`, `ltaylor`, `gstep_r`; `family.py`, `seg_sig`,
  `lc_clearance`; `krawczyk.py`, `seg_box`; rat_verify).

Ends:
* `hball₁` (V): `W' (x σ 0 - L⁻)` in the Lean ball of radius `ρ₁` (`lean_radii.py`, `check`,
  column `ball`; rat_verify).
* `hrow₁` (V): the two imposed stable rows `z₃ = Φ₁(z₀ z₁ z₂)₀`, `z₄ = Φ₁(z₀ z₁ z₂)₁`
  (`krawczyk.py`, `assemble`, rows `r, r + 1`, `end_coordinates`, `frame_coords`; `family.py`,
  `krawczyk_fam`; rat_verify).
* `hball₂ hrow₂` (V): the same at `E⁺`, the imposed unstable row `z₀ = Ψ₂(z₂ .. z₅)₀`
  (`krawczyk.py`, `assemble`, row `r + 5`; rat_verify).
* `hB₁ hB₂` (V): the base conditions over the boxes of the first and last nodes (`family.py`,
  `krawczyk_fam`, `base`, `inside` over the hull `big`; `lean_radii.py`, `check`, column `hbase`;
  rat_verify).
* `hslow hp0` (V): the slow cone at the last node, on the stable coordinate `(W' (x σ N - E⁺)).2`
  (`run_family.py`, `slow_ok`; `lean_radii.py`, `check`; rat_verify).
* The energy equations at the end nodes are `hGR` at `j = 0` and `j = N`.

Transversality:
* `hnd` (V, with an L claim, see below): the nonsingularity half of the Krawczyk test
  (`family.py`, `krawczyk_fam`; rat_verify).

The compact set of the pieces:
* `hδ` (V): a rational comparison (`kset.py`, `choose`; `runs/*.kset.json`).
* `hSR` (V): every point of every red piece lies in `Kset n δ B` (`kset.py`, `seg_kset`,
  `all_kset`, `fallback`, `KSET=1` mode of `verify_chain.py`;
  `runs/*.kset.json`, `runs/*.kset.out`).
* `hSL` (V): the chart image `fromLC pair23 (y σ i s)`, `s ∈ [0, T i]`, of every regularized
  segment lies in `Kset n δ B` (same files; interval evaluation of `N P M` and the sum of squares
  on the step tubes of `seg_sig` mapped by `from_lc`, with the clearance replay of
  `lc_clearance`).

The code's angle:
* `hRR hRL hLL hLR` (V): `psi[i]` encloses `code` with the meaning of each kind of segment, and the
  branch checks `Re (z conj g) > 0` (`krawczyk.py`, `arg_enclosure`; `branch_sheet_check.py`;
  `family.py`, `seg_sig`; rat_verify).

The Krawczyk test:
* `hBR hBL` (V): boxes of red nodes collision free, boxes of regular nodes in `UL` (`family.py`,
  `lc_clearance`; `krawczyk.py`, `assemble`; rat_verify).
* `hexR hexL` (V): existence of the flow from every point of the first box of each segment
  (`full_box_replay.py`, the integrator of `kset.py` from the whole boxes;
  `runs/full_box_replay.jsonl`).
* `hin hGR hph hfam` (V): the nodes in the boxes, energy, phase and family equations
  (`family.py`, `krawczyk_fam`, `G_node`; rat_verify).
* `huniq` (V, with an L claim, see below): uniqueness of the zero in the boxes (`family.py`,
  `krawczyk_fam`; rat_verify).

## The fields of `FinalChain A B` and their tags

* `K w hw` (V, layout): number of intervals and half-widths (`verify_chain.py`; the run's `.npz`).
* `F` (V): one `FinalInterval` per interval.
* `hred` (V, layout): for each joint, a parameter `σ` of interval `k` with `joinParam ∈` the
  parameter interval of `k + 1` and `ReducedJoin`: the layout equalities `hN hlc hdR hT hmid hvhat`
  (layout: comparison of the stored layouts, `join_recheck.py`, `same_as_previous`;
  `combine_chains.py`), `box` and `fbox` (V: `join_recheck.py`, `check_join`, exact rational
  arithmetic; `runs/*.joins_rigorous.json`, `runs/combine.joins_rigorous.json`, summary
  `runs/joins_rigorous.out` through `reproduce.sh`). The certifying check uses the
  RATIONAL_FRAMES enclosure `T_k` of each interval (`rat_tight.py`, `runs/*.rat.tight*.npz`,
  computed for all 1278 intervals) with `join_recheck.py --tight rat`, output
  `runs/joins_rigorous.rat.out`: all joins pass, so no claim relating the float-frame and the
  rational-frame systems is needed.
* `plo phi henc` (V): the printed enclosure (`verify_chain.py`, `main`, `directed_sum`;
  `run_family.py`, `tails`; constants `tail_constants.py`; rat_verify), stated with
  `FinalInterval.codeSum` and `FinalInterval.tail` (the tail on the frame coordinates of the end
  nodes, with `K₁ = 11161/5000`, `K₂ = 1`).
* `hwin hrange` (V): `verify_chain.py`, `combine_chains.py`;
  `runs/coverage.rat.out`.

## The other hypotheses of the final theorem

* `hMV`: Theorem 1.1 of Maderna and Venturelli (`MVBridge.mvTheorem11`, `MVFromLeanEval.lean`).
* `hdGL hdGE` (V): `ends_wprime.py`, `conditions("L", R)`, `conditions("E", R)`; the line
  `at rho = R` of `runs/ends_wprime.out` (`dG/de ∈ [6.928194, 6.928212]` at `L⁻`,
  `[2.659147, 2.659149]` at `E⁺`).

## The correspondence between the program and the fields

The rows, end rows, regularized pieces and joins are Lean theorems. The correspondence consists of:
* the code's rows and inequalities are what it says it checks: the verifier's interval tests
  decide the stated V fields (including, inside `hnd`, that a nonzero solution of the Lean
  variational hypotheses gives a nonzero solution of the code's linear system, by the argument
  `δX_i = w(t_i) + c_i f(x_i)`;
  and inside `huniq`, that a zero of `Sys` is a zero of the code's Krawczyk system, whose
  algebraic parts are checked in `numerics/fieldcheck`);
* the layout numbers (`N lc T g kb dR mid vhat sval dvec n δ B code Λ₁ Λ₂ blo bhi xh th t2h rad`)
  are the run's;
* the kset bound on the chart image (`hSL`) is what `kset.py` computes;
* the slopes: the program's end rows use `|Φ u| ≤ L |u|` with the slope `L` of the run, which lies
  in the range of the local theorem, so the local manifold is a graph of slope `L` and agrees with
  `PhiL`, `PsiE` on the admissible base points (`graphL_unique`, `graphE_unique`);
* the order of the joins: where a stored chain is traversed against its stored order, the join
  `ReducedJoin` in the order of the chain follows from the stored one, since by `huniq` the two
  node vectors coincide and each lies in its own boxes (`hin`).
-/

namespace CollinearScattering.FinalCertificate

open Set
open scoped NNReal
open CollinearScattering.Reduced CollinearScattering.CertificateChart
  CollinearScattering.BranchInteger CollinearScattering.EndToEnd
  CollinearScattering.EndToEndContinuity CollinearScattering.ComputedCertificate
  CollinearScattering.JoinAndPieces

noncomputable section

/-- The parametrization of the Lean local unstable manifold of `L⁻` in the ball of radius `ρ`
(the Perron construction, `EndRowsManifold.graphL_exists`). -/
def PhiL {ρ : ℝ} (hρ : 0 ≤ ρ) (hR : ρ ≤ 1 / 1000000) : RadiusLminus.E3 → RadiusLminus.E3 :=
  Classical.choose (EndRowsManifold.graphL_exists hρ hR)

lemma PhiL_spec {ρ : ℝ} (hρ : 0 ≤ ρ) (hR : ρ ≤ 1 / 1000000) :
    EndRowsManifold.GraphL ρ (PhiL hρ hR) :=
  Classical.choose_spec (EndRowsManifold.graphL_exists hρ hR)

/-- The parametrization of the Lean local stable manifold of `E⁺` in the ball of radius `ρ`
(`EndRowsManifold.graphE_exists`). -/
def PsiE {ρ : ℝ} (hρ : 0 ≤ ρ) (hR : ρ ≤ 1 / 1000000) : RadiusEplus.E4 → RadiusEplus.E2 :=
  Classical.choose (EndRowsManifold.graphE_exists hρ hR)

lemma PsiE_spec {ρ : ℝ} (hρ : 0 ≤ ρ) (hR : ρ ≤ 1 / 1000000) :
    EndRowsManifold.GraphE ρ (PsiE hρ hR) :=
  Classical.choose_spec (EndRowsManifold.graphE_exists hρ hR)

/-- **The computed data and claims of one certified interval**, final form: only computed fields
(V) and layout data; see the header for every field, its tag and its source. -/
structure FinalInterval (I : Set ℝ) where
  -- radii and slopes (V)
  ρ₁ : ℝ
  ρ₂ : ℝ
  L₁ : ℝ
  L₂ : ℝ
  hρ₁ : 0 ≤ ρ₁
  hR₁ : ρ₁ ≤ 1 / 1000000
  hρ₂ : 0 ≤ ρ₂
  hR₂ : ρ₂ ≤ 1 / 1000000
  hL₁lo : (63 / 100) * CertificateExplicit.ellL ρ₁ ≤ L₁
  hL₁hi : L₁ ≤ 1
  hL₂lo : (377 / 1000) * CertificateExplicit.ellE ρ₂ ≤ L₂
  hL₂hi : L₂ ≤ 1
  -- the layout
  N : ℕ
  lc : ℕ → Bool
  h0 : lc 0 = false
  hN : lc N = false
  T : ℕ → ℝ
  g : ℕ → ℂ
  kb : ℕ → ℤ
  -- the nodes (V)
  x : ℝ → ℕ → Fin 6 → ℝ
  ynode : ℝ → ℕ → Fin 6 → ℝ
  -- segments in the chart of red.py (layout dR; V)
  dR : ℕ → ℝ
  γR : ℝ → ℕ → ℝ → Fin 6 → ℝ
  hsegR : ∀ σ ∈ I, ∀ i < N, lc i = false →
    0 ≤ dR i ∧ Glue.SolOn fieldVec (γR σ i) (Icc 0 (dR i)) ∧ γR σ i 0 = x σ i ∧
      γR σ i (dR i) = x σ (i + 1)
  hregR : ∀ σ ∈ I, ∀ i < N, lc i = false → ∀ t ∈ Icc 0 (dR i), (State.ofVec (γR σ i t)).Regular
  -- Levi-Civita segments (V)
  y : ℝ → ℕ → ℝ → Fin 6 → ℝ
  J : ℝ → ℕ → Set ℝ
  hLC : ∀ σ ∈ I, ∀ i < N, lc i = true →
    LCFlow pair23 (y σ i) (J σ i) (T i) ∧ y σ i 0 = ynode σ i
  hG0 : ∀ σ ∈ I, ∀ i < N, lc i = true → GLC (y σ i 0) = 0
  hLp : ∀ σ ∈ I, ∀ i < N, lc i = true → ∀ s ∈ J σ i, Lp (y σ i s) ≠ 0
  hxLC : ∀ σ ∈ I, ∀ i < N, lc i = true →
    x σ i = fromLC pair23 (y σ i 0) ∧ x σ (i + 1) = fromLC pair23 (y σ i (T i))
  -- the end rows at the Lagrange collision point (V)
  hball₁ : ∀ σ ∈ I, RadiusLminus.frame (x σ 0 - Lminus.toVec)
    ∈ Metric.closedBall (0 : RadiusLminus.E3 × RadiusLminus.E3) ρ₁
  hrow₁ : ∀ σ ∈ I,
    (RadiusLminus.frame (x σ 0 - Lminus.toVec)).2 0
        = PhiL hρ₁ hR₁ (RadiusLminus.frame (x σ 0 - Lminus.toVec)).1 0 ∧
      (RadiusLminus.frame (x σ 0 - Lminus.toVec)).2 1
        = PhiL hρ₁ hR₁ (RadiusLminus.frame (x σ 0 - Lminus.toVec)).1 1
  -- the end rows at the Euler ejection point (V)
  hball₂ : ∀ σ ∈ I, RadiusEplus.frame (x σ N - Eplus.toVec)
    ∈ Metric.closedBall (0 : RadiusEplus.E2 × RadiusEplus.E4) ρ₂
  hrow₂ : ∀ σ ∈ I, (RadiusEplus.frame (x σ N - Eplus.toVec)).1 0
    = PsiE hρ₂ hR₂ (RadiusEplus.frame (x σ N - Eplus.toVec)).2 0
  -- the slow cone at the last node (V)
  hslow : ∀ σ ∈ I, ‖CertificateExplicit.πr (RadiusEplus.frame (x σ N - Eplus.toVec)).2‖
    ≤ ‖CertificateExplicit.πp (RadiusEplus.frame (x σ N - Eplus.toVec)).2‖
  hp0 : ∀ σ ∈ I, CertificateExplicit.πp (RadiusEplus.frame (x σ N - Eplus.toVec)).2 ≠ 0
  -- transversality (layout Λ₁ Λ₂; V)
  Λ₁ : ℝ → (ℝ → Fin 6 → ℝ) →ₗ[ℝ] ℝ
  Λ₂ : ℝ → (ℝ → Fin 6 → ℝ) →ₗ[ℝ] ℝ
  hnd : ∀ σ ∈ I, ∀ Q w : ℝ → Fin 6 → ℝ,
    (∀ i < N, ∀ t ∈ Icc 0 (segDur lc dR (y σ) T i),
      Q (∑ j ∈ Finset.range i, segDur lc dR (y σ) T j + t) = segPiece lc (γR σ) (y σ) T i t) →
    (∀ t ∈ Icc 0 (∑ j ∈ Finset.range N, segDur lc dR (y σ) T j),
      HasDerivAt w (fderiv ℝ fieldVec (Q t) (w t)) t) →
    (∀ t ∈ Icc 0 (∑ j ∈ Finset.range N, segDur lc dR (y σ) T j),
      fderiv ℝ Gvec (Q t) (w t) = 0) →
    ‖(RadiusLminus.frame (w 0)).2‖ ≤ L₁ * ‖(RadiusLminus.frame (w 0)).1‖ →
    (∀ c : ℝ,
      ‖(RadiusEplus.frame (w (∑ j ∈ Finset.range N, segDur lc dR (y σ) T j)
          + c • fieldVec (x σ N))).1‖
        ≤ L₂ * ‖(RadiusEplus.frame (w (∑ j ∈ Finset.range N, segDur lc dR (y σ) T j)
          + c • fieldVec (x σ N))).2‖) →
    Λ₁ σ w = 0 → Λ₂ σ w = 0 →
    ∀ t ∈ Icc 0 (∑ j ∈ Finset.range N, segDur lc dR (y σ) T j), w t = 0
  -- the compact set of the pieces (layout n δ B; V)
  n : ℝ
  δ : ℝ
  B : ℝ
  hδ : 0 < δ
  hSR : ∀ σ ∈ I, ∀ i < N, lc i = false → ∀ t ∈ Icc 0 (dR i), γR σ i t ∈ Clustering.Kset n δ B
  hSL : ∀ σ ∈ I, ∀ i < N, lc i = true → ∀ s ∈ Icc 0 (T i),
    fromLC pair23 (y σ i s) ∈ Clustering.Kset n δ B
  -- the code's angle (layout code; V)
  code : ℝ → ℕ → ℝ
  hRR : ∀ σ ∈ I, ∀ i < N, lc i = false → lc (i + 1) = false →
    code σ i = ∫ t in (0 : ℝ)..dR i, γR σ i t 3
  hRL : ∀ σ ∈ I, ∀ i < N, lc i = false → lc (i + 1) = true →
    0 < (D2 pair23 (x σ (i + 1)) * (starRingEnd ℂ) (g i)).re ∧
    code σ i = (∫ t in (0 : ℝ)..dR i, γR σ i t 3)
      + codeArg (g i) (kb i) (D2 pair23 (x σ (i + 1)))
  hLL : ∀ σ ∈ I, ∀ i < N, lc i = true → lc (i + 1) = true →
    y σ i (T i) = ynode σ (i + 1) ∧ code σ i = ∫ s in (0 : ℝ)..T i, codeIntegrand (y σ i s)
  hLR : ∀ σ ∈ I, ∀ i < N, lc i = true → lc (i + 1) = false →
    0 < (E1 pair23 (y σ i (T i)) * (starRingEnd ℂ) (g i)).re ∧
    code σ i = (∫ s in (0 : ℝ)..T i, codeIntegrand (y σ i s))
      + codeArg (g i) (kb i) (E1 pair23 (y σ i (T i)))
  -- the verifier's boxes and the data of its system (layout)
  blo : ℕ → Fin 6 → ℝ
  bhi : ℕ → Fin 6 → ℝ
  xh : ℕ → Fin 6 → ℝ
  th : ℕ → Fin 6 → ℝ
  t2h : ℕ → Fin 6 → ℝ
  rad : ℕ → Fin 6 → ℝ
  mid : Fin (N + 1)
  vhat : ℝ
  sval : ℝ
  dvec : Fin 6 → ℝ
  -- the Krawczyk test (V)
  hBR : ∀ j ≤ N, lc j = false → Icc (blo j) (bhi j) ⊆ UR
  hBL : ∀ j ≤ N, lc j = true → Icc (blo j) (bhi j) ⊆ UL
  hexR : ∀ i < N, lc i = false → ∃ S, IsCompact S ∧ S ⊆ UR ∧
    ∀ p ∈ Icc (blo i) (bhi i), ∃ γ, FlowSpec fieldVec (dR i) S p γ
  hexL : ∀ i < N, lc i = true → ∃ S, IsCompact S ∧ S ⊆ UL ∧
    ∀ p ∈ Icc (blo i) (bhi i), ∃ γ, FlowSpec fieldLC (T i) S p γ
  hin : ∀ σ ∈ I, ∀ j ≤ N, node lc x ynode σ j ∈ Icc (blo j) (bhi j) ∧
    ∀ c, |node lc x ynode σ j c - (xh j c + σ * th j c + σ ^ 2 * t2h j c)| ≤ rad j c
  hGR : ∀ σ ∈ I, ∀ j ≤ N, lc j = false → Gvec (x σ j) = 0
  hph : ∀ σ ∈ I, phaseV (node lc x ynode σ mid) = vhat
  hfam : ∀ σ ∈ I, familyV dvec (node lc x ynode σ mid) = sval + σ
  -- the base conditions over the end boxes (V)
  hB₁ : ∀ q ∈ Icc (blo 0) (bhi 0), ‖(RadiusLminus.frame (q - Lminus.toVec)).1‖
    + CertificateExplicit.ellL ρ₁ * ρ₁ / RadiusLminus.aL ≤ ρ₁
  hB₂ : ∀ q ∈ Icc (blo N) (bhi N), ‖(RadiusEplus.frame (q - Eplus.toVec)).2‖
    + CertificateExplicit.ellE ρ₂ * ρ₂ / RadiusEplus.bE ≤ ρ₂
  -- the uniqueness half of the Krawczyk test (V)
  huniq : ∀ σ ∈ I, ∀ ξ ∈ nodeBox N blo bhi,
    Sys N lc dR T ρ₁ ρ₂ xh th t2h rad mid vhat sval dvec σ ξ →
      ξ = fun j : Fin (N + 1) => node lc x ynode σ j

namespace FinalInterval

variable {I I' : Set ℝ}

/-- The base condition at the first node, from `hB₁` and `hin`. -/
lemma hbase₁ (F : FinalInterval I) : ∀ σ ∈ I,
    ‖(RadiusLminus.frame (F.x σ 0 - Lminus.toVec)).1‖
      + CertificateExplicit.ellL F.ρ₁ * F.ρ₁ / RadiusLminus.aL ≤ F.ρ₁ := fun σ hσ =>
  F.hB₁ _ (by have h := (F.hin σ hσ 0 (Nat.zero_le _)).1; rwa [node_false F.h0] at h)

/-- The base condition at the last node, from `hB₂` and `hin`. -/
lemma hbase₂ (F : FinalInterval I) : ∀ σ ∈ I,
    ‖(RadiusEplus.frame (F.x σ F.N - Eplus.toVec)).2‖
      + CertificateExplicit.ellE F.ρ₂ * F.ρ₂ / RadiusEplus.bE ≤ F.ρ₂ := fun σ hσ =>
  F.hB₂ _ (by have h := (F.hin σ hσ F.N le_rfl).1; rwa [node_false F.hN] at h)

/-- The end data at `L⁻` (`EndRowsManifold.data_of_rows_L`). -/
theorem endsL (F : FinalInterval I) (hdGL : EndRowsManifold.DGcubeL) :
    ∃ (u₁ s₁ : ℝ → ℝ → RadiusLminus.E3),
      (∀ σ ∈ I, Cone.BackwardOrbit (adaptedU fieldVec Lminus.toVec RadiusLminus.frame)
        (adaptedS fieldVec Lminus.toVec RadiusLminus.frame)
        (Metric.closedBall (0 : RadiusLminus.E3 × RadiusLminus.E3) F.ρ₁) (u₁ σ) (s₁ σ) 0) ∧
      (∀ σ ∈ I, ‖u₁ σ 0‖ + CertificateExplicit.ellL F.ρ₁ * F.ρ₁ / RadiusLminus.aL ≤ F.ρ₁) ∧
      (∀ σ ∈ I, F.x σ 0 = Lminus.toVec + RadiusLminus.frame.symm (u₁ σ 0, s₁ σ 0)) ∧
      (∀ σ ∈ I, u₁ σ 0 = (RadiusLminus.frame (F.x σ 0 - Lminus.toVec)).1) :=
  EndRowsManifold.data_of_rows_L F.hρ₁ F.hR₁ (PhiL_spec F.hρ₁ F.hR₁) hdGL F.hball₁ F.hbase₁
    (fun σ hσ => (F.hrow₁ σ hσ).1) (fun σ hσ => (F.hrow₁ σ hσ).2)
    (fun σ hσ => F.hGR σ hσ 0 (Nat.zero_le _) F.h0)

/-- The end data at `E⁺` (`EndRowsManifold.data_of_rows_E`). -/
theorem endsE (F : FinalInterval I) (hdGE : EndRowsManifold.DGcubeE) :
    ∃ (u₂ : ℝ → ℝ → RadiusEplus.E2) (s₂ : ℝ → ℝ → RadiusEplus.E4),
      (∀ σ ∈ I, Cone.ForwardOrbit (adaptedU fieldVec Eplus.toVec RadiusEplus.frame)
        (adaptedS fieldVec Eplus.toVec RadiusEplus.frame)
        (Metric.closedBall (0 : RadiusEplus.E2 × RadiusEplus.E4) F.ρ₂) (u₂ σ) (s₂ σ) 0) ∧
      (∀ σ ∈ I, ‖s₂ σ 0‖ + CertificateExplicit.ellE F.ρ₂ * F.ρ₂ / RadiusEplus.bE ≤ F.ρ₂) ∧
      (∀ σ ∈ I, F.x σ F.N = Eplus.toVec + RadiusEplus.frame.symm (u₂ σ 0, s₂ σ 0)) ∧
      (∀ σ ∈ I, s₂ σ 0 = (RadiusEplus.frame (F.x σ F.N - Eplus.toVec)).2) :=
  EndRowsManifold.data_of_rows_E F.hρ₂ F.hR₂ (PsiE_spec F.hρ₂ F.hR₂) hdGE F.hball₂ F.hbase₂
    F.hrow₂ (fun σ hσ => F.hGR σ hσ F.N le_rfl F.hN)

/-- The chosen backward orbit at `L⁻` (unstable part). -/
def u₁ (F : FinalInterval I) (hdGL : EndRowsManifold.DGcubeL) : ℝ → ℝ → RadiusLminus.E3 :=
  Classical.choose (F.endsL hdGL)

/-- The chosen backward orbit at `L⁻` (stable part). -/
def s₁ (F : FinalInterval I) (hdGL : EndRowsManifold.DGcubeL) : ℝ → ℝ → RadiusLminus.E3 :=
  Classical.choose (Classical.choose_spec (F.endsL hdGL))

lemma u₁_spec (F : FinalInterval I) (hdGL : EndRowsManifold.DGcubeL) :
    (∀ σ ∈ I, Cone.BackwardOrbit (adaptedU fieldVec Lminus.toVec RadiusLminus.frame)
        (adaptedS fieldVec Lminus.toVec RadiusLminus.frame)
        (Metric.closedBall (0 : RadiusLminus.E3 × RadiusLminus.E3) F.ρ₁)
        (F.u₁ hdGL σ) (F.s₁ hdGL σ) 0) ∧
      (∀ σ ∈ I, ‖F.u₁ hdGL σ 0‖ + CertificateExplicit.ellL F.ρ₁ * F.ρ₁ / RadiusLminus.aL
        ≤ F.ρ₁) ∧
      (∀ σ ∈ I, F.x σ 0 = Lminus.toVec + RadiusLminus.frame.symm (F.u₁ hdGL σ 0, F.s₁ hdGL σ 0)) ∧
      (∀ σ ∈ I, F.u₁ hdGL σ 0 = (RadiusLminus.frame (F.x σ 0 - Lminus.toVec)).1) :=
  Classical.choose_spec (Classical.choose_spec (F.endsL hdGL))

/-- The chosen forward orbit at `E⁺` (unstable part). -/
def u₂ (F : FinalInterval I) (hdGE : EndRowsManifold.DGcubeE) : ℝ → ℝ → RadiusEplus.E2 :=
  Classical.choose (F.endsE hdGE)

/-- The chosen forward orbit at `E⁺` (stable part). -/
def s₂ (F : FinalInterval I) (hdGE : EndRowsManifold.DGcubeE) : ℝ → ℝ → RadiusEplus.E4 :=
  Classical.choose (Classical.choose_spec (F.endsE hdGE))

lemma s₂_spec (F : FinalInterval I) (hdGE : EndRowsManifold.DGcubeE) :
    (∀ σ ∈ I, Cone.ForwardOrbit (adaptedU fieldVec Eplus.toVec RadiusEplus.frame)
        (adaptedS fieldVec Eplus.toVec RadiusEplus.frame)
        (Metric.closedBall (0 : RadiusEplus.E2 × RadiusEplus.E4) F.ρ₂)
        (F.u₂ hdGE σ) (F.s₂ hdGE σ) 0) ∧
      (∀ σ ∈ I, ‖F.s₂ hdGE σ 0‖ + CertificateExplicit.ellE F.ρ₂ * F.ρ₂ / RadiusEplus.bE
        ≤ F.ρ₂) ∧
      (∀ σ ∈ I, F.x σ F.N
        = Eplus.toVec + RadiusEplus.frame.symm (F.u₂ hdGE σ 0, F.s₂ hdGE σ 0)) ∧
      (∀ σ ∈ I, F.s₂ hdGE σ 0 = (RadiusEplus.frame (F.x σ F.N - Eplus.toVec)).2) :=
  Classical.choose_spec (Classical.choose_spec (F.endsE hdGE))

/-- **The computed interval of a final interval**: end data from the end rows
(`data_of_rows_L`, `data_of_rows_E`), the compact set from the chart images (`hS_of_chart`). -/
def toComputed (F : FinalInterval I) (hdGL : EndRowsManifold.DGcubeL)
    (hdGE : EndRowsManifold.DGcubeE) : ComputedInterval I :=
  { F with
    u₁ := F.u₁ hdGL
    s₁ := F.s₁ hdGL
    o₁ := (F.u₁_spec hdGL).1
    hbase₁ := (F.u₁_spec hdGL).2.1
    hx₀ := (F.u₁_spec hdGL).2.2.1
    u₂ := F.u₂ hdGE
    s₂ := F.s₂ hdGE
    o₂ := (F.s₂_spec hdGE).1
    hbase₂ := (F.s₂_spec hdGE).2.1
    hxN := (F.s₂_spec hdGE).2.2.1
    hslow := fun σ hσ => by rw [(F.s₂_spec hdGE).2.2.2 σ hσ]; exact F.hslow σ hσ
    hp0 := fun σ hσ => by rw [(F.s₂_spec hdGE).2.2.2 σ hσ]; exact F.hp0 σ hσ
    hS := hS_of_chart (fun σ hσ i hi h => (F.hLC σ hσ i hi h).1) F.hG0 F.hLp F.hSR F.hSL }

/-- The code's angle (the sum of `psi`). -/
def codeSum (F : FinalInterval I) (σ : ℝ) : ℝ := ∑ i ∈ Finset.range F.N, F.code σ i

/-- The tail bound with the Lean frame constants `K₁ = 11161/5000`, `K₂ = 1`, on the frame
coordinates of the end nodes. -/
def tail (F : FinalInterval I) (σ : ℝ) : ℝ :=
  EndToEndAnalytic.K₁ * ((1 + F.L₁) * ‖(RadiusLminus.frame (F.x σ 0 - Lminus.toVec)).1‖)
      / (RadiusLminus.aL - CertificateExplicit.ellL F.ρ₁ - CertificateExplicit.ellL F.ρ₁ * F.L₁)
    + EndToEndAnalytic.K₂ * ((1 + F.L₂) * ‖(RadiusEplus.frame (F.x σ F.N - Eplus.toVec)).2‖)
      / (RadiusEplus.bE - CertificateExplicit.ellE F.ρ₂ - CertificateExplicit.ellE F.ρ₂ * F.L₂)

lemma toComputed_codeSum (F : FinalInterval I) (hdGL : EndRowsManifold.DGcubeL)
    (hdGE : EndRowsManifold.DGcubeE) (σ : ℝ) :
    (F.toComputed hdGL hdGE).codeSum σ = F.codeSum σ := rfl

lemma toComputed_tail (F : FinalInterval I) (hdGL : EndRowsManifold.DGcubeL)
    (hdGE : EndRowsManifold.DGcubeE) {σ : ℝ} (hσ : σ ∈ I) :
    (F.toComputed hdGL hdGE).tail σ = F.tail σ := by
  have h1 : (F.toComputed hdGL hdGE).u₁ σ 0 = (RadiusLminus.frame (F.x σ 0 - Lminus.toVec)).1 :=
    (F.u₁_spec hdGL).2.2.2 σ hσ
  have h2 : (F.toComputed hdGL hdGE).s₂ σ 0 = (RadiusEplus.frame (F.x σ F.N - Eplus.toVec)).2 :=
    (F.s₂_spec hdGE).2.2.2 σ hσ
  rw [ComputedInterval.tail, h1, h2]
  rfl

/-- The certified node vector at `σ`, node `j` in its own chart. -/
def nodes (F : FinalInterval I) (σ : ℝ) : ℕ → Fin 6 → ℝ := node F.lc F.x F.ynode σ

/-- The parameter of the next interval at which the previous node vector is taken
(`JoinAndPieces.joinParam`; `sig` of `verify_chain.py`, `join_recheck.py`). -/
def joinParam (F : FinalInterval I) (F' : FinalInterval I') (σ : ℝ) : ℝ :=
  familyV F'.dvec (F.nodes σ F'.mid) - F'.sval

/-- **The reduced join claim** at the parameter `σ` of `F` (`JoinAndPieces.ReducedJoin` with
`SameLayout` written out): the same layout, the previous nodes in the stored boxes of the next
interval, and in its family boxes at `joinParam F F' σ`. -/
structure ReducedJoin (F : FinalInterval I) (F' : FinalInterval I') (σ : ℝ) : Prop where
  hN : F'.N = F.N
  hlc : ∀ j ≤ F.N, F'.lc j = F.lc j
  hdR : ∀ i < F.N, F.lc i = false → F'.dR i = F.dR i
  hT : ∀ i < F.N, F.lc i = true → F'.T i = F.T i
  hmid : (F'.mid : ℕ) = F.mid
  hvhat : F'.vhat = F.vhat
  box : (fun j : Fin (F'.N + 1) => F.nodes σ j) ∈ nodeBox F'.N F'.blo F'.bhi
  fbox : FamBox F'.N F'.xh F'.th F'.t2h F'.rad (F.joinParam F' σ) (F.nodes σ)

lemma ReducedJoin.toComputed {F : FinalInterval I} {F' : FinalInterval I'} {σ : ℝ}
    (h : ReducedJoin F F' σ) (hdGL : EndRowsManifold.DGcubeL) (hdGE : EndRowsManifold.DGcubeE) :
    JoinAndPieces.ReducedJoin (F.toComputed hdGL hdGE) (F'.toComputed hdGL hdGE) σ :=
  ⟨⟨h.hN, h.hlc, h.hdR, h.hT, h.hmid, h.hvhat⟩, h.box, h.fbox⟩

end FinalInterval

/-- **The computed data and claims of one chain** covering the rotation range `[A, B]`, final
form. -/
structure FinalChain (A B : ℝ) where
  K : ℕ
  w : ℕ → ℝ
  hw : ∀ k ≤ K, 0 ≤ w k
  F : ∀ k, k ≤ K → FinalInterval (Icc (-w k) (w k))
  hred : ∀ k (hk : k < K), ∃ σ ∈ Icc (-w k) (w k),
    (F k hk.le).joinParam (F (k + 1) hk) σ ∈ Icc (-w (k + 1)) (w (k + 1)) ∧
      FinalInterval.ReducedJoin (F k hk.le) (F (k + 1) hk) σ
  plo : ℕ → ℝ
  phi : ℕ → ℝ
  henc : ∀ k (hk : k ≤ K), ∀ σ ∈ Icc (-w k) (w k),
    plo k ≤ (F k hk).codeSum σ - (F k hk).tail σ ∧ (F k hk).codeSum σ + (F k hk).tail σ ≤ phi k
  hwin : ∀ k < K, max (phi k) (phi (k + 1)) - min (plo k) (plo (k + 1)) < 2 * Real.pi
  hrange : (phi 0 ≤ A ∧ B ≤ plo K) ∨ (phi K ≤ A ∧ B ≤ plo 0)

/-- The computed chain of a final chain (`hjoin` from `JoinAndPieces.hjoin_of_reduced`). -/
def FinalChain.toComputed {A B : ℝ} (C : FinalChain A B) (hdGL : EndRowsManifold.DGcubeL)
    (hdGE : EndRowsManifold.DGcubeE) : ComputedChain A B where
  K := C.K
  w := C.w
  hw := C.hw
  F := fun k hk => (C.F k hk).toComputed hdGL hdGE
  hjoin := hjoin_of_reduced (fun k hk => (C.F k hk).toComputed hdGL hdGE)
    (fun k hk => (C.F k hk).hB₁) (fun k hk => (C.F k hk).hB₂)
    fun k hk => by
      obtain ⟨σ, hσ, hσ', h⟩ := C.hred k hk
      exact ⟨σ, hσ, hσ', h.toComputed hdGL hdGE⟩
  plo := C.plo
  phi := C.phi
  henc := fun k hk σ hσ => by
    rw [FinalInterval.toComputed_codeSum, FinalInterval.toComputed_tail _ _ _ hσ]
    exact C.henc k hk σ hσ
  hwin := C.hwin
  hrange := C.hrange

/-- **The collinear density theorem for equal masses from Theorem 1.1 of Maderna and Venturelli
and the verifier's computation, final form.** Besides `MVTheorem11` the hypotheses are the two
computed inequalities of `ends_wprime.py` and the six final chains, whose fields are computed
claims (V) and layout data. -/
theorem collinearDensityEqualMasses_of_MV_and_final (hMV : MVBridge.MVTheorem11)
    (hdGL : EndRowsManifold.DGcubeL) (hdGE : EndRowsManifold.DGcubeE)
    (hcomp : ∀ c : Fin 6, FinalChain (CircleCover.chainLo c) (CircleCover.chainHi c)) :
    CollinearDensityEqualMasses :=
  collinearDensityEqualMasses_of_MV_and_computation hMV fun c => (hcomp c).toComputed hdGL hdGE

end

end CollinearScattering.FinalCertificate
