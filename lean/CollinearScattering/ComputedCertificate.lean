import CollinearScattering.EndToEndAnalytic
import CollinearScattering.EndToEndContinuity
import CollinearScattering.DensityFromMV

/-!
# The density theorem from the theorem of Maderna and Venturelli and the computed chains

`ComputedInterval I` is the part of `EndToEnd.ExplicitCertifiedInterval I` that the interval
verifier computes (V) or that states what the code's numbers mean (L), together with the explicit
compact set of `EndToEndAnalytic.ofKset` and the computational hypotheses of
`EndToEndContinuity.hxc_hentry_of_krawczyk`. Every analytic field (A: frame constants `K₁ K₂`,
the Lipschitz set `S K hF M hM`) and every continuity field (C: `hxc`, `hentry`) of
`ExplicitCertifiedInterval` is discharged in Lean by `ComputedInterval.toExplicit`.

All paths of code below are in `numerics/validated`.

## The fields of `ComputedInterval I` and their tags

Radii and slopes:
* `ρ₁ ρ₂ hρ₁ hR₁ hρ₂ hR₂` (V): the radii at `L⁻` and `E⁺` in `[0, 10⁻⁶]`
  (`lean_radii.py`, `rest_checks`, `rational_ends`; `verify_chain.py`, `ends_for`).
* `L₁ L₂ hL₁lo hL₁hi hL₂lo hL₂hi` (V): the cone slopes in the ranges of
  `admissible_of_certificate_explicit` (`manifolds.py`, `cone_constants`, `slow_cone`;
  `krawczyk.py`, `cone_ends`; `lean_radii.py`, `rest_checks`).

Layout:
* `N lc h0 hN T g kb dR` (L): number of segments, chart of each node, the regularized durations
  `dts`, the reference numbers and branch integers of the chart changes, the ticks of red.py
  (`krawczyk.py`, `layout`, `dropped`, `pair_enclosure`; stored in the run files).

Nodes and segments:
* `x ynode` (V): the node tuples (reduced and regular chart), the Krawczyk solution
  (`krawczyk.py`, `krawczyk`; `family.py`, `krawczyk_fam`).
* `γR hsegR hregR` (V, with the L claim that red.py's field `red.py`/`field`, `rtaylor` is
  `fieldVec`; `numerics/fieldcheck/compare_red_field.py` compares the two): solution pieces of
  `fieldVec` in the chart of red.py, collision free (`red.py`, `rstep_r`; `krawczyk.py`, `seg_box`, `seg_point`).
* `y J hLC hG0 hLp hxLC` (V, with the L claim that `lc.py`/`field_lc`, `from_lc`, `G_lc` are
  `fieldLC`, `fromLC pair23`, `GLC`): the regularized segments, their energy, `L⁺ ≠ 0`, and the
  chart equations at their ends (`lc.py`, `ltaylor`, `gstep_r`; `family.py`, `seg_sig`,
  `lc_clearance`; `krawczyk.py`, `seg_box`).

Ends:
* `u₁ s₁ o₁ hbase₁ hx₀` (V, with L: the code's end rows with the manifold parametrization `Φ`
  describe the Lean local unstable manifold): backward orbit at `L⁻` in the ball of radius `ρ₁`
  (`krawczyk.py`, `end_row_radius`, `end_coordinates`, `frame_coords`; `lean_radii.py`, `check`).
* `u₂ s₂ o₂ hbase₂ hxN` (V, with the same L claim at `E⁺`): forward orbit at `E⁺`.
* `hslow hp0` (V): the slow cone at the last node (`run_family.py`, `slow_ok`).

Transversality:
* `Λ₁ Λ₂ hnd` (V, with L): nonsingularity half of the Krawczyk test (`family.py`,
  `krawczyk_fam`). L claim: a nonzero solution `w` of the Lean hypotheses of `hnd` gives a
  nonzero solution of the code's linear system. The code's system is not literally the
  variational equation of `fieldVec` restricted by `Gvec`: on a regular segment the code fixes
  the regularized duration `T i`, while the Lean equation runs for the physical duration
  `∫ θ`, and the two linearizations differ by multiples of the field `f`. The vector
  `δX_i = w(t_i) + c_i f(x_i)` (in the chart of node `i`, `c_0 = 0`, the `c_i` from the
  regularized time changes, linear in `w`) satisfies every row of the code's system, so its
  nonsingularity forces `w ≡ 0`.

The compact set of the pieces (in place of the fields `S K hF M hM hS`):
* `n δ B` (V): explicit numbers; `hδ : 0 < δ` (V, a rational comparison).
* `hS` (V, with L): every point of every piece lies in `Clustering.Kset n δ B`, i.e.
  `N ≤ n`, `δ ≤ P`, `δ ≤ M`, `x₂² + x₃² + x₄² + x₅² ≤ B`. Computed by `kset.py`, the `KSET=1`
  mode of `verify_chain.py` (output `runs/*.kset.*`): interval evaluation
  of `N`, `P`, `M` and the sum of squares on the step tubes of the integration of `seg_sig`
  (`family.py`) from the hull of the first node of each segment, with the clearance replay of
  `lc_clearance` where the tube does not exclude `ξ = 0`. L claim: on a regular segment the
  Lean piece `lcPiece (y i) (T i)` is `fromLC pair23 ∘ y i ∘ s` with `s` the inverse of the time
  change (uniqueness of solutions on the regular set, the argument of `lc_segment_angle`; proved as
  `JoinAndPieces.hS_of_chart`), so its image is the chart image of the image of `y i`.

The code's angle:
* `code hRR hRL hLL hLR` (L and V): `psi[i]` of the code and its meaning on the four kinds of
  segment, with the branch checks `Re (z conj g) > 0` (`krawczyk.py`, `arg_enclosure`;
  `branch_sheet_check.py`; `family.py`, `seg_sig`).

The verifier's boxes and its system (the inputs of `hxc_hentry_of_krawczyk`):
* `blo bhi` (V): the hulls `xh ± (w |th| + w² |t2h| + rad)` of the family boxes, rounded outward
  (`family.py`, `krawczyk_fam`, `big`; `lean_radii.py`, `hull`). Exception: on the intervals 127
  to 129 of `a_plus`, where `ξ ≠ 0` on the regular segments comes from the clearance replay
  (`family.py`, `lc_clearance`, one cell) and not from `seg_sig`, `blo bhi` are the exact-range
  boxes of the replay: the exact range of `c_j(σ) = xh_j + σ th_j + σ² t2h_j` over `[-w, w]`,
  widened by `rad`. They contain the nodes and lie inside the hull, so `hBR`, `hexR` and `huniq`
  on them follow from the same checks on the hull.
* `xh th t2h rad` (V): the family boxes `xh + σ th + σ² t2h ± rad` (the boxes `c(σ) ± rad` of
  `family.py`, `krawczyk_fam`; `t2h` is half the second derivative along the family, stored as
  `t2h_k`; `run_family.py`, `prepare`, `certify`).
* `mid vhat sval dvec` (L): the middle node, the phase value, the family offset and direction
  (`krawczyk.py`, `v_jet`, `assemble`, `tangent`; `family.py`, `assemble_sig`).
* `hBR hBL` (V): boxes of red nodes collision free, boxes of regular nodes in `UL`
  (`family.py`, `lc_clearance`; interval evaluation in `krawczyk.py`, `assemble`).
* `hexR hexL` (V): from every point of the box of the first node the flow exists for the
  duration and stays in a compact subset of the domain (`full_box_replay.py`, on the hulls;
  `runs/full_box_replay.jsonl`).
* `hin hGR hph hfam` (V): the certified nodes lie in the boxes and solve the energy, phase and
  family equations (`family.py`, `krawczyk_fam`, `G_node`).
* `huniq` (V via L): every zero of the Lean system `EndToEndContinuity.Sys` in the boxes is the
  certified node vector. The code certifies uniqueness of the zero of its own Krawczyk system
  (`family.py`, `krawczyk_fam`); `huniq` follows because a zero of `Sys` is a zero of the code's
  system (L: full flow equations imply the five imposed coordinates; `fromLC q = z` implies
  `to_lc z = q` on the box, the branch being fixed by the reference number; a point of the Lean
  local manifold in the ball of radius `ρ` satisfies the code's end rows with `Φ`).

## `ComputedChain A B`

* `K w hw` (V), `F` (V: one `ComputedInterval` per interval of the chain).
* `hjoin` (V, with L): for each joint, the certified node vector of interval `k` at a parameter
  `σ` (the end `σ = ± w k` in the direction of the chain) lies in the stored boxes of interval
  `k + 1` and is a zero of the shooting system `Sys` of interval `k + 1` at a parameter `σ'` of
  its interval. The code's test (`verify_chain.py`, `main`, block `if prev is not None`; for the
  joins of two chains at the centres of their first intervals, `combine_chains.py`) checks: the
  enclosure `cA ± tight` of the nodes of interval `k` lies in the family box `cB ± rad` of interval
  `k + 1` at the mapped parameter `sig = dvec · cA_mid - sval`, with a slack covering the change
  of `c(σ)` over `|σ' - sig| ≤ srad`, and `|sig| + srad ≤ w (k + 1)` (`sig`, `cA`, `cB` and the
  slack are computed in round-to-nearest; the terms `1e-13 (1 + |cA|)` and `+ 1e-13` in `srad`
  cover the rounding; the joins are rechecked in exact rational arithmetic by `join_recheck.py`). The family equation then
  holds at `σ' = dvec · ξ_mid - sval` by definition. L part: the remaining equations of `Sys`
  (segments, energies, phase, ends) hold because the layout (`dts kind pair mid vhat`) is the same
  for the two intervals and the end conditions of interval `k + 1` hold on its boxes (`inside`
  and `hbase` checks of `krawczyk_fam`). The equality of the two Lean orbits is then proved
  (`ComputedInterval.orbit_eq_of_join`: `huniq` of interval `k + 1` identifies the node vectors,
  and `EndToEndContinuity.orbit_eq_of_x_zero`, uniqueness of solutions, identifies the orbits).
* `plo phi henc` (V, `verify_chain.py`, `main`, `directed_sum`; `run_family.py`, `tails`): the
  printed enclosure; stated with `ComputedInterval.codeSum` and `ComputedInterval.tail`, whose
  frame constants are the Lean constants `K₁ = 11161/5000`, `K₂ = 1`. In the RATIONAL_FRAMES mode
  (the mode of the `runs/*.rat*` files) the code's tail factor is
  `brow' = Σ_j |W'^{-1}_{3j}|` of the frozen rational frame `W'`, rounded up
  (`lean_radii.py`, `rational_ends`), its rate `a - ℓ - ℓ L` has `ℓ` rounded up and `a` rounded
  down, and `uL`, `sE` bound the block norms over the hull, so the code's tail is at least the
  Lean `tail` once `brow'_L ≥ K₁` and `brow'_E ≥ K₂` (about `3.0468 ≥ 2.2322` and `1 ≥ 1`) and
  the constants of `lean_radii.py` are those of the Lean files; both are checked in exact
  rational arithmetic by `tail_constants.py`. So the printed bound implies `henc`.
* `hwin hrange` (V, `verify_chain.py`, `combine_chains.py`).

## List of claims

(a) V claims: all fields above tagged V; each is a finite interval computation on the stored run.

(b) L claims (the Lean objects are what the code computes):
* the field of red.py is `fieldVec`; `field_lc`, `from_lc`, `G_lc`, `theta_lc` of `lc.py` are
  `fieldLC`, `fromLC pair23`, `GLC`, `thetaLC` (inside `hsegR hregR hLC hG0 hxLC`);
* the layout numbers `N lc T g kb dR mid vhat sval dvec` are the run's;
* `code` is the exact value enclosed by `psi[i]` and `hRR hRL hLL hLR` give its meaning;
* the code's end rows describe the Lean local manifolds (inside `o₁ o₂ hx₀ hxN`);
* the code's linearized system is the Lean variational system (inside `hnd`);
* a zero of `Sys` is a zero of the code's Krawczyk system (giving `huniq`);
* at each joint the node vector of interval `k` satisfies the equations of `Sys` of interval
  `k + 1` other than the box and the family equation (inside `hjoin`);
* on a regular segment `lcPiece (y i) (T i)` is the chart image of the regularized solution
  (inside `hS`).

(c) No A or C hypothesis remains: `K₁ K₂ hK₁0 hK₂0 hK₁ hK₂ S K hF M hM` are proved in
`EndToEndAnalytic` (`ofKset`), and `hxc hentry` in `EndToEndContinuity`
(`hxc_hentry_of_krawczyk`). Fields whose truth rests on the existence of exact solutions
(`hsegR`, `hLC`, `o₁`, `o₂`, `hexR`, `hexL`) are tagged V: a validated integrator (resp. the cone
construction) certifies existence of the exact solution in the enclosure; this is the standard
meaning of a computer-assisted proof.

`hS` is computed by `kset.py` (`KSET=1`) for all 1278 intervals (`runs/kset_summary.out`).
-/

namespace CollinearScattering.ComputedCertificate

open Set
open scoped NNReal
open CollinearScattering.Reduced CollinearScattering.CertificateChart
  CollinearScattering.BranchInteger CollinearScattering.EndToEnd
  CollinearScattering.EndToEndContinuity

noncomputable section

/-- **The computed data and claims of one certified interval** with parameter set `I`. Only
fields of kind V (computed by the verifier) or L (meaning of the code's numbers); see the header
of the file for every field, its tag and its source. -/
structure ComputedInterval (I : Set ℝ) where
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
  -- the layout (L)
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
  -- segments in the chart of red.py (V, L)
  dR : ℕ → ℝ
  γR : ℝ → ℕ → ℝ → Fin 6 → ℝ
  hsegR : ∀ σ ∈ I, ∀ i < N, lc i = false →
    0 ≤ dR i ∧ Glue.SolOn fieldVec (γR σ i) (Icc 0 (dR i)) ∧ γR σ i 0 = x σ i ∧
      γR σ i (dR i) = x σ (i + 1)
  hregR : ∀ σ ∈ I, ∀ i < N, lc i = false → ∀ t ∈ Icc 0 (dR i), (State.ofVec (γR σ i t)).Regular
  -- Levi-Civita segments (V, L)
  y : ℝ → ℕ → ℝ → Fin 6 → ℝ
  J : ℝ → ℕ → Set ℝ
  hLC : ∀ σ ∈ I, ∀ i < N, lc i = true →
    LCFlow pair23 (y σ i) (J σ i) (T i) ∧ y σ i 0 = ynode σ i
  hG0 : ∀ σ ∈ I, ∀ i < N, lc i = true → GLC (y σ i 0) = 0
  hLp : ∀ σ ∈ I, ∀ i < N, lc i = true → ∀ s ∈ J σ i, Lp (y σ i s) ≠ 0
  hxLC : ∀ σ ∈ I, ∀ i < N, lc i = true →
    x σ i = fromLC pair23 (y σ i 0) ∧ x σ (i + 1) = fromLC pair23 (y σ i (T i))
  -- the end at the Lagrange collision point (V, L)
  u₁ : ℝ → ℝ → RadiusLminus.E3
  s₁ : ℝ → ℝ → RadiusLminus.E3
  o₁ : ∀ σ ∈ I, Cone.BackwardOrbit (adaptedU fieldVec Lminus.toVec RadiusLminus.frame)
    (adaptedS fieldVec Lminus.toVec RadiusLminus.frame)
    (Metric.closedBall (0 : RadiusLminus.E3 × RadiusLminus.E3) ρ₁) (u₁ σ) (s₁ σ) 0
  hbase₁ : ∀ σ ∈ I, ‖u₁ σ 0‖ + CertificateExplicit.ellL ρ₁ * ρ₁ / RadiusLminus.aL ≤ ρ₁
  hx₀ : ∀ σ ∈ I, x σ 0 = Lminus.toVec + RadiusLminus.frame.symm (u₁ σ 0, s₁ σ 0)
  -- the end at the Euler ejection point (V, L)
  u₂ : ℝ → ℝ → RadiusEplus.E2
  s₂ : ℝ → ℝ → RadiusEplus.E4
  o₂ : ∀ σ ∈ I, Cone.ForwardOrbit (adaptedU fieldVec Eplus.toVec RadiusEplus.frame)
    (adaptedS fieldVec Eplus.toVec RadiusEplus.frame)
    (Metric.closedBall (0 : RadiusEplus.E2 × RadiusEplus.E4) ρ₂) (u₂ σ) (s₂ σ) 0
  hbase₂ : ∀ σ ∈ I, ‖s₂ σ 0‖ + CertificateExplicit.ellE ρ₂ * ρ₂ / RadiusEplus.bE ≤ ρ₂
  hxN : ∀ σ ∈ I, x σ N = Eplus.toVec + RadiusEplus.frame.symm (u₂ σ 0, s₂ σ 0)
  -- the slow cone at the last node (V)
  hslow : ∀ σ ∈ I, ‖CertificateExplicit.πr (s₂ σ 0)‖ ≤ ‖CertificateExplicit.πp (s₂ σ 0)‖
  hp0 : ∀ σ ∈ I, CertificateExplicit.πp (s₂ σ 0) ≠ 0
  -- transversality (V, L)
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
  -- the compact set of the pieces (V)
  n : ℝ
  δ : ℝ
  B : ℝ
  hδ : 0 < δ
  hS : ∀ σ ∈ I, ∀ i < N, ∀ t ∈ Icc 0 (segDur lc dR (y σ) T i),
    segPiece lc (γR σ) (y σ) T i t ∈ Clustering.Kset n δ B
  -- the code's angle (L, V)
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
  -- the verifier's boxes and the data of its system (V, L)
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
  -- the uniqueness half of the Krawczyk test (V via L)
  huniq : ∀ σ ∈ I, ∀ ξ ∈ nodeBox N blo bhi,
    Sys N lc dR T ρ₁ ρ₂ xh th t2h rad mid vhat sval dvec σ ξ →
      ξ = fun j : Fin (N + 1) => node lc x ynode σ j

namespace ComputedInterval

variable {I : Set ℝ}

/-- The continuity fields, from the Krawczyk test (`hxc_hentry_of_krawczyk`). -/
theorem hxc_hentry (F : ComputedInterval I) :
    (∀ i ≤ F.N, ContinuousOn (fun σ => F.x σ i) I) ∧
      (∀ i < F.N, F.lc i = true → (∀ j, i = j + 1 → F.lc j = false) →
        ContinuousOn (fun σ => F.ynode σ i) I) :=
  hxc_hentry_of_krawczyk F.h0 F.hN F.hsegR F.hregR F.hLC F.hG0 F.hLp F.hxLC
    (fun σ hσ i hi h1 h2 => (F.hLL σ hσ i hi h1 h2).1) F.hρ₁ F.hR₁ F.hL₁lo F.hL₁hi F.o₁
    F.hbase₁ F.hx₀ F.hρ₂ F.hR₂ F.hL₂lo F.hL₂hi F.o₂ F.hbase₂ F.hxN F.hBR F.hBL F.hexR F.hexL
    F.hin F.hGR F.hph F.hfam F.huniq

/-- **The explicit certified interval of the computation**: frame bounds and Lipschitz set from
`EndToEndAnalytic.ofKset`, continuity from `hxc_hentry_of_krawczyk`. -/
def toExplicit (F : ComputedInterval I) : ExplicitCertifiedInterval I :=
  EndToEndAnalytic.ofKset F.ρ₁ F.ρ₂ F.L₁ F.L₂ F.hρ₁ F.hR₁ F.hρ₂ F.hR₂ F.hL₁lo F.hL₁hi F.hL₂lo
    F.hL₂hi F.N F.lc F.h0 F.hN F.T F.g F.kb F.x F.ynode F.dR F.γR F.hsegR F.hregR F.y F.J F.hLC
    F.hG0 F.hLp F.hxLC F.u₁ F.s₁ F.o₁ F.hbase₁ F.hx₀ F.u₂ F.s₂ F.o₂ F.hbase₂ F.hxN F.hslow F.hp0
    F.Λ₁ F.Λ₂ F.hnd F.n F.δ F.B F.hδ F.hS F.code F.hRR F.hRL F.hLL F.hLR F.hxc_hentry.1
    F.hxc_hentry.2

/-- The code's angle (the sum of `psi`). -/
def codeSum (F : ComputedInterval I) (σ : ℝ) : ℝ := ∑ i ∈ Finset.range F.N, F.code σ i

/-- The tail bound with the Lean frame constants `K₁ = 11161/5000`, `K₂ = 1`. -/
def tail (F : ComputedInterval I) (σ : ℝ) : ℝ :=
  EndToEndAnalytic.K₁ * ((1 + F.L₁) * ‖F.u₁ σ 0‖)
      / (RadiusLminus.aL - CertificateExplicit.ellL F.ρ₁ - CertificateExplicit.ellL F.ρ₁ * F.L₁)
    + EndToEndAnalytic.K₂ * ((1 + F.L₂) * ‖F.s₂ σ 0‖)
      / (RadiusEplus.bE - CertificateExplicit.ellE F.ρ₂ - CertificateExplicit.ellE F.ρ₂ * F.L₂)

lemma toExplicit_codeSum (F : ComputedInterval I) (σ : ℝ) :
    F.toExplicit.codeSum σ = F.codeSum σ := rfl

lemma toExplicit_tail (F : ComputedInterval I) (σ : ℝ) :
    F.toExplicit.tail σ = F.tail σ := rfl

/-- The certified node vector at `σ`, node `j` in its own chart. -/
def nodes (F : ComputedInterval I) (σ : ℝ) : ℕ → Fin 6 → ℝ := node F.lc F.x F.ynode σ

/-- The shooting system `EndToEndContinuity.Sys` of the interval at the parameter `σ`. -/
def sys (F : ComputedInterval I) (σ : ℝ) (ξ : Fin (F.N + 1) → Fin 6 → ℝ) : Prop :=
  Sys F.N F.lc F.dR F.T F.ρ₁ F.ρ₂ F.xh F.th F.t2h F.rad F.mid F.vhat F.sval F.dvec σ ξ

/-- **The join of two certificates gives one orbit.** If the certified node vector of `F` at `σ`
lies in the boxes of `F'` and is a zero of the system of `F'` at `σ'` (the computed join claim),
then the two chosen orbits are equal: `huniq` of `F'` identifies the node vectors, so the first
nodes agree, and `orbit_eq_of_x_zero` (uniqueness of solutions) identifies the orbits. -/
theorem orbit_eq_of_join {I' : Set ℝ} (F : ComputedInterval I) (F' : ComputedInterval I')
    {σ σ' : ℝ} (hσ : σ ∈ I) (hσ' : σ' ∈ I')
    (hbox : (fun j : Fin (F'.N + 1) => F.nodes σ j) ∈ nodeBox F'.N F'.blo F'.bhi)
    (hsys : F'.sys σ' fun j => F.nodes σ j) :
    F.toExplicit.orbit σ = F'.toExplicit.orbit σ' := by
  have he := congrFun (F'.huniq σ' hσ' _ hbox hsys) 0
  simp only [nodes, Fin.val_zero, node, F.h0, F'.h0] at he
  exact orbit_eq_of_x_zero F.toExplicit F'.toExplicit hσ hσ' he

end ComputedInterval

/-- **The computed data and claims of one chain** covering the rotation range `[A, B]`. -/
structure ComputedChain (A B : ℝ) where
  K : ℕ
  w : ℕ → ℝ
  hw : ∀ k ≤ K, 0 ≤ w k
  F : ∀ k, k ≤ K → ComputedInterval (Icc (-w k) (w k))
  hjoin : ∀ k (hk : k < K), ∃ σ ∈ Icc (-w k) (w k), ∃ σ' ∈ Icc (-w (k + 1)) (w (k + 1)),
    (fun j : Fin ((F (k + 1) hk).N + 1) => (F k hk.le).nodes σ j) ∈
        nodeBox (F (k + 1) hk).N (F (k + 1) hk).blo (F (k + 1) hk).bhi ∧
      (F (k + 1) hk).sys σ' fun j => (F k hk.le).nodes σ j
  plo : ℕ → ℝ
  phi : ℕ → ℝ
  henc : ∀ k (hk : k ≤ K), ∀ σ ∈ Icc (-w k) (w k),
    plo k ≤ (F k hk).codeSum σ - (F k hk).tail σ ∧ (F k hk).codeSum σ + (F k hk).tail σ ≤ phi k
  hwin : ∀ k < K, max (phi k) (phi (k + 1)) - min (plo k) (plo (k + 1)) < 2 * Real.pi
  hrange : (phi 0 ≤ A ∧ B ≤ plo K) ∨ (phi K ≤ A ∧ B ≤ plo 0)

/-- The explicit certified chain of a computed chain. -/
def ComputedChain.toExplicit {A B : ℝ} (C : ComputedChain A B) : ExplicitCertifiedChain A B where
  K := C.K
  w := C.w
  hw := C.hw
  F := fun k hk => (C.F k hk).toExplicit
  hjoin := fun k hk => by
    obtain ⟨σ, hσ, σ', hσ', hbox, hsys⟩ := C.hjoin k hk
    refine ⟨σ, hσ, σ', hσ', 0, fun t => ?_⟩
    rw [add_zero]
    exact congrFun (ComputedInterval.orbit_eq_of_join _ _ hσ hσ' hbox hsys) t
  plo := C.plo
  phi := C.phi
  henc := C.henc
  hwin := C.hwin
  hrange := C.hrange

/-- **The collinear density theorem for equal masses from Theorem 1.1 of Maderna and Venturelli
and the verifier's computation.** The only hypotheses besides `MVTheorem11` are the six computed
chains, whose fields are computed claims (V) and code-correspondence claims (L). -/
theorem collinearDensityEqualMasses_of_MV_and_computation (hMV : MVBridge.MVTheorem11)
    (hcomp : ∀ c : Fin 6, ComputedChain (CircleCover.chainLo c) (CircleCover.chainHi c)) :
    CollinearDensityEqualMasses :=
  DensityFromMV.collinearDensityEqualMasses_of_MV_and_certificates hMV
    fun c => (hcomp c).toExplicit

end

end CollinearScattering.ComputedCertificate
