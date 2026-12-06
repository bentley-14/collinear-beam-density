import CollinearScattering.CertificateExplicit
import CollinearScattering.LCFlowContinuity
import CollinearScattering.RotationContinuityChain
import CollinearScattering.DensityFromCitations

/-!
# The collinear density theorem from the two citations and the six certified chains

`collinearDensityEqualMasses_of_citations_and_certificates` has three hypotheses: Theorem 1.1 of
Maderna and Venturelli (`MVBridge.MVTheorem11`), the classical clustering of the shape at total
collision (`ShapeLimit.ClassicalShapeClustering`), and, for each of the six ranges
`[chainLo c, chainHi c]` of `CircleCover`, a term of `ExplicitCertifiedChain`. That structure is
the statement of what the computer must supply; everything else is proved.

## One certified interval: `ExplicitCertifiedInterval I`

`I` is the parameter interval `[-w, w]` of the interval. Fields marked (V) are claims the verifier
computes or checks; fields marked (C) are continuity statements about the verifier's maps
(the Krawczyk solution maps); fields marked (L) are statements about the layout or the meaning
of the code's numbers; (A) is the one analytic bound that the verifier does not compute.

Radii and slopes (one value per interval):
* `ρ₁, ρ₂` with `hρ₁ hR₁ hρ₂ hR₂`: the radii of the balls at `L⁻` and `E⁺`, in `[0, 10⁻⁶]` (V).
* `L₁, L₂` with `hL₁lo hL₁hi hL₂lo hL₂hi`: the cone slopes, in the ranges of
  `CertificateExplicit.admissible_of_certificate_explicit`:
  `(63/100) ellL ρ₁ ≤ L₁ ≤ 1`, `(377/1000) ellE ρ₂ ≤ L₂ ≤ 1` (V).
* `K₁, K₂, hK₁0, hK₂0, hK₁, hK₂`: bounds `|(frame.symm z) 3| ≤ K ‖z‖` of coordinate 3 in the two
  frozen frames, the constants of the tail bound (V, `lean_constants.py`).

Layout (fixed for the interval):
* `N`: the number of segments; `lc i`: node `i` is in the regular (Levi-Civita) chart; `h0`, `hN`:
  the first and last nodes are in the chart of red.py; `T i`: the regularized duration of a regular
  segment (`dts`); `g i`, `kb i`: the reference number and branch integer of the chart change at the
  end of segment `i` (`layout`) (L). All regular segments use the pair matrix `pair23` (the stored
  runs use only pair 23 on regular nodes).

Nodes (functions of the parameter `σ`):
* `x σ i`: the node tuple in reduced coordinates; `ynode σ i`: the regular-chart node values (V:
  the Krawczyk solution).

Segments in the chart of red.py (`lc i = false`):
* `dR i`, `γR σ i`, `hsegR`, `hregR`: duration (the tick, independent of `σ`), the solution piece of
  `fieldVec` from node `i` to node `i + 1`, and freedom from collisions on it (V; the identity of
  red.py's field with `fieldVec` is part of this claim).

Levi-Civita segments (`lc i = true`):
* `y σ i`, `J σ i`, `hLC`: the regularized solution on an open convex `J ⊇ [0, T i]` with
  `ξ ≠ 0`, `E1 ≠ 0` (`BranchInteger.LCFlow`), starting at `ynode σ i` (V).
* `hG0`: the regularized energy `GLC` vanishes at the start (V).
* `hLp`: `L⁺ ≠ 0` along the segment (V; `L⁻ ≠ 0` follows from `E1 ≠ 0`).
* `hxLC`: the Lean nodes at both ends are the chart images `fromLC pair23` of the regularized values
  (V: the Krawczyk equations).
  The Lean solution piece and its physical duration `∫ θ` are then produced by
  `BranchInteger.lc_segment_angle` (`lcPiece`, `segDur`), not assumed.

Ends (functions of `σ`):
* `u₁ s₁ o₁ hbase₁ hx₀`: an orbit of the adapted field at `L⁻` in `RadiusLminus.frame`, staying in
  the ball of radius `ρ₁` in the past, with the base condition, ending at the first node (V).
* `u₂ s₂ o₂ hbase₂ hxN`: the same at `E⁺` in `RadiusEplus.frame`, in the future, from the last
  node (V).
* `hslow`, `hp0`: the slow cone at the last node (V).
* `Λ₁ Λ₂ hnd`: transversality of the linearized boundary value problem with the end cones (V: the
  nonsingularity part of the Krawczyk test), stated along the segments `segPiece`, `segDur`.

The set of the pieces:
* `S K hF M hM hS`: a set containing every piece of every orbit of the interval on which
  `fieldVec` is `K`-Lipschitz and `|z 3| ≤ M` (A: not computed by the verifier; proved in
  `EndToEndAnalytic.lean` for the sets `Clustering.Kset`; needed by `rotation_continuousOn_family`).

The code's angle:
* `code σ i`: the exact value of the angle increment that the code encloses on segment `i`
  (`psi[i]`); `hRR hRL hLL hLR`: its meaning on the four kinds of segment, with the branch checks
  `Re (z conj g) > 0` of `cjarg` and the flow end `y σ i (T i) = ynode σ (i + 1)` inside a regular
  excursion (L and V).

Continuity in the parameter:
* `hxc`: every node `x σ i` is continuous in `σ` on `I` (C: the Krawczyk solution map).
* `hentry`: the regular node at the first segment of each regular excursion is continuous in `σ`
  (C: the Krawczyk solution map in the regular chart).
  The joint continuity of the regularized flows and the continuity of the durations are proved
  (`LCFlowContinuity.hyc_of_flow`, `hdc_of_flow`).

## One chain: `ExplicitCertifiedChain A B`

* `K`, `w`, `hw`, `F`: the intervals `k = 0, …, K` with parameter sets `[-w k, w k]` and their data
  (V).
* `hjoin`: consecutive intervals share an orbit: for some parameters of intervals `k` and `k + 1`
  the two certified connecting orbits agree up to a time shift (V: `verify_chain.py`, "joined to the
  previous one"). The orbit of a certificate (`ExplicitCertifiedInterval.orbit`) is the curve of
  `admissible_of_certificate_explicit`; it is determined by the data (past, pieces, future).
* `plo`, `phi`, `henc`: the printed enclosure of interval `k`:
  `plo k ≤ ∑ code - tail` and `∑ code + tail ≤ phi k` for every parameter (V).
* `hwin`: at each joint the two enclosures fit in a window shorter than `2π` (V, "same branch").
* `hrange`: `[A, B]` lies in `[phi 0, plo K]` or in `[phi K, plo 0]` (V, the range of the chain).

## Results

* `hchain_of_explicit`: a chain over `[A, B]` gives one integer `N` with
  `y - 2πN ∈ closure AdmissibleRotations` for every `y ∈ [A, B]`.
* `collinearDensityEqualMasses_of_citations_and_certificates`: the main theorem.

The proof uses `admissible_of_certificate_explicit` (orbit, admissibility),
`Reduced.rotation_enclosure` (the tail bound), `rotation_continuousOn_family` with `hdc_of_flow`
and `hyc_of_flow` (continuity of the rotation), `piece_mod_of_flow` (the branch integer, the content
of `chain_hmod`), `lc_segment_angle` (the Levi-Civita pieces) and `CertificateRanges.chain_hchain`.
The space of orbits `E` of `chain_range` is taken to be `ℝ` (an orbit is represented by its
rotation), so no topology on orbits and no rotation function `Δ` is needed. `chain_range_of_families`
and `chain_hmod` ask for a family for every `k : ℕ`, also `k > K`; the proof carries out their
argument (the argument of `chain_pieces`, and `piece_mod_of_flow`) for `k ≤ K` only.
-/

set_option maxHeartbeats 400000

namespace CollinearScattering.EndToEnd

open Set Filter MeasureTheory
open scoped NNReal
open CollinearScattering.Reduced CollinearScattering.CertificateChart
  CollinearScattering.BranchInteger

noncomputable section

/-! ## The Levi-Civita pieces -/

/-- The conclusion of `BranchInteger.lc_segment_angle` for the regularized segment `y` on
`[0, T]`: a solution piece of `fieldVec` of length `∫_0^T θ`, from `fromLC (y 0)` to
`fromLC (y T)`, collision free, whose coordinate 3 integrates to `∫ leanIntegrand`. -/
def LCPieceSpec (y : ℝ → Fin 6 → ℝ) (T : ℝ) (γ : ℝ → Fin 6 → ℝ) : Prop :=
  0 ≤ ∫ s in (0 : ℝ)..T, thetaLC (y s) ∧
    Glue.SolOn fieldVec γ (Icc 0 (∫ s in (0 : ℝ)..T, thetaLC (y s))) ∧
    γ 0 = fromLC pair23 (y 0) ∧ γ (∫ s in (0 : ℝ)..T, thetaLC (y s)) = fromLC pair23 (y T) ∧
    (∀ t ∈ Icc 0 (∫ s in (0 : ℝ)..T, thetaLC (y s)), (State.ofVec (γ t)).Regular) ∧
    ∫ t in (0 : ℝ)..(∫ s in (0 : ℝ)..T, thetaLC (y s)), γ t 3
      = ∫ s in (0 : ℝ)..T, leanIntegrand pair23 (y s)

/-- The solution piece of a regularized segment (`lc_segment_angle`; unique by uniqueness of
solutions, chosen here). -/
def lcPiece (y : ℝ → Fin 6 → ℝ) (T : ℝ) : ℝ → Fin 6 → ℝ :=
  Classical.epsilon (LCPieceSpec y T)

/-- The Lean duration of segment `i`: the tick `dR i` on a segment of red.py, the physical time
`∫_0^{T i} θ` on a regular segment. -/
def segDur (lc : ℕ → Bool) (dR : ℕ → ℝ) (y : ℕ → ℝ → Fin 6 → ℝ) (T : ℕ → ℝ) (i : ℕ) : ℝ :=
  if lc i = true then ∫ s in (0 : ℝ)..T i, thetaLC (y i s) else dR i

/-- The Lean solution piece of segment `i`. -/
def segPiece (lc : ℕ → Bool) (γR : ℕ → ℝ → Fin 6 → ℝ) (y : ℕ → ℝ → Fin 6 → ℝ) (T : ℕ → ℝ)
    (i : ℕ) : ℝ → Fin 6 → ℝ :=
  if lc i = true then lcPiece (y i) (T i) else γR i

lemma Lm_ne {z : Fin 6 → ℝ} (h : E1 pair23 z ≠ 0) : Lm z ≠ 0 := by
  rw [pair23_Lm]
  exact mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Reduced.b0_pos.ne')) h

/-! ## One certified interval -/

/-- **The data and the verified properties of one certified interval** with parameter set `I`.
See the header of the file for every field and its source. -/
structure ExplicitCertifiedInterval (I : Set ℝ) where
  -- radii and slopes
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
  -- coordinate 3 in the two frozen frames
  K₁ : ℝ
  K₂ : ℝ
  hK₁0 : 0 ≤ K₁
  hK₂0 : 0 ≤ K₂
  hK₁ : ∀ z, |(RadiusLminus.frame.symm z) 3| ≤ K₁ * ‖z‖
  hK₂ : ∀ z, |(RadiusEplus.frame.symm z) 3| ≤ K₂ * ‖z‖
  -- the layout
  N : ℕ
  lc : ℕ → Bool
  h0 : lc 0 = false
  hN : lc N = false
  T : ℕ → ℝ
  g : ℕ → ℂ
  kb : ℕ → ℤ
  -- the nodes
  x : ℝ → ℕ → Fin 6 → ℝ
  ynode : ℝ → ℕ → Fin 6 → ℝ
  -- segments in the chart of red.py
  dR : ℕ → ℝ
  γR : ℝ → ℕ → ℝ → Fin 6 → ℝ
  hsegR : ∀ σ ∈ I, ∀ i < N, lc i = false →
    0 ≤ dR i ∧ Glue.SolOn fieldVec (γR σ i) (Icc 0 (dR i)) ∧ γR σ i 0 = x σ i ∧
      γR σ i (dR i) = x σ (i + 1)
  hregR : ∀ σ ∈ I, ∀ i < N, lc i = false → ∀ t ∈ Icc 0 (dR i), (State.ofVec (γR σ i t)).Regular
  -- Levi-Civita segments
  y : ℝ → ℕ → ℝ → Fin 6 → ℝ
  J : ℝ → ℕ → Set ℝ
  hLC : ∀ σ ∈ I, ∀ i < N, lc i = true →
    LCFlow pair23 (y σ i) (J σ i) (T i) ∧ y σ i 0 = ynode σ i
  hG0 : ∀ σ ∈ I, ∀ i < N, lc i = true → GLC (y σ i 0) = 0
  hLp : ∀ σ ∈ I, ∀ i < N, lc i = true → ∀ s ∈ J σ i, Lp (y σ i s) ≠ 0
  hxLC : ∀ σ ∈ I, ∀ i < N, lc i = true →
    x σ i = fromLC pair23 (y σ i 0) ∧ x σ (i + 1) = fromLC pair23 (y σ i (T i))
  -- the end at the Lagrange collision point
  u₁ : ℝ → ℝ → RadiusLminus.E3
  s₁ : ℝ → ℝ → RadiusLminus.E3
  o₁ : ∀ σ ∈ I, Cone.BackwardOrbit (adaptedU fieldVec Lminus.toVec RadiusLminus.frame)
    (adaptedS fieldVec Lminus.toVec RadiusLminus.frame)
    (Metric.closedBall (0 : RadiusLminus.E3 × RadiusLminus.E3) ρ₁) (u₁ σ) (s₁ σ) 0
  hbase₁ : ∀ σ ∈ I, ‖u₁ σ 0‖ + CertificateExplicit.ellL ρ₁ * ρ₁ / RadiusLminus.aL ≤ ρ₁
  hx₀ : ∀ σ ∈ I, x σ 0 = Lminus.toVec + RadiusLminus.frame.symm (u₁ σ 0, s₁ σ 0)
  -- the end at the Euler ejection point
  u₂ : ℝ → ℝ → RadiusEplus.E2
  s₂ : ℝ → ℝ → RadiusEplus.E4
  o₂ : ∀ σ ∈ I, Cone.ForwardOrbit (adaptedU fieldVec Eplus.toVec RadiusEplus.frame)
    (adaptedS fieldVec Eplus.toVec RadiusEplus.frame)
    (Metric.closedBall (0 : RadiusEplus.E2 × RadiusEplus.E4) ρ₂) (u₂ σ) (s₂ σ) 0
  hbase₂ : ∀ σ ∈ I, ‖s₂ σ 0‖ + CertificateExplicit.ellE ρ₂ * ρ₂ / RadiusEplus.bE ≤ ρ₂
  hxN : ∀ σ ∈ I, x σ N = Eplus.toVec + RadiusEplus.frame.symm (u₂ σ 0, s₂ σ 0)
  -- the slow cone at the last node
  hslow : ∀ σ ∈ I, ‖CertificateExplicit.πr (s₂ σ 0)‖ ≤ ‖CertificateExplicit.πp (s₂ σ 0)‖
  hp0 : ∀ σ ∈ I, CertificateExplicit.πp (s₂ σ 0) ≠ 0
  -- transversality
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
  -- the set containing the pieces
  S : Set (Fin 6 → ℝ)
  K : ℝ≥0
  hF : LipschitzOnWith K fieldVec S
  M : ℝ
  hM : ∀ z ∈ S, |z 3| ≤ M
  hS : ∀ σ ∈ I, ∀ i < N, ∀ t ∈ Icc 0 (segDur lc dR (y σ) T i),
    segPiece lc (γR σ) (y σ) T i t ∈ S
  -- the code's angle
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
  -- continuity in the parameter (the Krawczyk solution maps)
  hxc : ∀ i ≤ N, ContinuousOn (fun σ => x σ i) I
  hentry : ∀ i < N, lc i = true → (∀ j, i = j + 1 → lc j = false) →
    ContinuousOn (fun σ => ynode σ i) I

namespace ExplicitCertifiedInterval

variable {I : Set ℝ} (F : ExplicitCertifiedInterval I)

/-- The durations of the pieces at the parameter `σ`. -/
def dur (σ : ℝ) (i : ℕ) : ℝ := segDur F.lc F.dR (F.y σ) F.T i

/-- The pieces at the parameter `σ`. -/
def gam (σ : ℝ) (i : ℕ) : ℝ → Fin 6 → ℝ := segPiece F.lc (F.γR σ) (F.y σ) F.T i

/-- The Lean angle increment of segment `i`: `∫_0^{d i} γ i t 3`. -/
def leanInc (σ : ℝ) (i : ℕ) : ℝ := ∫ t in (0 : ℝ)..F.dur σ i, F.gam σ i t 3

/-- The Lean segment sum. -/
def leanSum (σ : ℝ) : ℝ := ∑ i ∈ Finset.range F.N, F.leanInc σ i

/-- The code's angle (the sum of `psi`). -/
def codeSum (σ : ℝ) : ℝ := ∑ i ∈ Finset.range F.N, F.code σ i

/-- The tail bound of `rotation_enclosure` (`tails` of `run_family.py`). -/
def tail (σ : ℝ) : ℝ :=
  F.K₁ * ((1 + F.L₁) * ‖F.u₁ σ 0‖)
      / (RadiusLminus.aL - CertificateExplicit.ellL F.ρ₁ - CertificateExplicit.ellL F.ρ₁ * F.L₁)
    + F.K₂ * ((1 + F.L₂) * ‖F.s₂ σ 0‖)
      / (RadiusEplus.bE - CertificateExplicit.ellE F.ρ₂ - CertificateExplicit.ellE F.ρ₂ * F.L₂)

/-- The conclusion of `admissible_of_certificate_explicit` for the certificate at `σ`. -/
def OrbitSpec (σ : ℝ) (Q : ℝ → Fin 6 → ℝ) : Prop :=
  (∃ ψ : ℝ → ℝ, IsConnecting (fun t => State.ofVec (Q t)) ψ (CertificateRanges.rot Q) ∧
      Transversal (fun t => State.ofVec (Q t)) ∧ SlowApproach (fun t => State.ofVec (Q t))) ∧
    (∀ t ≤ 0, Q t = Lminus.toVec + RadiusLminus.frame.symm (F.u₁ σ t, F.s₁ σ t)) ∧
    (∀ i < F.N, ∀ t ∈ Icc 0 (F.dur σ i),
      Q (∑ j ∈ Finset.range i, F.dur σ j + t) = F.gam σ i t) ∧
    (∀ t, ∑ j ∈ Finset.range F.N, F.dur σ j ≤ t →
      Q t = Eplus.toVec + RadiusEplus.frame.symm (F.u₂ σ (t - ∑ j ∈ Finset.range F.N, F.dur σ j),
        F.s₂ σ (t - ∑ j ∈ Finset.range F.N, F.dur σ j)))

/-- **The connecting orbit of the certificate at `σ`** (the curve of
`admissible_of_certificate_explicit`; it is determined by the past, the pieces and the future). -/
def orbit (σ : ℝ) : ℝ → Fin 6 → ℝ := Classical.epsilon (F.OrbitSpec σ)

variable {F}

lemma dur_red {σ : ℝ} {i : ℕ} (h1 : F.lc i = false) : F.dur σ i = F.dR i := by
  simp [dur, segDur, h1]

lemma gam_red {σ : ℝ} {i : ℕ} (h1 : F.lc i = false) : F.gam σ i = F.γR σ i := by
  simp [gam, segPiece, h1]

lemma dur_lc {σ : ℝ} {i : ℕ} (h1 : F.lc i = true) :
    F.dur σ i = ∫ s in (0 : ℝ)..F.T i, thetaLC (F.y σ i s) := by
  simp [dur, segDur, h1]

lemma gam_lc {σ : ℝ} {i : ℕ} (h1 : F.lc i = true) :
    F.gam σ i = lcPiece (F.y σ i) (F.T i) := by
  simp [gam, segPiece, h1]

lemma lc_spec {σ : ℝ} (hσ : σ ∈ I) {i : ℕ} (hi : i < F.N) (h1 : F.lc i = true) :
    LCPieceSpec (F.y σ i) (F.T i) (lcPiece (F.y σ i) (F.T i)) := by
  obtain ⟨hfl, -⟩ := F.hLC σ hσ i hi h1
  exact Classical.epsilon_spec (p := LCPieceSpec (F.y σ i) (F.T i))
    (lc_segment_angle hfl.isOpen hfl.convex hfl.nonneg hfl.sub hfl.sol (F.hG0 σ hσ i hi h1)
      hfl.xi_ne hfl.E1_ne (F.hLp σ hσ i hi h1) fun s hs => Lm_ne (hfl.E1_ne s hs))

lemma seg {σ : ℝ} (hσ : σ ∈ I) {i : ℕ} (hi : i < F.N) :
    0 ≤ F.dur σ i ∧ Glue.SolOn fieldVec (F.gam σ i) (Icc 0 (F.dur σ i)) ∧
      F.gam σ i 0 = F.x σ i ∧ F.gam σ i (F.dur σ i) = F.x σ (i + 1) := by
  cases h1 : F.lc i
  · rw [dur_red h1, gam_red h1]
    exact F.hsegR σ hσ i hi h1
  · obtain ⟨a, b, c, e, -, -⟩ := lc_spec hσ hi h1
    obtain ⟨hx0, hx1⟩ := F.hxLC σ hσ i hi h1
    rw [dur_lc h1, gam_lc h1]
    exact ⟨a, b, c.trans hx0.symm, e.trans hx1.symm⟩

lemma reg {σ : ℝ} (hσ : σ ∈ I) {i : ℕ} (hi : i < F.N) :
    ∀ t ∈ Icc 0 (F.dur σ i), (State.ofVec (F.gam σ i t)).Regular := by
  cases h1 : F.lc i
  · rw [dur_red h1, gam_red h1]
    exact F.hregR σ hσ i hi h1
  · rw [dur_lc h1, gam_lc h1]
    exact (lc_spec hσ hi h1).2.2.2.2.1

lemma leanInc_red {σ : ℝ} {i : ℕ} (h1 : F.lc i = false) :
    F.leanInc σ i = ∫ t in (0 : ℝ)..F.dR i, F.γR σ i t 3 := by
  rw [leanInc, dur_red h1, gam_red h1]

lemma leanInc_lc {σ : ℝ} (hσ : σ ∈ I) {i : ℕ} (hi : i < F.N) (h1 : F.lc i = true) :
    F.leanInc σ i = ∫ s in (0 : ℝ)..F.T i, leanIntegrand pair23 (F.y σ i s) := by
  rw [leanInc, dur_lc h1, gam_lc h1]
  exact (lc_spec hσ hi h1).2.2.2.2.2

/-- **The orbit exists** (`admissible_of_certificate_explicit`). -/
lemma exists_orbit {σ : ℝ} (hσ : σ ∈ I) : ∃ Q, F.OrbitSpec σ Q := by
  obtain ⟨Q, ψ, h1, h2, h3, h4, h5, h6⟩ :=
    CertificateExplicit.admissible_of_certificate_explicit F.hρ₁ F.hR₁ F.hρ₂ F.hR₂
      F.hL₁lo F.hL₁hi F.hL₂lo F.hL₂hi (F.x σ) (F.dur σ) (F.gam σ) F.N (fun i hi => seg hσ hi)
      (F.o₁ σ hσ) (F.hbase₁ σ hσ) (F.hx₀ σ hσ) (F.o₂ σ hσ) (F.hbase₂ σ hσ) (F.hxN σ hσ)
      (fun i hi => reg hσ hi) (F.hslow σ hσ) (F.hp0 σ hσ) (F.Λ₁ σ) (F.Λ₂ σ) (F.hnd σ hσ)
  exact ⟨Q, ⟨ψ, h1, h2, h3⟩, h4, h5, h6⟩

lemma orbit_spec {σ : ℝ} (hσ : σ ∈ I) : F.OrbitSpec σ (F.orbit σ) :=
  Classical.epsilon_spec (exists_orbit hσ)

/-- The rest-point data, the slopes and the slow cone, from the explicit radii. -/
lemma rest (F : ExplicitCertifiedInterval I) :
    Perron.Hyp RadiusLminus.A RadiusLminus.D
      (fun z => adaptedU fieldVec Lminus.toVec RadiusLminus.frame z - RadiusLminus.A z.1)
      (fun z => adaptedS fieldVec Lminus.toVec RadiusLminus.frame z - RadiusLminus.D z.2)
      RadiusLminus.aL RadiusLminus.bL (CertificateExplicit.ellL F.ρ₁) F.ρ₁ ∧
    (0 < F.L₁ ∧ CertificateExplicit.ellL F.ρ₁
        < (RadiusLminus.bL - CertificateExplicit.ellL F.ρ₁) * F.L₁ ∧
      CertificateExplicit.ellL F.ρ₁ * F.L₁ < RadiusLminus.aL - CertificateExplicit.ellL F.ρ₁) ∧
    Perron.Hyp RadiusEplus.A RadiusEplus.D
      (fun z => adaptedU fieldVec Eplus.toVec RadiusEplus.frame z - RadiusEplus.A z.1)
      (fun z => adaptedS fieldVec Eplus.toVec RadiusEplus.frame z - RadiusEplus.D z.2)
      RadiusEplus.aE RadiusEplus.bE (CertificateExplicit.ellE F.ρ₂) F.ρ₂ ∧
    (0 < F.L₂ ∧ CertificateExplicit.ellE F.ρ₂
        < (RadiusEplus.aE - CertificateExplicit.ellE F.ρ₂) * F.L₂ ∧
      CertificateExplicit.ellE F.ρ₂ * F.L₂ < RadiusEplus.bE - CertificateExplicit.ellE F.ρ₂) :=
  ⟨(RadiusLminus.restData_Lminus_explicit F.hρ₁ F.hR₁).1.hyp,
    CertificateExplicit.slope_Lminus (CertificateExplicit.ellL_pos F.hρ₁)
      (CertificateExplicit.ellL_le F.hR₁) F.hL₁lo F.hL₁hi,
    (RadiusEplus.restData_Eplus_explicit F.hρ₂ F.hR₂).1.hyp,
    CertificateExplicit.slope_Eplus (CertificateExplicit.ellE_pos F.hρ₂)
      (CertificateExplicit.ellE_le F.hR₂) F.hL₂lo F.hL₂hi⟩

/-- **The rotation enclosure** (`Reduced.rotation_enclosure`): the rotation of the orbit at `σ` is
within `tail σ` of the Lean segment sum. -/
lemma enclosure {σ : ℝ} (hσ : σ ∈ I) :
    |CertificateRanges.rot (F.orbit σ) - F.leanSum σ| ≤ F.tail σ := by
  obtain ⟨⟨ψ, hconn, -, -⟩, hpast, hpieces, hfut⟩ := orbit_spec (F := F) hσ
  obtain ⟨h₁, ⟨hL₁, hL₁a, hL₁b⟩, h₂, ⟨hL₂, hL₂a, hL₂b⟩⟩ := F.rest
  exact Reduced.rotation_enclosure h₁ hL₁ hL₁a hL₁b h₂ hL₂ hL₂a hL₂b (F.dur σ) (F.gam σ) F.N
    (fun i hi => (seg hσ hi).1) (F.o₁ σ hσ) (F.hbase₁ σ hσ) (F.o₂ σ hσ) (F.hbase₂ σ hσ)
    (RotationContinuityChain.continuous_of_isSol hconn.sol) hpast hpieces hfut F.hK₁0 F.hK₂0
    F.hK₁ F.hK₂

/-- Coordinate 3 of the orbit is integrable on `ℝ`. -/
lemma integrable_orbit {σ : ℝ} (hσ : σ ∈ I) : Integrable (fun t => F.orbit σ t 3) := by
  obtain ⟨⟨ψ, hconn, -, -⟩, hpast, hpieces, hfut⟩ := orbit_spec (F := F) hσ
  obtain ⟨h₁, ⟨hL₁, hL₁a, hL₁b⟩, h₂, ⟨hL₂, hL₂a, hL₂b⟩⟩ := F.rest
  have hQc := RotationContinuityChain.continuous_of_isSol hconn.sol
  obtain ⟨him, hiT, -⟩ := Reduced.rotation_parts h₁ hL₁ hL₁a hL₁b h₂ hL₂ hL₂a hL₂b (F.dur σ)
    (F.gam σ) F.N (fun i hi => (seg hσ hi).1) (F.o₁ σ hσ) (F.hbase₁ σ hσ) (F.o₂ σ hσ)
    (F.hbase₂ σ hσ) hQc hpast hpieces hfut F.hK₁0 F.hK₂0 F.hK₁ F.hK₂
  have hc : Continuous fun t => F.orbit σ t 3 := (continuous_apply 3).comp hQc
  have hmid : IntegrableOn (fun t => F.orbit σ t 3)
      (Icc 0 (∑ j ∈ Finset.range F.N, F.dur σ j)) := hc.integrableOn_Icc
  rw [← integrableOn_univ]
  refine ((him.union hmid).union hiT).mono_set fun t _ => ?_
  rcases le_or_gt t 0 with h | h
  · exact Or.inl (Or.inl h)
  rcases le_or_gt t (∑ j ∈ Finset.range F.N, F.dur σ j) with h' | h'
  · exact Or.inl (Or.inr ⟨h.le, h'⟩)
  · exact Or.inr h'

/-- The durations are continuous in `σ` (`hdc_of_flow`, `hyc_of_flow`). -/
lemma hLC' :
    ∀ σ ∈ I, ∀ i < F.N, F.lc i = true →
      LCFlow pair23 (F.y σ i) (F.J σ i) (F.T i) ∧ F.y σ i 0 = F.ynode σ i ∧
        F.leanInc σ i = ∫ s in (0 : ℝ)..F.T i, leanIntegrand pair23 (F.y σ i s) :=
  fun σ hσ i hi h1 => ⟨(F.hLC σ hσ i hi h1).1, (F.hLC σ hσ i hi h1).2, leanInc_lc hσ hi h1⟩

lemma hL :
    ∀ σ ∈ I, ∀ i < F.N, F.lc i = true → ∀ s ∈ Icc 0 (F.T i),
      Lp (F.y σ i s) ≠ 0 ∧ Lm (F.y σ i s) ≠ 0 := by
  intro σ hσ i hi h1 s hs
  have hfl := (F.hLC σ hσ i hi h1).1
  exact ⟨F.hLp σ hσ i hi h1 s (hfl.sub hs), Lm_ne (hfl.E1_ne s (hfl.sub hs))⟩

lemma hyc :
    ∀ i < F.N, F.lc i = true →
      ContinuousOn (fun p : ℝ × ℝ => F.y p.1 i p.2) (I ×ˢ Icc 0 (F.T i)) :=
  LCFlowContinuity.hyc_of_flow (pr := fun _ => pair23) (code := F.code) (lean := F.leanInc)
    (ynode := F.ynode) (J := F.J) hLC'
    (fun σ hσ i hi h1 h2 => ⟨(F.hLL σ hσ i hi h1 h2).1, rfl, (F.hLL σ hσ i hi h1 h2).2⟩)
    hL F.hentry

/-- **The rotation of the orbit is continuous in the parameter**
(`rotation_continuousOn_family`). -/
theorem continuousOn_rot (hIne : I.Nonempty) :
    ContinuousOn (fun σ => CertificateRanges.rot (F.orbit σ)) I := by
  obtain ⟨σ₀, hσ₀⟩ := hIne
  obtain ⟨h₁, ⟨hL₁, hL₁a, hL₁b⟩, h₂, ⟨hL₂, hL₂a, hL₂b⟩⟩ := F.rest
  have hT : ∀ i < F.N, F.lc i = true → 0 ≤ F.T i := fun i hi h1 =>
    (F.hLC σ₀ hσ₀ i hi h1).1.nonneg
  have hdc : ∀ i < F.N, ContinuousOn (fun σ => F.dur σ i) I :=
    LCFlowContinuity.hdc_of_flow (fun i _ h1 => ⟨F.dR i, fun σ _ => dur_red h1⟩) hT
      (fun i _ h1 σ _ => dur_lc h1) hyc
  exact RotationContinuityChain.rotation_continuousOn_family h₁ hL₁ hL₁a hL₁b h₂ hL₂ hL₂a hL₂b
    F.N F.hK₁0 F.hK₂0 F.hK₁ F.hK₂ F.hF F.hM I F.x F.dur F.gam F.u₁ F.s₁ F.u₂ F.s₂ F.orbit
    (fun σ hσ i hi => ⟨(seg hσ hi).1, (seg hσ hi).2.1, (seg hσ hi).2.2.1⟩) F.hS F.o₁ F.hbase₁
    F.hx₀ F.o₂ F.hbase₂ F.hxN (fun σ hσ => (orbit_spec hσ).1.choose_spec.1.sol)
    (fun σ hσ => (orbit_spec hσ).2.1) (fun σ hσ => (orbit_spec hσ).2.2.1)
    (fun σ hσ => (orbit_spec hσ).2.2.2) F.hxc hdc

/-- **One branch integer for the interval** (`piece_mod_of_flow`). -/
theorem piece_mod (hI : IsPreconnected I) (hIne : I.Nonempty) :
    ∃ n : ℤ, ∀ σ ∈ I, F.codeSum σ = F.leanSum σ + n * (2 * Real.pi) := by
  refine LCFlowContinuity.piece_mod_of_flow I hI hIne F.N F.lc F.h0 F.hN (fun _ => pair23)
    (fun _ => pairInvolution_pair23) F.g F.kb F.T F.x F.ynode F.y F.J F.code F.leanInc
    (fun σ hσ i hi h1 h2 => (F.hRR σ hσ i hi h1 h2).trans (leanInc_red h1).symm) ?_ hLC'
    (fun σ hσ i hi h1 h2 => ⟨(F.hLL σ hσ i hi h1 h2).1, rfl, (F.hLL σ hσ i hi h1 h2).2⟩)
    F.hLR (fun i hi _ _ => F.hxc (i + 1) hi) hL F.hentry
  intro σ hσ i hi h1 h2
  have hi1 : i + 1 < F.N := by
    rcases Nat.lt_or_ge (i + 1) F.N with h | h
    · exact h
    · have he : i + 1 = F.N := le_antisymm hi h
      rw [he, F.hN] at h2
      exact absurd h2 (by decide)
  obtain ⟨hfl, hy0⟩ := F.hLC σ hσ (i + 1) hi1 h2
  have h0J : (0 : ℝ) ∈ F.J σ (i + 1) := hfl.sub ⟨le_rfl, hfl.nonneg⟩
  obtain ⟨hpos, hcode⟩ := F.hRL σ hσ i hi h1 h2
  refine ⟨?_, ?_, hpos, ?_⟩
  · rw [(F.hxLC σ hσ (i + 1) hi1 h2).1, hy0]
  · rw [← hy0]
    exact hfl.E1_ne 0 h0J
  · rw [hcode, leanInc_red h1]

end ExplicitCertifiedInterval

/-! ## The rotation is invariant under time shifts -/

lemma rot_eq_integral {Q : ℝ → Fin 6 → ℝ} (h : Integrable fun t => Q t 3) :
    CertificateRanges.rot Q = ∫ t, Q t 3 := by
  unfold CertificateRanges.rot
  rw [add_comm, ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi h.integrableOn
    h.integrableOn, Iic_union_Ioi, Measure.restrict_univ]

lemma rot_shift {Q Q' : ℝ → Fin 6 → ℝ} (τ : ℝ) (hQ : Integrable fun t => Q t 3)
    (h : ∀ t, Q (t + τ) = Q' t) : CertificateRanges.rot Q = CertificateRanges.rot Q' := by
  have e : (fun t => Q' t 3) = fun t => (fun s => Q s 3) (t + τ) :=
    funext fun t => by simp only [h]
  have hQ' : Integrable fun t => Q' t 3 := by
    rw [e]; exact hQ.comp_add_right τ
  rw [rot_eq_integral hQ, rot_eq_integral hQ', e]
  exact (integral_add_right_eq_self (fun s => Q s 3) τ).symm

/-! ## One chain -/

/-- **The data and the verified properties of one chain of certified intervals covering the
rotation range `[A, B]`.** See the header of the file for every field and its source. -/
structure ExplicitCertifiedChain (A B : ℝ) where
  K : ℕ
  w : ℕ → ℝ
  hw : ∀ k ≤ K, 0 ≤ w k
  F : ∀ k, k ≤ K → ExplicitCertifiedInterval (Icc (-w k) (w k))
  hjoin : ∀ k (hk : k < K), ∃ σ ∈ Icc (-w k) (w k), ∃ σ' ∈ Icc (-w (k + 1)) (w (k + 1)),
    ∃ τ : ℝ, ∀ t, (F k hk.le).orbit σ (t + τ) = (F (k + 1) hk).orbit σ' t
  plo : ℕ → ℝ
  phi : ℕ → ℝ
  henc : ∀ k (hk : k ≤ K), ∀ σ ∈ Icc (-w k) (w k),
    plo k ≤ (F k hk).codeSum σ - (F k hk).tail σ ∧ (F k hk).codeSum σ + (F k hk).tail σ ≤ phi k
  hwin : ∀ k < K, max (phi k) (phi (k + 1)) - min (plo k) (plo (k + 1)) < 2 * Real.pi
  hrange : (phi 0 ≤ A ∧ B ≤ plo K) ∨ (phi K ≤ A ∧ B ≤ plo 0)

/-- **A certified chain over `[A, B]` gives the statement `hchain` of
`CircleCover.rotationCoverageMod_of_six_ranges` for `[A, B]`.** -/
theorem hchain_of_explicit {A B : ℝ} (C : ExplicitCertifiedChain A B) :
    ∃ N : ℤ, ∀ y ∈ Icc A B, y - N * (2 * Real.pi) ∈ closure Reduced.AdmissibleRotations := by
  classical
  -- the pieces in `E = ℝ`: an orbit is represented by its rotation
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℝ → ℝ, ∀ k (hk : k ≤ C.K) σ,
      φ k σ = CertificateRanges.rot ((C.F k hk).orbit σ) :=
    ⟨fun k σ => if hk : k ≤ C.K then CertificateRanges.rot ((C.F k hk).orbit σ) else 0,
      fun k hk σ => dif_pos hk⟩
  have hne : ∀ k ≤ C.K, (Icc (-C.w k) (C.w k)).Nonempty := fun k hk =>
    ⟨C.w k, by linarith [C.hw k hk], le_rfl⟩
  have hcont : ∀ k ≤ C.K, ContinuousOn (φ k) (Icc (-C.w k) (C.w k)) := fun k hk =>
    ((C.F k hk).continuousOn_rot (hne k hk)).congr fun σ _ => hφ k hk σ
  -- a parameter for each point of a piece
  obtain ⟨sel, hsel⟩ : ∃ sel : ℕ → ℝ → ℝ, ∀ k x, x ∈ φ k '' Icc (-C.w k) (C.w k) →
      sel k x ∈ Icc (-C.w k) (C.w k) ∧ φ k (sel k x) = x := by
    refine ⟨fun k x => if h : ∃ σ, σ ∈ Icc (-C.w k) (C.w k) ∧ φ k σ = x then h.choose else 0,
      fun k x hx => ?_⟩
    have h : ∃ σ, σ ∈ Icc (-C.w k) (C.w k) ∧ φ k σ = x := hx
    simp only [dif_pos h]
    exact h.choose_spec
  -- the Lean sum, the tail and the code's angle as functions on the pieces
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ → ℝ, ∀ k (hk : k ≤ C.K) x,
      S k x = (C.F k hk).leanSum (sel k x) :=
    ⟨fun k x => if hk : k ≤ C.K then (C.F k hk).leanSum (sel k x) else 0,
      fun k hk x => dif_pos hk⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ → ℝ, ∀ k (hk : k ≤ C.K) x,
      T k x = (C.F k hk).tail (sel k x) :=
    ⟨fun k x => if hk : k ≤ C.K then (C.F k hk).tail (sel k x) else 0,
      fun k hk x => dif_pos hk⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ → ℝ, ∀ k (hk : k ≤ C.K) x,
      c k x = (C.F k hk).codeSum (sel k x) :=
    ⟨fun k x => if hk : k ≤ C.K then (C.F k hk).codeSum (sel k x) else 0,
      fun k hk x => dif_pos hk⟩
  refine CertificateRanges.chain_hchain (E := ℝ) C.K (fun k => φ k '' Icc (-C.w k) (C.w k))
    (fun k hk => isPreconnected_Icc.image _ (hcont k hk)) (fun k hk => (hne k hk).image _)
    ?_ id continuousOn_id S T ?_ c ?_ C.plo C.phi ?_ C.hwin A B C.hrange
  · -- the joins
    intro k hk
    obtain ⟨σ, hσ, σ', hσ', τ, hτ⟩ := C.hjoin k hk
    refine ⟨φ k σ, ⟨σ, hσ, rfl⟩, σ', hσ', ?_⟩
    rw [hφ k hk.le σ, hφ (k + 1) hk σ']
    exact (rot_shift τ ((C.F k hk.le).integrable_orbit hσ) hτ).symm
  · -- the certificates
    intro k hk x hx
    obtain ⟨hs, he⟩ := hsel k x hx
    obtain ⟨⟨ψ, hconn, htr, hsl⟩, -⟩ := (C.F k hk).orbit_spec hs
    refine ⟨(C.F k hk).orbit (sel k x), ψ, hconn, htr, hsl, ?_, ?_⟩
    · exact he.symm.trans (hφ k hk _)
    · rw [hS k hk, hT k hk]
      exact (C.F k hk).enclosure hs
  · -- the branch integer
    intro k hk
    obtain ⟨n, hn⟩ := (C.F k hk).piece_mod isPreconnected_Icc (hne k hk)
    exact ⟨n, fun x hx => by rw [hc k hk, hS k hk]; exact hn _ (hsel k x hx).1⟩
  · -- the printed enclosures
    intro k hk x hx
    rw [hc k hk, hT k hk]
    exact C.henc k hk _ (hsel k x hx).1

/-- **The collinear density theorem for equal masses from the two citations and the six certified
chains.** The hypotheses are Theorem 1.1 of Maderna and Venturelli, the classical clustering of
the shape at total collision, and, for each of the six ranges `[chainLo c, chainHi c]` of
`CircleCover`, a chain of explicitly certified intervals covering it. -/
theorem collinearDensityEqualMasses_of_citations_and_certificates
    (hMV : MVBridge.MVTheorem11) (hC : ShapeLimit.ClassicalShapeClustering)
    (hcert : ∀ c : Fin 6,
      ExplicitCertifiedChain (CircleCover.chainLo c) (CircleCover.chainHi c)) :
    CollinearDensityEqualMasses :=
  DensityFromCitations.collinearDensityEqualMasses_of_citations hMV hC
    (CircleCover.rotationCoverageMod_of_six_ranges fun c => hchain_of_explicit (hcert c))

end

end CollinearScattering.EndToEnd
