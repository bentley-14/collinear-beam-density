import CollinearScattering.EllSharp
import CollinearScattering.TransitDefect

/-!
# The two passages in the form of the matching scheme

Glue between the boundary value problems in the boxes at `Eplus` and `Lminus`
(`PassageMaps.passU`, `PassageMaps.passS`, `ConnectingData.Box`) and the fields of
`MatchingScheme.Scheme`.

* (P1) `orbit_of_passage`, `passage_of_orbit`, `passage_orbit`: a passage in adapted coordinates
  is a solution of `y' = F y` and conversely.
* (P2) The passage at `Eplus`. The bending pair `bendP` of the state with adapted coordinates
  `(u, s)` is `bendE s = s 0 - i s 1` (`bendP_ptE`). Rates: `ν = vE / 4`, `ω = RestMargins.omega`
  (`EulerBendingError.lam = ν - i ω`), angular momentum rate `vE / 2 = 2 ν`, box rates
  `a = vE`, `b = vE / 4`.
  `bend_exit_E`, `ell_exit_E`, `long_exit_E`, `entr_unstable_E`, the continuity lemmas,
  `bendE_lip`, `bendE_inj`, `ell_lip_E`, `stable_eq_of_data`.
* (P3) The passage at `Lminus` (`a = √6 / 2`, `b = LagrangeFrame.bL`): `lagrange_exit`,
  `lagrange_entrance`, `continuousOn_lagrange_exit`.
* (P4) The composite entrance data at `Eplus`: `composite_entrance`, `composite_z0_near`,
  `composite_transversal`.
-/

namespace CollinearScattering.PassageData

open Set Filter Topology Metric
open CollinearScattering.Reduced CollinearScattering.ConnectingData CollinearScattering.PassageBVP
open CollinearScattering.Reduced.EulerBendingNative

noncomputable section

/-! ## (P1) Passages and solutions of the field -/

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- **(P1) From the adapted equations to the field.** A solution `(u, s)` of the passage equations
on `[0, T]` gives the solution `t ↦ p + W⁻¹ (u t, s t)` of `y' = F y`, with coordinates
`(u t, s t)`. -/
theorem orbit_of_passage {F : E → E} {p : E} {W : E ≃L[ℝ] X × Y} {A : X →L[ℝ] X}
    {D : Y →L[ℝ] Y} {T : ℝ} {u : ℝ → X} {s : ℝ → Y}
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (A (u t) + (adaptedU F p W (u t, s t) - A (u t, s t).1)) t)
    (hs : ∀ t ∈ Icc 0 T, HasDerivAt s (D (s t) + (adaptedS F p W (u t, s t) - D (u t, s t).2)) t) :
    ∀ t ∈ Icc 0 T, HasDerivAt (fun τ => p + W.symm (u τ, s τ)) (F (p + W.symm (u t, s t))) t ∧
      W (p + W.symm (u t, s t) - p) = (u t, s t) := by
  intro t ht
  refine ⟨?_, by rw [add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply]⟩
  have e1 : A (u t) + (adaptedU F p W (u t, s t) - A (u t, s t).1) = adaptedU F p W (u t, s t) :=
    add_sub_cancel _ _
  have e2 : D (s t) + (adaptedS F p W (u t, s t) - D (u t, s t).2) = adaptedS F p W (u t, s t) :=
    add_sub_cancel _ _
  have h1 := hu t ht
  have h2 := hs t ht
  rw [e1] at h1
  rw [e2] at h2
  have hz : HasDerivAt (fun τ => (u τ, s τ))
      (adaptedU F p W (u t, s t), adaptedS F p W (u t, s t)) t := h1.prodMk h2
  have h3 := ((W.symm : X × Y →L[ℝ] E).hasFDerivAt.comp_hasDerivAt t hz).const_add p
  convert h3 using 1
  all_goals try rfl
  show F (p + W.symm (u t, s t)) = W.symm (W (F (p + W.symm (u t, s t))))
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- **(P1) From the field to the adapted equations.** A solution of `y' = F y` on `[0, T]`, read
in the coordinates `W (y - p)`, solves the passage equations (any reference blocks `A`, `D`). -/
theorem passage_of_orbit {F : E → E} {p : E} (W : E ≃L[ℝ] X × Y) (A : X →L[ℝ] X)
    (D : Y →L[ℝ] Y) {T : ℝ} {y : ℝ → E} (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (F (y t)) t) :
    (∀ t ∈ Icc 0 T, HasDerivAt (fun τ => (W (y τ - p)).1)
      (A (W (y t - p)).1 + (adaptedU F p W ((W (y t - p)).1, (W (y t - p)).2)
        - A ((W (y t - p)).1, (W (y t - p)).2).1)) t) ∧
    (∀ t ∈ Icc 0 T, HasDerivAt (fun τ => (W (y τ - p)).2)
      (D (W (y t - p)).2 + (adaptedS F p W ((W (y t - p)).1, (W (y t - p)).2)
        - D ((W (y t - p)).1, (W (y t - p)).2).2)) t) :=
  ⟨fun t ht => (adapted_orbit W A D (hy t ht)).1, fun t ht => (adapted_orbit W A D (hy t ht)).2⟩

variable [CompleteSpace X] [CompleteSpace Y]
  {F : E → E} {p : E} {W : E ≃L[ℝ] X × Y} {A : X →L[ℝ] X} {D : Y →L[ℝ] Y}
  {a b ℓ L ρ : ℝ} {Φ : X → Y} {Ψ : Y → X}

/-- **(P1) The orbit of the boundary value problem.** For admissible data the passage of
`passage_spec` is a solution `y` of `y' = F y` on `[0, T]` in the box, from the entrance state
`p + W⁻¹ (passU, s₀)` to the exit state `p + W⁻¹ (u₁, passS)`. -/
theorem passage_orbit (hB : ConnectingData.Box F p W A D a b ℓ L ρ Φ Ψ) {T : ℝ} (hT : 0 ≤ T)
    {s₀ : Y} {u₁ : X} (hs₀ : ‖s₀‖ + ℓ * ρ / b ≤ ρ) (hu₁ : ‖u₁‖ + ℓ * ρ / a ≤ ρ) :
    ∃ y : ℝ → E, (∀ t ∈ Icc 0 T, HasDerivAt y (F (y t)) t) ∧
      (∀ t ∈ Icc 0 T, W (y t - p) ∈ closedBall (0 : X × Y) ρ) ∧
      y 0 = p + W.symm (passU A D (fun z => adaptedU F p W z - A z.1)
        (fun z => adaptedS F p W z - D z.2) ρ T s₀ u₁, s₀) ∧
      y T = p + W.symm (u₁, passS A D (fun z => adaptedU F p W z - A z.1)
        (fun z => adaptedS F p W z - D z.2) ρ T s₀ u₁) := by
  obtain ⟨u, s, hu, hs, hm, h0, hT1, eU, eS⟩ := passage_spec hB.hyp hT hs₀ hu₁
  have H := orbit_of_passage (F := F) (p := p) (W := W) (A := A) (D := D) (u := u) (s := s) hu hs
  refine ⟨fun τ => p + W.symm (u τ, s τ), fun t ht => (H t ht).1, fun t ht => ?_, ?_, ?_⟩
  · rw [(H t ht).2]
    exact hm t ht
  · show p + W.symm (u 0, s 0) = _
    rw [eU, h0]
  · show p + W.symm (u T, s T) = _
    rw [eS, hT1]

/-- **The exit of the boundary value problem is near the unstable graph**, in passage-map form. -/
theorem passS_near_graph (hB : ConnectingData.Box F p W A D a b ℓ L ρ Φ Ψ) {T : ℝ} (hT : 0 ≤ T)
    {s₀ : Y} {u₁ : X} (hs₀ : ‖s₀‖ + ℓ * ρ / b ≤ ρ) (hu₁ : ‖u₁‖ + ℓ * ρ / a ≤ ρ) :
    ‖passS A D (fun z => adaptedU F p W z - A z.1) (fun z => adaptedS F p W z - D z.2) ρ T s₀ u₁
      - Φ u₁‖ ≤ 2 * ρ * Real.exp (-(b - 2 * ℓ) * T) := by
  obtain ⟨u, s, hu, hs, hm, h0, hT1, eU, eS⟩ := passage_spec hB.hyp hT hs₀ hu₁
  have h := hB.exit_near_graph hT hu hs hm (by rw [hT1]; exact hu₁)
  rw [eS, ← hT1]
  exact h

/-- **The entrance of the boundary value problem is near the stable graph**, in passage-map
form. -/
theorem passU_near_graph (hB : ConnectingData.Box F p W A D a b ℓ L ρ Φ Ψ) {T : ℝ} (hT : 0 ≤ T)
    {s₀ : Y} {u₁ : X} (hs₀ : ‖s₀‖ + ℓ * ρ / b ≤ ρ) (hu₁ : ‖u₁‖ + ℓ * ρ / a ≤ ρ) :
    ‖passU A D (fun z => adaptedU F p W z - A z.1) (fun z => adaptedS F p W z - D z.2) ρ T s₀ u₁
      - Ψ s₀‖ ≤ 2 * ρ * Real.exp (-(a - 2 * ℓ) * T) := by
  obtain ⟨u, s, hu, hs, hm, h0, hT1, eU, eS⟩ := passage_spec hB.hyp hT hs₀ hu₁
  have h := hB.entrance_near_graph hT hu hs hm (by rw [h0]; exact hs₀)
  rw [eU, ← h0]
  exact h

/-- **Continuity of the exit value along continuous data** with values in the admissible set. -/
theorem continuousOn_passS_comp (hB : ConnectingData.Box F p W A D a b ℓ L ρ Φ Ψ)
    {V : Type*} [TopologicalSpace V] {S : Set V} {Tf : V → ℝ} {sf : V → Y} {uf : V → X}
    (hT : ContinuousOn Tf S) (hs : ContinuousOn sf S) (hu : ContinuousOn uf S)
    (hadm : ∀ v ∈ S, 0 ≤ Tf v ∧ ‖sf v‖ + ℓ * ρ / b ≤ ρ ∧ ‖uf v‖ + ℓ * ρ / a ≤ ρ) :
    ContinuousOn (fun v => passS A D (fun z => adaptedU F p W z - A z.1)
      (fun z => adaptedS F p W z - D z.2) ρ (Tf v) (sf v) (uf v)) S :=
  (continuousOn_passS hB.hyp hB.gap4).comp (hT.prodMk (hs.prodMk hu)) (fun v hv => hadm v hv)

/-- **Continuity of the entrance value along continuous data** with values in the admissible
set. -/
theorem continuousOn_passU_comp (hB : ConnectingData.Box F p W A D a b ℓ L ρ Φ Ψ)
    {V : Type*} [TopologicalSpace V] {S : Set V} {Tf : V → ℝ} {sf : V → Y} {uf : V → X}
    (hT : ContinuousOn Tf S) (hs : ContinuousOn sf S) (hu : ContinuousOn uf S)
    (hadm : ∀ v ∈ S, 0 ≤ Tf v ∧ ‖sf v‖ + ℓ * ρ / b ≤ ρ ∧ ‖uf v‖ + ℓ * ρ / a ≤ ρ) :
    ContinuousOn (fun v => passU A D (fun z => adaptedU F p W z - A z.1)
      (fun z => adaptedS F p W z - D z.2) ρ (Tf v) (sf v) (uf v)) S :=
  (continuousOn_passU hB.hyp hB.gap4).comp (hT.prodMk (hs.prodMk hu)) (fun v hv => hadm v hv)

end Generic

/-! ## (P2) The passage at the Euler ejection point -/

/-- The remainder of the unstable equation at `Eplus`. -/
local notation "NuE" => (fun z : EulerFrame.E2 × EulerFrame.E4 =>
  adaptedU fieldVec Eplus.toVec EulerFrame.frame z - EulerFrame.A (Prod.fst z))
/-- The remainder of the stable equation at `Eplus`. -/
local notation "NsE" => (fun z : EulerFrame.E2 × EulerFrame.E4 =>
  adaptedS fieldVec Eplus.toVec EulerFrame.frame z - EulerFrame.D (Prod.snd z))

/-- The point of `ℝ⁶` with adapted coordinates `z` at `Eplus`. -/
def ptE (z : EulerFrame.E2 × EulerFrame.E4) : Fin 6 → ℝ := Eplus.toVec + EulerFrame.frame.symm z

lemma ptE_0 (z : EulerFrame.E2 × EulerFrame.E4) : ptE z 0 = z.1 1 + z.2 3 := by
  have h : ptE z 0 = 0 + (z.1 1 + z.2 3) := rfl
  rw [h, zero_add]

lemma ptE_1 (z : EulerFrame.E2 × EulerFrame.E4) : ptE z 1 = z.2 0 := by
  have h : ptE z 1 = 0 + z.2 0 := rfl
  rw [h, zero_add]

lemma ptE_2 (z : EulerFrame.E2 × EulerFrame.E4) : ptE z 2 = vE + z.1 0 := rfl

lemma ptE_3 (z : EulerFrame.E2 × EulerFrame.E4) : ptE z 3 = z.2 2 := by
  have h : ptE z 3 = 0 + z.2 2 := rfl
  rw [h, zero_add]

lemma ptE_4 (z : EulerFrame.E2 × EulerFrame.E4) :
    ptE z 4 = (vE + EulerFrame.lamP) * z.1 1 + (vE + EulerFrame.lamM) * z.2 3 := by
  have h : ptE z 4 = 0 + ((vE + EulerFrame.lamP) * z.1 1 + (vE + EulerFrame.lamM) * z.2 3) := rfl
  rw [h, zero_add]

lemma ptE_5 (z : EulerFrame.E2 × EulerFrame.E4) :
    ptE z 5 = RestMargins.omega * z.2 1 + 3 * vE / 4 * z.2 0 := by
  have h : ptE z 5 = 0 + (RestMargins.omega * z.2 1 + 3 * vE / 4 * z.2 0) := rfl
  rw [h, zero_add]

lemma frame_ptE (z : EulerFrame.E2 × EulerFrame.E4) : EulerFrame.frame (ptE z - Eplus.toVec) = z := by
  rw [ptE, add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply]

/-- The bending coordinate of the stable coordinates at `Eplus`: `B(s) = s 0 - i s 1`. -/
def bendE (s : EulerFrame.E4) : ℂ := (s 0 : ℂ) - (s 1 : ℂ) * Complex.I

lemma bendE_re (s : EulerFrame.E4) : (bendE s).re = s 0 := by simp [bendE]
lemma bendE_im (s : EulerFrame.E4) : (bendE s).im = -s 1 := by simp [bendE]

/-- **(P2) The bending pair at a point of the box depends only on the stable coordinates
`0, 1`**: `bendP (Eplus + W⁻¹ (u, s)) = s 0 - i s 1`. -/
theorem bendP_ptE (z : EulerFrame.E2 × EulerFrame.E4) :
    bendP (State.ofVec (ptE z)) = bendE z.2 := by
  rw [bendP_eq]
  have h1 : (State.ofVec (ptE z)).y = z.2 0 := ptE_1 z
  have h5 : (State.ofVec (ptE z)).d = RestMargins.omega * z.2 1 + 3 * vE / 4 * z.2 0 := ptE_5 z
  rw [h1, h5]
  have hω := RestMargins.omega_pos.ne'
  apply Complex.ext
  · rw [bendE_re]
    rfl
  · rw [bendE_im]
    show (-(RestMargins.omega * z.2 1 + 3 * vE / 4 * z.2 0) + 3 * vE / 4 * z.2 0)
      / RestMargins.omega = -z.2 1
    field_simp
    try ring

lemma bendE_sub (s s' : EulerFrame.E4) : bendE s - bendE s' = bendE (s - s') := by
  apply Complex.ext
  · rw [Complex.sub_re, bendE_re, bendE_re, bendE_re, PiLp.sub_apply]
  · rw [Complex.sub_im, bendE_im, bendE_im, bendE_im, PiLp.sub_apply]
    ring

lemma norm_bendE_le (s : EulerFrame.E4) : ‖bendE s‖ ≤ ‖s‖ := by
  have h4 := EulerFrame.norm4 s
  have hc : ‖bendE s‖ ^ 2 = s 0 ^ 2 + s 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, bendE_re, bendE_im]
    ring
  have h0 : 0 ≤ ‖bendE s‖ := norm_nonneg _
  have h1 : 0 ≤ ‖s‖ := norm_nonneg _
  nlinarith [sq_nonneg (s 2), sq_nonneg (s 3)]

/-- **(P2) Lipschitz bound of the entrance bending in the stable data** (constant `1`). -/
theorem bendE_lip (s s' : EulerFrame.E4) : ‖bendE s - bendE s'‖ ≤ ‖s - s'‖ := by
  rw [bendE_sub]
  exact norm_bendE_le _

/-- **(P2) The stable coordinates `0, 1` are determined by the bending.** -/
theorem bendE_inj {s s' : EulerFrame.E4} (h : bendE s = bendE s') : s 0 = s' 0 ∧ s 1 = s' 1 := by
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  rw [bendE_re, bendE_re] at h0
  rw [bendE_im, bendE_im] at h1
  exact ⟨h0, by linarith⟩

lemma continuous_bendE : Continuous bendE := by
  have h0 : Continuous fun s : EulerFrame.E4 => s 0 :=
    (EuclideanSpace.proj (0 : Fin 4) : EulerFrame.E4 →L[ℝ] ℝ).continuous
  have h1 : Continuous fun s : EulerFrame.E4 => s 1 :=
    (EuclideanSpace.proj (1 : Fin 4) : EulerFrame.E4 →L[ℝ] ℝ).continuous
  exact (Complex.continuous_ofReal.comp h0).sub
    ((Complex.continuous_ofReal.comp h1).mul continuous_const)

lemma ell_ofVec (w : Fin 6 → ℝ) :
    (State.ofVec w).ell = (w 3 + w 0 * w 5 - w 1 * w 4) / (1 + w 0 ^ 2 + w 1 ^ 2) := rfl

lemma contDiff_ell : ContDiff ℝ 1 (fun w : Fin 6 → ℝ => (State.ofVec w).ell) := by
  have hc : ∀ i : Fin 6, ContDiff ℝ 1 (fun w : Fin 6 → ℝ => w i) := fun i =>
    contDiff_apply ℝ ℝ i
  have h : ContDiff ℝ 1 (fun w : Fin 6 → ℝ =>
      (w 3 + w 0 * w 5 - w 1 * w 4) / (1 + w 0 ^ 2 + w 1 ^ 2)) :=
    ContDiff.div (((hc 3).add ((hc 0).mul (hc 5))).sub ((hc 1).mul (hc 4)))
      ((contDiff_const.add ((hc 0).pow 2)).add ((hc 1).pow 2)) (fun w => by positivity)
  exact h

lemma contDiff_ell_ptE : ContDiff ℝ 1 (fun z => (State.ofVec (ptE z)).ell) :=
  contDiff_ell.comp (contDiff_const.add EulerFrame.frame.symm.contDiff)

/-- **(P2) Continuity of the angular momentum in the adapted coordinates.** -/
lemma continuous_ell_ptE : Continuous (fun z => (State.ofVec (ptE z)).ell) :=
  contDiff_ell_ptE.continuous

lemma ell_ptE_zero : (State.ofVec (ptE 0)).ell = 0 := by
  rw [ell_ofVec, ptE_0, ptE_1, ptE_3, ptE_4, ptE_5]
  simp

/-- **(P2) The angular momentum in the box at `Eplus` is `O(ρ)` and Lipschitz.** There are a
radius `r > 0` and a constant `C ≥ 0` such that for adapted coordinates of norm at most `r`:
`|ℓ(z) - ℓ(z')| ≤ C ‖z - z'‖` and `|ℓ(z)| ≤ C ‖z‖`. -/
theorem ell_lip_E : ∃ r > 0, ∃ C ≥ 0, ∀ z z' : EulerFrame.E2 × EulerFrame.E4, ‖z‖ ≤ r → ‖z'‖ ≤ r →
    |(State.ofVec (ptE z)).ell - (State.ofVec (ptE z')).ell| ≤ C * ‖z - z'‖ ∧
    |(State.ofVec (ptE z)).ell| ≤ C * ‖z‖ := by
  obtain ⟨K, t, ht, hK⟩ := contDiff_ell_ptE.locallyLipschitz 0
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨ε / 2, by positivity, K, K.coe_nonneg, fun z z' hz hz' => ?_⟩
  have hzt : z ∈ t := hsub (by rw [mem_ball_zero_iff]; linarith)
  have hzt' : z' ∈ t := hsub (by rw [mem_ball_zero_iff]; linarith)
  have h0t : (0 : EulerFrame.E2 × EulerFrame.E4) ∈ t := hsub (mem_ball_self hε)
  have h1 := hK.dist_le_mul z hzt z' hzt'
  have h2 := hK.dist_le_mul z hzt 0 h0t
  rw [Real.dist_eq, dist_eq_norm] at h1 h2
  rw [ell_ptE_zero, sub_zero, sub_zero] at h2
  exact ⟨h1, h2⟩

/-- **(P2) Reconstruction of the exit point.** Two points of the box at `Eplus` with the same
unstable coordinates, the same bending pair, the same fourth stable coordinate and the same
angular momentum coincide. -/
theorem stable_eq_of_data {u : EulerFrame.E2} {s s' : EulerFrame.E4}
    (hb : bendP (State.ofVec (ptE (u, s))) = bendP (State.ofVec (ptE (u, s'))))
    (h3 : s 3 = s' 3)
    (hl : (State.ofVec (ptE (u, s))).ell = (State.ofVec (ptE (u, s'))).ell) : s = s' := by
  rw [bendP_ptE, bendP_ptE] at hb
  obtain ⟨h0, h1⟩ := bendE_inj hb
  dsimp only at h0 h1
  rw [ell_ofVec, ell_ofVec, ptE_0, ptE_1, ptE_3, ptE_4, ptE_5, ptE_0, ptE_1, ptE_3, ptE_4,
    ptE_5] at hl
  dsimp only at hl
  rw [← h0, ← h1, ← h3] at hl
  have hN : (1 + (u 1 + s 3) ^ 2 + s 0 ^ 2) ≠ 0 := by positivity
  rw [div_left_inj' hN] at hl
  have h2 : s 2 = s' 2 := by linarith
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Algebra of the bending estimate: from `|e^{λτ} zO - zI| ≤ ε M` to the scheme form, with
`λ = EulerBendingError.lam = vE/4 - i ω`. -/
lemma bend_scheme_form {zI zO : ℂ} {τ M ε : ℝ}
    (h : ‖Complex.exp (EulerBendingError.lam * τ) * zO - zI‖ ≤ ε * M) :
    ‖zO - (Real.exp (-(vE / 4) * τ) : ℂ) * Complex.exp ((RestMargins.omega * τ : ℝ) * Complex.I)
        * zI‖ ≤ ε * Real.exp (-(vE / 4) * τ) * M := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (Real.exp (-(vE / 4) * τ) : ℂ) *
      Complex.exp ((RestMargins.omega * τ : ℝ) * Complex.I) := ⟨_, rfl⟩
  have hce : c * Complex.exp (EulerBendingError.lam * τ) = 1 := by
    rw [hc, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    all_goals try rfl
    apply Complex.ext
    · simp [EulerBendingError.lam]
    · simp [EulerBendingError.lam]
  have hcn : ‖c‖ = Real.exp (-(vE / 4) * τ) := by
    rw [hc, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [← hc]
  have key : zO - c * zI = c * (Complex.exp (EulerBendingError.lam * τ) * zO - zI) := by
    linear_combination (-zO) * hce
  rw [key, norm_mul, hcn]
  calc Real.exp (-(vE / 4) * τ) * ‖Complex.exp (EulerBendingError.lam * τ) * zO - zI‖
      ≤ Real.exp (-(vE / 4) * τ) * (ε * M) := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by ring

/-- **(P2) Bending through the box at `Eplus`, in the shape of `bend_exit`.** For `ε > 0` there
is `ρ₁ > 0` such that for every box at `Eplus` of radius `ρ ≤ ρ₁` and admissible data
`(τ, s₀, u₁)`, with `U = passU`, `S = passS`:
`|z(S) - e^{-ντ} e^{iωτ} z(U, s₀)| ≤ ε e^{-ντ} (|z(U, s₀)| + |ℓ(U, s₀)|)`, `ν = vE/4`, `ω = omega`. -/
theorem bend_exit_E {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₁ > 0, ∀ {ℓ L ρ : ℝ} {Φ : EulerFrame.E2 → EulerFrame.E4} {Ψ : EulerFrame.E4 → EulerFrame.E2},
      ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
        vE (vE / 4) ℓ L ρ Φ Ψ → ρ ≤ ρ₁ →
      ∀ {τ : ℝ} {s₀ : EulerFrame.E4} {u₁ : EulerFrame.E2}, 0 ≤ τ →
        ‖s₀‖ + ℓ * ρ / (vE / 4) ≤ ρ → ‖u₁‖ + ℓ * ρ / vE ≤ ρ →
        ‖bendP (State.ofVec (ptE (u₁, passS EulerFrame.A EulerFrame.D NuE NsE ρ τ s₀ u₁)))
          - (Real.exp (-(vE / 4) * τ) : ℂ) * Complex.exp ((RestMargins.omega * τ : ℝ) * Complex.I)
            * bendP (State.ofVec (ptE (passU EulerFrame.A EulerFrame.D NuE NsE ρ τ s₀ u₁, s₀)))‖
        ≤ ε * Real.exp (-(vE / 4) * τ) *
          (‖bendP (State.ofVec (ptE (passU EulerFrame.A EulerFrame.D NuE NsE ρ τ s₀ u₁, s₀)))‖
            + |(State.ofVec (ptE (passU EulerFrame.A EulerFrame.D NuE NsE ρ τ s₀ u₁, s₀))).ell|) := by
  obtain ⟨ρ₁, hρ₁, H⟩ := passage_bending_Eplus_ball hε
  refine ⟨ρ₁, hρ₁, ?_⟩
  intro ℓ L ρ Φ Ψ hB hρ τ s₀ u₁ hτ hs₀ hu₁
  obtain ⟨y, hy, hm, hy0, hyT⟩ := passage_orbit hB hτ hs₀ hu₁
  have h := H _ hB.hρ hρ hτ hy hm
  rw [hy0, hyT] at h
  have hmax : ε * max ‖bendP (State.ofVec (ptE (passU EulerFrame.A EulerFrame.D NuE NsE ρ τ s₀ u₁, s₀)))‖
      |(State.ofVec (ptE (passU EulerFrame.A EulerFrame.D NuE NsE ρ τ s₀ u₁, s₀))).ell| ≤
      ε * (‖bendP (State.ofVec (ptE (passU EulerFrame.A EulerFrame.D NuE NsE ρ τ s₀ u₁, s₀)))‖
        + |(State.ofVec (ptE (passU EulerFrame.A EulerFrame.D NuE NsE ρ τ s₀ u₁, s₀))).ell|) :=
    mul_le_mul_of_nonneg_left (max_le_add_of_nonneg (norm_nonneg _) (abs_nonneg _)) hε.le
  exact bend_scheme_form (h.trans hmax)

/-- **(P2) Angular momentum through the box at `Eplus`, in the shape of `ell_exit`** (rate
`vE / 2 = 2 ν`, bounded factor `exp (K ρ)`). -/
theorem ell_exit_E :
    ∃ ρ₁ > 0, ∃ K ≥ 0, ∀ {ℓ L ρ : ℝ} {Φ : EulerFrame.E2 → EulerFrame.E4}
      {Ψ : EulerFrame.E4 → EulerFrame.E2},
      ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
        vE (vE / 4) ℓ L ρ Φ Ψ → ρ ≤ ρ₁ →
      ∀ {τ : ℝ} {s₀ : EulerFrame.E4} {u₁ : EulerFrame.E2}, 0 ≤ τ →
        ‖s₀‖ + ℓ * ρ / (vE / 4) ≤ ρ → ‖u₁‖ + ℓ * ρ / vE ≤ ρ →
        |(State.ofVec (ptE (u₁, passS EulerFrame.A EulerFrame.D NuE NsE ρ τ s₀ u₁))).ell| ≤
          |(State.ofVec (ptE (passU EulerFrame.A EulerFrame.D NuE NsE ρ τ s₀ u₁, s₀))).ell|
            * Real.exp (-(vE / 2) * τ) * Real.exp (K * ρ) := by
  obtain ⟨ρ₁, hρ₁, K, hK, H⟩ := EllSharp.ell_decay_Eplus_sharp
  refine ⟨ρ₁, hρ₁, K, hK, ?_⟩
  intro ℓ L ρ Φ Ψ hB hρ τ s₀ u₁ hτ hs₀ hu₁
  obtain ⟨y, hy, hm, hy0, hyT⟩ := passage_orbit hB hτ hs₀ hu₁
  have h := (H _ hB.hρ hρ hτ hy hm).1
  rw [hy0, hyT, Real.exp_add, ← mul_assoc] at h
  exact h

lemma abs_apply_le_norm4 (y : EulerFrame.E4) (i : Fin 4) : |y i| ≤ ‖y‖ := by
  have h4 := EulerFrame.norm4 y
  have hsq : y i ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [h4]
    fin_cases i
    · show y 0 ^ 2 ≤ _
      nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
    · show y 1 ^ 2 ≤ _
      nlinarith [sq_nonneg (y 0), sq_nonneg (y 2), sq_nonneg (y 3)]
    · show y 2 ^ 2 ≤ _
      nlinarith [sq_nonneg (y 1), sq_nonneg (y 0), sq_nonneg (y 3)]
    · show y 3 ^ 2 ≤ _
      nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 0)]
  have := sq_le_sq.mp hsq
  rwa [abs_norm] at this

/-- **(P2) The exit is near the unstable graph, in the shape of `long_exit`**:
`‖S - Φ u₁‖ ≤ 2 ρ e^{-(vE/4 - 2ℓ) τ}` and the same for the fourth stable coordinate. -/
theorem long_exit_E {ℓ L ρ : ℝ} {Φ : EulerFrame.E2 → EulerFrame.E4}
    {Ψ : EulerFrame.E4 → EulerFrame.E2}
    (hB : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      vE (vE / 4) ℓ L ρ Φ Ψ) {τ : ℝ} {s₀ : EulerFrame.E4} {u₁ : EulerFrame.E2} (hτ : 0 ≤ τ)
    (hs₀ : ‖s₀‖ + ℓ * ρ / (vE / 4) ≤ ρ) (hu₁ : ‖u₁‖ + ℓ * ρ / vE ≤ ρ) :
    ‖passS EulerFrame.A EulerFrame.D NuE NsE ρ τ s₀ u₁ - Φ u₁‖
        ≤ 2 * ρ * Real.exp (-(vE / 4 - 2 * ℓ) * τ) ∧
      |(passS EulerFrame.A EulerFrame.D NuE NsE ρ τ s₀ u₁ - Φ u₁) 3|
        ≤ 2 * ρ * Real.exp (-(vE / 4 - 2 * ℓ) * τ) := by
  have h := passS_near_graph hB hτ hs₀ hu₁
  exact ⟨h, (abs_apply_le_norm4 _ 3).trans h⟩

/-- **(P2) The entrance is near the stable graph, in the shape of `entr_unstable`**:
`|φ (U - Ψ s₀)| ≤ 2 ρ e^{-(vE - 2ℓ) τ}` for `‖φ‖ ≤ 1`. -/
theorem entr_unstable_E {ℓ L ρ : ℝ} {Φ : EulerFrame.E2 → EulerFrame.E4}
    {Ψ : EulerFrame.E4 → EulerFrame.E2}
    (hB : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      vE (vE / 4) ℓ L ρ Φ Ψ) {τ : ℝ} {s₀ : EulerFrame.E4} {u₁ : EulerFrame.E2} (hτ : 0 ≤ τ)
    (hs₀ : ‖s₀‖ + ℓ * ρ / (vE / 4) ≤ ρ) (hu₁ : ‖u₁‖ + ℓ * ρ / vE ≤ ρ)
    {φ : EulerFrame.E2 →L[ℝ] ℝ} (hφ : ‖φ‖ ≤ 1) :
    ‖passU EulerFrame.A EulerFrame.D NuE NsE ρ τ s₀ u₁ - Ψ s₀‖
        ≤ 2 * ρ * Real.exp (-(vE - 2 * ℓ) * τ) ∧
      |φ (passU EulerFrame.A EulerFrame.D NuE NsE ρ τ s₀ u₁ - Ψ s₀)|
        ≤ 2 * ρ * Real.exp (-(vE - 2 * ℓ) * τ) := by
  have h := passU_near_graph hB hτ hs₀ hu₁
  refine ⟨h, ?_⟩
  rw [← Real.norm_eq_abs]
  exact (φ.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hφ).trans h)

/-! ## (P3) The passage at the Lagrange collision point -/

/-- **(P3) The exit at `Lminus` is near the unstable graph**:
`‖S_L - Φ_L κ‖ ≤ 2 ρ_L e^{-(bL - 2ℓ_L) σ}`, uniformly in the data. -/
theorem lagrange_exit {ℓ L ρ : ℝ} {Φ Ψ : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hB : ConnectingData.Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A
      LagrangeFrame.D (√6 / 2) LagrangeFrame.bL ℓ L ρ Φ Ψ)
    {σ : ℝ} {s : LagrangeFrame.E3} {κ : LagrangeFrame.E3} (hσ : 0 ≤ σ)
    (hs : ‖s‖ + ℓ * ρ / LagrangeFrame.bL ≤ ρ) (hκ : ‖κ‖ + ℓ * ρ / (√6 / 2) ≤ ρ) :
    ‖passS LagrangeFrame.A LagrangeFrame.D
        (fun z => adaptedU fieldVec Lminus.toVec LagrangeFrame.frame z - LagrangeFrame.A z.1)
        (fun z => adaptedS fieldVec Lminus.toVec LagrangeFrame.frame z - LagrangeFrame.D z.2)
        ρ σ s κ - Φ κ‖ ≤ 2 * ρ * Real.exp (-(LagrangeFrame.bL - 2 * ℓ) * σ) :=
  passS_near_graph hB hσ hs hκ

/-- **(P3) The entrance at `Lminus` is near the stable graph**:
`‖U_L - Ψ_L s‖ ≤ 2 ρ_L e^{-(√6/2 - 2ℓ_L) σ}`, uniformly in `κ`. -/
theorem lagrange_entrance {ℓ L ρ : ℝ} {Φ Ψ : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hB : ConnectingData.Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A
      LagrangeFrame.D (√6 / 2) LagrangeFrame.bL ℓ L ρ Φ Ψ)
    {σ : ℝ} {s : LagrangeFrame.E3} {κ : LagrangeFrame.E3} (hσ : 0 ≤ σ)
    (hs : ‖s‖ + ℓ * ρ / LagrangeFrame.bL ≤ ρ) (hκ : ‖κ‖ + ℓ * ρ / (√6 / 2) ≤ ρ) :
    ‖passU LagrangeFrame.A LagrangeFrame.D
        (fun z => adaptedU fieldVec Lminus.toVec LagrangeFrame.frame z - LagrangeFrame.A z.1)
        (fun z => adaptedS fieldVec Lminus.toVec LagrangeFrame.frame z - LagrangeFrame.D z.2)
        ρ σ s κ - Ψ s‖ ≤ 2 * ρ * Real.exp (-(√6 / 2 - 2 * ℓ) * σ) :=
  passU_near_graph hB hσ hs hκ

/-- **(P3) Continuity of the exit at `Lminus` in `(σ, κ)`** for fixed admissible entrance data. -/
theorem continuousOn_lagrange_exit {ℓ L ρ : ℝ} {Φ Ψ : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hB : ConnectingData.Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A
      LagrangeFrame.D (√6 / 2) LagrangeFrame.bL ℓ L ρ Φ Ψ)
    {s : LagrangeFrame.E3} (hs : ‖s‖ + ℓ * ρ / LagrangeFrame.bL ≤ ρ) :
    ContinuousOn (fun p : ℝ × LagrangeFrame.E3 => passS LagrangeFrame.A LagrangeFrame.D
        (fun z => adaptedU fieldVec Lminus.toVec LagrangeFrame.frame z - LagrangeFrame.A z.1)
        (fun z => adaptedS fieldVec Lminus.toVec LagrangeFrame.frame z - LagrangeFrame.D z.2)
        ρ p.1 s p.2)
      {p | 0 ≤ p.1 ∧ ‖p.2‖ + ℓ * ρ / (√6 / 2) ≤ ρ} :=
  continuousOn_passS_comp hB continuous_fst.continuousOn continuousOn_const
    continuous_snd.continuousOn (fun _ hp => ⟨hp.1, hs, hp.2⟩)

/-! ## (P4) The composite entrance data at the Euler ejection point -/

open CollinearScattering.TransitDefect CollinearScattering.FlowTaylor

/-- The exit stable coordinate of the passage at `Lminus` of duration `σ`, entrance stable data
`sL`, exit unstable data `κ`. -/
def SL (ρL σ : ℝ) (sL κ : LagrangeFrame.E3) : LagrangeFrame.E3 :=
  passS LagrangeFrame.A LagrangeFrame.D
    (fun z => adaptedU fieldVec Lminus.toVec LagrangeFrame.frame z - LagrangeFrame.A z.1)
    (fun z => adaptedS fieldVec Lminus.toVec LagrangeFrame.frame z - LagrangeFrame.D z.2)
    ρL σ sL κ

/-- **The composite entrance data at `Eplus`**: the transit of the exit point of the passage at
`Lminus` with `κ = κ₀ + μ e`, `κ₀ = (baseL q τL).1`. -/
def zT (q : ℝ → State) (τL τE ρL : ℝ) (e sL : LagrangeFrame.E3) (σ μ : ℝ) :
    EulerFrame.E2 × EulerFrame.E4 :=
  transitMap τL τE ((baseL q τL).1 + μ • e, SL ρL σ sL ((baseL q τL).1 + μ • e))

/-- A decaying exponential is eventually below any positive level. -/
lemma exists_exp_small {β K η : ℝ} (hβ : 0 < β) (hη : 0 < η) :
    ∃ σ₀ ≥ 0, ∀ σ, σ₀ ≤ σ → K * Real.exp (-β * σ) ≤ η := by
  have hg : Tendsto (fun σ : ℝ => β * σ) atTop atTop := tendsto_id.const_mul_atTop hβ
  have h1 : Tendsto (fun σ => K * Real.exp (-(β * σ))) atTop (𝓝 (K * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hg).const_mul K
  rw [mul_zero] at h1
  obtain ⟨σ₀, hσ₀⟩ := eventually_atTop.mp (h1.eventually (gt_mem_nhds hη))
  refine ⟨max σ₀ 0, le_max_right _ _, fun σ hσ => ?_⟩
  have h2 := hσ₀ σ (le_trans (le_max_left _ _) hσ)
  rw [neg_mul]
  exact h2.le

/-- The bending pair of a state is `bendE` of the stable part of its adapted coordinates. -/
lemma bendP_eq_bendE (x : State) :
    bendP x = bendE (EulerFrame.frame (x.toVec - Eplus.toVec)).2 := by
  have h : ptE (EulerFrame.frame (x.toVec - Eplus.toVec)) = x.toVec := by
    rw [ptE, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]
  rw [← bendP_ptE, h]
  rfl

/-- **The common estimates for the composite data.** For every `δ > 0` there are `μa > 0` and
`σa ≥ 0` such that for `|μ| ≤ μa`, `σ ≥ σa`: `κ = κ₀ + μ e` is admissible, the exit of the
passage at `Lminus` is within `2 ρL e^{-(bL - 2ℓL) σ}` of `ΦL κ`, and the transit data
`(κ, SL)` and `(κ, ΦL κ)` are within `(1 + LL) |μ| + 2 ρL e^{-(bL - 2ℓL) σ} ≤ δ` of
`baseL q τL`. -/
theorem composite_core {q : ℝ → State} {τL : ℝ} {ℓL LL ρL : ℝ}
    {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hBL : ConnectingData.Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A
      LagrangeFrame.D (√6 / 2) LagrangeFrame.bL ℓL LL ρL ΦL ΨL)
    {A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3}
    (hP : PastEnd fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame
      (√6 / 2) ℓL ρL LL ΦL τL A₀)
    {e : LagrangeFrame.E3} (he : ‖e‖ = 1) {sL : LagrangeFrame.E3}
    (hsL : ‖sL‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL) {δ : ℝ} (hδ : 0 < δ) :
    ∃ μa > 0, ∃ σa ≥ 0, ∀ σ μ : ℝ, σa ≤ σ → |μ| ≤ μa →
      ‖(baseL q τL).1 + μ • e‖ + ℓL * ρL / (√6 / 2) ≤ ρL ∧
      ‖SL ρL σ sL ((baseL q τL).1 + μ • e) - ΦL ((baseL q τL).1 + μ • e)‖
        ≤ 2 * ρL * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ) ∧
      ‖((baseL q τL).1 + μ • e, SL ρL σ sL ((baseL q τL).1 + μ • e)) - baseL q τL‖
        ≤ (1 + LL) * |μ| + 2 * ρL * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ) ∧
      (1 + LL) * |μ| + 2 * ρL * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ) ≤ δ ∧
      ‖((baseL q τL).1 + μ • e, ΦL ((baseL q τL).1 + μ • e)) - baseL q τL‖
        ≤ (1 + LL) * |μ| := by
  have hstrict : ‖(baseL q τL).1‖ + ℓL * ρL / (√6 / 2) < ρL := hP.strict
  have hg : (baseL q τL).2 = ΦL (baseL q τL).1 := hP.graph
  have hL := hBL.hL
  have hβ : 0 < LagrangeFrame.bL - 2 * ℓL := by linarith [hBL.gapb]
  obtain ⟨σa, hσa, Hσ⟩ := exists_exp_small (K := 2 * ρL) hβ (half_pos hδ)
  obtain ⟨m, hm⟩ : ∃ m, m = ρL - ‖(baseL q τL).1‖ - ℓL * ρL / (√6 / 2) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; linarith
  refine ⟨min m (δ / (2 * (1 + LL))), lt_min hm0 (by positivity), σa, hσa,
    fun σ μ hσ hμ => ?_⟩
  have hμm : |μ| ≤ m := hμ.trans (min_le_left _ _)
  have hμδ : |μ| ≤ δ / (2 * (1 + LL)) := hμ.trans (min_le_right _ _)
  have hne : ‖μ • e‖ = |μ| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  have hκ : ‖(baseL q τL).1 + μ • e‖ + ℓL * ρL / (√6 / 2) ≤ ρL := by
    have h := norm_add_le (baseL q τL).1 (μ • e)
    rw [hne] at h
    rw [hm] at hμm
    linarith
  have hS : ‖SL ρL σ sL ((baseL q τL).1 + μ • e) - ΦL ((baseL q τL).1 + μ • e)‖
      ≤ 2 * ρL * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ) :=
    lagrange_exit hBL (le_trans hσa hσ) hsL hκ
  have hΦ := hBL.Φlip _ _ hκ hstrict.le
  have hk : (baseL q τL).1 + μ • e - (baseL q τL).1 = μ • e := by abel
  rw [hk, hne] at hΦ
  have hE := Hσ σ hσ
  have hμ0 := abs_nonneg μ
  have hLμ : 0 ≤ LL * |μ| := mul_nonneg hL.le hμ0
  have hexp := Real.exp_pos (-(LagrangeFrame.bL - 2 * ℓL) * σ)
  have hρL := hBL.hρ
  have hρe : 0 ≤ 2 * ρL * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ) := by positivity
  have hx : (1 + LL) * |μ| = |μ| + LL * |μ| := by ring
  have h1 : (1 + LL) * |μ| ≤ δ / 2 := by
    have h := mul_le_mul_of_nonneg_left hμδ (by positivity : (0 : ℝ) ≤ 1 + LL)
    have e2 : (1 + LL) * (δ / (2 * (1 + LL))) = δ / 2 := by
      field_simp
      try ring
    linarith
  refine ⟨hκ, hS, ?_, by linarith, ?_⟩
  · rw [Prod.norm_def, max_le_iff]
    constructor
    · show ‖(baseL q τL).1 + μ • e - (baseL q τL).1‖ ≤ _
      rw [hk, hne]
      linarith
    · show ‖SL ρL σ sL ((baseL q τL).1 + μ • e) - (baseL q τL).2‖ ≤ _
      rw [hg]
      have h3 := norm_sub_le_norm_sub_add_norm_sub (SL ρL σ sL ((baseL q τL).1 + μ • e))
        (ΦL ((baseL q τL).1 + μ • e)) (ΦL (baseL q τL).1)
      linarith
  · rw [Prod.norm_def, max_le_iff]
    constructor
    · show ‖(baseL q τL).1 + μ • e - (baseL q τL).1‖ ≤ _
      rw [hk, hne]
      linarith
    · show ‖ΦL ((baseL q τL).1 + μ • e) - (baseL q τL).2‖ ≤ _
      rw [hg]
      linarith

/-- **(P4) The composite entrance data at `Eplus`.** For a solution `q`, `τL ≤ τE`, the boxes
and the two ends of `ConnectingData.connecting_data`, a unit vector `e` and admissible entrance
data `sL` at `Lminus`, there are `C ≥ 0`, `μa > 0`, `σa ≥ 0` such that `zT` is continuous on
`{σ ≥ σa, |μ| ≤ μa}` and for `σ ≥ σa`, `|μ| ≤ μa`:
* `κ₀ + μ e` is admissible for the passage at `Lminus`;
* `‖zT σ μ - baseE q τE‖ ≤ C (|μ| + e^{-(bL - 2ℓL) σ})`;
* the stable part of `zT σ μ` is admissible for the box at `Eplus`;
* the bending at the entrance of `Eplus` (`bendE` of the stable part, which is `bendP` of the
  entrance state whatever its unstable part, `bendP_ptE`) is within
  `C (|μ| + e^{-(bL - 2ℓL) σ})` of `bendP (q τE)`. -/
theorem composite_entrance {q : ℝ → State} (hq : IsSol q) {τL τE : ℝ} (hτ : τL ≤ τE)
    {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hBL : ConnectingData.Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A
      LagrangeFrame.D (√6 / 2) LagrangeFrame.bL ℓL LL ρL ΦL ΨL)
    {A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3}
    (hP : PastEnd fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame
      (√6 / 2) ℓL ρL LL ΦL τL A₀)
    {ℓE LE ρE : ℝ} {ΨE : EulerFrame.E4 → EulerFrame.E2} {B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2}
    (hF : FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
      (vE / 4) ℓE ρE LE ΨE τE B₀)
    {e : LagrangeFrame.E3} (he : ‖e‖ = 1) {sL : LagrangeFrame.E3}
    (hsL : ‖sL‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL) :
    ∃ C ≥ 0, ∃ μa > 0, ∃ σa ≥ 0,
      ContinuousOn (fun p : ℝ × ℝ => zT q τL τE ρL e sL p.1 p.2) {p | σa ≤ p.1 ∧ |p.2| ≤ μa} ∧
      ∀ σ μ : ℝ, σa ≤ σ → |μ| ≤ μa →
        ‖(baseL q τL).1 + μ • e‖ + ℓL * ρL / (√6 / 2) ≤ ρL ∧
        ‖zT q τL τE ρL e sL σ μ - baseE q τE‖ ≤
          C * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ)) ∧
        ‖(zT q τL τE ρL e sL σ μ).2‖ + ℓE * ρE / (vE / 4) ≤ ρE ∧
        ‖bendE (zT q τL τE ρL e sL σ μ).2 - bendP (q τE)‖ ≤
          C * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ)) := by
  obtain ⟨δ₁, hδ₁, Ct, hCt, Hz, -, Hcont⟩ := transit_lipschitz hq hτ
  obtain ⟨δ, hδ, hδδ, Hadm⟩ := transit_admissible hF hδ₁ hCt (fun z hz => (Hz z hz).2.2.2)
  obtain ⟨μa, hμa, σa, hσa, H⟩ := composite_core hBL hP he hsL hδ
  have hL := hBL.hL
  have hρL := hBL.hρ
  refine ⟨Ct * (1 + LL + 2 * ρL), by positivity, μa, hμa, σa, hσa, ?_, fun σ μ hσ hμ => ?_⟩
  · -- continuity
    have hκc : Continuous fun p : ℝ × ℝ => (baseL q τL).1 + p.2 • e :=
      continuous_const.add (continuous_snd.smul continuous_const)
    have hSc : ContinuousOn (fun p : ℝ × ℝ => SL ρL p.1 sL ((baseL q τL).1 + p.2 • e))
        {p | σa ≤ p.1 ∧ |p.2| ≤ μa} :=
      continuousOn_passS_comp hBL continuous_fst.continuousOn continuousOn_const
        hκc.continuousOn (fun p hp => ⟨le_trans hσa hp.1, hsL, (H p.1 p.2 hp.1 hp.2).1⟩)
    refine Hcont.comp (hκc.continuousOn.prodMk hSc) (fun p hp => ?_)
    obtain ⟨-, -, h3, h4, -⟩ := H p.1 p.2 hp.1 hp.2
    rw [mem_closedBall, dist_eq_norm]
    linarith
  obtain ⟨hκ, -, h3, h4, -⟩ := H σ μ hσ hμ
  have hz : ‖zT q τL τE ρL e sL σ μ - baseE q τE‖ ≤
      Ct * ((1 + LL) * |μ| + 2 * ρL * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ)) :=
    ((Hz _ (by linarith)).2.2.2).trans (mul_le_mul_of_nonneg_left h3 hCt)
  have hμ0 := abs_nonneg μ
  have hexp := Real.exp_pos (-(LagrangeFrame.bL - 2 * ℓL) * σ)
  have hbound : Ct * ((1 + LL) * |μ| + 2 * ρL * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ)) ≤
      Ct * (1 + LL + 2 * ρL) * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ)) := by
    have e1 : Ct * (1 + LL + 2 * ρL) * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ)) =
        Ct * ((1 + LL) * |μ| + 2 * ρL * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ)) +
        Ct * (2 * ρL * |μ| + (1 + LL) * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ)) := by ring
    have e2 : 0 ≤ Ct * (2 * ρL * |μ| + (1 + LL) * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ)) :=
      by positivity
    linarith
  have hzC := hz.trans hbound
  refine ⟨hκ, hzC, (Hadm _ (by linarith)).le, ?_⟩
  rw [bendP_eq_bendE]
  refine (bendE_lip _ _).trans ((norm_snd_le (zT q τL τE ρL e sL σ μ - baseE q τE)).trans hzC)

/-- **(P4) The field `z0_near`.** With the hypotheses of `composite_entrance`, for every `η > 0`
there are `μ₁ > 0` and `σ₁` such that the entrance bending at `Eplus` is within `η` of
`zstar = bendP (q τE)` for `|μ| ≤ μ₁`, `σ ≥ σ₁`. -/
theorem composite_z0_near {q : ℝ → State} (hq : IsSol q) {τL τE : ℝ} (hτ : τL ≤ τE)
    {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hBL : ConnectingData.Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A
      LagrangeFrame.D (√6 / 2) LagrangeFrame.bL ℓL LL ρL ΦL ΨL)
    {A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3}
    (hP : PastEnd fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame
      (√6 / 2) ℓL ρL LL ΦL τL A₀)
    {ℓE LE ρE : ℝ} {ΨE : EulerFrame.E4 → EulerFrame.E2} {B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2}
    (hF : FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
      (vE / 4) ℓE ρE LE ΨE τE B₀)
    {e : LagrangeFrame.E3} (he : ‖e‖ = 1) {sL : LagrangeFrame.E3}
    (hsL : ‖sL‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL) :
    ∀ η > 0, ∃ μ₁ > 0, ∃ σ₁ : ℝ, ∀ σ μ : ℝ, |μ| ≤ μ₁ → σ₁ ≤ σ →
      ‖bendE (zT q τL τE ρL e sL σ μ).2 - bendP (q τE)‖ ≤ η := by
  intro η hη
  obtain ⟨C, hC, μa, hμa, σa, hσa, -, H⟩ := composite_entrance hq hτ hBL hP hF he hsL
  have hβ : 0 < LagrangeFrame.bL - 2 * ℓL := by linarith [hBL.gapb]
  obtain ⟨σ₀, -, Hσ⟩ := exists_exp_small (K := C) hβ (half_pos hη)
  refine ⟨min μa (η / (2 * (C + 1))), lt_min hμa (by positivity), max σa σ₀,
    fun σ μ hμ hσ => ?_⟩
  have h := (H σ μ (le_trans (le_max_left _ _) hσ) (hμ.trans (min_le_left _ _))).2.2.2
  have hE := Hσ σ (le_trans (le_max_right _ _) hσ)
  have hμ' : |μ| ≤ η / (2 * (C + 1)) := hμ.trans (min_le_right _ _)
  have h2 : C * |μ| ≤ η / 2 := by
    have h3 := mul_le_mul_of_nonneg_left hμ' hC
    have h4 : C * (η / (2 * (C + 1))) ≤ η / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have e1 : C * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ)) =
      C * |μ| + C * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ) := by ring
  linarith

/-- **(P4) The field `transversal`, with a lower bound on `σ` independent of `ε'`.** With the
hypotheses of `composite_entrance`, the box at `Eplus`, and the data `Wv`, `Λ`, `φ` of the rank
statement: there are `C ≥ 0` and `σa ≥ 0` such that for every `ε' > 0` there is `μ₁ > 0` with
`|φ (zT.1 - ΨE zT.2) - μ φ (Λ e)| ≤ ε' |μ| + C e^{-(bL - 2ℓL) σ}` for `|μ| ≤ μ₁`, `σ ≥ σa`. -/
theorem composite_transversal {q : ℝ → State} (hq : IsSol q) {τL τE : ℝ} (hτ : τL ≤ τE)
    {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hBL : ConnectingData.Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A
      LagrangeFrame.D (√6 / 2) LagrangeFrame.bL ℓL LL ρL ΦL ΨL)
    {A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3}
    (hP : PastEnd fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame
      (√6 / 2) ℓL ρL LL ΦL τL A₀)
    {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}
    (hBE : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      vE (vE / 4) ℓE LE ρE ΦE ΨE)
    {B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2}
    (hF : FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
      (vE / 4) ℓE ρE LE ΨE τE B₀)
    {Wv : LagrangeFrame.E3 →ₗ[ℝ] (ℝ → Fin 6 → ℝ)} {Λ : LagrangeFrame.E3 →ₗ[ℝ] EulerFrame.E2}
    (hWv : ∀ κ, IsVariation q (Wv κ)) (hWL : ∀ κ, LagrangeFrame.frame (Wv κ τL) = (κ, A₀ κ))
    (hΛ : ∀ κ, Λ κ = (EulerFrame.frame (Wv κ τE)).1 - B₀ (EulerFrame.frame (Wv κ τE)).2)
    {e : LagrangeFrame.E3} (he : ‖e‖ = 1) {φ : EulerFrame.E2 →L[ℝ] ℝ} (hφ : ‖φ‖ ≤ 1)
    {sL : LagrangeFrame.E3} (hsL : ‖sL‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL) :
    ∃ C ≥ 0, ∃ σa ≥ 0, ∀ ε' > 0, ∃ μ₁ > 0, ∀ σ μ : ℝ, σa ≤ σ → |μ| ≤ μ₁ →
      |φ ((zT q τL τE ρL e sL σ μ).1 - ΨE (zT q τL τE ρL e sL σ μ).2) - μ * φ (Λ e)| ≤
        ε' * |μ| + C * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ) := by
  obtain ⟨δ₁, hδ₁, Ct, hCt, Hz, Hzz, -⟩ := transit_lipschitz hq hτ
  obtain ⟨δ, hδ, hδδ, Hadm⟩ := transit_admissible hF hδ₁ hCt (fun z hz => (Hz z hz).2.2.2)
  obtain ⟨μa, hμa, σa, hσa, H⟩ := composite_core hBL hP he hsL hδ
  obtain ⟨C2, -, H2⟩ := transit_first_order_line hq hτ hP hF hWv hWL hΛ he hφ
  have hLE := hBE.hL
  have hρL := hBL.hρ
  refine ⟨(1 + LE) * Ct * (2 * ρL), by positivity, σa, hσa, fun ε' hε' => ?_⟩
  obtain ⟨δ₂, hδ₂, H2'⟩ := H2 ε' hε'
  refine ⟨min μa δ₂, lt_min hμa hδ₂, fun σ μ hσ hμ => ?_⟩
  obtain ⟨-, hS, h3, h4, h5⟩ := H σ μ hσ (hμ.trans (min_le_left _ _))
  -- the two transit data
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (baseL q τL).1 + μ • e := ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S, S = SL ρL σ sL κ := ⟨_, rfl⟩
  rw [← hκ] at hS h3 h5
  rw [← hSd] at hS h3
  have hz1 : ‖(κ, S) - baseL q τL‖ ≤ δ := by linarith
  have hz2 : ‖(κ, ΦL κ) - baseL q τL‖ ≤ δ := by
    have := abs_nonneg μ
    have : 0 ≤ 2 * ρL * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ) := by positivity
    linarith
  have hzT : zT q τL τE ρL e sL σ μ = transitMap τL τE (κ, S) := by
    rw [zT, hSd, hκ]
  rw [hzT]
  -- first-order estimate on the unstable graph
  have hA := H2' μ (ΦL ((baseL q τL).1 + μ • e)) (hμ.trans (min_le_right _ _))
    (by rw [sub_self, norm_zero]; exact hδ₂.le)
  rw [sub_self, norm_zero, mul_zero, add_zero, ← hκ] at hA
  -- Lipschitz dependence on the stable data
  have hT := (Hzz (κ, ΦL κ) (κ, S) (hz2.trans hδδ) (hz1.trans hδδ)).2
  have hzz : ‖(κ, S) - (κ, ΦL κ)‖ = ‖S - ΦL κ‖ := by
    rw [Prod.norm_def]
    show max ‖κ - κ‖ ‖S - ΦL κ‖ = _
    rw [sub_self, norm_zero, max_eq_right (norm_nonneg _)]
  rw [hzz] at hT
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = transitMap τL τE (κ, S) := ⟨_, rfl⟩
  obtain ⟨Z', hZ'⟩ : ∃ Z', Z' = transitMap τL τE (κ, ΦL κ) := ⟨_, rfl⟩
  rw [← hZ, ← hZ'] at hT
  rw [← hZ'] at hA
  rw [← hZ]
  have hadm1 := (Hadm (κ, S) hz1).le
  have hadm2 := (Hadm (κ, ΦL κ) hz2).le
  rw [← hZ] at hadm1
  rw [← hZ'] at hadm2
  have hΨ := hBE.Ψlip Z.2 Z'.2 hadm1 hadm2
  have h1 : ‖Z.1 - Z'.1‖ ≤ ‖Z - Z'‖ := norm_fst_le (Z - Z')
  have h2 : ‖Z.2 - Z'.2‖ ≤ ‖Z - Z'‖ := norm_snd_le (Z - Z')
  have hD : ‖(Z.1 - ΨE Z.2) - (Z'.1 - ΨE Z'.2)‖ ≤ (1 + LE) * (Ct * ‖S - ΦL κ‖) := by
    have e1 : (Z.1 - ΨE Z.2) - (Z'.1 - ΨE Z'.2) = (Z.1 - Z'.1) - (ΨE Z.2 - ΨE Z'.2) := by abel
    rw [e1]
    have h6 := norm_sub_le (Z.1 - Z'.1) (ΨE Z.2 - ΨE Z'.2)
    have h7 : LE * ‖Z.2 - Z'.2‖ ≤ LE * ‖Z - Z'‖ := mul_le_mul_of_nonneg_left h2 hLE.le
    have h8 : ‖Z - Z'‖ ≤ Ct * ‖S - ΦL κ‖ := hT
    nlinarith
  have hφD : |φ ((Z.1 - ΨE Z.2) - (Z'.1 - ΨE Z'.2))| ≤ (1 + LE) * (Ct * ‖S - ΦL κ‖) := by
    rw [← Real.norm_eq_abs]
    exact (φ.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hφ).trans hD)
  rw [map_sub] at hφD
  have hfin : (1 + LE) * (Ct * ‖S - ΦL κ‖) ≤
      (1 + LE) * Ct * (2 * ρL) * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ) := by
    have h9 := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ (1 + LE) * Ct)
    linarith
  have htri := abs_sub_le (φ (Z.1 - ΨE Z.2)) (φ (Z'.1 - ΨE Z'.2)) (μ * φ (Λ e))
  linarith

end

end CollinearScattering.PassageData
