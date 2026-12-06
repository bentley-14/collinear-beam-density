import CollinearScattering.RotationContinuity
import CollinearScattering.CertificateRanges

/-!
# Continuity of the rotation along a certified chain (the hypothesis `hΔ` of `chain_range`)

`CertificateRanges.chain_range` needs, for a chain of parameter intervals `k = 0, …, K`, a
topological space `E` of orbits, pieces `P k ⊆ E` and the rotation `Δ : E → ℝ` with

* `hP : ∀ k ≤ K, IsPreconnected (P k)`, `hne : ∀ k ≤ K, (P k).Nonempty`,
* `hΔ : ContinuousOn Δ (⋃ k ∈ Iic K, P k)`.

This file supplies `hP`, `hne` and `hΔ` (and `hjoin` from the verifier's join statement).

## The space `E` and the pieces

`E` is any Hausdorff space of orbits (for instance connecting orbits up to time shift with any
Hausdorff topology). Only the solution maps of the Krawczyk tests enter: for interval `k` the map
`φ k : ℝ → E` sends the parameter `σ ∈ [-w k, w k]` to the orbit certified at `σ`, and
`P k = φ k '' Icc (-w k) (w k)`. Everything is proved in the parameter `σ`, where the verifier's
statements live; the passage to `E` (`continuousOn_image_of_comp`) uses only that `φ k` is
continuous on the compact interval and that `E` is Hausdorff. No injectivity of `φ k` is needed.

## Why the durations may vary

`Reduced.rotation_sub_le` (RotationContinuity.lean) compares two orbits with the same durations
`d i` of the pieces. On the Levi-Civita segments the Lean duration is the physical time
`∫ θ` of a fixed regularized time (`CertificateChart.segment_of_timeChange`, `lc_segment`), which
depends on the orbit. Here the durations are functions of `σ`:

* `abs_integral_piece_sub_le_var`: two solution pieces of lengths `d`, `d'` in a set `S` on which
  `fieldVec` is `K`-Lipschitz and `|z 3| ≤ M` give
  `|∫_0^d γ·3 - ∫_0^{d'} γ'·3| ≤ d e^{K d} ‖γ 0 - γ' 0‖ + M |d - d'|`;
* `rotation_sub_le_var`: the rotation estimate for two certified orbits with their own durations,
  the tails controlled by the end nodes (`‖u₁ 0 - u₁' 0‖ ≤ ‖W₁‖ ‖x 0 - x' 0‖`, and the same for
  `s₂ 0` at the last node); the tail after the last node is compared after the time shift
  `t ↦ t + T`, so the two total times `T`, `T'` may differ.

## Results

* `rotation_continuousOn_family`: along a family of certificates indexed by `σ ∈ I` (nodes and
  durations continuous on `I`), `σ ↦ rot (Q σ)` is continuous on `I`.
* `CertifiedFamily`: the data of one interval, bundled; `CertifiedFamily.continuousOn_rot`.
* `chain_pieces`: from continuous Krawczyk maps and the continuity of `σ ↦ Δ (φ k σ)` on each
  interval, the three hypotheses `hP`, `hne`, `hΔ` of `chain_range`, literally.
* `chain_hΔ_of_families`: the same with the per-interval continuity supplied by certified
  families (`Δ (φ k σ) = rot ((F k).Q σ)`).
* `chain_range_of_families`: `CertificateRanges.chain_range` with `hP`, `hne`, `hjoin`, `hΔ`
  discharged.

## The hypotheses of a certified family and what supplies them

For one interval `k` (parameter set `I = Icc (-w k) (w k)`), for every `σ ∈ I`:

* `h₁ … hL₂b`, `K₁`, `K₂`, `hK₁`, `hK₂`: the rest-point data of interval `k` (radii `rL`, `rE`),
  exactly the hypotheses of `Reduced.rotation_enclosure`; `h₁ = hd₁.hyp` from the `RestData` of
  `admissible_of_certificate` (`lean_constants.py`).
* `x σ`, `d σ`, `γ σ`, `hseg`, `o₁`, `hbase₁`, `hx₀`, `o₂`, `hbase₂`, `hxN`: the certificate of the
  orbit at `σ` (`hseg` of `admissible_of_certificate`, without the end equality, which is not
  used here; on LC pieces through `CertificateChart.lc_segment`).
* `Q σ`, `hQ`, `hpast`, `hpieces`, `hfut`: the conclusion of `admissible_of_certificate` (or
  `admissible_of_certificate'`): `hQ` is the field `sol` of its `IsConnecting`.
* `S`, `hF : LipschitzOnWith K fieldVec S`, `hM : ∀ z ∈ S, |z 3| ≤ M`, `hS` (every piece of every
  orbit of the interval lies in `S`): `S` is a compact set of regular states containing the
  interval hulls of the step boxes of interval `k` (the Picard tubes of `family.py`, over all
  `σ` of the interval); `fieldVec` is smooth on the regular states, so it is Lipschitz on a convex
  compact regular neighbourhood with the constant of a Jacobian bound
  (`Convex.lipschitzOnWith_of_nnnorm_fderiv_le`), and `M` is the bound of coordinate 3 on the
  boxes. This is a hypothesis of the family; a Jacobian enclosure over the tubes gives it.
* `hxc : ∀ i ≤ N, ContinuousOn (fun σ => x σ i) I`: the node tuple depends continuously on `σ`:
  the Krawczyk test proves, for each `σ` of the interval, a unique zero in the box of a
  `C¹` system with nonsingular derivative, so by the implicit function theorem the solution map is
  continuous (`family.py`, `krawczyk.py`). On LC pieces the
  physical node is the image under the smooth chart `fromLC` of the LC node.
* `hdc : ∀ i < N, ContinuousOn (fun σ => d σ i) I`: on S-chart pieces `d σ i = 0.25` (constant);
  on LC pieces `d σ i = ∫_0^{0.25} θ(y_σ s) ds` along the LC solution from the LC node of `σ`,
  continuous by continuous dependence of the LC flow on its initial value (Gronwall for the
  smooth regularized field) and continuity of `θ`. Stated as a hypothesis.

At the level of the chain:

* `hφ : ContinuousOn (φ k) (Icc (-w k) (w k))`: the same continuity of the Krawczyk solution map,
  read in `E`.
* `hrot : Δ (φ k σ) = rot ((F k).Q σ)`: the meaning of `Δ` (the same condition as in `hcert`).
* `hjoin'`: `φ k σ = φ (k + 1) σ'` for some parameters of the two intervals: the verifier's join
  (`verify_chain.py`).
-/

namespace CollinearScattering.RotationContinuityChain

open Set Filter Topology MeasureTheory
open scoped NNReal
open CollinearScattering.Reduced

/-! ### Two measure-theoretic helpers -/

/-- An integral over `(T, ∞)` as an integral over `(0, ∞)` after the shift `τ ↦ τ + T`. -/
lemma setIntegral_Ioi_eq_shift (f : ℝ → ℝ) (T : ℝ) :
    ∫ t in Ioi T, f t = ∫ τ in Ioi 0, f (τ + T) := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) T).setIntegral_preimage_emb
    (Homeomorph.addRight T).isClosedEmbedding.measurableEmbedding f (Ioi T)
  have e : (fun x : ℝ => x + T) ⁻¹' Ioi T = Ioi 0 := by
    rw [preimage_add_const_Ioi, sub_self]
  rw [e] at h
  exact h.symm

/-- Integrability over `(T, ∞)` gives integrability of the shifted function over `(0, ∞)`. -/
lemma integrableOn_Ioi_shift {f : ℝ → ℝ} {T : ℝ} (h : IntegrableOn f (Ioi T)) :
    IntegrableOn (fun τ => f (τ + T)) (Ioi 0) := by
  have h2 := ((measurePreserving_add_right (volume : Measure ℝ) T).integrableOn_comp_preimage
    (Homeomorph.addRight T).isClosedEmbedding.measurableEmbedding (f := f) (s := Ioi T)).mpr h
  have e : (fun x : ℝ => x + T) ⁻¹' Ioi T = Ioi 0 := by
    rw [preimage_add_const_Ioi, sub_self]
  rw [e] at h2
  exact h2

/-! ### One piece with variable duration -/

/-- **Two solution pieces of different lengths.** If both lie in a set on which `F` is
`K`-Lipschitz and coordinate `3` is bounded by `M`, the integrals of coordinate `3` differ by at
most `d e^{K d} ‖γ 0 - γ' 0‖ + M |d - d'|`. -/
lemma abs_integral_piece_sub_le_var {F : (Fin 6 → ℝ) → (Fin 6 → ℝ)} {S : Set (Fin 6 → ℝ)}
    {K : ℝ≥0} (hF : LipschitzOnWith K F S) {M : ℝ} (hM : ∀ z ∈ S, |z 3| ≤ M)
    {γ γ' : ℝ → Fin 6 → ℝ} {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d')
    (hγ : Glue.SolOn F γ (Icc 0 d)) (hγ' : Glue.SolOn F γ' (Icc 0 d'))
    (hS : ∀ t ∈ Icc 0 d, γ t ∈ S) (hS' : ∀ t ∈ Icc 0 d', γ' t ∈ S) :
    |(∫ t in (0 : ℝ)..d, γ t 3) - ∫ t in (0 : ℝ)..d', γ' t 3|
      ≤ d * Real.exp (K * d) * ‖γ 0 - γ' 0‖ + M * |d - d'| := by
  set m := min d d' with hm
  have hm0 : 0 ≤ m := le_min hd hd'
  have hmd : m ≤ d := min_le_left _ _
  have hmd' : m ≤ d' := min_le_right _ _
  have hγm : Glue.SolOn F γ (Icc 0 m) := fun t ht =>
    (hγ t ⟨ht.1, ht.2.trans hmd⟩).mono (Icc_subset_Icc le_rfl hmd)
  have hγm' : Glue.SolOn F γ' (Icc 0 m) := fun t ht =>
    (hγ' t ⟨ht.1, ht.2.trans hmd'⟩).mono (Icc_subset_Icc le_rfl hmd')
  have hcore := Reduced.abs_integral_piece_sub_le hF hm0 hγm hγm'
    (fun t ht => hS t ⟨ht.1, ht.2.trans hmd⟩) (fun t ht => hS' t ⟨ht.1, ht.2.trans hmd'⟩)
  have hc : ContinuousOn (fun t => γ t 3) (Icc 0 d) :=
    (continuous_apply 3).comp_continuousOn fun t ht => (hγ t ht).continuousWithinAt
  have hc' : ContinuousOn (fun t => γ' t 3) (Icc 0 d') :=
    (continuous_apply 3).comp_continuousOn fun t ht => (hγ' t ht).continuousWithinAt
  have hsplit : ∀ {g : ℝ → Fin 6 → ℝ} {D : ℝ}, m ≤ D → ContinuousOn (fun t => g t 3) (Icc 0 D) →
      (∫ t in (0 : ℝ)..D, g t 3) = (∫ t in (0 : ℝ)..m, g t 3) + ∫ t in m..D, g t 3 := by
    intro g D hmD hg
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hm0]
      exact hg.mono (Icc_subset_Icc le_rfl hmD)
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hmD]
      exact hg.mono (Icc_subset_Icc hm0 le_rfl)
  have hrest : ∀ {g : ℝ → Fin 6 → ℝ} {D : ℝ}, m ≤ D → (∀ t ∈ Icc 0 D, g t ∈ S) →
      |∫ t in m..D, g t 3| ≤ M * (D - m) := by
    intro g D hmD hg
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := m) (b := D) (C := M)
      (f := fun t => g t 3) (fun t ht => by
        rw [uIoc_of_le hmD] at ht
        rw [Real.norm_eq_abs]
        exact hM _ (hg t ⟨hm0.trans ht.1.le, ht.2⟩))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hmD)] at h
    exact h
  rw [hsplit hmd hc, hsplit hmd' hc']
  have h1 := abs_le.mp (hrest hmd hS)
  have h2 := abs_le.mp (hrest hmd' hS')
  have h3 := abs_le.mp hcore
  have hexp : m * Real.exp (K * m) * ‖γ 0 - γ' 0‖ ≤ d * Real.exp (K * d) * ‖γ 0 - γ' 0‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_mul hmd (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmd K.coe_nonneg))
      (Real.exp_pos _).le hd
  have hsum : (d - m) + (d' - m) = |d - d'| := by
    rcases le_total d d' with h | h
    · rw [hm, min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [hm, min_eq_right h, abs_of_nonneg (by linarith)]; ring
  have hMs : M * (d - m) + M * (d' - m) = M * |d - d'| := by rw [← hsum]; ring
  rw [abs_le]
  constructor
  · linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, hexp, hMs]
  · linarith only [h1.1, h1.2, h2.1, h2.2, h3.2, hexp, hMs]

/-- The difference of two adapted coordinates is bounded by the difference of the nodes. -/
lemma norm_sub_le_of_base {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (W : (Fin 6 → ℝ) ≃L[ℝ] X × Y) (p : Fin 6 → ℝ) {x x' : Fin 6 → ℝ} {z z' : X × Y}
    (h : x = p + W.symm z) (h' : x' = p + W.symm z') :
    ‖z - z'‖ ≤ ‖(W : (Fin 6 → ℝ) →L[ℝ] X × Y)‖ * ‖x - x'‖ := by
  have e : z - z' = W (x - x') := by
    rw [h, h', add_sub_add_left_eq_sub, map_sub, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [e]
  exact (W : (Fin 6 → ℝ) →L[ℝ] X × Y).le_opNorm _

/-- A solution in vector form is continuous. -/
lemma continuous_of_isSol {Q : ℝ → Fin 6 → ℝ} (h : IsSol fun t => State.ofVec (Q t)) :
    Continuous Q := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have h1 := h.hasDerivAt_toVec t
  simp only [State.toVec_ofVec] at h1
  exact h1.continuousAt

section parts

variable {X₁ Y₁ X₂ Y₂ : Type*}
  [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
  [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
  [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [CompleteSpace Y₂]
  {W₁ : (Fin 6 → ℝ) ≃L[ℝ] X₁ × Y₁} {gu₁ : X₁ × Y₁ → X₁} {gs₁ : X₁ × Y₁ → Y₁}
  {A₁ : X₁ →L[ℝ] X₁} {D₁ : Y₁ →L[ℝ] Y₁} {a₁ b₁ ℓ₁ ρ₁ L₁ : ℝ}
  {W₂ : (Fin 6 → ℝ) ≃L[ℝ] X₂ × Y₂} {gu₂ : X₂ × Y₂ → X₂} {gs₂ : X₂ × Y₂ → Y₂}
  {A₂ : X₂ →L[ℝ] X₂} {D₂ : Y₂ →L[ℝ] Y₂} {a₂ b₂ ℓ₂ ρ₂ L₂ : ℝ}

/-- **The rotation estimate with variable durations.** Two certified orbits with the same rest
point data but their own nodes `x`, `x'` and durations `d`, `d'`: the rotations differ by at most
the node distances and the duration differences, with explicit constants. -/
theorem rotation_sub_le_var
    (h₁ : Perron.Hyp A₁ D₁ (fun z => gu₁ z - A₁ z.1) (fun z => gs₁ z - D₁ z.2) a₁ b₁ ℓ₁ ρ₁)
    (hL₁ : 0 < L₁) (hL₁a : ℓ₁ < (b₁ - ℓ₁) * L₁) (hL₁b : ℓ₁ * L₁ < a₁ - ℓ₁)
    (h₂ : Perron.Hyp A₂ D₂ (fun z => gu₂ z - A₂ z.1) (fun z => gs₂ z - D₂ z.2) a₂ b₂ ℓ₂ ρ₂)
    (hL₂ : 0 < L₂) (hL₂a : ℓ₂ < (a₂ - ℓ₂) * L₂) (hL₂b : ℓ₂ * L₂ < b₂ - ℓ₂)
    (N : ℕ) {K₁ K₂ : ℝ} (hK₁0 : 0 ≤ K₁) (hK₂0 : 0 ≤ K₂)
    (hK₁ : ∀ z, |(W₁.symm z) 3| ≤ K₁ * ‖z‖) (hK₂ : ∀ z, |(W₂.symm z) 3| ≤ K₂ * ‖z‖)
    {S : Set (Fin 6 → ℝ)} {K : ℝ≥0} (hF : LipschitzOnWith K fieldVec S)
    {M : ℝ} (hM : ∀ z ∈ S, |z 3| ≤ M)
    -- the first orbit
    (x : ℕ → Fin 6 → ℝ) (d : ℕ → ℝ) (γ : ℕ → ℝ → Fin 6 → ℝ)
    (hseg : ∀ i < N, 0 ≤ d i ∧ Glue.SolOn fieldVec (γ i) (Icc 0 (d i)) ∧ γ i 0 = x i)
    (hS : ∀ i < N, ∀ t ∈ Icc 0 (d i), γ i t ∈ S)
    {u₁ : ℝ → X₁} {s₁ : ℝ → Y₁}
    (o₁ : Cone.BackwardOrbit gu₁ gs₁ (Metric.closedBall (0 : X₁ × Y₁) ρ₁) u₁ s₁ 0)
    (hbase₁ : ‖u₁ 0‖ + ℓ₁ * ρ₁ / a₁ ≤ ρ₁) (hx₀ : x 0 = Lminus.toVec + W₁.symm (u₁ 0, s₁ 0))
    {u₂ : ℝ → X₂} {s₂ : ℝ → Y₂}
    (o₂ : Cone.ForwardOrbit gu₂ gs₂ (Metric.closedBall (0 : X₂ × Y₂) ρ₂) u₂ s₂ 0)
    (hbase₂ : ‖s₂ 0‖ + ℓ₂ * ρ₂ / b₂ ≤ ρ₂) (hxN : x N = Eplus.toVec + W₂.symm (u₂ 0, s₂ 0))
    {Q : ℝ → Fin 6 → ℝ} (hQ : IsSol fun t => State.ofVec (Q t))
    (hpast : ∀ t ≤ 0, Q t = Lminus.toVec + W₁.symm (u₁ t, s₁ t))
    (hpieces : ∀ i < N, ∀ t ∈ Icc 0 (d i), Q (∑ j ∈ Finset.range i, d j + t) = γ i t)
    (hfut : ∀ t, ∑ j ∈ Finset.range N, d j ≤ t →
      Q t = Eplus.toVec + W₂.symm (u₂ (t - ∑ j ∈ Finset.range N, d j),
        s₂ (t - ∑ j ∈ Finset.range N, d j)))
    -- the second orbit
    (x' : ℕ → Fin 6 → ℝ) (d' : ℕ → ℝ) (γ' : ℕ → ℝ → Fin 6 → ℝ)
    (hseg' : ∀ i < N, 0 ≤ d' i ∧ Glue.SolOn fieldVec (γ' i) (Icc 0 (d' i)) ∧ γ' i 0 = x' i)
    (hS' : ∀ i < N, ∀ t ∈ Icc 0 (d' i), γ' i t ∈ S)
    {u₁' : ℝ → X₁} {s₁' : ℝ → Y₁}
    (o₁' : Cone.BackwardOrbit gu₁ gs₁ (Metric.closedBall (0 : X₁ × Y₁) ρ₁) u₁' s₁' 0)
    (hbase₁' : ‖u₁' 0‖ + ℓ₁ * ρ₁ / a₁ ≤ ρ₁) (hx₀' : x' 0 = Lminus.toVec + W₁.symm (u₁' 0, s₁' 0))
    {u₂' : ℝ → X₂} {s₂' : ℝ → Y₂}
    (o₂' : Cone.ForwardOrbit gu₂ gs₂ (Metric.closedBall (0 : X₂ × Y₂) ρ₂) u₂' s₂' 0)
    (hbase₂' : ‖s₂' 0‖ + ℓ₂ * ρ₂ / b₂ ≤ ρ₂) (hxN' : x' N = Eplus.toVec + W₂.symm (u₂' 0, s₂' 0))
    {Q' : ℝ → Fin 6 → ℝ} (hQ' : IsSol fun t => State.ofVec (Q' t))
    (hpast' : ∀ t ≤ 0, Q' t = Lminus.toVec + W₁.symm (u₁' t, s₁' t))
    (hpieces' : ∀ i < N, ∀ t ∈ Icc 0 (d' i), Q' (∑ j ∈ Finset.range i, d' j + t) = γ' i t)
    (hfut' : ∀ t, ∑ j ∈ Finset.range N, d' j ≤ t →
      Q' t = Eplus.toVec + W₂.symm (u₂' (t - ∑ j ∈ Finset.range N, d' j),
        s₂' (t - ∑ j ∈ Finset.range N, d' j))) :
    |CertificateRanges.rot Q - CertificateRanges.rot Q'|
      ≤ (∑ i ∈ Finset.range N, (d i * Real.exp (K * d i) * ‖x i - x' i‖ + M * |d i - d' i|))
        + K₁ * (1 + L₁) * ‖(W₁ : (Fin 6 → ℝ) →L[ℝ] X₁ × Y₁)‖ * ‖x 0 - x' 0‖
          / (a₁ - ℓ₁ - ℓ₁ * L₁)
        + K₂ * (1 + L₂) * ‖(W₂ : (Fin 6 → ℝ) →L[ℝ] X₂ × Y₂)‖ * ‖x N - x' N‖
          / (b₂ - ℓ₂ - ℓ₂ * L₂) := by
  have hd : ∀ i < N, 0 ≤ d i := fun i hi => (hseg i hi).1
  have hd' : ∀ i < N, 0 ≤ d' i := fun i hi => (hseg' i hi).1
  obtain ⟨him, hiT, hdec⟩ := rotation_parts h₁ hL₁ hL₁a hL₁b h₂ hL₂ hL₂a hL₂b d γ N hd o₁ hbase₁
    o₂ hbase₂ (continuous_of_isSol hQ) hpast hpieces hfut hK₁0 hK₂0 hK₁ hK₂
  obtain ⟨him', hiT', hdec'⟩ := rotation_parts h₁ hL₁ hL₁a hL₁b h₂ hL₂ hL₂a hL₂b d' γ' N hd' o₁'
    hbase₁' o₂' hbase₂' (continuous_of_isSol hQ') hpast' hpieces' hfut' hK₁0 hK₂0 hK₁ hK₂
  have hκ₁ : 0 < a₁ - ℓ₁ - ℓ₁ * L₁ := by linarith
  have hκ₂ : 0 < b₂ - ℓ₂ - ℓ₂ * L₂ := by linarith
  have hL3 : Lminus.toVec 3 = 0 := by simp [State.toVec, Lminus]
  have hE3 : Eplus.toVec 3 = 0 := by simp [State.toVec, Eplus]
  -- the pieces
  have hP : |(∑ i ∈ Finset.range N, ∫ t in (0 : ℝ)..d i, γ i t 3)
      - ∑ i ∈ Finset.range N, ∫ t in (0 : ℝ)..d' i, γ' i t 3|
      ≤ ∑ i ∈ Finset.range N, (d i * Real.exp (K * d i) * ‖x i - x' i‖ + M * |d i - d' i|) := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i hi => ?_)
    have hi' := Finset.mem_range.mp hi
    have h := abs_integral_piece_sub_le_var hF hM (hseg i hi').1 (hseg' i hi').1 (hseg i hi').2.1
      (hseg' i hi').2.1 (hS i hi') (hS' i hi')
    rwa [(hseg i hi').2.2, (hseg' i hi').2.2] at h
  -- the tail after the last node, after the time shift
  have hT : |(∫ τ in Ioi (∑ j ∈ Finset.range N, d j), Q τ 3)
      - ∫ τ in Ioi (∑ j ∈ Finset.range N, d' j), Q' τ 3|
      ≤ K₂ * ((1 + L₂) * ‖s₂ 0 - s₂' 0‖) / (b₂ - ℓ₂ - ℓ₂ * L₂) := by
    have hdf := forward_orbits_diff h₂ hL₂ hL₂a hL₂b o₂ o₂'
    have e1 : (∫ τ in Ioi (∑ j ∈ Finset.range N, d j), Q τ 3)
        = ∫ τ in Ioi 0, Q (τ + ∑ j ∈ Finset.range N, d j) 3 :=
      setIntegral_Ioi_eq_shift (fun t => Q t 3) _
    have e2 : (∫ τ in Ioi (∑ j ∈ Finset.range N, d' j), Q' τ 3)
        = ∫ τ in Ioi 0, Q' (τ + ∑ j ∈ Finset.range N, d' j) 3 :=
      setIntegral_Ioi_eq_shift (fun t => Q' t 3) _
    have i1 : IntegrableOn (fun τ => Q (τ + ∑ j ∈ Finset.range N, d j) 3) (Ioi 0) :=
      integrableOn_Ioi_shift (f := fun t => Q t 3) hiT
    have i2 : IntegrableOn (fun τ => Q' (τ + ∑ j ∈ Finset.range N, d' j) 3) (Ioi 0) :=
      integrableOn_Ioi_shift (f := fun t => Q' t 3) hiT'
    rw [e1, e2, ← integral_sub i1 i2]
    refine abs_integral_Ioi_le hκ₂ (mul_nonneg hK₂0 (mul_nonneg (by linarith) (norm_nonneg _)))
      (i1.sub i2) (fun τ hτ => ?_)
    have hq : Q (τ + ∑ j ∈ Finset.range N, d j) = Eplus.toVec + W₂.symm (u₂ τ, s₂ τ) := by
      rw [hfut _ (by linarith), add_sub_cancel_right]
    have hq' : Q' (τ + ∑ j ∈ Finset.range N, d' j) = Eplus.toVec + W₂.symm (u₂' τ, s₂' τ) := by
      rw [hfut' _ (by linarith), add_sub_cancel_right]
    have h1 : Q (τ + ∑ j ∈ Finset.range N, d j) 3 - Q' (τ + ∑ j ∈ Finset.range N, d' j) 3
        = (W₂.symm ((u₂ τ, s₂ τ) - (u₂' τ, s₂' τ))) 3 := by
      rw [hq, hq', map_sub, Pi.add_apply, Pi.add_apply, Pi.sub_apply, hE3]
      ring
    rw [h1, sub_zero]
    calc |(W₂.symm ((u₂ τ, s₂ τ) - (u₂' τ, s₂' τ))) 3|
        ≤ K₂ * ‖(u₂ τ, s₂ τ) - (u₂' τ, s₂' τ)‖ := hK₂ _
      _ ≤ K₂ * ((1 + L₂) * ‖s₂ 0 - s₂' 0‖ * Real.exp (-(b₂ - ℓ₂ - ℓ₂ * L₂) * τ)) :=
          mul_le_mul_of_nonneg_left (hdf τ hτ) hK₂0
      _ = K₂ * ((1 + L₂) * ‖s₂ 0 - s₂' 0‖) * Real.exp (-(b₂ - ℓ₂ - ℓ₂ * L₂) * τ) := by ring
  -- the tail before the first node
  have hB : |(∫ τ in Iic 0, Q τ 3) - ∫ τ in Iic 0, Q' τ 3|
      ≤ K₁ * ((1 + L₁) * ‖u₁ 0 - u₁' 0‖) / (a₁ - ℓ₁ - ℓ₁ * L₁) := by
    have hdb := backward_orbits_diff h₁ hL₁ hL₁a hL₁b o₁ o₁'
    rw [← integral_sub him him']
    refine abs_integral_Iic_le hκ₁ (mul_nonneg hK₁0 (mul_nonneg (by linarith) (norm_nonneg _)))
      (him.sub him') (fun τ hτ => ?_)
    have h1 : Q τ 3 - Q' τ 3 = (W₁.symm ((u₁ τ, s₁ τ) - (u₁' τ, s₁' τ))) 3 := by
      rw [hpast τ hτ, hpast' τ hτ, map_sub, Pi.add_apply, Pi.add_apply, Pi.sub_apply, hL3]
      ring
    rw [h1]
    calc |(W₁.symm ((u₁ τ, s₁ τ) - (u₁' τ, s₁' τ))) 3|
        ≤ K₁ * ‖(u₁ τ, s₁ τ) - (u₁' τ, s₁' τ)‖ := hK₁ _
      _ ≤ K₁ * ((1 + L₁) * ‖u₁ 0 - u₁' 0‖ * Real.exp ((a₁ - ℓ₁ - ℓ₁ * L₁) * τ)) :=
          mul_le_mul_of_nonneg_left (hdb τ hτ) hK₁0
      _ = K₁ * ((1 + L₁) * ‖u₁ 0 - u₁' 0‖) * Real.exp ((a₁ - ℓ₁ - ℓ₁ * L₁) * τ) := by ring
  -- the base points through the end nodes
  have hu : ‖u₁ 0 - u₁' 0‖ ≤ ‖(W₁ : (Fin 6 → ℝ) →L[ℝ] X₁ × Y₁)‖ * ‖x 0 - x' 0‖ := by
    have h := norm_fst_le ((u₁ 0, s₁ 0) - (u₁' 0, s₁' 0))
    exact le_trans h (norm_sub_le_of_base W₁ _ hx₀ hx₀')
  have hs : ‖s₂ 0 - s₂' 0‖ ≤ ‖(W₂ : (Fin 6 → ℝ) →L[ℝ] X₂ × Y₂)‖ * ‖x N - x' N‖ := by
    have h := norm_snd_le ((u₂ 0, s₂ 0) - (u₂' 0, s₂' 0))
    exact le_trans h (norm_sub_le_of_base W₂ _ hxN hxN')
  have hB' : K₁ * ((1 + L₁) * ‖u₁ 0 - u₁' 0‖) / (a₁ - ℓ₁ - ℓ₁ * L₁)
      ≤ K₁ * (1 + L₁) * ‖(W₁ : (Fin 6 → ℝ) →L[ℝ] X₁ × Y₁)‖ * ‖x 0 - x' 0‖
          / (a₁ - ℓ₁ - ℓ₁ * L₁) := by
    apply div_le_div_of_nonneg_right _ hκ₁.le
    have hc : 0 ≤ K₁ * (1 + L₁) := mul_nonneg hK₁0 (by linarith)
    have h := mul_le_mul_of_nonneg_left hu hc
    calc K₁ * ((1 + L₁) * ‖u₁ 0 - u₁' 0‖) = K₁ * (1 + L₁) * ‖u₁ 0 - u₁' 0‖ := by ring
      _ ≤ K₁ * (1 + L₁) * (‖(W₁ : (Fin 6 → ℝ) →L[ℝ] X₁ × Y₁)‖ * ‖x 0 - x' 0‖) := h
      _ = K₁ * (1 + L₁) * ‖(W₁ : (Fin 6 → ℝ) →L[ℝ] X₁ × Y₁)‖ * ‖x 0 - x' 0‖ := by ring
  have hT' : K₂ * ((1 + L₂) * ‖s₂ 0 - s₂' 0‖) / (b₂ - ℓ₂ - ℓ₂ * L₂)
      ≤ K₂ * (1 + L₂) * ‖(W₂ : (Fin 6 → ℝ) →L[ℝ] X₂ × Y₂)‖ * ‖x N - x' N‖
          / (b₂ - ℓ₂ - ℓ₂ * L₂) := by
    apply div_le_div_of_nonneg_right _ hκ₂.le
    have hc : 0 ≤ K₂ * (1 + L₂) := mul_nonneg hK₂0 (by linarith)
    have h := mul_le_mul_of_nonneg_left hs hc
    calc K₂ * ((1 + L₂) * ‖s₂ 0 - s₂' 0‖) = K₂ * (1 + L₂) * ‖s₂ 0 - s₂' 0‖ := by ring
      _ ≤ K₂ * (1 + L₂) * (‖(W₂ : (Fin 6 → ℝ) →L[ℝ] X₂ × Y₂)‖ * ‖x N - x' N‖) := h
      _ = K₂ * (1 + L₂) * ‖(W₂ : (Fin 6 → ℝ) →L[ℝ] X₂ × Y₂)‖ * ‖x N - x' N‖ := by ring
  unfold CertificateRanges.rot
  rw [hdec, hdec']
  have a1 := abs_le.mp hP
  have a2 := abs_le.mp hT
  have a3 := abs_le.mp hB
  rw [abs_le]
  constructor
  · linarith only [a1.1, a2.1, a3.1, hB', hT']
  · linarith only [a1.2, a2.2, a3.2, hB', hT']

/-- **Continuity of the rotation along a certified family.** For each parameter `σ ∈ I` a
certificate (rest-point data fixed for the interval, nodes `x σ`, durations `d σ`, pieces
`γ σ`, and the connecting orbit `Q σ` that `admissible_of_certificate` builds from them). If all
pieces lie in a set `S` on which `fieldVec` is Lipschitz and coordinate `3` is bounded, and the
nodes and durations depend continuously on `σ`, the rotation `rot (Q σ)` is continuous on `I`.
See the header for the source of each hypothesis. -/
theorem rotation_continuousOn_family
    (h₁ : Perron.Hyp A₁ D₁ (fun z => gu₁ z - A₁ z.1) (fun z => gs₁ z - D₁ z.2) a₁ b₁ ℓ₁ ρ₁)
    (hL₁ : 0 < L₁) (hL₁a : ℓ₁ < (b₁ - ℓ₁) * L₁) (hL₁b : ℓ₁ * L₁ < a₁ - ℓ₁)
    (h₂ : Perron.Hyp A₂ D₂ (fun z => gu₂ z - A₂ z.1) (fun z => gs₂ z - D₂ z.2) a₂ b₂ ℓ₂ ρ₂)
    (hL₂ : 0 < L₂) (hL₂a : ℓ₂ < (a₂ - ℓ₂) * L₂) (hL₂b : ℓ₂ * L₂ < b₂ - ℓ₂)
    (N : ℕ) {K₁ K₂ : ℝ} (hK₁0 : 0 ≤ K₁) (hK₂0 : 0 ≤ K₂)
    (hK₁ : ∀ z, |(W₁.symm z) 3| ≤ K₁ * ‖z‖) (hK₂ : ∀ z, |(W₂.symm z) 3| ≤ K₂ * ‖z‖)
    {S : Set (Fin 6 → ℝ)} {K : ℝ≥0} (hF : LipschitzOnWith K fieldVec S)
    {M : ℝ} (hM : ∀ z ∈ S, |z 3| ≤ M)
    (I : Set ℝ) (x : ℝ → ℕ → Fin 6 → ℝ) (d : ℝ → ℕ → ℝ) (γ : ℝ → ℕ → ℝ → Fin 6 → ℝ)
    (u₁ : ℝ → ℝ → X₁) (s₁ : ℝ → ℝ → Y₁) (u₂ : ℝ → ℝ → X₂) (s₂ : ℝ → ℝ → Y₂)
    (Q : ℝ → ℝ → Fin 6 → ℝ)
    (hseg : ∀ σ ∈ I, ∀ i < N,
      0 ≤ d σ i ∧ Glue.SolOn fieldVec (γ σ i) (Icc 0 (d σ i)) ∧ γ σ i 0 = x σ i)
    (hS : ∀ σ ∈ I, ∀ i < N, ∀ t ∈ Icc 0 (d σ i), γ σ i t ∈ S)
    (o₁ : ∀ σ ∈ I,
      Cone.BackwardOrbit gu₁ gs₁ (Metric.closedBall (0 : X₁ × Y₁) ρ₁) (u₁ σ) (s₁ σ) 0)
    (hbase₁ : ∀ σ ∈ I, ‖u₁ σ 0‖ + ℓ₁ * ρ₁ / a₁ ≤ ρ₁)
    (hx₀ : ∀ σ ∈ I, x σ 0 = Lminus.toVec + W₁.symm (u₁ σ 0, s₁ σ 0))
    (o₂ : ∀ σ ∈ I,
      Cone.ForwardOrbit gu₂ gs₂ (Metric.closedBall (0 : X₂ × Y₂) ρ₂) (u₂ σ) (s₂ σ) 0)
    (hbase₂ : ∀ σ ∈ I, ‖s₂ σ 0‖ + ℓ₂ * ρ₂ / b₂ ≤ ρ₂)
    (hxN : ∀ σ ∈ I, x σ N = Eplus.toVec + W₂.symm (u₂ σ 0, s₂ σ 0))
    (hQ : ∀ σ ∈ I, IsSol fun t => State.ofVec (Q σ t))
    (hpast : ∀ σ ∈ I, ∀ t ≤ 0, Q σ t = Lminus.toVec + W₁.symm (u₁ σ t, s₁ σ t))
    (hpieces : ∀ σ ∈ I, ∀ i < N, ∀ t ∈ Icc 0 (d σ i),
      Q σ (∑ j ∈ Finset.range i, d σ j + t) = γ σ i t)
    (hfut : ∀ σ ∈ I, ∀ t, ∑ j ∈ Finset.range N, d σ j ≤ t →
      Q σ t = Eplus.toVec + W₂.symm (u₂ σ (t - ∑ j ∈ Finset.range N, d σ j),
        s₂ σ (t - ∑ j ∈ Finset.range N, d σ j)))
    (hxc : ∀ i ≤ N, ContinuousOn (fun σ => x σ i) I)
    (hdc : ∀ i < N, ContinuousOn (fun σ => d σ i) I) :
    ContinuousOn (fun σ => CertificateRanges.rot (Q σ)) I := by
  intro σ₀ hσ₀
  have hle : ∀ σ ∈ I, |CertificateRanges.rot (Q σ) - CertificateRanges.rot (Q σ₀)|
      ≤ (∑ i ∈ Finset.range N, (d σ₀ i * Real.exp (K * d σ₀ i) * ‖x σ₀ i - x σ i‖
          + M * |d σ₀ i - d σ i|))
        + K₁ * (1 + L₁) * ‖(W₁ : (Fin 6 → ℝ) →L[ℝ] X₁ × Y₁)‖ * ‖x σ₀ 0 - x σ 0‖
          / (a₁ - ℓ₁ - ℓ₁ * L₁)
        + K₂ * (1 + L₂) * ‖(W₂ : (Fin 6 → ℝ) →L[ℝ] X₂ × Y₂)‖ * ‖x σ₀ N - x σ N‖
          / (b₂ - ℓ₂ - ℓ₂ * L₂) := by
    intro σ hσ
    rw [abs_sub_comm]
    exact rotation_sub_le_var h₁ hL₁ hL₁a hL₁b h₂ hL₂ hL₂a hL₂b N hK₁0 hK₂0 hK₁ hK₂ hF hM
      (x σ₀) (d σ₀) (γ σ₀) (hseg σ₀ hσ₀) (hS σ₀ hσ₀) (o₁ σ₀ hσ₀) (hbase₁ σ₀ hσ₀) (hx₀ σ₀ hσ₀)
      (o₂ σ₀ hσ₀) (hbase₂ σ₀ hσ₀) (hxN σ₀ hσ₀) (hQ σ₀ hσ₀) (hpast σ₀ hσ₀) (hpieces σ₀ hσ₀)
      (hfut σ₀ hσ₀)
      (x σ) (d σ) (γ σ) (hseg σ hσ) (hS σ hσ) (o₁ σ hσ) (hbase₁ σ hσ) (hx₀ σ hσ)
      (o₂ σ hσ) (hbase₂ σ hσ) (hxN σ hσ) (hQ σ hσ) (hpast σ hσ) (hpieces σ hσ) (hfut σ hσ)
  have hB : ContinuousOn (fun σ =>
      (∑ i ∈ Finset.range N, (d σ₀ i * Real.exp (K * d σ₀ i) * ‖x σ₀ i - x σ i‖
          + M * |d σ₀ i - d σ i|))
        + K₁ * (1 + L₁) * ‖(W₁ : (Fin 6 → ℝ) →L[ℝ] X₁ × Y₁)‖ * ‖x σ₀ 0 - x σ 0‖
          / (a₁ - ℓ₁ - ℓ₁ * L₁)
        + K₂ * (1 + L₂) * ‖(W₂ : (Fin 6 → ℝ) →L[ℝ] X₂ × Y₂)‖ * ‖x σ₀ N - x σ N‖
          / (b₂ - ℓ₂ - ℓ₂ * L₂)) I := by
    refine ((continuousOn_finsetSum _ fun i hi => ?_).add ?_).add ?_
    · have hi' := Finset.mem_range.mp hi
      exact (continuousOn_const.mul (continuousOn_const.sub (hxc i hi'.le)).norm).add
        (continuousOn_const.mul (continuousOn_const.sub (hdc i hi')).abs)
    · exact (continuousOn_const.mul (continuousOn_const.sub (hxc 0 (Nat.zero_le N))).norm).div_const _
    · exact (continuousOn_const.mul (continuousOn_const.sub (hxc N le_rfl)).norm).div_const _
  have ht := hB σ₀ hσ₀
  rw [ContinuousWithinAt] at ht
  simp only [sub_self, norm_zero, abs_zero, mul_zero, add_zero, Finset.sum_const_zero,
    zero_div] at ht
  show Tendsto (fun σ => CertificateRanges.rot (Q σ)) (𝓝[I] σ₀)
    (𝓝 (CertificateRanges.rot (Q σ₀)))
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  rw [Real.norm_eq_abs]
  exact hle σ hσ

end parts

/-! ### One interval of a chain, bundled -/

/-- **The certificates of one parameter interval `I`, as a family in `σ ∈ I`.** The fields are
the hypotheses of `rotation_continuousOn_family`; see the header for the source of each. -/
structure CertifiedFamily (X₁ Y₁ X₂ Y₂ : Type*)
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [CompleteSpace Y₂]
    (I : Set ℝ) where
  -- the Lagrange rest point (frame and data of this interval)
  W₁ : (Fin 6 → ℝ) ≃L[ℝ] X₁ × Y₁
  gu₁ : X₁ × Y₁ → X₁
  gs₁ : X₁ × Y₁ → Y₁
  A₁ : X₁ →L[ℝ] X₁
  D₁ : Y₁ →L[ℝ] Y₁
  a₁ : ℝ
  b₁ : ℝ
  ℓ₁ : ℝ
  ρ₁ : ℝ
  L₁ : ℝ
  h₁ : Perron.Hyp A₁ D₁ (fun z => gu₁ z - A₁ z.1) (fun z => gs₁ z - D₁ z.2) a₁ b₁ ℓ₁ ρ₁
  hL₁ : 0 < L₁
  hL₁a : ℓ₁ < (b₁ - ℓ₁) * L₁
  hL₁b : ℓ₁ * L₁ < a₁ - ℓ₁
  -- the Euler rest point
  W₂ : (Fin 6 → ℝ) ≃L[ℝ] X₂ × Y₂
  gu₂ : X₂ × Y₂ → X₂
  gs₂ : X₂ × Y₂ → Y₂
  A₂ : X₂ →L[ℝ] X₂
  D₂ : Y₂ →L[ℝ] Y₂
  a₂ : ℝ
  b₂ : ℝ
  ℓ₂ : ℝ
  ρ₂ : ℝ
  L₂ : ℝ
  h₂ : Perron.Hyp A₂ D₂ (fun z => gu₂ z - A₂ z.1) (fun z => gs₂ z - D₂ z.2) a₂ b₂ ℓ₂ ρ₂
  hL₂ : 0 < L₂
  hL₂a : ℓ₂ < (a₂ - ℓ₂) * L₂
  hL₂b : ℓ₂ * L₂ < b₂ - ℓ₂
  -- the coordinate `3` in the two frames
  K₁ : ℝ
  K₂ : ℝ
  hK₁0 : 0 ≤ K₁
  hK₂0 : 0 ≤ K₂
  hK₁ : ∀ z, |(W₁.symm z) 3| ≤ K₁ * ‖z‖
  hK₂ : ∀ z, |(W₂.symm z) 3| ≤ K₂ * ‖z‖
  -- the set containing the pieces
  S : Set (Fin 6 → ℝ)
  K : ℝ≥0
  hF : LipschitzOnWith K fieldVec S
  M : ℝ
  hM : ∀ z ∈ S, |z 3| ≤ M
  -- the certificates
  N : ℕ
  x : ℝ → ℕ → Fin 6 → ℝ
  d : ℝ → ℕ → ℝ
  γ : ℝ → ℕ → ℝ → Fin 6 → ℝ
  u₁ : ℝ → ℝ → X₁
  s₁ : ℝ → ℝ → Y₁
  u₂ : ℝ → ℝ → X₂
  s₂ : ℝ → ℝ → Y₂
  Q : ℝ → ℝ → Fin 6 → ℝ
  hseg : ∀ σ ∈ I, ∀ i < N,
    0 ≤ d σ i ∧ Glue.SolOn fieldVec (γ σ i) (Icc 0 (d σ i)) ∧ γ σ i 0 = x σ i
  hS : ∀ σ ∈ I, ∀ i < N, ∀ t ∈ Icc 0 (d σ i), γ σ i t ∈ S
  o₁ : ∀ σ ∈ I,
    Cone.BackwardOrbit gu₁ gs₁ (Metric.closedBall (0 : X₁ × Y₁) ρ₁) (u₁ σ) (s₁ σ) 0
  hbase₁ : ∀ σ ∈ I, ‖u₁ σ 0‖ + ℓ₁ * ρ₁ / a₁ ≤ ρ₁
  hx₀ : ∀ σ ∈ I, x σ 0 = Lminus.toVec + W₁.symm (u₁ σ 0, s₁ σ 0)
  o₂ : ∀ σ ∈ I,
    Cone.ForwardOrbit gu₂ gs₂ (Metric.closedBall (0 : X₂ × Y₂) ρ₂) (u₂ σ) (s₂ σ) 0
  hbase₂ : ∀ σ ∈ I, ‖s₂ σ 0‖ + ℓ₂ * ρ₂ / b₂ ≤ ρ₂
  hxN : ∀ σ ∈ I, x σ N = Eplus.toVec + W₂.symm (u₂ σ 0, s₂ σ 0)
  hQ : ∀ σ ∈ I, IsSol fun t => State.ofVec (Q σ t)
  hpast : ∀ σ ∈ I, ∀ t ≤ 0, Q σ t = Lminus.toVec + W₁.symm (u₁ σ t, s₁ σ t)
  hpieces : ∀ σ ∈ I, ∀ i < N, ∀ t ∈ Icc 0 (d σ i),
    Q σ (∑ j ∈ Finset.range i, d σ j + t) = γ σ i t
  hfut : ∀ σ ∈ I, ∀ t, ∑ j ∈ Finset.range N, d σ j ≤ t →
    Q σ t = Eplus.toVec + W₂.symm (u₂ σ (t - ∑ j ∈ Finset.range N, d σ j),
      s₂ σ (t - ∑ j ∈ Finset.range N, d σ j))
  -- continuity in the parameter (the Krawczyk solution map; the durations)
  hxc : ∀ i ≤ N, ContinuousOn (fun σ => x σ i) I
  hdc : ∀ i < N, ContinuousOn (fun σ => d σ i) I

/-- The rotation of a certified family is continuous in the parameter. -/
theorem CertifiedFamily.continuousOn_rot {X₁ Y₁ X₂ Y₂ : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [CompleteSpace Y₂]
    {I : Set ℝ} (F : CertifiedFamily X₁ Y₁ X₂ Y₂ I) :
    ContinuousOn (fun σ => CertificateRanges.rot (F.Q σ)) I :=
  rotation_continuousOn_family F.h₁ F.hL₁ F.hL₁a F.hL₁b F.h₂ F.hL₂ F.hL₂a F.hL₂b F.N F.hK₁0
    F.hK₂0 F.hK₁ F.hK₂ F.hF F.hM I F.x F.d F.γ F.u₁ F.s₁ F.u₂ F.s₂ F.Q F.hseg F.hS F.o₁
    F.hbase₁ F.hx₀ F.o₂ F.hbase₂ F.hxN F.hQ F.hpast F.hpieces F.hfut F.hxc F.hdc

/-! ### From the parameter to the space of orbits -/

/-- A function whose composition with a map continuous on a compact set is continuous there is
continuous on the image (the image of a compact set in a Hausdorff space carries the quotient
topology). No injectivity is needed. -/
theorem continuousOn_image_of_comp {E : Type*} [TopologicalSpace E] [T2Space E] {φ : ℝ → E}
    {I : Set ℝ} (hI : IsCompact I) (hφ : ContinuousOn φ I) {g : E → ℝ}
    (hg : ContinuousOn (fun σ => g (φ σ)) I) : ContinuousOn g (φ '' I) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨φ '' (I ∩ (fun σ => g (φ σ)) ⁻¹' t), ?_, ?_⟩
  · have hc : IsClosed (I ∩ (fun σ => g (φ σ)) ⁻¹' t) :=
      hg.preimage_isClosed_of_isClosed hI.isClosed ht
    exact ((hI.of_isClosed_subset hc inter_subset_left).image_of_continuousOn
      (hφ.mono inter_subset_left)).isClosed
  · ext y
    constructor
    · rintro ⟨hy, σ, hσ, rfl⟩
      exact ⟨⟨σ, ⟨hσ, hy⟩, rfl⟩, σ, hσ, rfl⟩
    · rintro ⟨⟨σ, ⟨hσ, hgt⟩, rfl⟩, -⟩
      exact ⟨hgt, σ, hσ, rfl⟩

/-- Continuity on finitely many closed sets gives continuity on their union. -/
theorem continuousOn_biUnion_Iic {E : Type*} [TopologicalSpace E] {K : ℕ} {P : ℕ → Set E}
    (hcl : ∀ k ≤ K, IsClosed (P k)) {g : E → ℝ} (hg : ∀ k ≤ K, ContinuousOn g (P k)) :
    ContinuousOn g (⋃ k ∈ Iic K, P k) := by
  intro y _
  rw [ContinuousWithinAt, nhdsWithin_biUnion (finite_Iic K), tendsto_iSup]
  intro k
  rw [tendsto_iSup]
  intro hk
  have hk' := mem_Iic.mp hk
  by_cases hyk : y ∈ P k
  · exact hg k hk' y hyk
  · have h : 𝓝[P k] y = ⊥ := by
      rw [← not_neBot, ← mem_closure_iff_nhdsWithin_neBot, (hcl k hk').closure_eq]
      exact hyk
    rw [h]
    exact tendsto_bot

/-- **The hypotheses `hP`, `hne`, `hΔ` of `chain_range`.** The pieces are the images of the
parameter intervals `[-w k, w k]` under the Krawczyk solution maps `φ k` (continuous on the
interval), in a Hausdorff space `E`; if `σ ↦ Δ (φ k σ)` is continuous on each interval, the
pieces are preconnected and nonempty and `Δ` is continuous on their union. -/
theorem chain_pieces {E : Type*} [TopologicalSpace E] [T2Space E] (K : ℕ) (w : ℕ → ℝ)
    (hw : ∀ k ≤ K, 0 ≤ w k) (φ : ℕ → ℝ → E)
    (hφ : ∀ k ≤ K, ContinuousOn (φ k) (Icc (-w k) (w k))) (Δ : E → ℝ)
    (hrot : ∀ k ≤ K, ContinuousOn (fun σ => Δ (φ k σ)) (Icc (-w k) (w k))) :
    (∀ k ≤ K, IsPreconnected (φ k '' Icc (-w k) (w k))) ∧
    (∀ k ≤ K, (φ k '' Icc (-w k) (w k)).Nonempty) ∧
    ContinuousOn Δ (⋃ k ∈ Iic K, φ k '' Icc (-w k) (w k)) := by
  refine ⟨fun k hk => isPreconnected_Icc.image _ (hφ k hk), fun k hk => ?_, ?_⟩
  · exact ⟨φ k (w k), w k, ⟨by linarith [hw k hk], le_rfl⟩, rfl⟩
  · refine continuousOn_biUnion_Iic (fun k hk => ?_) (fun k hk => ?_)
    · exact (isCompact_Icc.image_of_continuousOn (hφ k hk)).isClosed
    · exact continuousOn_image_of_comp isCompact_Icc (hφ k hk) (hrot k hk)

/-- The join of the verifier (the same orbit at a parameter of interval `k` and one of interval
`k + 1`) gives `hjoin` of `chain_range`. -/
theorem chain_join {E : Type*} (K : ℕ) (w : ℕ → ℝ) (φ : ℕ → ℝ → E)
    (hjoin' : ∀ k < K, ∃ σ ∈ Icc (-w k) (w k), ∃ σ' ∈ Icc (-w (k + 1)) (w (k + 1)),
      φ k σ = φ (k + 1) σ') :
    ∀ k < K, (φ k '' Icc (-w k) (w k) ∩ φ (k + 1) '' Icc (-w (k + 1)) (w (k + 1))).Nonempty := by
  intro k hk
  obtain ⟨σ, hσ, σ', hσ', he⟩ := hjoin' k hk
  exact ⟨φ k σ, ⟨σ, hσ, rfl⟩, ⟨σ', hσ', he.symm⟩⟩

section chain

variable {X₁ Y₁ X₂ Y₂ : Type*}
  [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
  [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
  [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [CompleteSpace Y₂]

/-- **`hΔ` (with `hP`, `hne`) from certified families.** For each interval `k ≤ K` a certified
family `F k` over `[-w k, w k]` whose orbit at `σ` is `φ k σ` with rotation `Δ (φ k σ)`. -/
theorem chain_hΔ_of_families {E : Type*} [TopologicalSpace E] [T2Space E] (K : ℕ) (w : ℕ → ℝ)
    (hw : ∀ k ≤ K, 0 ≤ w k) (φ : ℕ → ℝ → E)
    (hφ : ∀ k ≤ K, ContinuousOn (φ k) (Icc (-w k) (w k))) (Δ : E → ℝ)
    (F : ∀ k : ℕ, CertifiedFamily X₁ Y₁ X₂ Y₂ (Icc (-w k) (w k)))
    (hrot : ∀ k ≤ K, ∀ σ ∈ Icc (-w k) (w k), Δ (φ k σ) = CertificateRanges.rot ((F k).Q σ)) :
    (∀ k ≤ K, IsPreconnected (φ k '' Icc (-w k) (w k))) ∧
    (∀ k ≤ K, (φ k '' Icc (-w k) (w k)).Nonempty) ∧
    ContinuousOn Δ (⋃ k ∈ Iic K, φ k '' Icc (-w k) (w k)) :=
  chain_pieces K w hw φ hφ Δ fun k hk =>
    (F k).continuousOn_rot.congr fun σ hσ => hrot k hk σ hσ

/-- **`chain_range` with the pieces, the joins and the continuity of the rotation discharged.**
The remaining hypotheses are the certificate statement `hcert`, the branch hypothesis `hmod`, the
printed enclosures `henc` and the branch check `hwin`, exactly as in
`CertificateRanges.chain_range`. -/
theorem chain_range_of_families {E : Type*} [TopologicalSpace E] [T2Space E] (K : ℕ)
    (w : ℕ → ℝ) (hw : ∀ k ≤ K, 0 ≤ w k) (φ : ℕ → ℝ → E)
    (hφ : ∀ k ≤ K, ContinuousOn (φ k) (Icc (-w k) (w k)))
    (hjoin' : ∀ k < K, ∃ σ ∈ Icc (-w k) (w k), ∃ σ' ∈ Icc (-w (k + 1)) (w (k + 1)),
      φ k σ = φ (k + 1) σ')
    (Δ : E → ℝ) (F : ∀ k : ℕ, CertifiedFamily X₁ Y₁ X₂ Y₂ (Icc (-w k) (w k)))
    (hrot : ∀ k ≤ K, ∀ σ ∈ Icc (-w k) (w k), Δ (φ k σ) = CertificateRanges.rot ((F k).Q σ))
    (S T : ℕ → E → ℝ)
    (hcert : ∀ k ≤ K, ∀ x ∈ φ k '' Icc (-w k) (w k),
      CertificateRanges.CertifiedAt (Δ x) (S k x) (T k x))
    (c : ℕ → E → ℝ)
    (hmod : ∀ k ≤ K, ∃ n : ℤ, ∀ x ∈ φ k '' Icc (-w k) (w k), c k x = S k x + n * (2 * Real.pi))
    (lo hi : ℕ → ℝ)
    (henc : ∀ k ≤ K, ∀ x ∈ φ k '' Icc (-w k) (w k), lo k ≤ c k x - T k x ∧ c k x + T k x ≤ hi k)
    (hwin : ∀ k < K, max (hi k) (hi (k + 1)) - min (lo k) (lo (k + 1)) < 2 * Real.pi) :
    ∃ N : ℤ, ∀ y ∈ Icc (hi 0) (lo K) ∪ Icc (hi K) (lo 0),
      y - N * (2 * Real.pi) ∈ Reduced.AdmissibleRotations := by
  obtain ⟨hP, hne, hΔ⟩ := chain_hΔ_of_families K w hw φ hφ Δ F hrot
  exact CertificateRanges.chain_range K (fun k => φ k '' Icc (-w k) (w k)) hP hne
    (chain_join K w φ hjoin') Δ hΔ S T hcert c hmod lo hi henc hwin

end chain

end CollinearScattering.RotationContinuityChain
