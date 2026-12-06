import CollinearScattering.TailContinuity

/-!
# The rotation of a certified orbit depends continuously on its nodes

The chain lemma (`chain_values_mod`) assumes that the rotation is a continuous function on a
certified family. This file proves the statement behind that hypothesis: for two certified orbits
with the same layout (same durations of the pieces, same data at the two rest points) the
rotations differ by at most a constant times the distance of the nodes
(`rotation_sub_le`). The three contributions are

* the pieces: two solutions of `x' = F(x)` on `[0, d]` in a set on which `F` is Lipschitz with
  constant `K` satisfy `|∫_0^d (γ - γ')·3| ≤ d exp(K d) |γ(0) - γ'(0)|` (Gronwall);
* the two tails (`TailContinuity.lean`).

Hence along a family whose nodes depend continuously on a parameter, the rotation is continuous.
The Lipschitz constant `K` of the reduced field near the pieces is a hypothesis (a bound on its
Jacobian on a neighbourhood of the pieces).
-/

namespace CollinearScattering.Reduced

open Set Filter Topology MeasureTheory
open scoped NNReal

/-- Two solution pieces with nearby initial values: the integrals of the coordinate `3` differ by
at most `d exp(K d)` times the distance of the initial values. -/
lemma abs_integral_piece_sub_le {F : (Fin 6 → ℝ) → (Fin 6 → ℝ)} {S : Set (Fin 6 → ℝ)} {K : ℝ≥0}
    (hF : LipschitzOnWith K F S) {γ γ' : ℝ → Fin 6 → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hγ : Glue.SolOn F γ (Icc 0 d)) (hγ' : Glue.SolOn F γ' (Icc 0 d))
    (hS : ∀ t ∈ Icc 0 d, γ t ∈ S) (hS' : ∀ t ∈ Icc 0 d, γ' t ∈ S) :
    |(∫ t in (0 : ℝ)..d, γ t 3) - ∫ t in (0 : ℝ)..d, γ' t 3|
      ≤ d * Real.exp (K * d) * ‖γ 0 - γ' 0‖ := by
  have hc : ContinuousOn γ (Icc 0 d) := fun t ht => (hγ t ht).continuousWithinAt
  have hc' : ContinuousOn γ' (Icc 0 d) := fun t ht => (hγ' t ht).continuousWithinAt
  have hder : ∀ {g : ℝ → Fin 6 → ℝ}, Glue.SolOn F g (Icc 0 d) → ∀ t ∈ Ico (0 : ℝ) d,
      HasDerivWithinAt g (F (g t)) (Ici t) t := fun hg t ht =>
    (hg t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun _ => F) (s := fun _ => S)
    (fun _ _ => hF) hc (hder hγ) (fun t ht => hS t ⟨ht.1, ht.2.le⟩) hc' (hder hγ')
    (fun t ht => hS' t ⟨ht.1, ht.2.le⟩) (le_refl (dist (γ 0) (γ' 0)))
  have hb : ∀ t ∈ Icc (0 : ℝ) d, |γ t 3 - γ' t 3| ≤ Real.exp (K * d) * ‖γ 0 - γ' 0‖ := by
    intro t ht
    have h1 := hdist t ht
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at h1
    have h2 : |γ t 3 - γ' t 3| ≤ ‖γ t - γ' t‖ := by
      have := norm_le_pi_norm (γ t - γ' t) 3
      rwa [Real.norm_eq_abs] at this
    have h3 : Real.exp (K * t) ≤ Real.exp (K * d) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)
    calc |γ t 3 - γ' t 3| ≤ ‖γ t - γ' t‖ := h2
      _ ≤ ‖γ 0 - γ' 0‖ * Real.exp (K * t) := h1
      _ ≤ ‖γ 0 - γ' 0‖ * Real.exp (K * d) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = Real.exp (K * d) * ‖γ 0 - γ' 0‖ := mul_comm _ _
  have hi : IntervalIntegrable (fun t => γ t 3) volume 0 d := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hd]
    exact (continuous_apply 3).comp_continuousOn hc
  have hi' : IntervalIntegrable (fun t => γ' t 3) volume 0 d := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hd]
    exact (continuous_apply 3).comp_continuousOn hc'
  rw [← intervalIntegral.integral_sub hi hi']
  have h4 := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => γ t 3 - γ' t 3) (a := 0) (b := d) (C := Real.exp (K * d) * ‖γ 0 - γ' 0‖)
    (fun t ht => by
      rw [Set.uIoc_of_le hd] at ht
      rw [Real.norm_eq_abs]
      exact hb t ⟨ht.1.le, ht.2⟩)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hd] at h4
  calc |∫ t in (0 : ℝ)..d, (γ t 3 - γ' t 3)| ≤ Real.exp (K * d) * ‖γ 0 - γ' 0‖ * d := h4
    _ = d * Real.exp (K * d) * ‖γ 0 - γ' 0‖ := by ring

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

/-- The rotation of a certified orbit as the sum of three parts, with the integrability of the
two tails. (The computation inside `rotation_enclosure`, stated as an identity.) -/
theorem rotation_parts
    (h₁ : Perron.Hyp A₁ D₁ (fun z => gu₁ z - A₁ z.1) (fun z => gs₁ z - D₁ z.2) a₁ b₁ ℓ₁ ρ₁)
    (hL₁ : 0 < L₁) (hL₁a : ℓ₁ < (b₁ - ℓ₁) * L₁) (hL₁b : ℓ₁ * L₁ < a₁ - ℓ₁)
    (h₂ : Perron.Hyp A₂ D₂ (fun z => gu₂ z - A₂ z.1) (fun z => gs₂ z - D₂ z.2) a₂ b₂ ℓ₂ ρ₂)
    (hL₂ : 0 < L₂) (hL₂a : ℓ₂ < (a₂ - ℓ₂) * L₂) (hL₂b : ℓ₂ * L₂ < b₂ - ℓ₂)
    (d : ℕ → ℝ) (γ : ℕ → ℝ → Fin 6 → ℝ) (N : ℕ) (hd : ∀ i < N, 0 ≤ d i)
    {u₁ : ℝ → X₁} {s₁ : ℝ → Y₁}
    (o₁ : Cone.BackwardOrbit gu₁ gs₁ (Metric.closedBall (0 : X₁ × Y₁) ρ₁) u₁ s₁ 0)
    (hbase₁ : ‖u₁ 0‖ + ℓ₁ * ρ₁ / a₁ ≤ ρ₁)
    {u₂ : ℝ → X₂} {s₂ : ℝ → Y₂}
    (o₂ : Cone.ForwardOrbit gu₂ gs₂ (Metric.closedBall (0 : X₂ × Y₂) ρ₂) u₂ s₂ 0)
    (hbase₂ : ‖s₂ 0‖ + ℓ₂ * ρ₂ / b₂ ≤ ρ₂)
    {Q : ℝ → Fin 6 → ℝ} (hQc : Continuous Q)
    (hpast : ∀ t ≤ 0, Q t = Lminus.toVec + W₁.symm (u₁ t, s₁ t))
    (hpieces : ∀ i < N, ∀ t ∈ Icc 0 (d i), Q (∑ j ∈ Finset.range i, d j + t) = γ i t)
    (hfut : ∀ t, ∑ j ∈ Finset.range N, d j ≤ t →
      Q t = Eplus.toVec + W₂.symm (u₂ (t - ∑ j ∈ Finset.range N, d j),
        s₂ (t - ∑ j ∈ Finset.range N, d j)))
    {K₁ K₂ : ℝ} (hK₁0 : 0 ≤ K₁) (hK₂0 : 0 ≤ K₂)
    (hK₁ : ∀ z, |(W₁.symm z) 3| ≤ K₁ * ‖z‖) (hK₂ : ∀ z, |(W₂.symm z) 3| ≤ K₂ * ‖z‖) :
    IntegrableOn (fun τ => Q τ 3) (Iic 0) ∧
    IntegrableOn (fun τ => Q τ 3) (Ioi (∑ j ∈ Finset.range N, d j)) ∧
    (∫ τ in Ioi 0, Q τ 3) + ∫ τ in Iic 0, Q τ 3
      = (∑ i ∈ Finset.range N, ∫ t in (0 : ℝ)..d i, γ i t 3)
        + (∫ τ in Ioi (∑ j ∈ Finset.range N, d j), Q τ 3) + ∫ τ in Iic 0, Q τ 3 := by
  have hT0 : 0 ≤ ∑ j ∈ Finset.range N, d j :=
    Finset.sum_nonneg fun j hj => hd j (Finset.mem_range.mp hj)
  obtain ⟨Φ, -, hΦ, -, -⟩ := Perron.exists_unstable_manifold_of_fderiv h₁ hL₁ hL₁a hL₁b
  obtain ⟨-, hcone₁, hdec₁⟩ := hΦ u₁ s₁ o₁ hbase₁
  obtain ⟨Ψ, -, hΨ, -, -⟩ := Perron.exists_stable_manifold_of_fderiv h₂ hL₂ hL₂a hL₂b
  obtain ⟨-, hcone₂, hdec₂⟩ := hΨ u₂ s₂ o₂ hbase₂
  have hκ₁ : 0 < a₁ - ℓ₁ - ℓ₁ * L₁ := by linarith
  have hκ₂ : 0 < b₂ - ℓ₂ - ℓ₂ * L₂ := by linarith
  have hf : Continuous fun τ => Q τ 3 := (continuous_apply 3).comp hQc
  have hL3 : Lminus.toVec 3 = 0 := by simp [State.toVec, Lminus]
  have hE3 : Eplus.toVec 3 = 0 := by simp [State.toVec, Eplus]
  have hC₂ : 0 ≤ K₂ * ((1 + L₂) * ‖s₂ 0‖) :=
    mul_nonneg hK₂0 (mul_nonneg (by linarith) (norm_nonneg _))
  have hbm : ∀ τ ≤ 0, |Q τ 3|
      ≤ K₁ * ((1 + L₁) * ‖u₁ 0‖) * Real.exp ((a₁ - ℓ₁ - ℓ₁ * L₁) * τ) := by
    intro τ hτ
    have h1 : Q τ 3 = (W₁.symm (u₁ τ, s₁ τ)) 3 := by
      rw [hpast τ hτ, Pi.add_apply, hL3, zero_add]
    have h2 : ‖(u₁ τ, s₁ τ)‖ ≤ (1 + L₁) * ‖u₁ τ‖ := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · nlinarith [mul_nonneg hL₁.le (norm_nonneg (u₁ τ))]
      · nlinarith [hcone₁ τ hτ, norm_nonneg (u₁ τ)]
    have h3 := hdec₁ τ hτ
    rw [sub_zero] at h3
    rw [h1]
    calc |(W₁.symm (u₁ τ, s₁ τ)) 3| ≤ K₁ * ‖(u₁ τ, s₁ τ)‖ := hK₁ _
      _ ≤ K₁ * ((1 + L₁) * (‖u₁ 0‖ * Real.exp ((a₁ - ℓ₁ - ℓ₁ * L₁) * τ))) :=
          mul_le_mul_of_nonneg_left
            (le_trans h2 (mul_le_mul_of_nonneg_left h3 (by linarith))) hK₁0
      _ = K₁ * ((1 + L₁) * ‖u₁ 0‖) * Real.exp ((a₁ - ℓ₁ - ℓ₁ * L₁) * τ) := by ring
  have hbp : ∀ τ ≥ ∑ j ∈ Finset.range N, d j, |Q τ 3|
      ≤ K₂ * ((1 + L₂) * ‖s₂ 0‖)
        * Real.exp (-(b₂ - ℓ₂ - ℓ₂ * L₂) * (τ - ∑ j ∈ Finset.range N, d j)) := by
    intro τ hτ
    have ht' : 0 ≤ τ - ∑ j ∈ Finset.range N, d j := by linarith
    have h1 : Q τ 3 = (W₂.symm (u₂ (τ - ∑ j ∈ Finset.range N, d j),
        s₂ (τ - ∑ j ∈ Finset.range N, d j))) 3 := by
      rw [hfut τ hτ, Pi.add_apply, hE3, zero_add]
    have h2 : ‖(u₂ (τ - ∑ j ∈ Finset.range N, d j), s₂ (τ - ∑ j ∈ Finset.range N, d j))‖
        ≤ (1 + L₂) * ‖s₂ (τ - ∑ j ∈ Finset.range N, d j)‖ := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · nlinarith [hcone₂ _ ht', norm_nonneg (s₂ (τ - ∑ j ∈ Finset.range N, d j))]
      · nlinarith [mul_nonneg hL₂.le (norm_nonneg (s₂ (τ - ∑ j ∈ Finset.range N, d j)))]
    have h3 := hdec₂ _ ht'
    rw [h1]
    calc |(W₂.symm (u₂ (τ - ∑ j ∈ Finset.range N, d j),
          s₂ (τ - ∑ j ∈ Finset.range N, d j))) 3|
        ≤ K₂ * ‖(u₂ (τ - ∑ j ∈ Finset.range N, d j),
            s₂ (τ - ∑ j ∈ Finset.range N, d j))‖ := hK₂ _
      _ ≤ K₂ * ((1 + L₂) * (‖s₂ 0‖
            * Real.exp (-(b₂ - ℓ₂ - ℓ₂ * L₂) * (τ - ∑ j ∈ Finset.range N, d j)))) :=
          mul_le_mul_of_nonneg_left
            (le_trans h2 (mul_le_mul_of_nonneg_left h3 (by linarith))) hK₂0
      _ = K₂ * ((1 + L₂) * ‖s₂ 0‖)
            * Real.exp (-(b₂ - ℓ₂ - ℓ₂ * L₂) * (τ - ∑ j ∈ Finset.range N, d j)) := by ring
  have hint_m : IntegrableOn (fun τ => Q τ 3) (Iic 0) := integrableOn_Iic_of_exp_bound hf hκ₁ hbm
  obtain ⟨C, hC⟩ := exp_bound_from_zero (g := fun τ => |Q τ 3|) hf.abs hκ₂ hT0 hC₂ hbp
  have hint_p : IntegrableOn (fun τ => Q τ 3) (Ioi 0) := integrableOn_Ioi_of_exp_bound hf hκ₂ hC
  have hint_T : IntegrableOn (fun τ => Q τ 3) (Ioi (∑ j ∈ Finset.range N, d j)) :=
    hint_p.mono_set (Ioi_subset_Ioi hT0)
  have hsplit : (∫ τ in (0 : ℝ)..(∑ j ∈ Finset.range N, d j), Q τ 3)
      + ∫ τ in Ioi (∑ j ∈ Finset.range N, d j), Q τ 3 = ∫ τ in Ioi 0, Q τ 3 := by
    rw [intervalIntegral.integral_of_le hT0, ← Ioc_union_Ioi_eq_Ioi hT0]
    exact (setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_p.mono_set Ioc_subset_Ioi_self) hint_T).symm
  have hmid := integral_pieces hf hd (g := fun i t => γ i t 3)
    (fun i hi t ht => by rw [hpieces i hi t ht])
  refine ⟨hint_m, hint_T, ?_⟩
  rw [← hsplit, hmid]

/-- **The rotation is a Lipschitz function of the nodes.** Two certified orbits with the same
layout (durations `d`, data at the two rest points) have rotations that differ by at most the
distances of their nodes, with explicit constants. -/
theorem rotation_sub_le
    (h₁ : Perron.Hyp A₁ D₁ (fun z => gu₁ z - A₁ z.1) (fun z => gs₁ z - D₁ z.2) a₁ b₁ ℓ₁ ρ₁)
    (hL₁ : 0 < L₁) (hL₁a : ℓ₁ < (b₁ - ℓ₁) * L₁) (hL₁b : ℓ₁ * L₁ < a₁ - ℓ₁)
    (h₂ : Perron.Hyp A₂ D₂ (fun z => gu₂ z - A₂ z.1) (fun z => gs₂ z - D₂ z.2) a₂ b₂ ℓ₂ ρ₂)
    (hL₂ : 0 < L₂) (hL₂a : ℓ₂ < (a₂ - ℓ₂) * L₂) (hL₂b : ℓ₂ * L₂ < b₂ - ℓ₂)
    (d : ℕ → ℝ) (N : ℕ) (hd : ∀ i < N, 0 ≤ d i)
    {K₁ K₂ : ℝ} (hK₁0 : 0 ≤ K₁) (hK₂0 : 0 ≤ K₂)
    (hK₁ : ∀ z, |(W₁.symm z) 3| ≤ K₁ * ‖z‖) (hK₂ : ∀ z, |(W₂.symm z) 3| ≤ K₂ * ‖z‖)
    {S : Set (Fin 6 → ℝ)} {K : ℝ≥0} (hF : LipschitzOnWith K fieldVec S)
    -- the first orbit
    (γ : ℕ → ℝ → Fin 6 → ℝ) {u₁ : ℝ → X₁} {s₁ : ℝ → Y₁}
    (o₁ : Cone.BackwardOrbit gu₁ gs₁ (Metric.closedBall (0 : X₁ × Y₁) ρ₁) u₁ s₁ 0)
    (hbase₁ : ‖u₁ 0‖ + ℓ₁ * ρ₁ / a₁ ≤ ρ₁) {u₂ : ℝ → X₂} {s₂ : ℝ → Y₂}
    (o₂ : Cone.ForwardOrbit gu₂ gs₂ (Metric.closedBall (0 : X₂ × Y₂) ρ₂) u₂ s₂ 0)
    (hbase₂ : ‖s₂ 0‖ + ℓ₂ * ρ₂ / b₂ ≤ ρ₂)
    {Q : ℝ → Fin 6 → ℝ} (hQc : Continuous Q)
    (hpast : ∀ t ≤ 0, Q t = Lminus.toVec + W₁.symm (u₁ t, s₁ t))
    (hpieces : ∀ i < N, ∀ t ∈ Icc 0 (d i), Q (∑ j ∈ Finset.range i, d j + t) = γ i t)
    (hfut : ∀ t, ∑ j ∈ Finset.range N, d j ≤ t →
      Q t = Eplus.toVec + W₂.symm (u₂ (t - ∑ j ∈ Finset.range N, d j),
        s₂ (t - ∑ j ∈ Finset.range N, d j)))
    (hsol : ∀ i < N, Glue.SolOn fieldVec (γ i) (Icc 0 (d i)))
    (hS : ∀ i < N, ∀ t ∈ Icc 0 (d i), γ i t ∈ S)
    -- the second orbit
    (γ' : ℕ → ℝ → Fin 6 → ℝ) {u₁' : ℝ → X₁} {s₁' : ℝ → Y₁}
    (o₁' : Cone.BackwardOrbit gu₁ gs₁ (Metric.closedBall (0 : X₁ × Y₁) ρ₁) u₁' s₁' 0)
    (hbase₁' : ‖u₁' 0‖ + ℓ₁ * ρ₁ / a₁ ≤ ρ₁) {u₂' : ℝ → X₂} {s₂' : ℝ → Y₂}
    (o₂' : Cone.ForwardOrbit gu₂ gs₂ (Metric.closedBall (0 : X₂ × Y₂) ρ₂) u₂' s₂' 0)
    (hbase₂' : ‖s₂' 0‖ + ℓ₂ * ρ₂ / b₂ ≤ ρ₂)
    {Q' : ℝ → Fin 6 → ℝ} (hQc' : Continuous Q')
    (hpast' : ∀ t ≤ 0, Q' t = Lminus.toVec + W₁.symm (u₁' t, s₁' t))
    (hpieces' : ∀ i < N, ∀ t ∈ Icc 0 (d i), Q' (∑ j ∈ Finset.range i, d j + t) = γ' i t)
    (hfut' : ∀ t, ∑ j ∈ Finset.range N, d j ≤ t →
      Q' t = Eplus.toVec + W₂.symm (u₂' (t - ∑ j ∈ Finset.range N, d j),
        s₂' (t - ∑ j ∈ Finset.range N, d j)))
    (hsol' : ∀ i < N, Glue.SolOn fieldVec (γ' i) (Icc 0 (d i)))
    (hS' : ∀ i < N, ∀ t ∈ Icc 0 (d i), γ' i t ∈ S) :
    |((∫ τ in Ioi 0, Q τ 3) + ∫ τ in Iic 0, Q τ 3)
        - ((∫ τ in Ioi 0, Q' τ 3) + ∫ τ in Iic 0, Q' τ 3)|
      ≤ (∑ i ∈ Finset.range N, d i * Real.exp (K * d i) * ‖γ i 0 - γ' i 0‖)
        + K₁ * ((1 + L₁) * ‖u₁ 0 - u₁' 0‖) / (a₁ - ℓ₁ - ℓ₁ * L₁)
        + K₂ * ((1 + L₂) * ‖s₂ 0 - s₂' 0‖) / (b₂ - ℓ₂ - ℓ₂ * L₂) := by
  obtain ⟨him, hiT, hdec⟩ := rotation_parts h₁ hL₁ hL₁a hL₁b h₂ hL₂ hL₂a hL₂b d γ N hd o₁ hbase₁
    o₂ hbase₂ hQc hpast hpieces hfut hK₁0 hK₂0 hK₁ hK₂
  obtain ⟨him', hiT', hdec'⟩ := rotation_parts h₁ hL₁ hL₁a hL₁b h₂ hL₂ hL₂a hL₂b d γ' N hd o₁'
    hbase₁' o₂' hbase₂' hQc' hpast' hpieces' hfut' hK₁0 hK₂0 hK₁ hK₂
  have hκ₁ : 0 < a₁ - ℓ₁ - ℓ₁ * L₁ := by linarith
  have hκ₂ : 0 < b₂ - ℓ₂ - ℓ₂ * L₂ := by linarith
  have hL3 : Lminus.toVec 3 = 0 := by simp [State.toVec, Lminus]
  have hE3 : Eplus.toVec 3 = 0 := by simp [State.toVec, Eplus]
  -- the pieces
  have hP : |(∑ i ∈ Finset.range N, ∫ t in (0 : ℝ)..d i, γ i t 3)
      - ∑ i ∈ Finset.range N, ∫ t in (0 : ℝ)..d i, γ' i t 3|
      ≤ ∑ i ∈ Finset.range N, d i * Real.exp (K * d i) * ‖γ i 0 - γ' i 0‖ := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i hi => ?_)
    have hi' := Finset.mem_range.mp hi
    exact abs_integral_piece_sub_le hF (hd i hi') (hsol i hi') (hsol' i hi') (hS i hi')
      (hS' i hi')
  -- the tail after the last node
  have hT : |(∫ τ in Ioi (∑ j ∈ Finset.range N, d j), Q τ 3)
      - ∫ τ in Ioi (∑ j ∈ Finset.range N, d j), Q' τ 3|
      ≤ K₂ * ((1 + L₂) * ‖s₂ 0 - s₂' 0‖) / (b₂ - ℓ₂ - ℓ₂ * L₂) := by
    have hdf := forward_orbits_diff h₂ hL₂ hL₂a hL₂b o₂ o₂'
    rw [← integral_sub hiT hiT']
    refine abs_integral_Ioi_le hκ₂ (mul_nonneg hK₂0 (mul_nonneg (by linarith) (norm_nonneg _)))
      (hiT.sub hiT') (fun τ hτ => ?_)
    have ht' : 0 ≤ τ - ∑ j ∈ Finset.range N, d j := by linarith
    have h1 : Q τ 3 - Q' τ 3 = (W₂.symm ((u₂ (τ - ∑ j ∈ Finset.range N, d j),
        s₂ (τ - ∑ j ∈ Finset.range N, d j)) - (u₂' (τ - ∑ j ∈ Finset.range N, d j),
        s₂' (τ - ∑ j ∈ Finset.range N, d j)))) 3 := by
      rw [hfut τ hτ, hfut' τ hτ, map_sub, Pi.add_apply, Pi.add_apply, Pi.sub_apply, hE3]
      ring
    rw [h1]
    calc |(W₂.symm ((u₂ (τ - ∑ j ∈ Finset.range N, d j),
          s₂ (τ - ∑ j ∈ Finset.range N, d j)) - (u₂' (τ - ∑ j ∈ Finset.range N, d j),
          s₂' (τ - ∑ j ∈ Finset.range N, d j)))) 3|
        ≤ K₂ * ‖(u₂ (τ - ∑ j ∈ Finset.range N, d j),
            s₂ (τ - ∑ j ∈ Finset.range N, d j)) - (u₂' (τ - ∑ j ∈ Finset.range N, d j),
            s₂' (τ - ∑ j ∈ Finset.range N, d j))‖ := hK₂ _
      _ ≤ K₂ * ((1 + L₂) * ‖s₂ 0 - s₂' 0‖
            * Real.exp (-(b₂ - ℓ₂ - ℓ₂ * L₂) * (τ - ∑ j ∈ Finset.range N, d j))) :=
          mul_le_mul_of_nonneg_left (hdf _ ht') hK₂0
      _ = K₂ * ((1 + L₂) * ‖s₂ 0 - s₂' 0‖)
            * Real.exp (-(b₂ - ℓ₂ - ℓ₂ * L₂) * (τ - ∑ j ∈ Finset.range N, d j)) := by ring
  -- the tail before the first node
  have hM : |(∫ τ in Iic 0, Q τ 3) - ∫ τ in Iic 0, Q' τ 3|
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
  rw [hdec, hdec']
  have e : (∑ i ∈ Finset.range N, ∫ t in (0 : ℝ)..d i, γ i t 3)
      + (∫ τ in Ioi (∑ j ∈ Finset.range N, d j), Q τ 3) + (∫ τ in Iic 0, Q τ 3)
      - ((∑ i ∈ Finset.range N, ∫ t in (0 : ℝ)..d i, γ' i t 3)
        + (∫ τ in Ioi (∑ j ∈ Finset.range N, d j), Q' τ 3) + ∫ τ in Iic 0, Q' τ 3)
      = ((∑ i ∈ Finset.range N, ∫ t in (0 : ℝ)..d i, γ i t 3)
          - ∑ i ∈ Finset.range N, ∫ t in (0 : ℝ)..d i, γ' i t 3)
        + (((∫ τ in Ioi (∑ j ∈ Finset.range N, d j), Q τ 3)
          - ∫ τ in Ioi (∑ j ∈ Finset.range N, d j), Q' τ 3)
        + ((∫ τ in Iic 0, Q τ 3) - ∫ τ in Iic 0, Q' τ 3)) := by ring
  rw [e]
  refine le_trans (abs_add_le _ _) ?_
  have h3 := abs_add_le ((∫ τ in Ioi (∑ j ∈ Finset.range N, d j), Q τ 3)
      - ∫ τ in Ioi (∑ j ∈ Finset.range N, d j), Q' τ 3)
    ((∫ τ in Iic 0, Q τ 3) - ∫ τ in Iic 0, Q' τ 3)
  linarith

end parts

end CollinearScattering.Reduced
