import CollinearScattering.PassageBVP
import CollinearScattering.AdmissibleCertificate

/-!
# The rotation of a certified orbit: segment increments plus two bounded tails

`isConnecting_of_certificate` gives the rotation of the certified orbit `Q` as
`∫_{(0, ∞)} Im β₁ + ∫_{(-∞, 0]} Im β₁` (`Im β₁` is the coordinate `Q · 3`). A program encloses
something else: the integrals of `Im β₁` over the finitely many certified pieces, and a bound for
what is left before the first node and after the last. This file proves that the two agree:

    `|rotation - ∑_i ∫_0^{d_i} Im β₁(γ_i)| ≤ K₁ (1 + L₁) |u₁(0)| / κ₁ + K₂ (1 + L₂) |s₂(0)| / κ₂`

(`rotation_enclosure`), where `κ₁ = a₁ - ℓ₁ - ℓ₁ L₁`, `κ₂ = b₂ - ℓ₂ - ℓ₂ L₂` are the rates of the
two manifold theorems and `K₁`, `K₂` bound the coordinate `Im β₁` in the adapted coordinates.
This is the formula of the function `tails` in `numerics/validated/run_family.py`.
-/

namespace CollinearScattering.Reduced

open Set Filter Topology MeasureTheory

/-- An integral over `(a, ∞)` of a function bounded by `C exp(-κ (τ - a))`. -/
lemma abs_integral_Ioi_le {f : ℝ → ℝ} {a C κ : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (hint : IntegrableOn f (Ioi a)) (hb : ∀ τ ≥ a, |f τ| ≤ C * Real.exp (-κ * (τ - a))) :
    |∫ τ in Ioi a, f τ| ≤ C / κ := by
  have ht := (intervalIntegral_tendsto_integral_Ioi a hint tendsto_id).abs
  refine le_of_tendsto ht (Filter.eventually_atTop.mpr ⟨a, fun b hb' => ?_⟩)
  simp only [id]
  have e : ∫ t in (0 : ℝ)..(b - a), f (a + t) = ∫ τ in a..b, f τ := by
    rw [intervalIntegral.integral_comp_add_left]
    simp
  rw [← e]
  have h := PassageBVP.abs_integral_le_of_two_exp (f := fun t => f (a + t)) (T := b - a)
    (c₁ := C) (c₂ := 0) (κ₁ := κ) (κ₂ := 1) (by linarith) hκ one_pos hC le_rfl
    (fun t ht' => by
      have h1 := hb (a + t) (by linarith [ht'.1])
      have e2 : a + t - a = t := by ring
      rw [e2] at h1
      rw [zero_mul, add_zero]
      exact h1)
  rw [zero_div, add_zero] at h
  exact h

/-- An integral over `(-∞, 0]` of a function bounded by `C exp(κ τ)`. -/
lemma abs_integral_Iic_le {f : ℝ → ℝ} {C κ : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (hint : IntegrableOn f (Iic 0)) (hb : ∀ τ ≤ 0, |f τ| ≤ C * Real.exp (κ * τ)) :
    |∫ τ in Iic 0, f τ| ≤ C / κ := by
  have ht := (intervalIntegral_tendsto_integral_Iic 0 hint tendsto_id).abs
  refine le_of_tendsto ht (Filter.eventually_atBot.mpr ⟨0, fun b hb' => ?_⟩)
  simp only [id]
  have e : ∫ t in (0 : ℝ)..(0 - b), f (b + t) = ∫ τ in b..0, f τ := by
    rw [intervalIntegral.integral_comp_add_left]
    simp
  rw [← e]
  have h := PassageBVP.abs_integral_le_of_two_exp (f := fun t => f (b + t)) (T := 0 - b)
    (c₁ := 0) (c₂ := C) (κ₁ := 1) (κ₂ := κ) (by linarith) one_pos hκ le_rfl hC
    (fun t ht' => by
      have h1 := hb (b + t) (by linarith [ht'.2])
      have e2 : κ * (b + t) = -κ * (0 - b - t) := by ring
      rw [e2] at h1
      rw [zero_mul, zero_add]
      exact h1)
  rw [zero_div, zero_add] at h
  exact h

/-- The integral over `[0, ∑ d]` as the sum of the integrals over the pieces. -/
lemma integral_pieces {f : ℝ → ℝ} (hf : Continuous f) {d : ℕ → ℝ} {N : ℕ} {g : ℕ → ℝ → ℝ}
    (hd : ∀ i < N, 0 ≤ d i)
    (hpieces : ∀ i < N, ∀ t ∈ Icc 0 (d i), f (∑ j ∈ Finset.range i, d j + t) = g i t) :
    ∫ τ in (0 : ℝ)..(∑ j ∈ Finset.range N, d j), f τ
      = ∑ i ∈ Finset.range N, ∫ t in (0 : ℝ)..d i, g i t := by
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k => ∑ j ∈ Finset.range k, d j) (f := f) (μ := volume) (n := N)
    (fun k _ => hf.intervalIntegrable _ _)
  simp only [Finset.sum_range_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [Finset.sum_range_succ]
  have e : ∫ t in (0 : ℝ)..d i, f (∑ j ∈ Finset.range i, d j + t)
      = ∫ x in (∑ j ∈ Finset.range i, d j)..(∑ j ∈ Finset.range i, d j + d i), f x := by
    rw [intervalIntegral.integral_comp_add_left]
    simp
  rw [← e]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le (hd i hi')] at ht
  exact hpieces i hi' t ht

/-- **The rotation of a certified orbit is the sum of the angle increments over the pieces, up
to the two tails.** -/
theorem rotation_enclosure
    {X₁ Y₁ X₂ Y₂ : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [CompleteSpace Y₂]
    {W₁ : (Fin 6 → ℝ) ≃L[ℝ] X₁ × Y₁} {gu₁ : X₁ × Y₁ → X₁} {gs₁ : X₁ × Y₁ → Y₁}
    {A₁ : X₁ →L[ℝ] X₁} {D₁ : Y₁ →L[ℝ] Y₁} {a₁ b₁ ℓ₁ ρ₁ L₁ : ℝ}
    (h₁ : Perron.Hyp A₁ D₁ (fun z => gu₁ z - A₁ z.1) (fun z => gs₁ z - D₁ z.2) a₁ b₁ ℓ₁ ρ₁)
    (hL₁ : 0 < L₁) (hL₁a : ℓ₁ < (b₁ - ℓ₁) * L₁) (hL₁b : ℓ₁ * L₁ < a₁ - ℓ₁)
    {W₂ : (Fin 6 → ℝ) ≃L[ℝ] X₂ × Y₂} {gu₂ : X₂ × Y₂ → X₂} {gs₂ : X₂ × Y₂ → Y₂}
    {A₂ : X₂ →L[ℝ] X₂} {D₂ : Y₂ →L[ℝ] Y₂} {a₂ b₂ ℓ₂ ρ₂ L₂ : ℝ}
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
    |((∫ τ in Ioi 0, Q τ 3) + ∫ τ in Iic 0, Q τ 3)
        - ∑ i ∈ Finset.range N, ∫ t in (0 : ℝ)..d i, γ i t 3|
      ≤ K₁ * ((1 + L₁) * ‖u₁ 0‖) / (a₁ - ℓ₁ - ℓ₁ * L₁)
        + K₂ * ((1 + L₂) * ‖s₂ 0‖) / (b₂ - ℓ₂ - ℓ₂ * L₂) := by
  have hT0 : 0 ≤ ∑ j ∈ Finset.range N, d j :=
    Finset.sum_nonneg fun j hj => hd j (Finset.mem_range.mp hj)
  -- decay on the two local manifolds
  obtain ⟨Φ, -, hΦ, -, -⟩ := Perron.exists_unstable_manifold_of_fderiv h₁ hL₁ hL₁a hL₁b
  obtain ⟨-, hcone₁, hdec₁⟩ := hΦ u₁ s₁ o₁ hbase₁
  obtain ⟨Ψ, -, hΨ, -, -⟩ := Perron.exists_stable_manifold_of_fderiv h₂ hL₂ hL₂a hL₂b
  obtain ⟨-, hcone₂, hdec₂⟩ := hΨ u₂ s₂ o₂ hbase₂
  have hκ₁ : 0 < a₁ - ℓ₁ - ℓ₁ * L₁ := by linarith
  have hκ₂ : 0 < b₂ - ℓ₂ - ℓ₂ * L₂ := by linarith
  have hf : Continuous fun τ => Q τ 3 := (continuous_apply 3).comp hQc
  have hL3 : Lminus.toVec 3 = 0 := by simp [State.toVec, Lminus]
  have hE3 : Eplus.toVec 3 = 0 := by simp [State.toVec, Eplus]
  have hC₁ : 0 ≤ K₁ * ((1 + L₁) * ‖u₁ 0‖) :=
    mul_nonneg hK₁0 (mul_nonneg (by linarith) (norm_nonneg _))
  have hC₂ : 0 ≤ K₂ * ((1 + L₂) * ‖s₂ 0‖) :=
    mul_nonneg hK₂0 (mul_nonneg (by linarith) (norm_nonneg _))
  -- `Im β₁` before the first node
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
  -- `Im β₁` after the last node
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
  -- integrability
  have hint_m : IntegrableOn (fun τ => Q τ 3) (Iic 0) := integrableOn_Iic_of_exp_bound hf hκ₁ hbm
  obtain ⟨C, hC⟩ := exp_bound_from_zero (g := fun τ => |Q τ 3|) hf.abs hκ₂ hT0 hC₂ hbp
  have hint_p : IntegrableOn (fun τ => Q τ 3) (Ioi 0) := integrableOn_Ioi_of_exp_bound hf hκ₂ hC
  have hint_T : IntegrableOn (fun τ => Q τ 3) (Ioi (∑ j ∈ Finset.range N, d j)) :=
    hint_p.mono_set (Ioi_subset_Ioi hT0)
  -- the three parts
  have hsplit : (∫ τ in (0 : ℝ)..(∑ j ∈ Finset.range N, d j), Q τ 3)
      + ∫ τ in Ioi (∑ j ∈ Finset.range N, d j), Q τ 3 = ∫ τ in Ioi 0, Q τ 3 := by
    rw [intervalIntegral.integral_of_le hT0, ← Ioc_union_Ioi_eq_Ioi hT0]
    exact (setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_p.mono_set Ioc_subset_Ioi_self) hint_T).symm
  have hmid := integral_pieces hf hd (g := fun i t => γ i t 3)
    (fun i hi t ht => by rw [hpieces i hi t ht])
  have ht₂ := abs_integral_Ioi_le hκ₂ hC₂ hint_T hbp
  have ht₁ := abs_integral_Iic_le hκ₁ hC₁ hint_m hbm
  rw [← hsplit, hmid]
  have e : (∑ i ∈ Finset.range N, ∫ t in (0 : ℝ)..d i, γ i t 3)
      + (∫ τ in Ioi (∑ j ∈ Finset.range N, d j), Q τ 3) + (∫ τ in Iic 0, Q τ 3)
      - ∑ i ∈ Finset.range N, ∫ t in (0 : ℝ)..d i, γ i t 3
      = (∫ τ in Ioi (∑ j ∈ Finset.range N, d j), Q τ 3) + ∫ τ in Iic 0, Q τ 3 := by ring
  rw [e]
  exact le_trans (abs_add_le _ _) (by linarith)

end CollinearScattering.Reduced
