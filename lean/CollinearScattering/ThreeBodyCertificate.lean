import CollinearScattering.ManifoldOrbits
import CollinearScattering.Variations

/-!
# From a solution in `ℝ⁶` to a connecting orbit of the reduced three-body equations

`ManifoldOrbits.lean` produces solutions of an abstract field with limits at both ends. This file
turns such a solution of the reduced field `fieldVec` into the objects of
`CollisionManifold.lean`:

* `isSol_of_vec`: a curve in `ℝ⁶` that solves `Q' = fieldVec Q` and avoids the collisions of
  body 2 is a solution `IsSol` in the sense of the reduced equations;
* `isConnecting_of_vec`: if moreover it tends to the Lagrange collision point in the past and to
  the Euler ejection point in the future, exponentially fast, then it is a connecting orbit
  `IsConnecting q ψ Δ`, with the angle `ψ t = ∫₀ᵗ Im β₁` and the rotation

    `Δ = ∫_{(0, ∞)} Im β₁ + ∫_{(-∞, 0]} Im β₁`.

The exponential approach is what makes the two improper integrals converge: `Im β₁` vanishes at
both rest points.
-/

namespace CollinearScattering.Reduced

open Set Filter Topology MeasureTheory

/-- A solution in vector form is a solution of the reduced equations. -/
theorem isSol_of_vec {Q : ℝ → Fin 6 → ℝ} (hQ : ∀ t, HasDerivAt Q (fieldVec (Q t)) t)
    (hreg : ∀ t, (State.ofVec (Q t)).Regular) : IsSol (fun t => State.ofVec (Q t)) where
  reg := hreg
  hx t := (hasDerivAt_pi.mp (hQ t)) 0
  hy t := (hasDerivAt_pi.mp (hQ t)) 1
  ha t := (hasDerivAt_pi.mp (hQ t)) 2
  hb t := (hasDerivAt_pi.mp (hQ t)) 3
  hc t := (hasDerivAt_pi.mp (hQ t)) 4
  hd t := (hasDerivAt_pi.mp (hQ t)) 5

/-- Convergence in vector form is convergence of states. -/
lemma tendstoState_of_vec {Q : ℝ → Fin 6 → ℝ} {l : Filter ℝ} {s : State}
    (h : Tendsto Q l (𝓝 s.toVec)) : TendstoState (fun t => State.ofVec (Q t)) l s := by
  have hc := tendsto_pi_nhds.mp h
  exact ⟨hc 0, hc 1, hc 2, hc 3, hc 4, hc 5⟩

/-- A continuous function bounded by a decaying exponential on `[0, ∞)` is integrable there. -/
lemma integrableOn_Ioi_of_exp_bound {f : ℝ → ℝ} (hf : Continuous f) {C κ : ℝ} (hκ : 0 < κ)
    (hb : ∀ τ ≥ 0, |f τ| ≤ C * Real.exp (-κ * τ)) : IntegrableOn f (Ioi 0) := by
  have hC : 0 ≤ C := by
    have h := hb 0 le_rfl
    simp only [mul_zero, Real.exp_zero, mul_one] at h
    exact le_trans (abs_nonneg _) h
  have hg : IntegrableOn (fun τ : ℝ => C * Real.exp (-κ * τ)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hκ).const_mul C
  refine Integrable.mono' hg hf.aestronglyMeasurable.restrict ?_
  exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ => by
    rw [Real.norm_eq_abs]; exact hb τ (le_of_lt hτ))

/-- A continuous function bounded by a growing exponential on `(-∞, 0]` is integrable there. -/
lemma integrableOn_Iic_of_exp_bound {f : ℝ → ℝ} (hf : Continuous f) {C κ : ℝ} (hκ : 0 < κ)
    (hb : ∀ τ ≤ 0, |f τ| ≤ C * Real.exp (κ * τ)) : IntegrableOn f (Iic 0) := by
  have hC : 0 ≤ C := by
    have h := hb 0 le_rfl
    simp only [mul_zero, Real.exp_zero, mul_one] at h
    exact le_trans (abs_nonneg _) h
  have ha : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  refine integrableOn_Iic_of_intervalIntegral_norm_bounded (C / κ) 0
    (fun n => hf.integrableOn_Ioc) ha (Eventually.of_forall fun n => ?_)
  have hpq : -(n : ℝ) ≤ 0 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hw : Continuous fun τ : ℝ => C * Real.exp (κ * τ) := by fun_prop
  have hW : ∀ τ, HasDerivAt (fun τ : ℝ => C * Real.exp (κ * τ) / κ) (C * Real.exp (κ * τ)) τ := by
    intro τ
    have h := ((Cone.hasDerivAt_exp_mul κ τ).const_mul C).div_const κ
    convert h using 1
    all_goals try rfl
    field_simp
  calc ∫ τ in -(n : ℝ)..0, ‖f τ‖
      ≤ ∫ τ in -(n : ℝ)..0, C * Real.exp (κ * τ) :=
        intervalIntegral.integral_mono_on hpq (hf.norm.intervalIntegrable _ _)
          (hw.intervalIntegrable _ _) (fun τ hτ => by
            rw [Real.norm_eq_abs]; exact hb τ hτ.2)
    _ = C * Real.exp (κ * 0) / κ - C * Real.exp (κ * -(n : ℝ)) / κ :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hW τ)
          (hw.intervalIntegrable _ _)
    _ ≤ C / κ := by
        have h4 : 0 ≤ C * Real.exp (κ * -(n : ℝ)) / κ := by positivity
        have h5 : C * Real.exp (κ * 0) / κ = C / κ := by simp
        linarith

/-- **A connecting orbit from a solution in `ℝ⁶`.** Let `Q` solve `Q' = fieldVec Q`, avoid the
collisions of body 2, and approach the Lagrange collision point as `t → -∞` and the Euler
ejection point as `t → +∞` at exponential rates. Then the corresponding curve of states is a
connecting orbit, and its rotation is the integral of `Im β₁` (the coordinate `Q · 3`) over the
whole orbit. -/
theorem isConnecting_of_vec {Q : ℝ → Fin 6 → ℝ} (hQ : ∀ t, HasDerivAt Q (fieldVec (Q t)) t)
    (hreg : ∀ t, (State.ofVec (Q t)).Regular)
    {C₁ κ₁ C₂ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hdm : ∀ t ≤ 0, ‖Q t - Lminus.toVec‖ ≤ C₁ * Real.exp (κ₁ * t))
    (hdp : ∀ t ≥ 0, ‖Q t - Eplus.toVec‖ ≤ C₂ * Real.exp (-κ₂ * t)) :
    ∃ ψ : ℝ → ℝ, IsConnecting (fun t => State.ofVec (Q t)) ψ
      ((∫ τ in Ioi 0, Q τ 3) + ∫ τ in Iic 0, Q τ 3) := by
  have hcont : Continuous Q := continuous_iff_continuousAt.mpr fun t => (hQ t).continuousAt
  have hf : Continuous fun τ => Q τ 3 := (continuous_apply 3).comp hcont
  -- limits of the orbit
  have hm : Tendsto Q atBot (𝓝 Lminus.toVec) := by
    have h := tendsto_zero_atBot_of_exp_bound hκ₁ hdm
    have h2 := h.add_const Lminus.toVec
    simpa using h2
  have hp : Tendsto Q atTop (𝓝 Eplus.toVec) := by
    have h := tendsto_zero_atTop_of_exp_bound hκ₂ hdp
    have h2 := h.add_const Eplus.toVec
    simpa using h2
  -- `Im β₁` is small near both rest points
  have hbm : ∀ τ ≤ 0, |Q τ 3| ≤ C₁ * Real.exp (κ₁ * τ) := by
    intro τ hτ
    have h1 : |(Q τ - Lminus.toVec) 3| ≤ ‖Q τ - Lminus.toVec‖ := by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ 3
    have h2 : (Q τ - Lminus.toVec) 3 = Q τ 3 := by
      simp [State.toVec, Lminus]
    rw [h2] at h1
    exact le_trans h1 (hdm τ hτ)
  have hbp : ∀ τ ≥ 0, |Q τ 3| ≤ C₂ * Real.exp (-κ₂ * τ) := by
    intro τ hτ
    have h1 : |(Q τ - Eplus.toVec) 3| ≤ ‖Q τ - Eplus.toVec‖ := by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ 3
    have h2 : (Q τ - Eplus.toVec) 3 = Q τ 3 := by
      simp [State.toVec, Eplus]
    rw [h2] at h1
    exact le_trans h1 (hdp τ hτ)
  have hint_p : IntegrableOn (fun τ => Q τ 3) (Ioi 0) := integrableOn_Ioi_of_exp_bound hf hκ₂ hbp
  have hint_m : IntegrableOn (fun τ => Q τ 3) (Iic 0) := integrableOn_Iic_of_exp_bound hf hκ₁ hbm
  -- the angle
  refine ⟨fun t => ∫ τ in (0 : ℝ)..t, Q τ 3, isSol_of_vec hQ hreg, tendstoState_of_vec hm,
    tendstoState_of_vec hp, fun t => ?_, -(∫ τ in Iic 0, Q τ 3), ∫ τ in Ioi 0, Q τ 3, ?_, ?_, ?_⟩
  · exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  · have h1 := intervalIntegral_tendsto_integral_Iic (0 : ℝ) hint_m tendsto_id
    have h2 := h1.neg
    refine h2.congr (fun t => ?_)
    simp only [id]
    rw [intervalIntegral.integral_symm, neg_neg]
  · exact intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint_p tendsto_id
  · ring

/-- Every time before the last node lies on one of the segments. -/
lemma exists_segment {d : ℕ → ℝ} : ∀ {N : ℕ}, (∀ i < N, 0 ≤ d i) → ∀ {t : ℝ}, 0 ≤ t →
    t < ∑ j ∈ Finset.range N, d j →
    ∃ i < N, ∑ j ∈ Finset.range i, d j ≤ t ∧ t ≤ ∑ j ∈ Finset.range i, d j + d i := by
  intro N
  induction N with
  | zero =>
    intro _ t ht0 ht
    simp at ht
    linarith
  | succ N ih =>
    intro hd t ht0 ht
    rcases lt_or_ge t (∑ j ∈ Finset.range N, d j) with h | h
    · obtain ⟨i, hi, h1, h2⟩ := ih (fun i hi => hd i (Nat.lt_succ_of_lt hi)) ht0 h
      exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩
    · rw [Finset.sum_range_succ] at ht
      exact ⟨N, Nat.lt_succ_self N, h, ht.le⟩

/-- An exponential bound from some time on, for a continuous function, gives an exponential
bound from time `0` on. -/
lemma exp_bound_from_zero {g : ℝ → ℝ} (hg : Continuous g) {K κ T : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T)
    (hK : 0 ≤ K) (hb : ∀ t ≥ T, g t ≤ K * Real.exp (-κ * (t - T))) :
    ∃ C : ℝ, ∀ t ≥ 0, g t ≤ C * Real.exp (-κ * t) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image (hg.continuousOn (s := Icc 0 T))
  refine ⟨max K B * Real.exp (κ * T), fun t ht => ?_⟩
  have hmax : 0 ≤ max K B := le_trans hK (le_max_left _ _)
  have e : max K B * Real.exp (κ * T) * Real.exp (-κ * t) = max K B * Real.exp (-κ * (t - T)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [e]
  rcases le_total T t with h | h
  · exact le_trans (hb t h) (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have h1 : g t ≤ B := hB ⟨t, ⟨ht, h⟩, rfl⟩
    have h2 : 1 ≤ Real.exp (-κ * (t - T)) := by
      rw [Real.one_le_exp_iff]
      nlinarith
    calc g t ≤ max K B := le_trans h1 (le_max_right _ _)
      _ = max K B * 1 := (mul_one _).symm
      _ ≤ max K B * Real.exp (-κ * (t - T)) := mul_le_mul_of_nonneg_left h2 hmax

open CollinearScattering in
/-- **A boundary-value certificate gives a connecting orbit of the reduced three-body
equations.** The hypotheses are those of `exists_connecting_orbit_of_certificate` for the field
`fieldVec` and the two rest points (adapted coordinates and `Perron.Hyp` at each, the nodes with
their solution segments, and the two end conditions), together with: no collision of body 2 on
the two balls and on the segments. The conclusion is a connecting orbit in the sense of
`CollisionManifold.lean`, with its rotation as an integral of `Im β₁`, and the description of
the orbit on each piece (and the cone `|u₂| ≤ L₂ |s₂|` after the last node). -/
theorem isConnecting_of_certificate
    {X₁ Y₁ X₂ Y₂ : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [CompleteSpace Y₂]
    {W₁ : (Fin 6 → ℝ) ≃L[ℝ] X₁ × Y₁} {gu₁ : X₁ × Y₁ → X₁} {gs₁ : X₁ × Y₁ → Y₁}
    (hc₁ : Conjugate fieldVec Lminus.toVec W₁ gu₁ gs₁)
    {A₁ : X₁ →L[ℝ] X₁} {D₁ : Y₁ →L[ℝ] Y₁} {a₁ b₁ ℓ₁ ρ₁ L₁ : ℝ}
    (h₁ : Perron.Hyp A₁ D₁ (fun z => gu₁ z - A₁ z.1) (fun z => gs₁ z - D₁ z.2) a₁ b₁ ℓ₁ ρ₁)
    (hL₁ : 0 < L₁) (hL₁a : ℓ₁ < (b₁ - ℓ₁) * L₁) (hL₁b : ℓ₁ * L₁ < a₁ - ℓ₁)
    {W₂ : (Fin 6 → ℝ) ≃L[ℝ] X₂ × Y₂} {gu₂ : X₂ × Y₂ → X₂} {gs₂ : X₂ × Y₂ → Y₂}
    (hc₂ : Conjugate fieldVec Eplus.toVec W₂ gu₂ gs₂)
    {A₂ : X₂ →L[ℝ] X₂} {D₂ : Y₂ →L[ℝ] Y₂} {a₂ b₂ ℓ₂ ρ₂ L₂ : ℝ}
    (h₂ : Perron.Hyp A₂ D₂ (fun z => gu₂ z - A₂ z.1) (fun z => gs₂ z - D₂ z.2) a₂ b₂ ℓ₂ ρ₂)
    (hL₂ : 0 < L₂) (hL₂a : ℓ₂ < (a₂ - ℓ₂) * L₂) (hL₂b : ℓ₂ * L₂ < b₂ - ℓ₂)
    (x : ℕ → Fin 6 → ℝ) (d : ℕ → ℝ) (γ : ℕ → ℝ → Fin 6 → ℝ) (N : ℕ)
    (hseg : ∀ i < N, 0 ≤ d i ∧ Glue.SolOn fieldVec (γ i) (Icc 0 (d i)) ∧ γ i 0 = x i ∧
      γ i (d i) = x (i + 1))
    {u₁ : ℝ → X₁} {s₁ : ℝ → Y₁}
    (o₁ : Cone.BackwardOrbit gu₁ gs₁ (Metric.closedBall (0 : X₁ × Y₁) ρ₁) u₁ s₁ 0)
    (hbase₁ : ‖u₁ 0‖ + ℓ₁ * ρ₁ / a₁ ≤ ρ₁) (hx₀ : x 0 = Lminus.toVec + W₁.symm (u₁ 0, s₁ 0))
    {u₂ : ℝ → X₂} {s₂ : ℝ → Y₂}
    (o₂ : Cone.ForwardOrbit gu₂ gs₂ (Metric.closedBall (0 : X₂ × Y₂) ρ₂) u₂ s₂ 0)
    (hbase₂ : ‖s₂ 0‖ + ℓ₂ * ρ₂ / b₂ ≤ ρ₂) (hxN : x N = Eplus.toVec + W₂.symm (u₂ 0, s₂ 0))
    -- no collision of body 2 on any piece
    (hreg₁ : ∀ z ∈ Metric.closedBall (0 : X₁ × Y₁) ρ₁,
      (State.ofVec (Lminus.toVec + W₁.symm z)).Regular)
    (hreg₂ : ∀ z ∈ Metric.closedBall (0 : X₂ × Y₂) ρ₂,
      (State.ofVec (Eplus.toVec + W₂.symm z)).Regular)
    (hregγ : ∀ i < N, ∀ t ∈ Icc 0 (d i), (State.ofVec (γ i t)).Regular) :
    ∃ (Q : ℝ → Fin 6 → ℝ) (ψ : ℝ → ℝ),
      IsConnecting (fun t => State.ofVec (Q t)) ψ
        ((∫ τ in Ioi 0, Q τ 3) + ∫ τ in Iic 0, Q τ 3) ∧
      (∀ t ≤ 0, Q t = Lminus.toVec + W₁.symm (u₁ t, s₁ t)) ∧
      (∀ i < N, ∀ t ∈ Icc 0 (d i), Q (∑ j ∈ Finset.range i, d j + t) = γ i t) ∧
      (∀ t, ∑ j ∈ Finset.range N, d j ≤ t →
        Q t = Eplus.toVec + W₂.symm (u₂ (t - ∑ j ∈ Finset.range N, d j),
          s₂ (t - ∑ j ∈ Finset.range N, d j))) ∧
      (∀ t ≥ 0, ‖u₂ t‖ ≤ L₂ * ‖s₂ t‖) := by
  obtain ⟨Q, hQ, -, -, hpast, hpieces, hfut, hdec₁, hdec₂⟩ :=
    exists_connecting_orbit_of_certificate hc₁ h₁ hL₁ hL₁a hL₁b hc₂ h₂ hL₂ hL₂a hL₂b x d γ N hseg
      o₁ hbase₁ hx₀ o₂ hbase₂ hxN
  have hdnn : ∀ i < N, 0 ≤ d i := fun i hi => (hseg i hi).1
  have hS0 : 0 ≤ ∑ j ∈ Finset.range N, d j :=
    Finset.sum_nonneg fun j hj => hdnn j (Finset.mem_range.mp hj)
  have hcont : Continuous Q := continuous_iff_continuousAt.mpr fun t => (hQ t).continuousAt
  -- no collision along the whole orbit
  have hreg : ∀ t, (State.ofVec (Q t)).Regular := by
    intro t
    rcases le_total t 0 with ht | ht
    · rw [hpast t ht]
      exact hreg₁ _ (o₁.mem t ht)
    · rcases lt_or_ge t (∑ j ∈ Finset.range N, d j) with hT | hT
      · obtain ⟨i, hi, h1, h2⟩ := exists_segment hdnn ht hT
        have h3 := hpieces i hi (t - ∑ j ∈ Finset.range i, d j) ⟨by linarith, by linarith⟩
        rw [add_sub_cancel] at h3
        rw [h3]
        exact hregγ i hi _ ⟨by linarith, by linarith⟩
      · rw [hfut t hT]
        exact hreg₂ _ (o₂.mem _ (by linarith))
  -- exponential approach to the Lagrange collision point
  have hκ₁ : 0 < a₁ - ℓ₁ - ℓ₁ * L₁ := by linarith
  have hκ₂ : 0 < b₂ - ℓ₂ - ℓ₂ * L₂ := by linarith
  have hprod₁ : ∀ t ≤ 0, ‖(u₁ t, s₁ t)‖ ≤ (1 + L₁) * ‖u₁ 0‖
      * Real.exp ((a₁ - ℓ₁ - ℓ₁ * L₁) * t) := by
    intro t ht
    obtain ⟨hc, hd⟩ := hdec₁ t ht
    rw [Prod.norm_def]
    have h0 : 0 ≤ ‖u₁ 0‖ * Real.exp ((a₁ - ℓ₁ - ℓ₁ * L₁) * t) :=
      mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    refine max_le ?_ ?_
    · nlinarith
    · calc ‖s₁ t‖ ≤ L₁ * ‖u₁ t‖ := hc
        _ ≤ L₁ * (‖u₁ 0‖ * Real.exp ((a₁ - ℓ₁ - ℓ₁ * L₁) * t)) :=
          mul_le_mul_of_nonneg_left hd hL₁.le
        _ ≤ (1 + L₁) * ‖u₁ 0‖ * Real.exp ((a₁ - ℓ₁ - ℓ₁ * L₁) * t) := by nlinarith
  have hdm : ∀ t ≤ 0, ‖Q t - Lminus.toVec‖
      ≤ ‖(W₁.symm : X₁ × Y₁ →L[ℝ] (Fin 6 → ℝ))‖ * ((1 + L₁) * ‖u₁ 0‖)
        * Real.exp ((a₁ - ℓ₁ - ℓ₁ * L₁) * t) := by
    intro t ht
    rw [hpast t ht, add_sub_cancel_left]
    calc ‖W₁.symm (u₁ t, s₁ t)‖
        ≤ ‖(W₁.symm : X₁ × Y₁ →L[ℝ] (Fin 6 → ℝ))‖ * ‖(u₁ t, s₁ t)‖ :=
          (W₁.symm : X₁ × Y₁ →L[ℝ] (Fin 6 → ℝ)).le_opNorm _
      _ ≤ ‖(W₁.symm : X₁ × Y₁ →L[ℝ] (Fin 6 → ℝ))‖
            * ((1 + L₁) * ‖u₁ 0‖ * Real.exp ((a₁ - ℓ₁ - ℓ₁ * L₁) * t)) :=
          mul_le_mul_of_nonneg_left (hprod₁ t ht) (ContinuousLinearMap.opNorm_nonneg _)
      _ = _ := by ring
  -- exponential approach to the Euler ejection point, first from the last node on
  have hprod₂ : ∀ t ≥ 0, ‖(u₂ t, s₂ t)‖ ≤ (1 + L₂) * ‖s₂ 0‖
      * Real.exp (-(b₂ - ℓ₂ - ℓ₂ * L₂) * t) := by
    intro t ht
    obtain ⟨hc, hd⟩ := hdec₂ t ht
    rw [Prod.norm_def]
    have h0 : 0 ≤ ‖s₂ 0‖ * Real.exp (-(b₂ - ℓ₂ - ℓ₂ * L₂) * t) :=
      mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    refine max_le ?_ ?_
    · calc ‖u₂ t‖ ≤ L₂ * ‖s₂ t‖ := hc
        _ ≤ L₂ * (‖s₂ 0‖ * Real.exp (-(b₂ - ℓ₂ - ℓ₂ * L₂) * t)) :=
          mul_le_mul_of_nonneg_left hd hL₂.le
        _ ≤ (1 + L₂) * ‖s₂ 0‖ * Real.exp (-(b₂ - ℓ₂ - ℓ₂ * L₂) * t) := by nlinarith
    · nlinarith
  have htail : ∀ t ≥ ∑ j ∈ Finset.range N, d j, ‖Q t - Eplus.toVec‖
      ≤ ‖(W₂.symm : X₂ × Y₂ →L[ℝ] (Fin 6 → ℝ))‖ * ((1 + L₂) * ‖s₂ 0‖)
        * Real.exp (-(b₂ - ℓ₂ - ℓ₂ * L₂) * (t - ∑ j ∈ Finset.range N, d j)) := by
    intro t ht
    rw [hfut t ht, add_sub_cancel_left]
    calc ‖W₂.symm (u₂ (t - ∑ j ∈ Finset.range N, d j), s₂ (t - ∑ j ∈ Finset.range N, d j))‖
        ≤ ‖(W₂.symm : X₂ × Y₂ →L[ℝ] (Fin 6 → ℝ))‖
            * ‖(u₂ (t - ∑ j ∈ Finset.range N, d j), s₂ (t - ∑ j ∈ Finset.range N, d j))‖ :=
          (W₂.symm : X₂ × Y₂ →L[ℝ] (Fin 6 → ℝ)).le_opNorm _
      _ ≤ ‖(W₂.symm : X₂ × Y₂ →L[ℝ] (Fin 6 → ℝ))‖ * ((1 + L₂) * ‖s₂ 0‖
            * Real.exp (-(b₂ - ℓ₂ - ℓ₂ * L₂) * (t - ∑ j ∈ Finset.range N, d j))) :=
          mul_le_mul_of_nonneg_left (hprod₂ _ (by linarith)) (ContinuousLinearMap.opNorm_nonneg _)
      _ = _ := by ring
  obtain ⟨C₂, hC₂⟩ := exp_bound_from_zero (g := fun t => ‖Q t - Eplus.toVec‖)
    ((hcont.sub continuous_const).norm) hκ₂ hS0
    (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))) htail
  obtain ⟨ψ, hψ⟩ := isConnecting_of_vec hQ hreg hκ₁ hκ₂ hdm hC₂
  exact ⟨Q, ψ, hψ, hpast, hpieces, hfut, fun t ht => (hdec₂ t ht).1⟩

end CollinearScattering.Reduced
