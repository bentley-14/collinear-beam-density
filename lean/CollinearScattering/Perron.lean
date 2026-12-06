import CollinearScattering.ConeCondition

/-!
# The local unstable manifold: existence by Perron's method

The existence half of the cone-condition lemma, and with
`ConeCondition.lean` the whole lemma, in the following form.

Field: `u' = A u + Nu (u, s)`, `s' = D s + Ns (u, s)` on `X × Y` (real Hilbert spaces), with
`⟪x, A x⟫ ≥ a |x|²`, `⟪y, D y⟫ ≤ -b |y|²`, `a, b > 0`, and `Nu`, `Ns` vanishing at the origin and
Lipschitz with constant `ℓ < min a b` on the closed ball of radius `ρ` (structure `Hyp`).

* `exists_backward_orbit`: for every `u₀` with `|u₀| + ℓ ρ / a ≤ ρ` there is an orbit that stays
  in the ball for all `t ≤ 0` and has `u 0 = u₀`. Proof: the variation-of-constants operator
  (`Uop` for the unstable part, an integral over `[t, 0]`; `Sop` for the stable part, an integral
  over `(-∞, t]`) is a contraction with factor `ℓ / min a b` on the bounded continuous curves
  with values in the ball; its fixed point is the orbit.
* `exists_unstable_manifold`: with the cone lemma, the end points of these orbits form the graph
  of a function `Φ` with Lipschitz constant `L`, every orbit that stays in the ball ends on the
  graph, and such orbits tend to the rest point exponentially as `t → -∞`.

The proof needs the linear part to dominate the Lipschitz constant of the remainder,
which holds with a wide margin at the two rest points of the application. The local stable
manifold is the same statement for the time-reversed field.
-/

namespace CollinearScattering.Perron

open Set Filter Topology MeasureTheory NormedSpace
open scoped RealInnerProductSpace

section semigroup

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The one-parameter group `exp (t A)`. -/
noncomputable def E (A : X →L[ℝ] X) (t : ℝ) : X →L[ℝ] X := exp (t • A)

lemma E_zero (A : X →L[ℝ] X) : E A 0 = 1 := by
  simp [E]

lemma E_add (A : X →L[ℝ] X) (s t : ℝ) : E A (s + t) = E A s * E A t := by
  unfold E
  rw [add_smul]
  let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ (X →L[ℝ] X)
  exact exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t)

lemma E_apply_add (A : X →L[ℝ] X) (s t : ℝ) (x : X) : E A (s + t) x = E A s (E A t x) := by
  rw [E_add]; rfl

lemma E_neg_apply (A : X →L[ℝ] X) (t : ℝ) (x : X) : E A t (E A (-t) x) = x := by
  rw [← E_apply_add, add_neg_cancel, E_zero]; rfl

lemma hasDerivAt_E (A : X →L[ℝ] X) (t : ℝ) : HasDerivAt (fun t => E A t) (A * E A t) t :=
  hasDerivAt_exp_smul_const' A t

lemma hasDerivAt_E_apply (A : X →L[ℝ] X) (x : X) (t : ℝ) :
    HasDerivAt (fun t => E A t x) (A (E A t x)) t := by
  have h := (hasDerivAt_E A t).clm_apply (hasDerivAt_const t x)
  simpa using h

lemma continuous_E (A : X →L[ℝ] X) : Continuous fun t => E A t :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_E A t).continuousAt

/-- If `⟪x, A x⟫ ≥ a |x|²`, then `|exp(t A) x| ≤ exp(a t) |x|` for `t ≤ 0`. -/
lemma norm_E_le_of_nonpos {A : X →L[ℝ] X} {a : ℝ} (hA : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪x, A x⟫)
    {t : ℝ} (ht : t ≤ 0) (x : X) : ‖E A t x‖ ≤ Real.exp (a * t) * ‖x‖ := by
  have hd : ∀ τ, HasDerivAt (fun τ => Real.exp (-(2 * a) * τ) * ‖E A τ x‖ ^ 2)
      (Real.exp (-(2 * a) * τ) * (-(2 * a) * ‖E A τ x‖ ^ 2 + 2 * ⟪E A τ x, A (E A τ x)⟫)) τ := by
    intro τ
    have h := (Cone.hasDerivAt_exp_mul (-(2 * a)) τ).mul (hasDerivAt_E_apply A x τ).norm_sq
    convert h using 1
    all_goals first | rfl | ring
  have hmono : Monotone fun τ => Real.exp (-(2 * a) * τ) * ‖E A τ x‖ ^ 2 := by
    apply monotone_of_deriv_nonneg
    · exact fun τ => (hd τ).differentiableAt
    · intro τ
      rw [(hd τ).deriv]
      exact mul_nonneg (Real.exp_pos _).le (by linarith [hA (E A τ x)])
  have h := hmono ht
  simp only [E_zero, mul_zero, Real.exp_zero, one_mul] at h
  have h0 : ‖(1 : X →L[ℝ] X) x‖ = ‖x‖ := rfl
  rw [h0] at h
  have hpos : 0 < Real.exp (-(2 * a) * t) := Real.exp_pos _
  have e : Real.exp (a * t) * Real.exp (a * t) * Real.exp (-(2 * a) * t) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    have : a * t + a * t + -(2 * a) * t = 0 := by ring
    rw [this, Real.exp_zero]
  have hF : 0 < Real.exp (a * t) := Real.exp_pos _
  by_contra hcon
  push_neg at hcon
  have h1 : 0 ≤ Real.exp (a * t) * ‖x‖ := mul_nonneg hF.le (norm_nonneg _)
  have h2 : (Real.exp (a * t) * ‖x‖) ^ 2 < ‖E A t x‖ ^ 2 := by nlinarith
  have h3 : Real.exp (-(2 * a) * t) * (Real.exp (a * t) * ‖x‖) ^ 2
      < Real.exp (-(2 * a) * t) * ‖E A t x‖ ^ 2 := mul_lt_mul_of_pos_left h2 hpos
  have h4 : Real.exp (-(2 * a) * t) * (Real.exp (a * t) * ‖x‖) ^ 2 = ‖x‖ ^ 2 := by
    calc Real.exp (-(2 * a) * t) * (Real.exp (a * t) * ‖x‖) ^ 2
        = (Real.exp (a * t) * Real.exp (a * t) * Real.exp (-(2 * a) * t)) * ‖x‖ ^ 2 := by ring
      _ = ‖x‖ ^ 2 := by rw [e, one_mul]
  linarith

/-- If `⟪y, D y⟫ ≤ -b |y|²`, then `|exp(t D) y| ≤ exp(-b t) |y|` for `t ≥ 0`. -/
lemma norm_E_le_of_nonneg {D : X →L[ℝ] X} {b : ℝ} (hD : ∀ y, ⟪y, D y⟫ ≤ -b * ‖y‖ ^ 2)
    {t : ℝ} (ht : 0 ≤ t) (y : X) : ‖E D t y‖ ≤ Real.exp (-b * t) * ‖y‖ := by
  have hneg : ∀ y, b * ‖y‖ ^ 2 ≤ ⟪y, (-D) y⟫ := by
    intro y
    have := hD y
    simp only [ContinuousLinearMap.neg_apply, inner_neg_right]
    linarith
  have h := norm_E_le_of_nonpos hneg (by linarith : -t ≤ 0) y
  have e : E (-D) (-t) = E D t := by
    unfold E
    rw [neg_smul, smul_neg, neg_neg]
  rw [e] at h
  have e2 : b * -t = -b * t := by ring
  rw [e2] at h
  exact h

/-- Comparison of an interval integral with a scalar integrand that has an explicit primitive. -/
lemma norm_intervalIntegral_le_of_primitive {φ : ℝ → X} (hφ : Continuous φ) {p q : ℝ}
    (hpq : p ≤ q) {w W : ℝ → ℝ} (hw : Continuous w) (hW : ∀ τ, HasDerivAt W (w τ) τ)
    (hb : ∀ τ ∈ Icc p q, ‖φ τ‖ ≤ w τ) : ‖∫ τ in p..q, φ τ‖ ≤ W q - W p := by
  calc ‖∫ τ in p..q, φ τ‖ ≤ ∫ τ in p..q, ‖φ τ‖ :=
        intervalIntegral.norm_integral_le_integral_norm hpq
    _ ≤ ∫ τ in p..q, w τ :=
        intervalIntegral.integral_mono_on hpq (hφ.norm.intervalIntegrable _ _)
          (hw.intervalIntegrable _ _) hb
    _ = W q - W p :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hW τ)
          (hw.intervalIntegrable _ _)

lemma hasDerivAt_exp_affine (c t M k τ : ℝ) :
    HasDerivAt (fun τ : ℝ => M * Real.exp (c * (t - τ)) * k) (M * Real.exp (c * (t - τ)) * (-c * k))
      τ := by
  have h1 : HasDerivAt (fun τ : ℝ => c * (t - τ)) (-c) τ := by
    have := ((hasDerivAt_id τ).const_sub t).const_mul c
    simpa using this
  have h2 := ((h1.exp).const_mul M).mul_const k
  convert h2 using 1
  all_goals first | rfl | ring

lemma continuous_E_apply (A : X →L[ℝ] X) {θ : ℝ → ℝ} (hθ : Continuous θ) {f : ℝ → X}
    (hf : Continuous f) : Continuous fun τ => E A (θ τ) (f τ) :=
  ((continuous_E A).comp hθ).clm_apply hf

/-- The solution of `w' = A w + f`, `w 0 = u₀`. -/
noncomputable def Uop (A : X →L[ℝ] X) (u₀ : X) (f : ℝ → X) (t : ℝ) : X :=
  E A t (u₀ - ∫ τ in t..0, E A (-τ) (f τ))

lemma Uop_zero (A : X →L[ℝ] X) (u₀ : X) (f : ℝ → X) : Uop A u₀ f 0 = u₀ := by
  simp [Uop, E_zero]

lemma hasDerivAt_Uop (A : X →L[ℝ] X) (u₀ : X) {f : ℝ → X} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (Uop A u₀ f) (A (Uop A u₀ f t) + f t) t := by
  have hh : Continuous fun τ => E A (-τ) (f τ) := continuous_E_apply A continuous_neg hf
  have hI : HasDerivAt (fun t => ∫ τ in t..0, E A (-τ) (f τ)) (-(E A (-t) (f t))) t :=
    intervalIntegral.integral_hasDerivAt_left (hh.intervalIntegrable _ _)
      (hh.stronglyMeasurableAtFilter _ _) hh.continuousAt
  have hw : HasDerivAt (fun t => u₀ - ∫ τ in t..0, E A (-τ) (f τ)) (E A (-t) (f t)) t := by
    have := (hasDerivAt_const t u₀).sub hI
    exact this.congr_deriv (by simp)
  have h := (hasDerivAt_E A t).clm_apply hw
  have e : (A * E A t) (u₀ - ∫ τ in t..0, E A (-τ) (f τ)) + (E A t) (E A (-t) (f t))
      = A (Uop A u₀ f t) + f t := by
    rw [E_neg_apply]
    rfl
  rw [e] at h
  exact h

/-- The integral part of `Uop` is at most `M / a` in norm for `t ≤ 0`. -/
lemma norm_duhamel_unstable_le {A : X →L[ℝ] X} {a : ℝ} (ha : 0 < a)
    (hA : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) {g : ℝ → X} (hg : Continuous g) {M : ℝ} {t : ℝ}
    (ht : t ≤ 0) (hM : ∀ τ ∈ Icc t 0, ‖g τ‖ ≤ M) :
    ‖E A t (∫ τ in t..0, E A (-τ) (g τ))‖ ≤ M / a := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM t ⟨le_rfl, ht⟩)
  have hh : Continuous fun τ => E A (-τ) (g τ) := continuous_E_apply A continuous_neg hg
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm (E A t) (hh.intervalIntegrable _ _)]
  have hpt : ∀ τ, E A t (E A (-τ) (g τ)) = E A (t - τ) (g τ) := fun τ => by
    rw [← E_apply_add, sub_eq_add_neg]
  simp only [hpt]
  have hφ : Continuous fun τ => E A (t - τ) (g τ) :=
    continuous_E_apply A (continuous_const.sub continuous_id) hg
  have hw : Continuous fun τ : ℝ => M * Real.exp (a * (t - τ)) * 1 := by fun_prop
  have hW : ∀ τ, HasDerivAt (fun τ : ℝ => M * Real.exp (a * (t - τ)) * (-(1 / a)))
      (M * Real.exp (a * (t - τ)) * 1) τ := by
    intro τ
    have h := hasDerivAt_exp_affine a t M (-(1 / a)) τ
    convert h using 1
    field_simp
  have hb : ∀ τ ∈ Icc t 0, ‖E A (t - τ) (g τ)‖ ≤ M * Real.exp (a * (t - τ)) * 1 := by
    intro τ hτ
    have h1 := norm_E_le_of_nonpos hA (by linarith [hτ.1] : t - τ ≤ 0) (g τ)
    have h2 := hM τ hτ
    have h3 : 0 < Real.exp (a * (t - τ)) := Real.exp_pos _
    nlinarith
  have h := norm_intervalIntegral_le_of_primitive hφ ht hw hW hb
  have h4 : 0 < Real.exp (a * (t - 0)) := Real.exp_pos _
  have h5 : M * Real.exp (a * (t - 0)) * (-(1 / a)) - M * Real.exp (a * (t - t)) * (-(1 / a))
      ≤ M / a := by
    have h6 : Real.exp (a * (t - t)) = 1 := by simp
    rw [h6]
    have h7 : 0 ≤ M * Real.exp (a * (t - 0)) * (1 / a) := by positivity
    have h8 : M * 1 * (1 / a) = M / a := by ring
    linarith
  exact le_trans h h5

/-! ### The stable part: an integral over a half-line -/

/-- For `g` bounded by `M`, the integrand `exp(-τ D) g τ` is integrable on `(-∞, 0]`. -/
lemma integrableOn_stable_Iic_zero {D : X →L[ℝ] X} {b : ℝ} (hb : 0 < b)
    (hD : ∀ y, ⟪y, D y⟫ ≤ -b * ‖y‖ ^ 2) {g : ℝ → X} (hg : Continuous g) {M : ℝ}
    (hM : ∀ τ, ‖g τ‖ ≤ M) : IntegrableOn (fun τ => E D (-τ) (g τ)) (Iic 0) := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  have hk : Continuous fun τ => E D (-τ) (g τ) := continuous_E_apply D continuous_neg hg
  have ha : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  refine integrableOn_Iic_of_intervalIntegral_norm_bounded (M / b) 0
    (fun n => hk.integrableOn_Ioc) ha (Eventually.of_forall fun n => ?_)
  have hpq : -(n : ℝ) ≤ 0 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hw : Continuous fun τ : ℝ => M * Real.exp (-b * (0 - τ)) * 1 := by fun_prop
  have hW : ∀ τ, HasDerivAt (fun τ : ℝ => M * Real.exp (-b * (0 - τ)) * (1 / b))
      (M * Real.exp (-b * (0 - τ)) * 1) τ := by
    intro τ
    have h := hasDerivAt_exp_affine (-b) 0 M (1 / b) τ
    convert h using 1
    field_simp
  have hbound : ∀ τ ∈ Icc (-(n : ℝ)) 0, ‖E D (-τ) (g τ)‖ ≤ M * Real.exp (-b * (0 - τ)) * 1 := by
    intro τ hτ
    have h1 := norm_E_le_of_nonneg hD (by linarith [hτ.2] : 0 ≤ -τ) (g τ)
    have h2 := hM τ
    have h3 : 0 < Real.exp (-b * -τ) := Real.exp_pos _
    have e : -b * (0 - τ) = -b * -τ := by ring
    rw [e]
    nlinarith
  calc ∫ τ in -(n : ℝ)..0, ‖E D (-τ) (g τ)‖
      ≤ ∫ τ in -(n : ℝ)..0, M * Real.exp (-b * (0 - τ)) * 1 :=
        intervalIntegral.integral_mono_on hpq (hk.norm.intervalIntegrable _ _)
          (hw.intervalIntegrable _ _) hbound
    _ = M * Real.exp (-b * (0 - 0)) * (1 / b) - M * Real.exp (-b * (0 - -(n : ℝ))) * (1 / b) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hW τ)
          (hw.intervalIntegrable _ _)
    _ ≤ M / b := by
        have h4 : 0 ≤ M * Real.exp (-b * (0 - -(n : ℝ))) * (1 / b) := by positivity
        have h5 : M * Real.exp (-b * (0 - 0)) * (1 / b) = M / b := by simp; ring
        linarith

/-- The same integrand is integrable on every `(-∞, t]`. -/
lemma integrableOn_stable_Iic {D : X →L[ℝ] X} {b : ℝ} (hb : 0 < b)
    (hD : ∀ y, ⟪y, D y⟫ ≤ -b * ‖y‖ ^ 2) {g : ℝ → X} (hg : Continuous g) {M : ℝ}
    (hM : ∀ τ, ‖g τ‖ ≤ M) (t : ℝ) : IntegrableOn (fun τ => E D (-τ) (g τ)) (Iic t) := by
  have h0 := integrableOn_stable_Iic_zero hb hD hg hM
  have hk : Continuous fun τ => E D (-τ) (g τ) := continuous_E_apply D continuous_neg hg
  rcases le_total t 0 with ht | ht
  · exact h0.mono_set (Iic_subset_Iic.mpr ht)
  · have hsub : Iic t ⊆ Iic 0 ∪ Icc 0 t := fun x hx => by
      rcases le_total x 0 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hx⟩
    exact (h0.union hk.integrableOn_Icc).mono_set hsub

/-- The bounded solution on `(-∞, 0]` of `w' = D w + g`. -/
noncomputable def Sop (D : X →L[ℝ] X) (g : ℝ → X) (t : ℝ) : X :=
  E D t (∫ τ in Iic t, E D (-τ) (g τ))

lemma hasDerivAt_Sop {D : X →L[ℝ] X} {b : ℝ} (hb : 0 < b)
    (hD : ∀ y, ⟪y, D y⟫ ≤ -b * ‖y‖ ^ 2) {g : ℝ → X} (hg : Continuous g) {M : ℝ}
    (hM : ∀ τ, ‖g τ‖ ≤ M) (t : ℝ) : HasDerivAt (Sop D g) (D (Sop D g t) + g t) t := by
  have hk : Continuous fun τ => E D (-τ) (g τ) := continuous_E_apply D continuous_neg hg
  have hint := integrableOn_stable_Iic hb hD hg hM
  have hJ : HasDerivAt (fun t' => ∫ τ in Iic t', E D (-τ) (g τ)) (E D (-t) (g t)) t := by
    have h1 : HasDerivAt (fun t' => ∫ τ in t..t', E D (-τ) (g τ)) (E D (-t) (g t)) t :=
      intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable _ _)
        (hk.stronglyMeasurableAtFilter _ _) hk.continuousAt
    have h2 := h1.const_add (∫ τ in Iic t, E D (-τ) (g τ))
    have e : (fun t' => ∫ τ in Iic t', E D (-τ) (g τ))
        = fun t' => (∫ τ in Iic t, E D (-τ) (g τ)) + ∫ τ in t..t', E D (-τ) (g τ) := by
      funext t'
      rw [← intervalIntegral.integral_Iic_sub_Iic (hint t) (hint t')]
      abel
    rw [e]
    exact h2
  have h := (hasDerivAt_E D t).clm_apply hJ
  have e : (D * E D t) (∫ τ in Iic t, E D (-τ) (g τ)) + (E D t) (E D (-t) (g t))
      = D (Sop D g t) + g t := by
    rw [E_neg_apply]
    rfl
  rw [e] at h
  exact h

/-- `|Sop D g t| ≤ M / b`. -/
lemma norm_Sop_le {D : X →L[ℝ] X} {b : ℝ} (hb : 0 < b)
    (hD : ∀ y, ⟪y, D y⟫ ≤ -b * ‖y‖ ^ 2) {g : ℝ → X} (hg : Continuous g) {M : ℝ}
    (hM : ∀ τ, ‖g τ‖ ≤ M) (t : ℝ) : ‖Sop D g t‖ ≤ M / b := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  have hint := integrableOn_stable_Iic hb hD hg hM t
  have hpt : ∀ τ, E D t (E D (-τ) (g τ)) = E D (t - τ) (g τ) := fun τ => by
    rw [← E_apply_add, sub_eq_add_neg]
  have e1 : Sop D g t = ∫ τ in Iic t, E D (t - τ) (g τ) := by
    unfold Sop
    rw [← ContinuousLinearMap.integral_comp_comm (E D t) hint]
    simp only [hpt]
  have hφ : Continuous fun τ => E D (t - τ) (g τ) :=
    continuous_E_apply D (continuous_const.sub continuous_id) hg
  have hint2 : IntegrableOn (fun τ => E D (t - τ) (g τ)) (Iic t) := by
    have := (E D t).integrable_comp hint
    exact IntegrableOn.congr_fun this (fun τ _ => hpt τ) measurableSet_Iic
  have ha : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hlim := (intervalIntegral_tendsto_integral_Iic t hint2 ha).norm
  rw [e1]
  refine le_of_tendsto hlim ?_
  have hev : ∀ᶠ n : ℕ in atTop, -(n : ℝ) ≤ t := ha.eventually (eventually_le_atBot t)
  filter_upwards [hev] with n hn
  have hw : Continuous fun τ : ℝ => M * Real.exp (-b * (t - τ)) * 1 := by fun_prop
  have hW : ∀ τ, HasDerivAt (fun τ : ℝ => M * Real.exp (-b * (t - τ)) * (1 / b))
      (M * Real.exp (-b * (t - τ)) * 1) τ := by
    intro τ
    have h := hasDerivAt_exp_affine (-b) t M (1 / b) τ
    convert h using 1
    field_simp
  have hbound : ∀ τ ∈ Icc (-(n : ℝ)) t, ‖E D (t - τ) (g τ)‖ ≤ M * Real.exp (-b * (t - τ)) * 1 := by
    intro τ hτ
    have h1 := norm_E_le_of_nonneg hD (by linarith [hτ.2] : 0 ≤ t - τ) (g τ)
    have h2 := hM τ
    have h3 : 0 < Real.exp (-b * (t - τ)) := Real.exp_pos _
    nlinarith
  have h := norm_intervalIntegral_le_of_primitive hφ hn hw hW hbound
  have h4 : 0 ≤ M * Real.exp (-b * (t - -(n : ℝ))) * (1 / b) := by positivity
  have h5 : M * Real.exp (-b * (t - t)) * (1 / b) = M / b := by simp; ring
  linarith

/-- `Sop` is additive in the forcing. -/
lemma Sop_sub {D : X →L[ℝ] X} {b : ℝ} (hb : 0 < b)
    (hD : ∀ y, ⟪y, D y⟫ ≤ -b * ‖y‖ ^ 2) {g₁ g₂ : ℝ → X} (hg₁ : Continuous g₁)
    (hg₂ : Continuous g₂) {M₁ M₂ : ℝ} (hM₁ : ∀ τ, ‖g₁ τ‖ ≤ M₁) (hM₂ : ∀ τ, ‖g₂ τ‖ ≤ M₂) (t : ℝ) :
    Sop D g₁ t - Sop D g₂ t = Sop D (fun τ => g₁ τ - g₂ τ) t := by
  unfold Sop
  rw [← map_sub, ← integral_sub (integrableOn_stable_Iic hb hD hg₁ hM₁ t)
    (integrableOn_stable_Iic hb hD hg₂ hM₂ t)]
  simp only [map_sub]

/-- The difference of two `Uop` with the same initial value. -/
lemma Uop_sub (A : X →L[ℝ] X) (u₀ : X) {f₁ f₂ : ℝ → X} (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) (t : ℝ) :
    Uop A u₀ f₁ t - Uop A u₀ f₂ t = -E A t (∫ τ in t..0, E A (-τ) (f₁ τ - f₂ τ)) := by
  have h1 : Continuous fun τ => E A (-τ) (f₁ τ) := continuous_E_apply A continuous_neg hf₁
  have h2 : Continuous fun τ => E A (-τ) (f₂ τ) := continuous_E_apply A continuous_neg hf₂
  unfold Uop
  simp only [map_sub]
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    map_sub]
  abel

end semigroup

/-! ### The fixed point -/

section fixedpoint

open scoped BoundedContinuousFunction NNReal

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The hypotheses of the existence theorem: `u' = A u + Nu (u, s)`, `s' = D s + Ns (u, s)` with
`⟪x, A x⟫ ≥ a |x|²`, `⟪y, D y⟫ ≤ -b |y|²`, and `Nu`, `Ns` vanishing at the origin and Lipschitz
with constant `ℓ < min a b` on the closed ball of radius `ρ` of `X × Y` (maximum norm). -/
structure Hyp (A : X →L[ℝ] X) (D : Y →L[ℝ] Y) (Nu : X × Y → X) (Ns : X × Y → Y)
    (a b ℓ ρ : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hρ : 0 ≤ ρ
  hℓ : 0 ≤ ℓ
  hℓa : ℓ < a
  hℓb : ℓ < b
  hA : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪x, A x⟫
  hD : ∀ y, ⟪y, D y⟫ ≤ -b * ‖y‖ ^ 2
  hNu : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, ∀ w ∈ Metric.closedBall (0 : X × Y) ρ,
    ‖Nu z - Nu w‖ ≤ ℓ * ‖z - w‖
  hNs : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, ∀ w ∈ Metric.closedBall (0 : X × Y) ρ,
    ‖Ns z - Ns w‖ ≤ ℓ * ‖z - w‖
  hNu0 : Nu 0 = 0
  hNs0 : Ns 0 = 0

variable {A : X →L[ℝ] X} {D : Y →L[ℝ] Y} {Nu : X × Y → X} {Ns : X × Y → Y} {a b ℓ ρ : ℝ}

lemma Hyp.continuousOn_Nu (h : Hyp A D Nu Ns a b ℓ ρ) :
    ContinuousOn Nu (Metric.closedBall (0 : X × Y) ρ) := by
  have hl : LipschitzOnWith ⟨ℓ, h.hℓ⟩ Nu (Metric.closedBall (0 : X × Y) ρ) :=
    LipschitzOnWith.of_dist_le_mul fun z hz w hw => by
      rw [dist_eq_norm, dist_eq_norm]; exact h.hNu z hz w hw
  exact hl.continuousOn

lemma Hyp.continuousOn_Ns (h : Hyp A D Nu Ns a b ℓ ρ) :
    ContinuousOn Ns (Metric.closedBall (0 : X × Y) ρ) := by
  have hl : LipschitzOnWith ⟨ℓ, h.hℓ⟩ Ns (Metric.closedBall (0 : X × Y) ρ) :=
    LipschitzOnWith.of_dist_le_mul fun z hz w hw => by
      rw [dist_eq_norm, dist_eq_norm]; exact h.hNs z hz w hw
  exact hl.continuousOn

lemma Hyp.zero_mem (h : Hyp A D Nu Ns a b ℓ ρ) : (0 : X × Y) ∈ Metric.closedBall (0 : X × Y) ρ :=
  Metric.mem_closedBall_self h.hρ

lemma Hyp.norm_Nu_le (h : Hyp A D Nu Ns a b ℓ ρ) {z : X × Y}
    (hz : z ∈ Metric.closedBall (0 : X × Y) ρ) : ‖Nu z‖ ≤ ℓ * ρ := by
  have h1 := h.hNu z hz 0 h.zero_mem
  rw [h.hNu0, sub_zero, sub_zero] at h1
  exact le_trans h1 (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) h.hℓ)

lemma Hyp.norm_Ns_le (h : Hyp A D Nu Ns a b ℓ ρ) {z : X × Y}
    (hz : z ∈ Metric.closedBall (0 : X × Y) ρ) : ‖Ns z‖ ≤ ℓ * ρ := by
  have h1 := h.hNs z hz 0 h.zero_mem
  rw [h.hNs0, sub_zero, sub_zero] at h1
  exact le_trans h1 (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) h.hℓ)

/-- The curves on which the fixed point is sought: bounded continuous, with values in the ball. -/
abbrev Curves (X Y : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (ρ : ℝ) : Set (ℝ →ᵇ X × Y) :=
  {z | ∀ t, z t ∈ Metric.closedBall (0 : X × Y) ρ}

/-- The forcing terms of a curve, with the time clamped to `(-∞, 0]`. -/
def forceU (Nu : X × Y → X) (z : ℝ →ᵇ X × Y) (τ : ℝ) : X := Nu (z (min τ 0))
def forceS (Ns : X × Y → Y) (z : ℝ →ᵇ X × Y) (τ : ℝ) : Y := Ns (z (min τ 0))

lemma continuous_forceU (h : Hyp A D Nu Ns a b ℓ ρ) {z : ℝ →ᵇ X × Y} (hz : z ∈ Curves X Y ρ) :
    Continuous (forceU Nu z) :=
  h.continuousOn_Nu.comp_continuous (z.continuous.comp (continuous_id.min continuous_const))
    fun τ => hz _

lemma continuous_forceS (h : Hyp A D Nu Ns a b ℓ ρ) {z : ℝ →ᵇ X × Y} (hz : z ∈ Curves X Y ρ) :
    Continuous (forceS Ns z) :=
  h.continuousOn_Ns.comp_continuous (z.continuous.comp (continuous_id.min continuous_const))
    fun τ => hz _

/-- The Perron operator. -/
noncomputable def Tfun (A : X →L[ℝ] X) (D : Y →L[ℝ] Y) (Nu : X × Y → X) (Ns : X × Y → Y)
    (u₀ : X) (z : ℝ →ᵇ X × Y) (t : ℝ) : X × Y :=
  (Uop A u₀ (forceU Nu z) (min t 0), Sop D (forceS Ns z) (min t 0))

lemma continuous_Tfun (h : Hyp A D Nu Ns a b ℓ ρ) (u₀ : X) {z : ℝ →ᵇ X × Y}
    (hz : z ∈ Curves X Y ρ) : Continuous (Tfun A D Nu Ns u₀ z) := by
  have hU : Continuous (Uop A u₀ (forceU Nu z)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_Uop A u₀ (continuous_forceU h hz) t).continuousAt
  have hS : Continuous (Sop D (forceS Ns z)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_Sop h.hb h.hD (continuous_forceS h hz) (fun τ => h.norm_Ns_le (hz _)) t).continuousAt
  have hmin : Continuous fun t : ℝ => min t 0 := continuous_id.min continuous_const
  exact (hU.comp hmin).prodMk (hS.comp hmin)

lemma Tfun_mem (h : Hyp A D Nu Ns a b ℓ ρ) {u₀ : X} (hu₀ : ‖u₀‖ + ℓ * ρ / a ≤ ρ)
    {z : ℝ →ᵇ X × Y} (hz : z ∈ Curves X Y ρ) (t : ℝ) :
    Tfun A D Nu Ns u₀ z t ∈ Metric.closedBall (0 : X × Y) ρ := by
  have ht : min t 0 ≤ 0 := min_le_right _ _
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  refine max_le ?_ ?_
  · -- unstable component
    show ‖Uop A u₀ (forceU Nu z) (min t 0)‖ ≤ ρ
    unfold Uop
    rw [map_sub]
    have h1 := norm_E_le_of_nonpos h.hA ht u₀
    have h2 : Real.exp (a * min t 0) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos h.ha.le ht)
    have h3 := norm_duhamel_unstable_le h.ha h.hA (continuous_forceU h hz) ht
      (fun τ _ => h.norm_Nu_le (hz _))
    have h4 : Real.exp (a * min t 0) * ‖u₀‖ ≤ ‖u₀‖ := by
      have := mul_le_mul_of_nonneg_right h2 (norm_nonneg u₀)
      linarith
    calc ‖E A (min t 0) u₀ - E A (min t 0) (∫ τ in (min t 0)..0, E A (-τ) (forceU Nu z τ))‖
        ≤ ‖E A (min t 0) u₀‖ + ‖E A (min t 0) (∫ τ in (min t 0)..0, E A (-τ) (forceU Nu z τ))‖ :=
          norm_sub_le _ _
      _ ≤ ‖u₀‖ + ℓ * ρ / a := by linarith
      _ ≤ ρ := hu₀
  · show ‖Sop D (forceS Ns z) (min t 0)‖ ≤ ρ
    have h1 := norm_Sop_le h.hb h.hD (continuous_forceS h hz) (fun τ => h.norm_Ns_le (hz _))
      (min t 0)
    have h2 : ℓ * ρ / b ≤ ρ := by
      rw [div_le_iff₀ h.hb]
      nlinarith [h.hℓb, h.hρ, h.hℓ]
    linarith

/-- The Perron operator contracts distances by the factor `ℓ / min a b`. -/
lemma dist_Tfun_le (h : Hyp A D Nu Ns a b ℓ ρ) (u₀ : X) {z w : ℝ →ᵇ X × Y}
    (hz : z ∈ Curves X Y ρ) (hw : w ∈ Curves X Y ρ) (t : ℝ) :
    dist (Tfun A D Nu Ns u₀ z t) (Tfun A D Nu Ns u₀ w t) ≤ ℓ / min a b * dist z w := by
  have hd : ∀ τ, ‖z τ - w τ‖ ≤ dist z w := fun τ => by
    rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist τ
  have hfu : ∀ τ, ‖forceU Nu z τ - forceU Nu w τ‖ ≤ ℓ * dist z w := fun τ =>
    le_trans (h.hNu _ (hz _) _ (hw _)) (mul_le_mul_of_nonneg_left (hd _) h.hℓ)
  have hfs : ∀ τ, ‖forceS Ns z τ - forceS Ns w τ‖ ≤ ℓ * dist z w := fun τ =>
    le_trans (h.hNs _ (hz _) _ (hw _)) (mul_le_mul_of_nonneg_left (hd _) h.hℓ)
  have ht : min t 0 ≤ 0 := min_le_right _ _
  have hmin : 0 < min a b := lt_min h.ha h.hb
  have hx : 0 ≤ ℓ * dist z w := mul_nonneg h.hℓ dist_nonneg
  have hK : ∀ c : ℝ, min a b ≤ c → ℓ * dist z w / c ≤ ℓ / min a b * dist z w := by
    intro c hc
    have hc0 : 0 < c := lt_of_lt_of_le hmin hc
    rw [div_le_iff₀ hc0]
    have e : ℓ / min a b * dist z w * c = ℓ * dist z w * (c / min a b) := by
      field_simp
    rw [e]
    have h1 : 1 ≤ c / min a b := by rw [le_div_iff₀ hmin]; linarith
    nlinarith
  rw [dist_eq_norm, Prod.norm_def]
  refine max_le ?_ ?_
  · show ‖Uop A u₀ (forceU Nu z) (min t 0) - Uop A u₀ (forceU Nu w) (min t 0)‖ ≤ _
    rw [Uop_sub A u₀ (continuous_forceU h hz) (continuous_forceU h hw), norm_neg]
    have h2 := norm_duhamel_unstable_le h.ha h.hA
      ((continuous_forceU h hz).sub (continuous_forceU h hw)) ht (fun τ _ => hfu τ)
    exact le_trans h2 (hK a (min_le_left a b))
  · show ‖Sop D (forceS Ns z) (min t 0) - Sop D (forceS Ns w) (min t 0)‖ ≤ _
    rw [Sop_sub h.hb h.hD (continuous_forceS h hz) (continuous_forceS h hw)
      (fun τ => h.norm_Ns_le (hz _)) (fun τ => h.norm_Ns_le (hw _))]
    have h2 := norm_Sop_le h.hb h.hD
      ((continuous_forceS h hz).sub (continuous_forceS h hw)) (fun τ => hfs τ) (min t 0)
    exact le_trans h2 (hK b (min_le_right a b))

lemma isClosed_curves : IsClosed (Curves X Y ρ) := by
  have e : Curves X Y ρ
      = ⋂ t : ℝ, (fun z : ℝ →ᵇ X × Y => z t) ⁻¹' Metric.closedBall (0 : X × Y) ρ := by
    ext z
    simp [Curves]
  rw [e]
  exact isClosed_iInter fun t =>
    Metric.isClosed_closedBall.preimage (continuous_eval_const t)

/-- The Perron operator on the curves with values in the ball. -/
noncomputable def Tmap (h : Hyp A D Nu Ns a b ℓ ρ) (u₀ : X) (hu₀ : ‖u₀‖ + ℓ * ρ / a ≤ ρ) :
    Curves X Y ρ → Curves X Y ρ := fun z =>
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (Tfun A D Nu Ns u₀ z.1)
      (continuous_Tfun h u₀ z.2) ρ (fun t => mem_closedBall_zero_iff.mp (Tfun_mem h hu₀ z.2 t)),
    fun t => Tfun_mem h hu₀ z.2 t⟩

lemma Tmap_apply (h : Hyp A D Nu Ns a b ℓ ρ) (u₀ : X) (hu₀ : ‖u₀‖ + ℓ * ρ / a ≤ ρ)
    (z : Curves X Y ρ) (t : ℝ) :
    ((Tmap h u₀ hu₀ z : Curves X Y ρ) : ℝ →ᵇ X × Y) t = Tfun A D Nu Ns u₀ z.1 t := rfl

/-- **Existence of a backward orbit over a given unstable coordinate.** Under `Hyp`, for every
`u₀` with `|u₀| + ℓ ρ / a ≤ ρ` there is an orbit of `u' = A u + Nu (u, s)`,
`s' = D s + Ns (u, s)` that stays in the ball of radius `ρ` for all `t ≤ 0` and has `u 0 = u₀`. -/
theorem exists_backward_orbit (h : Hyp A D Nu Ns a b ℓ ρ) {u₀ : X}
    (hu₀ : ‖u₀‖ + ℓ * ρ / a ≤ ρ) :
    ∃ (u : ℝ → X) (s : ℝ → Y),
      Cone.BackwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
        (Metric.closedBall (0 : X × Y) ρ) u s 0 ∧ u 0 = u₀ := by
  haveI : CompleteSpace (Curves X Y ρ) := isClosed_curves.completeSpace_coe
  haveI : Nonempty (Curves X Y ρ) := ⟨⟨0, fun t => by simpa using h.zero_mem⟩⟩
  have hmin : 0 < min a b := lt_min h.ha h.hb
  have hK0 : 0 ≤ ℓ / min a b := div_nonneg h.hℓ hmin.le
  have hc : ContractingWith ⟨ℓ / min a b, hK0⟩ (Tmap h u₀ hu₀) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
    · show (⟨ℓ / min a b, hK0⟩ : NNReal) < 1
      apply NNReal.coe_lt_coe.mp
      show ℓ / min a b < ((1 : NNReal) : ℝ)
      rw [NNReal.coe_one, div_lt_one hmin]
      exact lt_min h.hℓa h.hℓb
    · change dist (Tmap h u₀ hu₀ z).1 (Tmap h u₀ hu₀ w).1 ≤ (ℓ / min a b) * dist z.1 w.1
      rw [BoundedContinuousFunction.dist_le (mul_nonneg hK0 dist_nonneg)]
      intro t
      exact dist_Tfun_le h u₀ z.2 w.2 t
  obtain ⟨z, hz⟩ : ∃ z, Tmap h u₀ hu₀ z = z := ⟨_, hc.fixedPoint_isFixedPt⟩
  have hzt : ∀ t, (z : ℝ →ᵇ X × Y) t = Tfun A D Nu Ns u₀ z.1 t := by
    intro t
    rw [← Tmap_apply h u₀ hu₀ z t, hz]
  have key : ∀ t ≤ 0, (z : ℝ →ᵇ X × Y) t
      = (Uop A u₀ (forceU Nu z.1) t, Sop D (forceS Ns z.1) t) := by
    intro t ht
    rw [hzt t]
    simp only [Tfun, min_eq_left ht]
  refine ⟨Uop A u₀ (forceU Nu z.1), Sop D (forceS Ns z.1), ⟨?_, ?_, ?_⟩, Uop_zero _ _ _⟩
  · intro t ht
    have h1 := hasDerivAt_Uop A u₀ (continuous_forceU h z.2) t
    have e : forceU Nu z.1 t = Nu (Uop A u₀ (forceU Nu z.1) t, Sop D (forceS Ns z.1) t) := by
      show Nu ((z : ℝ →ᵇ X × Y) (min t 0)) = _
      rw [min_eq_left ht, key t ht]
    rw [e] at h1
    exact h1
  · intro t ht
    have h1 := hasDerivAt_Sop h.hb h.hD (continuous_forceS h z.2)
      (fun τ => h.norm_Ns_le (z.2 _)) t
    have e : forceS Ns z.1 t = Ns (Uop A u₀ (forceU Nu z.1) t, Sop D (forceS Ns z.1) t) := by
      show Ns ((z : ℝ →ᵇ X × Y) (min t 0)) = _
      rw [min_eq_left ht, key t ht]
    rw [e] at h1
    exact h1
  · intro t ht
    rw [← key t ht]
    exact z.2 t

end fixedpoint

/-! ### The local unstable manifold -/

section manifold

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {A : X →L[ℝ] X} {D : Y →L[ℝ] Y} {Nu : X × Y → X} {Ns : X × Y → Y} {a b ℓ ρ : ℝ}

/-- Under `Hyp` the field satisfies the cone condition on the ball, with constants
`a - ℓ`, `b - ℓ`, `ℓ`, `ℓ`. -/
theorem Hyp.coneField (h : Hyp A D Nu Ns a b ℓ ρ) :
    Cone.ConeField (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
      (Metric.closedBall (0 : X × Y) ρ) (a - ℓ) (b - ℓ) ℓ ℓ := by
  have hnorm : ∀ z w : X × Y, ‖z - w‖ ≤ ‖z.1 - w.1‖ + ‖z.2 - w.2‖ := by
    intro z w
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  constructor
  · intro z hz w hw
    have h1 := h.hA (z.1 - w.1)
    have h2 : -(‖z.1 - w.1‖ * ‖Nu z - Nu w‖) ≤ ⟪z.1 - w.1, Nu z - Nu w⟫ := by
      have := abs_real_inner_le_norm (z.1 - w.1) (Nu z - Nu w)
      linarith [(abs_le.mp this).1]
    have h3 : ‖Nu z - Nu w‖ ≤ ℓ * (‖z.1 - w.1‖ + ‖z.2 - w.2‖) :=
      le_trans (h.hNu z hz w hw) (mul_le_mul_of_nonneg_left (hnorm z w) h.hℓ)
    have h4 : ‖z.1 - w.1‖ * ‖Nu z - Nu w‖
        ≤ ‖z.1 - w.1‖ * (ℓ * (‖z.1 - w.1‖ + ‖z.2 - w.2‖)) :=
      mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    have e : (A z.1 + Nu z) - (A w.1 + Nu w) = A (z.1 - w.1) + (Nu z - Nu w) := by
      rw [map_sub]; abel
    show (a - ℓ) * ‖z.1 - w.1‖ ^ 2 - ℓ * ‖z.1 - w.1‖ * ‖z.2 - w.2‖
      ≤ ⟪z.1 - w.1, (A z.1 + Nu z) - (A w.1 + Nu w)⟫
    rw [e, inner_add_right]
    nlinarith
  · intro z hz w hw
    have h1 := h.hD (z.2 - w.2)
    have h2 : ⟪z.2 - w.2, Ns z - Ns w⟫ ≤ ‖z.2 - w.2‖ * ‖Ns z - Ns w‖ :=
      real_inner_le_norm _ _
    have h3 : ‖Ns z - Ns w‖ ≤ ℓ * (‖z.1 - w.1‖ + ‖z.2 - w.2‖) :=
      le_trans (h.hNs z hz w hw) (mul_le_mul_of_nonneg_left (hnorm z w) h.hℓ)
    have h4 : ‖z.2 - w.2‖ * ‖Ns z - Ns w‖
        ≤ ‖z.2 - w.2‖ * (ℓ * (‖z.1 - w.1‖ + ‖z.2 - w.2‖)) :=
      mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    have e : (D z.2 + Ns z) - (D w.2 + Ns w) = D (z.2 - w.2) + (Ns z - Ns w) := by
      rw [map_sub]; abel
    show ⟪z.2 - w.2, (D z.2 + Ns z) - (D w.2 + Ns w)⟫
      ≤ -(b - ℓ) * ‖z.2 - w.2‖ ^ 2 + ℓ * ‖z.1 - w.1‖ * ‖z.2 - w.2‖
    rw [e, inner_add_right]
    nlinarith

/-- **The local unstable manifold as a Lipschitz graph.** For the field
`u' = A u + Nu (u, s)`, `s' = D s + Ns (u, s)` under `Hyp`, and `L > 0` with `ℓ < (b - ℓ) L` and
`ℓ L < a - ℓ`, there is a function `Φ` on the ball `|u₀| ≤ ρ - ℓ ρ / a` such that

* over every such `u₀` the point `(u₀, Φ u₀)` is the end point of an orbit that stays in the
  ball of radius `ρ` for all `t ≤ 0` (existence, by Perron's method);
* every orbit that stays in the ball for all `t ≤ 0` ends on the graph (uniqueness);
* `Φ` has Lipschitz constant `L` and `Φ 0 = 0`;
* such orbits satisfy `|s| ≤ L |u|` and `|u(t)| ≤ |u(0)| exp((a - ℓ - ℓ L) t)` for `t ≤ 0`, so
  they tend to the rest point as `t → -∞`. -/
theorem exists_unstable_manifold (h : Hyp A D Nu Ns a b ℓ ρ) {L : ℝ} (hL : 0 < L)
    (hL1 : ℓ < (b - ℓ) * L) (hL2 : ℓ * L < a - ℓ) :
    ∃ Φ : X → Y,
      (∀ u₀ : X, ‖u₀‖ + ℓ * ρ / a ≤ ρ → ∃ (u : ℝ → X) (s : ℝ → Y),
        Cone.BackwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
          (Metric.closedBall (0 : X × Y) ρ) u s 0 ∧ u 0 = u₀ ∧ s 0 = Φ u₀) ∧
      (∀ (u : ℝ → X) (s : ℝ → Y),
        Cone.BackwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
          (Metric.closedBall (0 : X × Y) ρ) u s 0 → ‖u 0‖ + ℓ * ρ / a ≤ ρ →
        s 0 = Φ (u 0) ∧ (∀ t ≤ 0, ‖s t‖ ≤ L * ‖u t‖) ∧
          ∀ t ≤ 0, ‖u t‖ ≤ ‖u 0‖ * Real.exp ((a - ℓ - ℓ * L) * (t - 0))) ∧
      (∀ u₀ u₁ : X, ‖u₀‖ + ℓ * ρ / a ≤ ρ → ‖u₁‖ + ℓ * ρ / a ≤ ρ →
        ‖Φ u₀ - Φ u₁‖ ≤ L * ‖u₀ - u₁‖) ∧
      Φ 0 = 0 := by
  classical
  have hcone := h.coneField
  have hR : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, ‖z.2‖ ≤ ρ := fun z hz =>
    le_trans (le_max_right _ _) (by rw [← Prod.norm_def]; exact mem_closedBall_zero_iff.mp hz)
  have h0u : (fun z : X × Y => A z.1 + Nu z) (0, 0) = 0 := by
    show A 0 + Nu ((0 : X), (0 : Y)) = 0
    rw [map_zero, zero_add]; exact h.hNu0
  have h0s : (fun z : X × Y => D z.2 + Ns z) (0, 0) = 0 := by
    show D 0 + Ns ((0 : X), (0 : Y)) = 0
    rw [map_zero, zero_add]; exact h.hNs0
  have h0B : ((0 : X), (0 : Y)) ∈ Metric.closedBall (0 : X × Y) ρ := h.zero_mem
  -- the function: the stable coordinate of the orbit given by `exists_backward_orbit`
  let Φ : X → Y := fun u₀ =>
    if hu : ‖u₀‖ + ℓ * ρ / a ≤ ρ then (Classical.choose (Classical.choose_spec
      (exists_backward_orbit h hu))) 0 else 0
  have hΦ : ∀ u₀ : X, ‖u₀‖ + ℓ * ρ / a ≤ ρ → ∃ (u : ℝ → X) (s : ℝ → Y),
      Cone.BackwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
        (Metric.closedBall (0 : X × Y) ρ) u s 0 ∧ u 0 = u₀ ∧ s 0 = Φ u₀ := by
    intro u₀ hu
    have hspec := Classical.choose_spec (Classical.choose_spec (exists_backward_orbit h hu))
    refine ⟨Classical.choose (exists_backward_orbit h hu),
      Classical.choose (Classical.choose_spec (exists_backward_orbit h hu)), hspec.1, hspec.2, ?_⟩
    simp only [Φ, dif_pos hu]
  have huniq : ∀ (u : ℝ → X) (s : ℝ → Y),
      Cone.BackwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
        (Metric.closedBall (0 : X × Y) ρ) u s 0 → ‖u 0‖ + ℓ * ρ / a ≤ ρ → s 0 = Φ (u 0) := by
    intro u s o hu
    obtain ⟨u', s', o', hu', hs'⟩ := hΦ (u 0) hu
    have hc := Cone.cone_of_backward_orbits hcone hL h.hℓ h.hℓ hL1 hL2 hR o o'
    rw [hu', sub_self, norm_zero, mul_zero] at hc
    have : s 0 - s' 0 = 0 := norm_le_zero_iff.mp hc
    rw [← hs']
    exact sub_eq_zero.mp this
  refine ⟨Φ, hΦ, ?_, ?_, ?_⟩
  · intro u s o hu
    refine ⟨huniq u s o hu, ?_, ?_⟩
    · exact Cone.backward_orbit_in_cone hcone hL h.hℓ h.hℓ hL1 hL2 hR h0u h0s h0B o
    · have hd := Cone.backward_orbit_decay hcone hL h.hℓ h.hℓ hL1 hL2 hR h0u h0s h0B o
      intro t ht
      have := hd t ht
      have e : a - ℓ - ℓ * L = a - ℓ - ℓ * L := rfl
      convert this using 2
  · intro u₀ u₁ hu₀ hu₁
    obtain ⟨u, s, o, hu, hs⟩ := hΦ u₀ hu₀
    obtain ⟨u', s', o', hu', hs'⟩ := hΦ u₁ hu₁
    have hc := Cone.cone_of_backward_orbits hcone hL h.hℓ h.hℓ hL1 hL2 hR o o'
    rw [hu, hu', hs, hs'] at hc
    exact hc
  · have hu0 : ‖(0 : X)‖ + ℓ * ρ / a ≤ ρ := by
      rw [norm_zero, zero_add, div_le_iff₀ h.ha]
      nlinarith [h.hℓa, h.hρ, h.hℓ]
    have hz := huniq (fun _ => (0 : X)) (fun _ => (0 : Y))
      (Cone.backwardOrbit_zero h0u h0s h0B 0) hu0
    exact hz.symm

end manifold

end CollinearScattering.Perron
