import CollinearScattering.PassageBVP

/-!
# A quantity with `g' = λ g` along a passage near a rest point

In the reduced three-body equations the energy function satisfies `G' = (3 v - 2 Re β₁) G` and the
size satisfies `r' = v r`: both are of the form `g' = λ(z) g` with `λ` a function of the state.
Along a passage near a rest point of duration `T`, such a quantity is multiplied by
`exp(λ₀ T)` up to a factor that is bounded independently of `T`, where `λ₀` is the value of `λ`
at the rest point:

* `scalar_linear_ode`: `g T = g 0 * exp(∫_0^T μ)` if `g' = μ g` on `[0, T]`;
* `growth_of_two_exp`: if `|μ - λ₀| ≤ c₁ exp(-κ₁ t) + c₂ exp(-κ₂ (T - t))` then
  `g 0 exp(λ₀ T - C) ≤ g T ≤ g 0 exp(λ₀ T + C)` with `C = c₁/κ₁ + c₂/κ₂`;
* `PassageBVP.growth_along_passage`: for an orbit in the ball on `[0, T]` and `|λ(z) - λ₀| ≤ K |z|`,
  the constant is `C = K |s 0| / (b - 2ℓ) + K |u T| / (a - 2ℓ)`.

This is what relates the passage time to the sizes before and after the passage in the matching
step: `r_exit ≈ r_entry exp(v₀ T)`, with `v₀ < 0` at a collision point and `v₀ > 0` at an ejection
point.
-/

namespace CollinearScattering

open Set Filter Topology

/-- The solution of a scalar linear equation with a continuous coefficient. -/
theorem scalar_linear_ode {g μ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hμ : ContinuousOn μ (Icc 0 T))
    (hg : ∀ t ∈ Icc 0 T, HasDerivAt g (μ t * g t) t) :
    g T = g 0 * Real.exp (∫ t in (0 : ℝ)..T, μ t) := by
  -- a continuous extension of the coefficient
  have hμc : Continuous fun t => μ (PassageBVP.clamp T t) :=
    hμ.comp_continuous (PassageBVP.continuous_clamp T) (fun t => PassageBVP.clamp_mem hT t)
  have hM : ∀ t, HasDerivAt (fun t => ∫ x in (0 : ℝ)..t, μ (PassageBVP.clamp T x))
      (μ (PassageBVP.clamp T t)) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hμc.intervalIntegrable _ _)
      (hμc.stronglyMeasurableAtFilter _ _) hμc.continuousAt
  have hh : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt
      (fun t => g t * Real.exp (-(∫ x in (0 : ℝ)..t, μ (PassageBVP.clamp T x)))) 0 t := by
    intro t ht
    have h1 := (hg t ht).mul ((hM t).neg.exp)
    convert h1 using 1
    all_goals try rfl
    rw [PassageBVP.clamp_of_mem ht]
    ring
  have hconst := constant_of_has_deriv_right_zero
    (f := fun t => g t * Real.exp (-(∫ x in (0 : ℝ)..t, μ (PassageBVP.clamp T x))))
    (fun t ht => (hh t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hh t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) T (right_mem_Icc.mpr hT)
  simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at hconst
  have hint : ∫ x in (0 : ℝ)..T, μ (PassageBVP.clamp T x) = ∫ t in (0 : ℝ)..T, μ t :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le hT] at ht
      show μ (PassageBVP.clamp T t) = μ t
      rw [PassageBVP.clamp_of_mem ht]
  rw [hint] at hconst
  have hE : Real.exp (-(∫ t in (0 : ℝ)..T, μ t)) * Real.exp (∫ t in (0 : ℝ)..T, μ t) = 1 := by
    rw [← Real.exp_add]
    simp
  calc g T = g T * (Real.exp (-(∫ t in (0 : ℝ)..T, μ t)) * Real.exp (∫ t in (0 : ℝ)..T, μ t)) := by
        rw [hE, mul_one]
    _ = g T * Real.exp (-(∫ t in (0 : ℝ)..T, μ t)) * Real.exp (∫ t in (0 : ℝ)..T, μ t) := by ring
    _ = g 0 * Real.exp (∫ t in (0 : ℝ)..T, μ t) := by rw [hconst]

/-- Growth of a positive quantity with `g' = μ g` when `μ` is close to a constant `λ₀` except
near the two ends of the interval. -/
theorem growth_of_two_exp {g μ : ℝ → ℝ} {T lam c₁ c₂ κ₁ κ₂ : ℝ} (hT : 0 ≤ T)
    (hμ : ContinuousOn μ (Icc 0 T)) (hg : ∀ t ∈ Icc 0 T, HasDerivAt g (μ t * g t) t)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hb : ∀ t ∈ Icc 0 T, |μ t - lam| ≤ c₁ * Real.exp (-κ₁ * t) + c₂ * Real.exp (-κ₂ * (T - t)))
    (h0 : 0 ≤ g 0) :
    g 0 * Real.exp (lam * T - (c₁ / κ₁ + c₂ / κ₂)) ≤ g T ∧
      g T ≤ g 0 * Real.exp (lam * T + (c₁ / κ₁ + c₂ / κ₂)) := by
  have hsol := scalar_linear_ode hT hμ hg
  have hdev := PassageBVP.abs_integral_le_of_two_exp (f := fun t => μ t - lam) hT hκ₁ hκ₂ hc₁ hc₂ hb
  have hμi : IntervalIntegrable μ MeasureTheory.volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hT]
    exact hμ
  have hsplit : ∫ t in (0 : ℝ)..T, μ t = lam * T + ∫ t in (0 : ℝ)..T, (μ t - lam) := by
    rw [intervalIntegral.integral_sub hμi intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  have h1 := abs_le.mp hdev
  rw [hsol, hsplit]
  constructor
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [h1.1])) h0
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [h1.2])) h0

namespace PassageBVP

open Perron

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {A : X →L[ℝ] X} {D : Y →L[ℝ] Y} {Nu : X × Y → X} {Ns : X × Y → Y} {a b ℓ ρ : ℝ}

/-- **A quantity with `g' = λ(z) g` along a passage** is multiplied by `exp(λ₀ T)` up to a factor
bounded independently of the passage time `T`. -/
theorem growth_along_passage (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b)
    (ha2 : 2 * ℓ < a) (hb2 : 2 * ℓ < b) {T : ℝ} (hT : 0 ≤ T) {u : ℝ → X} {s : ℝ → Y}
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (A (u t) + Nu (u t, s t)) t)
    (hs : ∀ t ∈ Icc 0 T, HasDerivAt s (D (s t) + Ns (u t, s t)) t)
    (hm : ∀ t ∈ Icc 0 T, (u t, s t) ∈ Metric.closedBall (0 : X × Y) ρ)
    {lamf : X × Y → ℝ} {lam K : ℝ} (hK : 0 ≤ K)
    (hlc : ContinuousOn lamf (Metric.closedBall (0 : X × Y) ρ))
    (hl : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, |lamf z - lam| ≤ K * ‖z‖)
    {g : ℝ → ℝ} (hg : ∀ t ∈ Icc 0 T, HasDerivAt g (lamf (u t, s t) * g t) t) (h0 : 0 ≤ g 0) :
    g 0 * Real.exp (lam * T - (K * ‖s 0‖ / (b - 2 * ℓ) + K * ‖u T‖ / (a - 2 * ℓ))) ≤ g T ∧
      g T ≤ g 0 * Real.exp (lam * T + (K * ‖s 0‖ / (b - 2 * ℓ) + K * ‖u T‖ / (a - 2 * ℓ))) := by
  have hzc : ContinuousOn (fun t => (u t, s t)) (Icc 0 T) := fun t ht =>
    ((hu t ht).continuousAt.prodMk (hs t ht).continuousAt).continuousWithinAt
  have hμ : ContinuousOn (fun t => lamf (u t, s t)) (Icc 0 T) :=
    hlc.comp hzc (fun t ht => hm t ht)
  refine growth_of_two_exp hT hμ hg (by linarith) (by linarith)
    (mul_nonneg hK (norm_nonneg _)) (mul_nonneg hK (norm_nonneg _)) (fun t ht => ?_) h0
  have h1 := passage_bound h hgap hu hs hm ht
  calc |lamf (u t, s t) - lam| ≤ K * ‖(u t, s t)‖ := hl _ (hm t ht)
    _ ≤ K * (‖s 0‖ * Real.exp (-(b - 2 * ℓ) * t)
          + ‖u T‖ * Real.exp (-(a - 2 * ℓ) * (T - t))) := mul_le_mul_of_nonneg_left h1 hK
    _ = K * ‖s 0‖ * Real.exp (-(b - 2 * ℓ) * t)
          + K * ‖u T‖ * Real.exp (-(a - 2 * ℓ) * (T - t)) := by ring

end PassageBVP

end CollinearScattering
