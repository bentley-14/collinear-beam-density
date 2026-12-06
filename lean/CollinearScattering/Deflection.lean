/-
A-priori bounds for actual solutions of Newton's equations (no existence theory needed).

Setting: a collision-free solution `(q, p)` for all time (`IsSolution`), whose pair distances
grow at least linearly away from time 0:
    κ (R + |t|) ≤ ‖q_j(t) - q_i(t)‖   for all t and all i ≠ j.
Results:
* `norm_velocity_sub_le` : each velocity stays within `2 C / R` of its incoming limit;
* `deflection_le`        : the total deflection of each body is at most `2 C / R`,
with `C = G (∑ m) / κ²`. This is an upper bound on the deflection
under an explicit separation hypothesis.

Technique: no integrals. Bounds on derivatives are integrated with the comparison lemma
`image_norm_le_of_norm_deriv_right_le_deriv_boundary'` and explicit antiderivatives.
-/
import CollinearScattering.Force

open Filter Topology Set

namespace CollinearScattering

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `‖f'‖ ≤ B'` on `[s,t]` then `‖f t - f s‖ ≤ B t - B s`. -/
theorem norm_sub_le_of_norm_deriv_le {f f' : ℝ → E} {B B' : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hf : ∀ x ∈ Icc s t, HasDerivAt f (f' x) x)
    (hB : ∀ x ∈ Icc s t, HasDerivAt B (B' x) x)
    (bound : ∀ x ∈ Icc s t, ‖f' x‖ ≤ B' x) :
    ‖f t - f s‖ ≤ B t - B s := by
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun x => f x - f s) (f' := f') (a := s) (b := t) (B := fun x => B x - B s) (B' := B')
    (fun x hx => ((hf x hx).sub_const (f s)).continuousAt.continuousWithinAt)
    (fun x hx => ((hf x (Ico_subset_Icc_self hx)).sub_const (f s)).hasDerivWithinAt)
    (by simp)
    (fun x hx => ((hB x hx).sub_const (B s)).continuousAt.continuousWithinAt)
    (fun x hx => ((hB x (Ico_subset_Icc_self hx)).sub_const (B s)).hasDerivWithinAt)
    (fun x hx => bound x (Ico_subset_Icc_self hx))
  exact key (right_mem_Icc.mpr hst)

/-- `d/dx [-(R + x)⁻¹] = ((R + x)²)⁻¹`. -/
theorem hasDerivAt_neg_inv_add {R x : ℝ} (h : R + x ≠ 0) :
    HasDerivAt (fun y : ℝ => -(R + y)⁻¹) (((R + x) ^ 2)⁻¹) x := by
  have h1 : HasDerivAt (fun y : ℝ => R + y) 1 x := by
    simpa using (hasDerivAt_id x).const_add R
  have h2 := (h1.inv h).neg
  refine h2.congr_deriv ?_
  rw [neg_div, neg_neg, one_div]

/-- `d/dx [(R - x)⁻¹] = ((R - x)²)⁻¹`. -/
theorem hasDerivAt_inv_sub {R x : ℝ} (h : R - x ≠ 0) :
    HasDerivAt (fun y : ℝ => (R - y)⁻¹) (((R - x) ^ 2)⁻¹) x := by
  have h1 : HasDerivAt (fun y : ℝ => R - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub R
  have h2 := h1.inv h
  refine h2.congr_deriv ?_
  simp

end Calculus

section Solutions

variable {n : ℕ} {G κ R : ℝ} {m : Fin n → ℝ} {q p : ℝ → Fin n → Pt}

/-- The constant `C = G (∑ m) / κ²`. -/
noncomputable def forceConst (G κ : ℝ) (m : Fin n → ℝ) : ℝ := G * (∑ j, m j) / κ ^ 2

theorem forceConst_nonneg (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) :
    0 ≤ forceConst G κ m := by
  unfold forceConst
  have : 0 ≤ ∑ j, m j := Finset.sum_nonneg fun j _ => hm j
  positivity

/-- Acceleration bound along a linearly separated solution. -/
theorem norm_accel_le_of_sep (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 0 < R)
    (hsep : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖) (t : ℝ) (i : Fin n) :
    ‖accel G m (q t) i‖ ≤ forceConst G κ m * ((R + |t|) ^ 2)⁻¹ := by
  have hpos : 0 < R + |t| := by positivity
  have hr : 0 < κ * (R + |t|) := by positivity
  have h := norm_accel_le (G := G) (m := m) (q := q t) (i := i) hG hm hr
    (fun j hj => hsep t i j (Ne.symm hj))
  have e : G * (∑ j, m j) / (κ * (R + |t|)) ^ 2 = forceConst G κ m * ((R + |t|) ^ 2)⁻¹ := by
    unfold forceConst
    have h1 : κ ≠ 0 := hκ.ne'
    have h2 : R + |t| ≠ 0 := hpos.ne'
    rw [mul_pow]
    field_simp
  rw [e] at h
  exact h

/-- Forward in time: for `0 ≤ s ≤ t`, `‖p_i(t) - p_i(s)‖ ≤ C ((R+s)⁻¹ - (R+t)⁻¹)`. -/
theorem velocity_change_forward (hsol : IsSolution G m q p) (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    (hκ : 0 < κ) (hR : 0 < R)
    (hsep : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (i : Fin n) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖p t i - p s i‖ ≤ forceConst G κ m * ((R + s)⁻¹ - (R + t)⁻¹) := by
  have key := norm_sub_le_of_norm_deriv_le (f := fun x => p x i)
    (f' := fun x => accel G m (q x) i)
    (B := fun x => forceConst G κ m * (-(R + x)⁻¹))
    (B' := fun x => forceConst G κ m * ((R + x) ^ 2)⁻¹) hst
    (fun x _ => hsol.newton x i)
    (fun x hx => (hasDerivAt_neg_inv_add (by linarith [hx.1] : R + x ≠ 0)).const_mul _)
    (fun x hx => by
      have hx0 : 0 ≤ x := le_trans hs hx.1
      have := norm_accel_le_of_sep hG hm hκ hR hsep x i
      rwa [abs_of_nonneg hx0] at this)
  calc ‖p t i - p s i‖ ≤ forceConst G κ m * (-(R + t)⁻¹) - forceConst G κ m * (-(R + s)⁻¹) := key
    _ = forceConst G κ m * ((R + s)⁻¹ - (R + t)⁻¹) := by ring

/-- Backward in time: for `s ≤ t ≤ 0`, `‖p_i(t) - p_i(s)‖ ≤ C ((R-t)⁻¹ - (R-s)⁻¹)`. -/
theorem velocity_change_backward (hsol : IsSolution G m q p) (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    (hκ : 0 < κ) (hR : 0 < R)
    (hsep : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (i : Fin n) {s t : ℝ} (ht : t ≤ 0) (hst : s ≤ t) :
    ‖p t i - p s i‖ ≤ forceConst G κ m * ((R - t)⁻¹ - (R - s)⁻¹) := by
  have key := norm_sub_le_of_norm_deriv_le (f := fun x => p x i)
    (f' := fun x => accel G m (q x) i)
    (B := fun x => forceConst G κ m * (R - x)⁻¹)
    (B' := fun x => forceConst G κ m * ((R - x) ^ 2)⁻¹) hst
    (fun x _ => hsol.newton x i)
    (fun x hx => (hasDerivAt_inv_sub (by linarith [hx.2] : R - x ≠ 0)).const_mul _)
    (fun x hx => by
      have hx0 : x ≤ 0 := le_trans hx.2 ht
      have := norm_accel_le_of_sep hG hm hκ hR hsep x i
      rwa [abs_of_nonpos hx0, ← sub_eq_add_neg] at this)
  calc ‖p t i - p s i‖ ≤ forceConst G κ m * (R - t)⁻¹ - forceConst G κ m * (R - s)⁻¹ := key
    _ = forceConst G κ m * ((R - t)⁻¹ - (R - s)⁻¹) := by ring

/-- For `t ≤ 0`, the velocity is within `C / (R - t)` of its incoming limit. -/
theorem norm_velocity_sub_past_le (hsol : IsSolution G m q p) (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    (hκ : 0 < κ) (hR : 0 < R)
    (hsep : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    {a : Fin n → Pt} (hpast : ∀ i, Tendsto (fun t => p t i) atBot (𝓝 (a i)))
    (i : Fin n) {t : ℝ} (ht : t ≤ 0) :
    ‖p t i - a i‖ ≤ forceConst G κ m * (R - t)⁻¹ := by
  have hC := forceConst_nonneg (m := m) hG hm hκ
  have hlim : Tendsto (fun s => ‖p t i - p s i‖) atBot (𝓝 ‖p t i - a i‖) :=
    ((tendsto_const_nhds.sub (hpast i)).norm)
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_le_atBot t] with s hs
  have h := velocity_change_backward hsol hG hm hκ hR hsep i ht hs
  have hpos : 0 ≤ (R - s)⁻¹ := by
    have : 0 < R - s := by linarith
    positivity
  calc ‖p t i - p s i‖ ≤ forceConst G κ m * ((R - t)⁻¹ - (R - s)⁻¹) := h
    _ ≤ forceConst G κ m * (R - t)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ hC
        linarith

/-- Every velocity stays within `2 C / R` of its incoming limit, for all time. -/
theorem norm_velocity_sub_le (hsol : IsSolution G m q p) (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    (hκ : 0 < κ) (hR : 0 < R)
    (hsep : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    {a : Fin n → Pt} (hpast : ∀ i, Tendsto (fun t => p t i) atBot (𝓝 (a i)))
    (i : Fin n) (t : ℝ) :
    ‖p t i - a i‖ ≤ 2 * forceConst G κ m / R := by
  have hC := forceConst_nonneg (m := m) hG hm hκ
  have h0 : ‖p 0 i - a i‖ ≤ forceConst G κ m * R⁻¹ := by
    simpa using norm_velocity_sub_past_le hsol hG hm hκ hR hsep hpast i (le_refl (0 : ℝ))
  have hRinv : 0 ≤ R⁻¹ := by positivity
  rcases le_total t 0 with ht | ht
  · have h := norm_velocity_sub_past_le hsol hG hm hκ hR hsep hpast i ht
    have hle : (R - t)⁻¹ ≤ R⁻¹ := inv_anti₀ hR (by linarith)
    calc ‖p t i - a i‖ ≤ forceConst G κ m * (R - t)⁻¹ := h
      _ ≤ forceConst G κ m * R⁻¹ := mul_le_mul_of_nonneg_left hle hC
      _ ≤ 2 * forceConst G κ m / R := by
          rw [div_eq_mul_inv]; nlinarith [mul_nonneg hC hRinv]
  · have h := velocity_change_forward hsol hG hm hκ hR hsep i (le_refl (0 : ℝ)) ht
    have hpos : 0 ≤ (R + t)⁻¹ := by
      have : 0 < R + t := by linarith
      positivity
    have h1 : ‖p t i - p 0 i‖ ≤ forceConst G κ m * R⁻¹ := by
      calc ‖p t i - p 0 i‖ ≤ forceConst G κ m * ((R + 0)⁻¹ - (R + t)⁻¹) := h
        _ ≤ forceConst G κ m * R⁻¹ := by
            apply mul_le_mul_of_nonneg_left _ hC
            simp only [add_zero]; linarith
    calc ‖p t i - a i‖ = ‖(p t i - p 0 i) + (p 0 i - a i)‖ := by congr 1; abel
      _ ≤ ‖p t i - p 0 i‖ + ‖p 0 i - a i‖ := norm_add_le _ _
      _ ≤ forceConst G κ m * R⁻¹ + forceConst G κ m * R⁻¹ := add_le_add h1 h0
      _ = 2 * forceConst G κ m / R := by rw [div_eq_mul_inv]; ring

/-- **Deflection bound.** Along a collision-free solution whose pair distances are at least
`κ (R + |t|)`, the outgoing asymptotic velocity of each body differs from the incoming one by at
most `2 G (∑ m) / (κ² R)`. -/
theorem deflection_le (hsol : IsSolution G m q p) (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    (hκ : 0 < κ) (hR : 0 < R)
    (hsep : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    {a b : Fin n → Pt} (hpast : ∀ i, Tendsto (fun t => p t i) atBot (𝓝 (a i)))
    (hfut : ∀ i, Tendsto (fun t => p t i) atTop (𝓝 (b i))) (i : Fin n) :
    ‖b i - a i‖ ≤ 2 * forceConst G κ m / R := by
  have hlim : Tendsto (fun t => ‖p t i - a i‖) atTop (𝓝 ‖b i - a i‖) :=
    ((hfut i).sub tendsto_const_nhds).norm
  exact le_of_tendsto hlim (Filter.Eventually.of_forall fun t =>
    norm_velocity_sub_le hsol hG hm hκ hR hsep hpast i t)

end Solutions

end CollinearScattering
