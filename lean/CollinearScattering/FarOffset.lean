/-
Sharp far-field form of `past_diff`.

Two solutions on the past half-line with the same incoming velocities, linear separation and
`4 lipK ≤ R`. With `β = ‖q 0 - q' 0‖` and `L = lipK G κ m`:

* `far_velocity`: `‖p t - p' t‖ ≤ L β / (R + |t|) ^ 2` for `t ≤ 0`;
* `far_position`: `‖(q t - q' t) - (q 0 - q' 0)‖ ≤ L β / R` for `t ≤ 0`;
* `far_limit`: `q - q'` converges at `-∞`, to a limit within `L β / R` of `q 0 - q' 0`;
* `gap_limits`, `gap_limits_pos`: the form needed by `GapComparison.gap_comparison`
  (three bodies, scalar gaps along a unit vector, reversed time).
-/
import CollinearScattering.PastEstimates

open Filter Topology Set
open scoped BoundedContinuousFunction

namespace CollinearScattering.FarOffset

open CollinearScattering

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasDerivAt_half_inv_sq {c R x : ℝ} (h : R - x ≠ 0) :
    HasDerivAt (fun y : ℝ => c / 2 * ((R - y) ^ 2)⁻¹) (c * ((R - x) ^ 3)⁻¹) x := by
  have h1 : HasDerivAt (fun y : ℝ => R - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub R
  have h2 := ((h1.pow 2).inv (pow_ne_zero 2 h)).const_mul (c / 2)
  refine h2.congr_deriv ?_
  symm
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem hasDerivAt_lin_inv {a b R x : ℝ} (h : R - x ≠ 0) :
    HasDerivAt (fun y : ℝ => a * y + b * (R - y)⁻¹) (a + b * ((R - x) ^ 2)⁻¹) x := by
  have h1 : HasDerivAt (fun y : ℝ => a * y) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  exact h1.add ((hasDerivAt_inv_sub h).const_mul b)

/-- A function tending to `0` at `-∞` whose derivative is at most `c / (R - t) ^ 2`. -/
theorem tail_sq {W w : ℝ → E} {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R)
    (hW : ∀ t, t ≤ 0 → HasDerivAt W (w t) t)
    (hw : ∀ t, t ≤ 0 → ‖w t‖ ≤ c * ((R - t) ^ 2)⁻¹)
    (hlim : Tendsto W atBot (𝓝 0)) {t : ℝ} (ht : t ≤ 0) : ‖W t‖ ≤ c * (R - t)⁻¹ := by
  have hl : Tendsto (fun s => ‖W t - W s‖) atBot (𝓝 ‖W t - 0‖) :=
    (tendsto_const_nhds.sub hlim).norm
  rw [sub_zero] at hl
  refine le_of_tendsto hl ?_
  filter_upwards [eventually_le_atBot t] with s hs
  have key := norm_sub_le_of_norm_deriv_le (f := W) (f' := w)
    (B := fun x => c * (R - x)⁻¹) (B' := fun x => c * ((R - x) ^ 2)⁻¹) hs
    (fun x hx => hW x (hx.2.trans ht))
    (fun x hx => (hasDerivAt_inv_sub (by linarith [hx.2] : 0 < R - x).ne').const_mul _)
    (fun x hx => hw x (hx.2.trans ht))
  have h1 : 0 ≤ (R - s)⁻¹ := inv_nonneg.2 (by linarith)
  have h3 := mul_nonneg hc h1
  linarith

/-- A function tending to `0` at `-∞` whose derivative is at most `c / (R - t) ^ 3`. -/
theorem tail_cubic {W w : ℝ → E} {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R)
    (hW : ∀ t, t ≤ 0 → HasDerivAt W (w t) t)
    (hw : ∀ t, t ≤ 0 → ‖w t‖ ≤ c * ((R - t) ^ 3)⁻¹)
    (hlim : Tendsto W atBot (𝓝 0)) {t : ℝ} (ht : t ≤ 0) :
    ‖W t‖ ≤ c / 2 * ((R - t) ^ 2)⁻¹ := by
  have hl : Tendsto (fun s => ‖W t - W s‖) atBot (𝓝 ‖W t - 0‖) :=
    (tendsto_const_nhds.sub hlim).norm
  rw [sub_zero] at hl
  refine le_of_tendsto hl ?_
  filter_upwards [eventually_le_atBot t] with s hs
  have key := norm_sub_le_of_norm_deriv_le (f := W) (f' := w)
    (B := fun x => c / 2 * ((R - x) ^ 2)⁻¹) (B' := fun x => c * ((R - x) ^ 3)⁻¹) hs
    (fun x hx => hW x (hx.2.trans ht))
    (fun x hx => hasDerivAt_half_inv_sq (by linarith [hx.2] : 0 < R - x).ne')
    (fun x hx => hw x (hx.2.trans ht))
  have h1 : 0 ≤ ((R - s) ^ 2)⁻¹ := by positivity
  have h3 := mul_nonneg (div_nonneg hc (by norm_num : (0:ℝ) ≤ 2)) h1
  linarith

/-- Cauchy estimate for a primitive of a function bounded by `c / (R - t) ^ 2`. -/
theorem pos_cauchy {Z W : ℝ → E} {c R : ℝ} (hR : 0 < R)
    (hZ : ∀ t, t ≤ 0 → HasDerivAt Z (W t) t)
    (hWb : ∀ t, t ≤ 0 → ‖W t‖ ≤ c * ((R - t) ^ 2)⁻¹)
    {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 0) : ‖Z t - Z s‖ ≤ c * (R - t)⁻¹ - c * (R - s)⁻¹ := by
  have key := norm_sub_le_of_norm_deriv_le (f := Z) (f' := W)
    (B := fun x => c * (R - x)⁻¹) (B' := fun x => c * ((R - x) ^ 2)⁻¹) hst
    (fun x hx => hZ x (hx.2.trans ht))
    (fun x hx => (hasDerivAt_inv_sub (by linarith [hx.2] : 0 < R - x).ne').const_mul _)
    (fun x hx => hWb x (hx.2.trans ht))
  simpa using key

omit [NormedSpace ℝ E] in
/-- Convergence at `-∞` from the Cauchy estimate of `pos_cauchy`. -/
theorem tendsto_of_pos_cauchy [CompleteSpace E] {Z : ℝ → E} {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R)
    (h : ∀ s t, s ≤ t → t ≤ 0 → ‖Z t - Z s‖ ≤ c * (R - t)⁻¹ - c * (R - s)⁻¹) :
    ∃ l, Tendsto Z atBot (𝓝 l) ∧ ∀ t, t ≤ 0 → ‖l - Z t‖ ≤ c * (R - t)⁻¹ := by
  have hle : ∀ s t, s ≤ t → t ≤ 0 → ‖Z t - Z s‖ ≤ c * (R - t)⁻¹ := by
    intro s t hst ht
    have h1 := h s t hst ht
    have h2 : 0 ≤ c * (R - s)⁻¹ := mul_nonneg hc (inv_nonneg.2 (by linarith))
    linarith
  have hb0 : Tendsto (fun t : ℝ => c * (R - t)⁻¹) atBot (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => R + -t) atBot atTop :=
      tendsto_atTop_add_const_left _ R tendsto_neg_atBot_atTop
    have h2 := (tendsto_inv_atTop_zero.comp h1).const_mul c
    simpa [sub_eq_add_neg, Function.comp_def] using h2
  have hbN : Tendsto (fun N : ℕ => c * (R - (-(N : ℝ)))⁻¹) atTop (𝓝 0) :=
    hb0.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hanti : ∀ s t : ℝ, s ≤ t → t ≤ 0 → c * (R - s)⁻¹ ≤ c * (R - t)⁻¹ := by
    intro s t hst ht
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) (by linarith)) hc
  have hcs : CauchySeq fun N : ℕ => Z (-(N : ℝ)) := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => c * (R - (-(N : ℝ)))⁻¹) ?_ hbN
    intro k l N hk hl
    have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
    have hl' : (N : ℝ) ≤ l := by exact_mod_cast hl
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [dist_eq_norm]
    rcases le_total (k : ℝ) l with hkl | hkl
    · exact (hle (-(l : ℝ)) (-(k : ℝ)) (by linarith) (by linarith)).trans
        (hanti _ _ (by linarith) (by linarith))
    · rw [norm_sub_rev]
      exact (hle (-(k : ℝ)) (-(l : ℝ)) (by linarith) (by linarith)).trans
        (hanti _ _ (by linarith) (by linarith))
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcs
  have hrate : ∀ t, t ≤ 0 → ‖l - Z t‖ ≤ c * (R - t)⁻¹ := by
    intro t ht
    have h1 : Tendsto (fun N : ℕ => ‖Z t - Z (-(N : ℝ))‖) atTop (𝓝 ‖Z t - l‖) :=
      (tendsto_const_nhds.sub hl).norm
    rw [norm_sub_rev]
    refine le_of_tendsto h1 ?_
    have hev : ∀ᶠ N : ℕ in atTop, -t ≤ (N : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-t))
    filter_upwards [hev] with N hN
    exact hle _ _ (by linarith) ht
  refine ⟨l, ?_, hrate⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hb0
  filter_upwards [eventually_le_atBot 0] with t ht
  rw [norm_sub_rev]
  exact hrate t ht

end Calculus

section Main

variable {n : ℕ} {G κ R : ℝ} {m : Fin n → ℝ} {q p q' p' : ℝ → Fin n → Pt} {a : Fin n → Pt}
  {Vb : ℝ}
  (hq : ∀ t, t ≤ 0 → HasDerivAt q (p t) t) (hp : ∀ t, t ≤ 0 → HasDerivAt p (accel G m (q t)) t)
  (hq' : ∀ t, t ≤ 0 → HasDerivAt q' (p' t) t)
  (hp' : ∀ t, t ≤ 0 → HasDerivAt p' (accel G m (q' t)) t)
  (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 1 ≤ R)
  (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
  (hsep' : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q' t j - q' t i‖)
  (hlim : Tendsto p atBot (𝓝 a)) (hlim' : Tendsto p' atBot (𝓝 a))
  (hvb : ∀ t, t ≤ 0 → ‖p t - a‖ ≤ Vb) (hvb' : ∀ t, t ≤ 0 → ‖p' t - a‖ ≤ Vb)
  (hL : 4 * lipK G κ m ≤ R)

include hq hp hq' hp' hG hm hκ hR hsep hsep' hlim hlim' hvb hvb' hL

/-- The weighted bound established inside the proof of `past_diff`: the difference of the
positions grows at most linearly, with slope controlled by the difference at time `0`. -/
theorem weighted_bound :
    ∀ s, s ≤ 0 → ‖q s - q' s‖ ≤ (1 + |s|) * (2 * ‖q 0 - q' 0‖) := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hLk := lipK_nonneg (m := m) hG hm hκ
  have hVb0 : 0 ≤ Vb := (norm_nonneg _).trans (hvb 0 le_rfl)
  obtain ⟨β, hβ⟩ : ∃ β, β = ‖q 0 - q' 0‖ := ⟨_, rfl⟩
  rw [← hβ]
  have hβ0 : 0 ≤ β := by rw [hβ]; exact norm_nonneg _
  have hWd : ∀ s, s ≤ 0 → HasDerivAt (fun s => p s - p' s)
      (accel G m (q s) - accel G m (q' s)) s := fun s hs => (hp s hs).sub (hp' s hs)
  have hzd : ∀ s, s ≤ 0 → HasDerivAt (fun s => (q s - q' s) - (q 0 - q' 0)) (p s - p' s) s :=
    fun s hs => ((hq s hs).sub (hq' s hs)).sub_const _
  have hWlim : Tendsto (fun s => p s - p' s) atBot (𝓝 0) := by
    simpa using hlim.sub hlim'
  have hW0 : ∀ s, s ≤ 0 → ‖p s - p' s‖ ≤ 2 * Vb := fun s hs => by
    have h1 := hvb s hs
    have h2 := hvb' s hs
    calc ‖p s - p' s‖ = ‖(p s - a) - (p' s - a)‖ := by congr 1; abel
      _ ≤ ‖p s - a‖ + ‖p' s - a‖ := norm_sub_le _ _
      _ ≤ 2 * Vb := by linarith
  have hgrow : ∀ c : ℝ, (∀ s, s ≤ 0 → ‖p s - p' s‖ ≤ c) → ∀ s, s ≤ 0 →
      ‖(q s - q' s) - (q 0 - q' 0)‖ ≤ c * |s| := by
    intro c hc s hs
    have key := norm_sub_le_mul_of_deriv_le (f := fun s => (q s - q' s) - (q 0 - q' 0))
      (c := c) hs (fun x hx => hzd x hx.2) (fun x hx => hc x hx.2)
    beta_reduce at key
    rw [sub_self, zero_sub, norm_neg] at key
    rw [abs_of_nonpos hs]
    linarith
  have hnz : ∀ s, ‖q s - q' s‖ ≤ β + ‖(q s - q' s) - (q 0 - q' 0)‖ := by
    intro s
    rw [hβ]
    calc ‖q s - q' s‖ = ‖(q 0 - q' 0) + ((q s - q' s) - (q 0 - q' 0))‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have hzcon : ContinuousOn (fun s => q s - q' s) (Iic 0) := fun s hs =>
    ((hq s hs).sub (hq' s hs)).continuousAt.continuousWithinAt
  have hzc : Continuous fun s : ℝ => q (-|s|) - q' (-|s|) :=
    hzcon.comp_continuous continuous_abs.neg (fun s => by simp)
  have hcont : Continuous fun s : ℝ => (1 + |s|)⁻¹ • (q (-|s|) - q' (-|s|)) :=
    ((continuous_const.add continuous_abs).inv₀ fun s => ne_of_gt (by have := abs_nonneg s; show 0 < 1 + |s|; linarith)).smul hzc
  have hbound : ∀ s : ℝ, ‖(1 + |s|)⁻¹ • (q (-|s|) - q' (-|s|))‖ ≤ β + 2 * Vb := by
    intro s
    have hs : 0 ≤ |s| := abs_nonneg s
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    have h1 := hnz (-|s|)
    have h2 := hgrow (2 * Vb) hW0 (-|s|) (by simp)
    rw [abs_neg, abs_abs] at h2
    nlinarith
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ →ᵇ (Fin n → Pt),
      ∀ s, ζ s = (1 + |s|)⁻¹ • (q (-|s|) - q' (-|s|)) :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hcont (β + 2 * Vb) hbound, fun _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ‖ζ‖ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact norm_nonneg _
  have hzM : ∀ s, s ≤ 0 → ‖q s - q' s‖ ≤ (1 + |s|) * M := by
    intro s hs
    have hs' : 0 ≤ |s| := abs_nonneg s
    have h1 : ‖ζ s‖ ≤ M := by rw [hM]; exact ζ.norm_coe_le_norm s
    have e : -|s| = s := by rw [abs_of_nonpos hs, neg_neg]
    rw [hζ, e, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity)] at h1
    exact h1
  have hW : ∀ s, s ≤ 0 → ‖p s - p' s‖ ≤ lipK G κ m * M * R⁻¹ :=
    fun s hs => norm_le_of_deriv_decay_past (by positivity) hR0 hWd (fun x hx => by
      have hx' : 0 ≤ |x| := abs_nonneg x
      have hpos : 0 < R + |x| := by positivity
      have h1 := norm_accel_sol_sub_le (G := G) (m := m) hG hm hκ hR0 (hsep x hx) (hsep' x hx)
      have h2 : ‖q x - q' x‖ ≤ (R + |x|) * M := (hzM x hx).trans (by nlinarith)
      calc ‖accel G m (q x) - accel G m (q' x)‖
          ≤ lipK G κ m * ‖q x - q' x‖ * ((R + |x|) ^ 3)⁻¹ := h1
        _ ≤ lipK G κ m * ((R + |x|) * M) * ((R + |x|) ^ 3)⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left h2 hLk
        _ = lipK G κ m * M * ((R + |x|) ^ 2)⁻¹ := by
            have : R + |x| ≠ 0 := hpos.ne'
            field_simp) hWlim hs
  have hK : lipK G κ m * M * R⁻¹ ≤ M / 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hR0]; nlinarith
  have hMle : M ≤ β + M / 4 := by
    rw [hM]
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun s => ?_
    rw [← hM]
    have hs : 0 ≤ |s| := abs_nonneg s
    rw [hζ, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    have h1 := hnz (-|s|)
    have h2 := hgrow _ hW (-|s|) (by simp)
    rw [abs_neg, abs_abs] at h2
    have h3 : lipK G κ m * M * R⁻¹ * |s| ≤ M / 4 * |s| := mul_le_mul_of_nonneg_right hK hs
    nlinarith
  have hM2 : M ≤ 2 * β := by linarith
  intro s hs
  exact (hzM s hs).trans (mul_le_mul_of_nonneg_left hM2 (by positivity))

/-- Internal form of the far-field bounds, in the variable `R - t`. -/
theorem far_internal :
    (∀ t, t ≤ 0 → ‖p t - p' t‖ ≤ lipK G κ m * ‖q 0 - q' 0‖ * ((R - t) ^ 2)⁻¹) ∧
    (∀ s t, s ≤ t → t ≤ 0 → ‖(q t - q' t) - (q s - q' s)‖
      ≤ lipK G κ m * ‖q 0 - q' 0‖ * (R - t)⁻¹ - lipK G κ m * ‖q 0 - q' 0‖ * (R - s)⁻¹) := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hLk := lipK_nonneg (m := m) hG hm hκ
  have hwb := weighted_bound hq hp hq' hp' hG hm hκ hR hsep hsep' hlim hlim' hvb hvb' hL
  obtain ⟨β, hβ⟩ : ∃ β, β = ‖q 0 - q' 0‖ := ⟨_, rfl⟩
  rw [← hβ] at hwb ⊢
  have hβ0 : 0 ≤ β := by rw [hβ]; exact norm_nonneg _
  obtain ⟨L, hLdef⟩ : ∃ L, L = lipK G κ m := ⟨_, rfl⟩
  rw [← hLdef] at hL hLk ⊢
  have h2Lβ : 0 ≤ 2 * L * β := mul_nonneg (mul_nonneg (by norm_num) hLk) hβ0
  have hWd : ∀ s, s ≤ 0 → HasDerivAt (fun s => p s - p' s)
      (accel G m (q s) - accel G m (q' s)) s := fun s hs => (hp s hs).sub (hp' s hs)
  have hZd : ∀ s, s ≤ 0 → HasDerivAt (fun s => q s - q' s) (p s - p' s) s :=
    fun s hs => (hq s hs).sub (hq' s hs)
  have hWlim : Tendsto (fun s => p s - p' s) atBot (𝓝 0) := by
    simpa using hlim.sub hlim'
  -- the difference of the accelerations, given a bound on the difference of the positions
  have hacc : ∀ x, x ≤ 0 → ∀ B, ‖q x - q' x‖ ≤ B →
      ‖accel G m (q x) - accel G m (q' x)‖ ≤ L * B * ((R - x) ^ 3)⁻¹ := by
    intro x hx B hB
    have h1 := norm_accel_sol_sub_le (G := G) (m := m) hG hm hκ hR0 (hsep x hx) (hsep' x hx)
    rw [abs_of_nonpos hx, ← sub_eq_add_neg, ← hLdef] at h1
    have hpos : 0 < R - x := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hLk) (by positivity))
  -- first decay of the velocities, from the weighted bound
  have hp1 : ∀ t, t ≤ 0 → ‖p t - p' t‖ ≤ 2 * L * β * (R - t)⁻¹ := fun t ht =>
    tail_sq (W := fun s => p s - p' s) h2Lβ hR0 hWd (fun x hx => by
      have hpos : 0 < R - x := by linarith
      have h1 : ‖q x - q' x‖ ≤ (R - x) * (2 * β) := by
        refine (hwb x hx).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        rw [abs_of_nonpos hx]; linarith
      refine (hacc x hx _ h1).trans (le_of_eq ?_)
      have : R - x ≠ 0 := hpos.ne'
      field_simp) hWlim ht
  -- boundedness of the difference of the positions
  have hA : ∀ t, t ≤ 0 → ‖q t - q' t‖ ≤ 2 * (1 + 2 * L) * β := by
    intro t0 ht0
    have hcont : ContinuousOn (fun s => ‖q s - q' s‖) (Icc t0 0) := fun s hs =>
      ((hZd s hs.2).continuousAt.norm).continuousWithinAt
    obtain ⟨σ, hσ, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ht0) hcont
    obtain ⟨N, hN⟩ : ∃ N, N = ‖q σ - q' σ‖ := ⟨_, rfl⟩
    have hN0 : 0 ≤ N := by rw [hN]; exact norm_nonneg _
    have hmax' : ∀ x, x ∈ Icc t0 0 → ‖q x - q' x‖ ≤ N := fun x hx => by
      rw [hN]; exact hmax hx
    have hRt : 0 < R - t0 := by linarith
    obtain ⟨c, hc⟩ : ∃ c, c = 2 * L * β * (R - t0)⁻¹ := ⟨_, rfl⟩
    have hLN : 0 ≤ L * N / 2 := div_nonneg (mul_nonneg hLk hN0) (by norm_num)
    have hv : ∀ x, x ∈ Icc t0 0 → ‖p x - p' x‖ ≤ c + L * N / 2 * ((R - x) ^ 2)⁻¹ := by
      intro x hx
      have key := norm_sub_le_of_norm_deriv_le (f := fun s => p s - p' s)
        (f' := fun s => accel G m (q s) - accel G m (q' s))
        (B := fun y => L * N / 2 * ((R - y) ^ 2)⁻¹) (B' := fun y => L * N * ((R - y) ^ 3)⁻¹) hx.1
        (fun y hy => hWd y (hy.2.trans hx.2))
        (fun y hy => hasDerivAt_half_inv_sq (by linarith [hy.2, hx.2] : 0 < R - y).ne')
        (fun y hy => hacc y (hy.2.trans hx.2) N (hmax' y ⟨hy.1, hy.2.trans hx.2⟩))
      have h0 := hp1 t0 ht0
      rw [← hc] at h0
      have h1 : 0 ≤ L * N / 2 * ((R - t0) ^ 2)⁻¹ := mul_nonneg hLN (by positivity)
      have h2 : ‖p x - p' x‖ ≤ ‖p t0 - p' t0‖ + ‖(p x - p' x) - (p t0 - p' t0)‖ := by
        calc ‖p x - p' x‖ = ‖(p t0 - p' t0) + ((p x - p' x) - (p t0 - p' t0))‖ := by
              congr 1; abel
          _ ≤ _ := norm_add_le _ _
      linarith
    have key := norm_sub_le_of_norm_deriv_le (f := fun s => q s - q' s)
      (f' := fun s => p s - p' s)
      (B := fun y => c * y + L * N / 2 * (R - y)⁻¹)
      (B' := fun y => c + L * N / 2 * ((R - y) ^ 2)⁻¹)
      hσ.2 (fun y hy => hZd y hy.2)
      (fun y hy => hasDerivAt_lin_inv (by linarith [hy.2] : 0 < R - y).ne')
      (fun y hy => hv y ⟨hσ.1.trans hy.1, hy.2⟩)
    rw [mul_zero, zero_add, sub_zero] at key
    have hinv : (R - t0)⁻¹ * (-σ) ≤ 1 := by
      rw [inv_mul_le_iff₀ hRt]; linarith [hσ.1]
    have h1 : c * (-σ) ≤ 2 * L * β := by
      rw [hc, mul_assoc]; exact mul_le_of_le_one_right h2Lβ hinv
    have h2 : 0 ≤ L * N / 2 * (R - σ)⁻¹ :=
      mul_nonneg hLN (inv_nonneg.2 (by linarith [hσ.2]))
    have h3 : L * N / 2 * R⁻¹ ≤ N / 8 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hR0]
      have := mul_le_mul_of_nonneg_right hL hN0
      linarith
    have h4 : N ≤ β + ‖(q 0 - q' 0) - (q σ - q' σ)‖ := by
      rw [hN, hβ]
      calc ‖q σ - q' σ‖ = ‖(q 0 - q' 0) - ((q 0 - q' 0) - (q σ - q' σ))‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    have h5 := hmax' t0 ⟨le_rfl, ht0⟩
    linarith
  -- the two bounds, given a uniform bound on the difference of the positions
  have hB : ∀ B, 0 ≤ B → (∀ s, s ≤ 0 → ‖q s - q' s‖ ≤ B) →
      (∀ t, t ≤ 0 → ‖p t - p' t‖ ≤ L * B / 2 * ((R - t) ^ 2)⁻¹) ∧
      (∀ s t, s ≤ t → t ≤ 0 → ‖(q t - q' t) - (q s - q' s)‖
        ≤ L * B / 2 * (R - t)⁻¹ - L * B / 2 * (R - s)⁻¹) := by
    intro B hB0 hBd
    have hv : ∀ t, t ≤ 0 → ‖p t - p' t‖ ≤ L * B / 2 * ((R - t) ^ 2)⁻¹ := fun t ht =>
      tail_cubic (W := fun s => p s - p' s) (mul_nonneg hLk hB0) hR0 hWd
        (fun x hx => hacc x hx B (hBd x hx)) hWlim ht
    exact ⟨hv, fun s t hst ht => pos_cauchy (Z := fun s => q s - q' s) hR0 hZd hv hst ht⟩
  -- the least uniform bound is at most `2 β`
  obtain ⟨S, hS⟩ : ∃ S, S = sSup ((fun s => ‖q s - q' s‖) '' Iic 0) := ⟨_, rfl⟩
  have hbdd : BddAbove ((fun s => ‖q s - q' s‖) '' Iic 0) :=
    ⟨2 * (1 + 2 * L) * β, by rintro _ ⟨s, hs, rfl⟩; exact hA s hs⟩
  have hSle : ∀ s, s ≤ 0 → ‖q s - q' s‖ ≤ S := fun s hs => by
    rw [hS]; exact le_csSup hbdd ⟨s, hs, rfl⟩
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hSle 0 le_rfl)
  have hSβ : S ≤ β + S / 8 := by
    conv_lhs => rw [hS]
    refine csSup_le ⟨_, 0, Set.mem_Iic.2 le_rfl, rfl⟩ ?_
    rintro _ ⟨s, hs', rfl⟩
    have hs : s ≤ 0 := hs'
    have h1 := (hB S hS0 hSle).2 s 0 hs le_rfl
    rw [sub_zero] at h1
    have h2 : 0 ≤ L * S / 2 * (R - s)⁻¹ :=
      mul_nonneg (div_nonneg (mul_nonneg hLk hS0) (by norm_num)) (inv_nonneg.2 (by linarith))
    have h3 : L * S / 2 * R⁻¹ ≤ S / 8 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hR0]
      have := mul_le_mul_of_nonneg_right hL hS0
      linarith
    have h4 : ‖q s - q' s‖ ≤ β + ‖(q 0 - q' 0) - (q s - q' s)‖ := by
      rw [hβ]
      calc ‖q s - q' s‖ = ‖(q 0 - q' 0) - ((q 0 - q' 0) - (q s - q' s))‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    show ‖q s - q' s‖ ≤ β + S / 8
    linarith
  have hfin := hB (2 * β) (by linarith) (fun s hs => (hSle s hs).trans (by linarith))
  have e : L * (2 * β) / 2 = L * β := by ring
  rw [e] at hfin
  exact hfin

/-- **Far-field decay of the velocity difference**, like `1 / t ^ 2`. -/
theorem far_velocity :
    ∀ t, t ≤ 0 → ‖p t - p' t‖ ≤ lipK G κ m * ‖q 0 - q' 0‖ / (R + |t|) ^ 2 := by
  intro t ht
  have h := (far_internal hq hp hq' hp' hG hm hκ hR hsep hsep' hlim hlim' hvb hvb' hL).1 t ht
  rwa [abs_of_nonpos ht, ← sub_eq_add_neg, div_eq_mul_inv]

/-- The weaker form of `far_velocity`, with the first power. -/
theorem far_velocity_weak :
    ∀ t, t ≤ 0 → ‖p t - p' t‖ ≤ lipK G κ m * ‖q 0 - q' 0‖ / (R + |t|) := by
  intro t ht
  have h := (far_internal hq hp hq' hp' hG hm hκ hR hsep hsep' hlim hlim' hvb hvb' hL).1 t ht
  have hLk := lipK_nonneg (m := m) hG hm hκ
  have hpos : 0 < R - t := by linarith
  have h1 : ((R - t) ^ 2)⁻¹ ≤ (R - t)⁻¹ := inv_anti₀ hpos (by nlinarith)
  rw [abs_of_nonpos ht, ← sub_eq_add_neg, div_eq_mul_inv]
  exact h.trans (mul_le_mul_of_nonneg_left h1 (mul_nonneg hLk (norm_nonneg _)))

/-- **The difference of the positions stays close to its value at time `0`.** -/
theorem far_position :
    ∀ t, t ≤ 0 → ‖(q t - q' t) - (q 0 - q' 0)‖ ≤ lipK G κ m * ‖q 0 - q' 0‖ / R := by
  intro t ht
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hLk := lipK_nonneg (m := m) hG hm hκ
  have h := (far_internal hq hp hq' hp' hG hm hκ hR hsep hsep' hlim hlim' hvb hvb' hL).2
    t 0 ht le_rfl
  rw [sub_zero, ← div_eq_mul_inv] at h
  have h2 : 0 ≤ lipK G κ m * ‖q 0 - q' 0‖ * (R - t)⁻¹ :=
    mul_nonneg (mul_nonneg hLk (norm_nonneg _)) (inv_nonneg.2 (by linarith))
  rw [norm_sub_rev]
  linarith

/-- **The difference of the positions converges at `-∞`**, to a limit close to the difference
at time `0`, with rate `1 / |t|`. -/
theorem far_limit :
    ∃ c : Fin n → Pt, Tendsto (fun t => q t - q' t) atBot (𝓝 c) ∧
      ‖c - (q 0 - q' 0)‖ ≤ lipK G κ m * ‖q 0 - q' 0‖ / R ∧
      ∀ t, t ≤ 0 → ‖c - (q t - q' t)‖ ≤ lipK G κ m * ‖q 0 - q' 0‖ / (R + |t|) := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hLk := lipK_nonneg (m := m) hG hm hκ
  obtain ⟨c, hc, hrate⟩ := tendsto_of_pos_cauchy (Z := fun t => q t - q' t)
    (mul_nonneg hLk (norm_nonneg (q 0 - q' 0))) hR0
    (far_internal hq hp hq' hp' hG hm hκ hR hsep hsep' hlim hlim' hvb hvb' hL).2
  refine ⟨c, hc, ?_, fun t ht => ?_⟩
  · have h := hrate 0 le_rfl
    rwa [sub_zero, ← div_eq_mul_inv] at h
  · have h := hrate t ht
    rwa [abs_of_nonpos ht, ← sub_eq_add_neg, div_eq_mul_inv]

end Main

section Gaps

variable {G κ R : ℝ} {m : Fin 3 → ℝ} {q p q' p' : ℝ → Fin 3 → Pt} {a : Fin 3 → Pt} {Vb : ℝ}
  (hq : ∀ t, t ≤ 0 → HasDerivAt q (p t) t) (hp : ∀ t, t ≤ 0 → HasDerivAt p (accel G m (q t)) t)
  (hq' : ∀ t, t ≤ 0 → HasDerivAt q' (p' t) t)
  (hp' : ∀ t, t ≤ 0 → HasDerivAt p' (accel G m (q' t)) t)
  (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 1 ≤ R)
  (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
  (hsep' : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q' t j - q' t i‖)
  (hlim : Tendsto p atBot (𝓝 a)) (hlim' : Tendsto p' atBot (𝓝 a))
  (hvb : ∀ t, t ≤ 0 → ‖p t - a‖ ≤ Vb) (hvb' : ∀ t, t ≤ 0 → ‖p' t - a‖ ≤ Vb)
  (hL : 4 * lipK G κ m ≤ R)

include hq hp hq' hp' hG hm hκ hR hsep hsep' hlim hlim' hvb hvb' hL

/-- **The far-field hypotheses of `GapComparison.gap_comparison`.** Three bodies, scalar gaps
along a unit vector `e`, in reversed time `s = -t`: the differences of the gaps converge at `+∞`
to limits close to their values at `s = 0`, and the differences of the gap velocities tend
to `0`. -/
theorem gap_limits {e : Pt} (he : ‖e‖ = 1) :
    ∃ c₀ c₁ : ℝ,
      Tendsto (fun s : ℝ => (inner ℝ e (q' (-s) 1 - q' (-s) 0) : ℝ)
        - (inner ℝ e (q (-s) 1 - q (-s) 0) : ℝ)) atTop (𝓝 c₀) ∧
      Tendsto (fun s : ℝ => (inner ℝ e (q (-s) 2 - q (-s) 1) : ℝ)
        - (inner ℝ e (q' (-s) 2 - q' (-s) 1) : ℝ)) atTop (𝓝 c₁) ∧
      |c₀ - ((inner ℝ e (q' 0 1 - q' 0 0) : ℝ) - (inner ℝ e (q 0 1 - q 0 0) : ℝ))|
        ≤ 2 * lipK G κ m * ‖q 0 - q' 0‖ / R ∧
      |c₁ - ((inner ℝ e (q 0 2 - q 0 1) : ℝ) - (inner ℝ e (q' 0 2 - q' 0 1) : ℝ))|
        ≤ 2 * lipK G κ m * ‖q 0 - q' 0‖ / R ∧
      Tendsto (fun s : ℝ => -(inner ℝ e (p' (-s) 1 - p' (-s) 0) : ℝ)
        - -(inner ℝ e (p (-s) 1 - p (-s) 0) : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun s : ℝ => -(inner ℝ e (p (-s) 2 - p (-s) 1) : ℝ)
        - -(inner ℝ e (p' (-s) 2 - p' (-s) 1) : ℝ)) atTop (𝓝 0) := by
  obtain ⟨c, hc, hcn, -⟩ :=
    far_limit hq hp hq' hp' hG hm hκ hR hsep hsep' hlim hlim' hvb hvb' hL
  have hD : Tendsto (fun s : ℝ => q (-s) - q' (-s)) atTop (𝓝 c) :=
    hc.comp tendsto_neg_atTop_atBot
  have hDi : ∀ i, Tendsto (fun s : ℝ => q (-s) i - q' (-s) i) atTop (𝓝 (c i)) :=
    fun i => (tendsto_pi_nhds.1 hD) i
  have hP : Tendsto (fun s : ℝ => p (-s) - p' (-s)) atTop (𝓝 0) := by
    have h : Tendsto (fun t => p t - p' t) atBot (𝓝 0) := by simpa using hlim.sub hlim'
    exact h.comp tendsto_neg_atTop_atBot
  have hPi : ∀ i, Tendsto (fun s : ℝ => p (-s) i - p' (-s) i) atTop (𝓝 0) :=
    fun i => (tendsto_pi_nhds.1 hP) i
  have hin : ∀ {f : ℝ → Pt} {l : Pt}, Tendsto f atTop (𝓝 l) →
      Tendsto (fun s => (inner ℝ e (f s) : ℝ)) atTop (𝓝 (inner ℝ e l)) :=
    fun h => Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := e)) h
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Fin 3 → Pt, Δ = c - (q 0 - q' 0) := ⟨_, rfl⟩
  rw [← hΔ] at hcn
  have hgap : ∀ i j, |(inner ℝ e (Δ i - Δ j) : ℝ)| ≤ 2 * ‖Δ‖ := by
    intro i j
    have h1 := abs_real_inner_le_norm e (Δ i - Δ j)
    rw [he, one_mul] at h1
    have h2 := norm_sub_le (Δ i) (Δ j)
    have h3 := norm_le_pi_norm Δ i
    have h4 := norm_le_pi_norm Δ j
    linarith
  have e2 : 2 * lipK G κ m * ‖q 0 - q' 0‖ / R = 2 * (lipK G κ m * ‖q 0 - q' 0‖ / R) := by ring
  refine ⟨-(inner ℝ e (c 1 - c 0) : ℝ), (inner ℝ e (c 2 - c 1) : ℝ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (hin ((hDi 1).sub (hDi 0))).neg.congr fun s => ?_
    simp only [inner_sub_right]; ring
  · refine (hin ((hDi 2).sub (hDi 1))).congr fun s => ?_
    simp only [inner_sub_right]; ring
  · have e1 : -(inner ℝ e (c 1 - c 0) : ℝ)
        - ((inner ℝ e (q' 0 1 - q' 0 0) : ℝ) - (inner ℝ e (q 0 1 - q 0 0) : ℝ))
        = (inner ℝ e (Δ 0 - Δ 1) : ℝ) := by
      rw [hΔ]; simp only [Pi.sub_apply, inner_sub_right]; ring
    rw [e1, e2]
    exact (hgap 0 1).trans (by linarith)
  · have e1 : (inner ℝ e (c 2 - c 1) : ℝ)
        - ((inner ℝ e (q 0 2 - q 0 1) : ℝ) - (inner ℝ e (q' 0 2 - q' 0 1) : ℝ))
        = (inner ℝ e (Δ 2 - Δ 1) : ℝ) := by
      rw [hΔ]; simp only [Pi.sub_apply, inner_sub_right]; ring
    rw [e1, e2]
    exact (hgap 2 1).trans (by linarith)
  · have h := hin ((hPi 1).sub (hPi 0))
    rw [sub_zero, inner_zero_right] at h
    refine h.congr fun s => ?_
    simp only [inner_sub_right]; ring
  · have h := (hin ((hPi 2).sub (hPi 1))).neg
    rw [sub_zero, inner_zero_right, neg_zero] at h
    refine h.congr fun s => ?_
    simp only [inner_sub_right]; ring

/-- **Positive limits of the gap differences.** If at time `0` the gap differences are at least
`θ ‖q 0 - q' 0‖` with `θ > 2 lipK / R`, and the two configurations differ, then the limits of
`gap_limits` are positive: all far-field hypotheses of `gap_comparison` hold. -/
theorem gap_limits_pos {e : Pt} (he : ‖e‖ = 1) {θ : ℝ} (hθ : 2 * lipK G κ m / R < θ)
    (hne : q 0 ≠ q' 0)
    (h₀ : θ * ‖q 0 - q' 0‖
      ≤ (inner ℝ e (q' 0 1 - q' 0 0) : ℝ) - (inner ℝ e (q 0 1 - q 0 0) : ℝ))
    (h₁ : θ * ‖q 0 - q' 0‖
      ≤ (inner ℝ e (q 0 2 - q 0 1) : ℝ) - (inner ℝ e (q' 0 2 - q' 0 1) : ℝ)) :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      Tendsto (fun s : ℝ => (inner ℝ e (q' (-s) 1 - q' (-s) 0) : ℝ)
        - (inner ℝ e (q (-s) 1 - q (-s) 0) : ℝ)) atTop (𝓝 c₀) ∧
      Tendsto (fun s : ℝ => (inner ℝ e (q (-s) 2 - q (-s) 1) : ℝ)
        - (inner ℝ e (q' (-s) 2 - q' (-s) 1) : ℝ)) atTop (𝓝 c₁) ∧
      Tendsto (fun s : ℝ => -(inner ℝ e (p' (-s) 1 - p' (-s) 0) : ℝ)
        - -(inner ℝ e (p (-s) 1 - p (-s) 0) : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun s : ℝ => -(inner ℝ e (p (-s) 2 - p (-s) 1) : ℝ)
        - -(inner ℝ e (p' (-s) 2 - p' (-s) 1) : ℝ)) atTop (𝓝 0) := by
  obtain ⟨c₀, c₁, hl₀, hl₁, hb₀, hb₁, hd₀, hd₁⟩ :=
    gap_limits hq hp hq' hp' hG hm hκ hR hsep hsep' hlim hlim' hvb hvb' hL he
  have hβ : 0 < ‖q 0 - q' 0‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have e2 : 2 * lipK G κ m * ‖q 0 - q' 0‖ / R = 2 * lipK G κ m / R * ‖q 0 - q' 0‖ := by ring
  have hlt := mul_lt_mul_of_pos_right hθ hβ
  rw [e2] at hb₀ hb₁
  have a₀ := (abs_le.1 hb₀).1
  have a₁ := (abs_le.1 hb₁).1
  exact ⟨c₀, c₁, by linarith, by linarith, hl₀, hl₁, hd₀, hd₁⟩

end Gaps

end CollinearScattering.FarOffset
