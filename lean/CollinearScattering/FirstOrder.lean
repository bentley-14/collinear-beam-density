/-
First-order expansion of the scattering map with a Lipschitz remainder (a-priori form).

For a separated solution with incoming velocities `a`, let `x(t) = q 0 + t a` be its free line and
`V0` the primitive of the force along the free line that vanishes at minus infinity. Then
`(p - a) - V0` is small (`first_order_error`), and for two solutions the difference of these
errors is bounded by a constant of second order times `‖q 0 - q' 0‖` (`first_order_remainder`).
-/
import CollinearScattering.Dependence
import CollinearScattering.SecondDiff
import CollinearScattering.MinimalDeflection

open Filter Topology Set

namespace CollinearScattering

section Decay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `W' = w`, `‖w t‖ ≤ c |t| / (R + |t|)³` and `W → 0` at minus infinity, then `‖W‖ ≤ c / R`. -/
theorem norm_le_of_deriv_decay3 {W w : ℝ → E} {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R)
    (hW : ∀ t, HasDerivAt W (w t) t) (hw : ∀ t, ‖w t‖ ≤ c * (|t| * ((R + |t|) ^ 3)⁻¹))
    (hlim : Tendsto W atBot (𝓝 0)) (t : ℝ) : ‖W t‖ ≤ c / R := by
  have hpast : ∀ t, t ≤ 0 → ‖W t‖ ≤ c * (1 / (2 * R)) := by
    intro t ht
    have hl : Tendsto (fun s => ‖W t - W s‖) atBot (𝓝 ‖W t - 0‖) :=
      (tendsto_const_nhds.sub hlim).norm
    rw [sub_zero] at hl
    refine le_of_tendsto hl ?_
    filter_upwards [eventually_le_atBot t] with s hs
    have key := norm_sub_le_of_norm_deriv_le (f := W) (f' := w)
      (B := fun y => c * ((R - y)⁻¹ - R / 2 * ((R - y) ^ 2)⁻¹))
      (B' := fun x => c * (-x * ((R - x) ^ 3)⁻¹)) hs (fun x _ => hW x)
      (fun x hx => (hasDerivAt_cubic_backward (by linarith [hx.2] : R - x ≠ 0)).const_mul c)
      (fun x hx => by
        have := hw x
        rwa [abs_of_nonpos (le_trans hx.2 ht), ← sub_eq_add_neg] at this)
    have hposs : 0 < R - s := by linarith
    have hpost : 0 < R - t := by linarith
    have es : (R - s)⁻¹ - R / 2 * ((R - s) ^ 2)⁻¹ = (R / 2 - s) * ((R - s) ^ 2)⁻¹ := by
      have : R - s ≠ 0 := hposs.ne'
      field_simp; ring
    have et : (R - t)⁻¹ - R / 2 * ((R - t) ^ 2)⁻¹ = (R / 2 - t) * ((R - t) ^ 2)⁻¹ := by
      have : R - t ≠ 0 := hpost.ne'
      field_simp; ring
    have h1 : 0 ≤ (R / 2 - s) * ((R - s) ^ 2)⁻¹ := by
      have : 0 ≤ R / 2 - s := by linarith
      positivity
    have h2 : (R / 2 - t) * ((R - t) ^ 2)⁻¹ ≤ 1 / (2 * R) := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg t]
    rw [es, et] at key
    have h3 := mul_le_mul_of_nonneg_left h1 hc
    have h4 := mul_le_mul_of_nonneg_left h2 hc
    linarith
  have hfin : c * (1 / (2 * R)) + c * (1 / (2 * R)) = c / R := by
    have : R ≠ 0 := hR.ne'
    field_simp; ring
  have hhalf : 0 ≤ c * (1 / (2 * R)) := by positivity
  rcases le_total t 0 with ht | ht
  · have := hpast t ht
    linarith
  · have key := norm_sub_le_of_norm_deriv_le (f := W) (f' := w)
      (B := fun y => c * (-(R + y)⁻¹ + R / 2 * ((R + y) ^ 2)⁻¹))
      (B' := fun x => c * (x * ((R + x) ^ 3)⁻¹)) ht (fun x _ => hW x)
      (fun x hx => (hasDerivAt_cubic_forward (by linarith [hx.1] : R + x ≠ 0)).const_mul c)
      (fun x hx => by
        have := hw x
        rwa [abs_of_nonneg hx.1] at this)
    have hpost : 0 < R + t := by linarith
    have et : -(R + t)⁻¹ + R / 2 * ((R + t) ^ 2)⁻¹ = -((R / 2 + t) * ((R + t) ^ 2)⁻¹) := by
      have : R + t ≠ 0 := hpost.ne'
      field_simp; ring
    have e0 : -(R + 0)⁻¹ + R / 2 * ((R + 0) ^ 2)⁻¹ = -(1 / (2 * R)) := by
      have : R ≠ 0 := hR.ne'
      field_simp; ring
    have h1 : 0 ≤ (R / 2 + t) * ((R + t) ^ 2)⁻¹ := by positivity
    rw [et, e0] at key
    have h3 := mul_le_mul_of_nonneg_left h1 hc
    have h0 := hpast 0 le_rfl
    have h5 : ‖W t‖ ≤ ‖W t - W 0‖ + ‖W 0‖ := by
      calc ‖W t‖ = ‖(W t - W 0) + W 0‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    linarith

end Decay

variable {n : ℕ} {G κ R : ℝ} {m : Fin n → ℝ} {q p q' p' : ℝ → Fin n → Pt} {a : Fin n → Pt}

/-- Velocities stay within `2 C / R` of the incoming ones (sup norm over bodies). -/
theorem norm_p_sub_le (hsol : IsSolution G m q p) (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    (hκ : 0 < κ) (hR : 0 < R)
    (hsep : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hpast : ∀ i, Tendsto (fun t => p t i) atBot (𝓝 (a i))) (t : ℝ) :
    ‖p t - a‖ ≤ 2 * forceConst G κ m / R := by
  have hC := forceConst_nonneg (m := m) hG hm hκ
  have hlim : Tendsto (fun s => p s - a) atBot (𝓝 0) := by
    have h1 : Tendsto p atBot (𝓝 a) := tendsto_pi_nhds.2 hpast
    simpa using h1.sub_const a
  exact norm_le_of_deriv_decay hC hR (fun s => (hsol.hasDerivAt_p s).sub_const a)
    (norm_accel_sol_le hG hm hκ hR hsep) hlim t

/-- The solution stays within `2 C |t| / R` of its free line. -/
theorem norm_q_sub_free_le (hsol : IsSolution G m q p) (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    (hκ : 0 < κ) (hR : 0 < R)
    (hsep : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hpast : ∀ i, Tendsto (fun t => p t i) atBot (𝓝 (a i))) (t : ℝ) :
    ‖q t - (q 0 + t • a)‖ ≤ 2 * forceConst G κ m / R * |t| := by
  have hd : ∀ s, HasDerivAt (fun s => q s - (q 0 + s • a)) (p s - a) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => q 0 + s • a) a s := by
      simpa using ((hasDerivAt_id s).smul_const a).const_add (q 0)
    exact (hsol.hasDerivAt_q s).sub h1
  exact norm_le_mul_abs_of_deriv_le hd (norm_p_sub_le hsol hG hm hκ hR hsep hpast) (by simp) t

/-- First-order error: the velocity change minus the free-line impulse up to time `t`. -/
theorem first_order_error (hsol : IsSolution G m q p) (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    (hκ : 0 < κ) (hR : 0 < R)
    (hsep : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hfree : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖(q 0 + t • a) j - (q 0 + t • a) i‖)
    (hpast : ∀ i, Tendsto (fun t => p t i) atBot (𝓝 (a i)))
    {V0 : ℝ → Fin n → Pt} (hV0 : ∀ t, HasDerivAt V0 (accel G m (q 0 + t • a)) t)
    (hV0lim : Tendsto V0 atBot (𝓝 0)) (t : ℝ) :
    ‖(p t - a) - V0 t‖ ≤ lipK G κ m * (2 * forceConst G κ m / R) / R := by
  have hC := forceConst_nonneg (m := m) hG hm hκ
  have hLk := lipK_nonneg (m := m) hG hm hκ
  have hlim : Tendsto (fun s => (p s - a) - V0 s) atBot (𝓝 0) := by
    have h1 : Tendsto p atBot (𝓝 a) := tendsto_pi_nhds.2 hpast
    simpa using (h1.sub_const a).sub hV0lim
  refine norm_le_of_deriv_decay3 (by positivity) hR
    (fun s => ((hsol.hasDerivAt_p s).sub_const a).sub (hV0 s)) (fun s => ?_) hlim t
  have h1 := norm_accel_sol_sub_le (G := G) (m := m) hG hm hκ hR (hsep s) (hfree s)
  have h2 := norm_q_sub_free_le hsol hG hm hκ hR hsep hpast s
  calc ‖accel G m (q s) - accel G m (q 0 + s • a)‖
      ≤ lipK G κ m * ‖q s - (q 0 + s • a)‖ * ((R + |s|) ^ 3)⁻¹ := h1
    _ ≤ lipK G κ m * (2 * forceConst G κ m / R * |s|) * ((R + |s|) ^ 3)⁻¹ := by
        gcongr
    _ = lipK G κ m * (2 * forceConst G κ m / R) * (|s| * ((R + |s|) ^ 3)⁻¹) := by ring

theorem rem_alg1 {κ R s C GM β : ℝ} (h1 : κ ≠ 0) (h2 : R + s ≠ 0) (h3 : R ≠ 0) :
    GM * (96 * (2 * C / R * s) * β / (κ / 2 * (R + s)) ^ 4)
      = 384 * (8 * GM / κ ^ 3) * C / (κ * R) * β * (s * ((R + s) ^ 4)⁻¹) := by
  field_simp
  ring

theorem rem_alg2 {κ R s GM β : ℝ} (h1 : κ ≠ 0) (h2 : R + s ≠ 0) (h3 : R ≠ 0) :
    GM * (8 * (4 * (8 * GM / κ ^ 3) * β / R * s) / (κ / 2 * (R + s)) ^ 3)
      = 32 * (8 * GM / κ ^ 3) ^ 2 / R * β * (s * ((R + s) ^ 3)⁻¹) := by
  field_simp
  ring

theorem rem_alg3 {κ R L C β x : ℝ} (h1 : κ ≠ 0) (h3 : R ≠ 0) :
    384 * L * C / (κ * R) * β * (x * (R⁻¹ * ((R + x) ^ 3)⁻¹))
      = 384 * L * C / (κ * R ^ 2) * β * (x * ((R + x) ^ 3)⁻¹) := by
  field_simp

/-- The Lipschitz constant of the first-order remainder. -/
noncomputable def remConst (G κ R : ℝ) (m : Fin n → ℝ) : ℝ :=
  384 * lipK G κ m * forceConst G κ m / (κ * R ^ 2) + 32 * lipK G κ m ^ 2 / R

/-- **First-order remainder is Lipschitz with a second-order constant.** -/
theorem first_order_remainder (hsol : IsSolution G m q p) (hsol' : IsSolution G m q' p')
    (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 1 ≤ R)
    (hsep : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hsep' : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖q' t j - q' t i‖)
    (hfree' : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖(q' 0 + t • a) j - (q' 0 + t • a) i‖)
    (hpast : ∀ i, Tendsto (fun t => p t i) atBot (𝓝 (a i)))
    (hpast' : ∀ i, Tendsto (fun t => p' t i) atBot (𝓝 (a i)))
    (hL : 4 * lipK G κ m ≤ R) (hC16 : 16 * forceConst G κ m ≤ κ * R)
    (hβ : ‖q 0 - q' 0‖ ≤ κ * R / 8)
    {V0 V0' : ℝ → Fin n → Pt} (hV0 : ∀ t, HasDerivAt V0 (accel G m (q 0 + t • a)) t)
    (hV0' : ∀ t, HasDerivAt V0' (accel G m (q' 0 + t • a)) t)
    (hV0lim : Tendsto V0 atBot (𝓝 0)) (hV0lim' : Tendsto V0' atBot (𝓝 0)) (t : ℝ) :
    ‖((p t - a) - V0 t) - ((p' t - a) - V0' t)‖ ≤ remConst G κ R m * ‖q 0 - q' 0‖ / R := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hC := forceConst_nonneg (m := m) hG hm hκ
  have hLk := lipK_nonneg (m := m) hG hm hκ
  have hM : 0 ≤ ∑ j, m j := Finset.sum_nonneg fun j _ => hm j
  obtain ⟨β, hβdef⟩ : ∃ β, β = ‖q 0 - q' 0‖ := ⟨_, rfl⟩
  rw [← hβdef] at hβ ⊢
  have hβ0 : 0 ≤ β := by rw [hβdef]; exact norm_nonneg _
  have hrem : 0 ≤ remConst G κ R m := by unfold remConst; positivity
  have hlim : Tendsto (fun s => ((p s - a) - V0 s) - ((p' s - a) - V0' s)) atBot (𝓝 0) := by
    have h1 : Tendsto p atBot (𝓝 a) := tendsto_pi_nhds.2 hpast
    have h2 : Tendsto p' atBot (𝓝 a) := tendsto_pi_nhds.2 hpast'
    simpa using ((h1.sub_const a).sub hV0lim).sub ((h2.sub_const a).sub hV0lim')
  refine norm_le_of_deriv_decay3 (by positivity) hR0
    (fun s => (((hsol.hasDerivAt_p s).sub_const a).sub (hV0 s)).sub
      (((hsol'.hasDerivAt_p s).sub_const a).sub (hV0' s))) (fun s => ?_) hlim t
  have hs : 0 ≤ |s| := abs_nonneg s
  have hpos : 0 < R + |s| := by positivity
  obtain ⟨r, hr⟩ : ∃ r, r = κ / 2 * (R + |s|) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = 2 * forceConst G κ m / R * |s| := ⟨_, rfl⟩
  have hz := norm_q_sub_free_le hsol hG hm hκ hR0 hsep hpast s
  have hz' := norm_q_sub_free_le hsol' hG hm hκ hR0 hsep' hpast' s
  have hdiff := (solutions_diff hsol hsol' hG hm hκ hR hsep hsep' hpast hpast' hL s).2.1
  rw [← hβdef] at hdiff
  rw [← hμ] at hz hz'
  have hxx : (q 0 + s • a) - (q' 0 + s • a) = q 0 - q' 0 := by abel
  have hμr : μ ≤ r / 4 := by
    have h1 : 2 * forceConst G κ m / R ≤ κ / 8 := by
      rw [div_le_iff₀ hR0]; linarith
    have h2 : 2 * forceConst G κ m / R * |s| ≤ κ / 8 * |s| := mul_le_mul_of_nonneg_right h1 hs
    rw [hμ, hr]; nlinarith
  have key := accel_second_diff (G := G) (m := m) (x := q 0 + s • a) (x' := q' 0 + s • a)
    (h := q s - (q 0 + s • a)) (h' := q' s - (q' 0 + s • a)) (r := r) (μ := μ) hG hm hr0
    (fun i j hij => by
      have := hfree' s i j hij
      rw [hr]; linarith)
    (by rw [hxx, ← hβdef, hr]; nlinarith) hz hz' hμr
  rw [hxx, ← hβdef] at key
  have e1 : q 0 + s • a + (q s - (q 0 + s • a)) = q s := by abel
  have e2 : q' 0 + s • a + (q' s - (q' 0 + s • a)) = q' s := by abel
  have e3 : (q s - (q 0 + s • a)) - (q' s - (q' 0 + s • a)) = (q s - q' s) - (q 0 - q' 0) := by
    abel
  rw [e1, e2, e3] at key
  have hinv4 : ((R + |s|) ^ 4)⁻¹ ≤ R⁻¹ * ((R + |s|) ^ 3)⁻¹ := by
    rw [← mul_inv]
    apply inv_anti₀ (by positivity)
    have : (R + |s|) ^ 4 = (R + |s|) * (R + |s|) ^ 3 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hR0' : R ≠ 0 := hR0.ne'
  have hpos' : R + |s| ≠ 0 := hpos.ne'
  have p1 : G * (∑ j, m j) * (96 * μ * β / r ^ 4)
      ≤ 384 * lipK G κ m * forceConst G κ m / (κ * R ^ 2) * β * (|s| * ((R + |s|) ^ 3)⁻¹) := by
    rw [hμ, hr, rem_alg1 hκ0 hpos' hR0', ← rem_alg3 hκ0 hR0']
    have hL' : lipK G κ m = 8 * (G * ∑ j, m j) / κ ^ 3 := by unfold lipK; ring
    rw [← hL']
    have hcoef : 0 ≤ 384 * lipK G κ m * forceConst G κ m / (κ * R) * β := by positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv4 hs) hcoef
  have p2 : G * (∑ j, m j) * (8 * ‖(q s - q' s) - (q 0 - q' 0)‖ / r ^ 3)
      ≤ 32 * lipK G κ m ^ 2 / R * β * (|s| * ((R + |s|) ^ 3)⁻¹) := by
    have hL' : lipK G κ m = 8 * (G * ∑ j, m j) / κ ^ 3 := by unfold lipK; ring
    have hr3 : 0 < r ^ 3 := by positivity
    have hGM : 0 ≤ G * ∑ j, m j := mul_nonneg hG hM
    calc G * (∑ j, m j) * (8 * ‖(q s - q' s) - (q 0 - q' 0)‖ / r ^ 3)
        ≤ G * (∑ j, m j) * (8 * (4 * lipK G κ m * β / R * |s|) / r ^ 3) := by
          apply mul_le_mul_of_nonneg_left _ hGM
          apply div_le_div_of_nonneg_right _ hr3.le
          linarith
      _ = 32 * lipK G κ m ^ 2 / R * β * (|s| * ((R + |s|) ^ 3)⁻¹) := by
          rw [hr, hL', rem_alg2 hκ0 hpos' hR0']
  calc _ ≤ G * (∑ j, m j) * (96 * μ * β / r ^ 4 + 8 * ‖(q s - q' s) - (q 0 - q' 0)‖ / r ^ 3) := key
    _ = G * (∑ j, m j) * (96 * μ * β / r ^ 4)
        + G * (∑ j, m j) * (8 * ‖(q s - q' s) - (q 0 - q' 0)‖ / r ^ 3) := by ring
    _ ≤ 384 * lipK G κ m * forceConst G κ m / (κ * R ^ 2) * β * (|s| * ((R + |s|) ^ 3)⁻¹)
        + 32 * lipK G κ m ^ 2 / R * β * (|s| * ((R + |s|) ^ 3)⁻¹) := add_le_add p1 p2
    _ = remConst G κ R m * β * (|s| * ((R + |s|) ^ 3)⁻¹) := by unfold remConst; ring

end CollinearScattering
