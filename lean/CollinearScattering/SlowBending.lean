import CollinearScattering.EllSharp
import CollinearScattering.PassageRotation
import CollinearScattering.OrbitsInBalls
import CollinearScattering.DensityStatement

/-!
# The slow bending component of an orbit that tends to the Euler ejection point

Let `y` be a solution of `y' = fieldVec y` on `[0, ∞)` that tends to `E⁺`. With the bending pair
`z t = bendP (y t)`, the scaled angular momentum `ℓ t` and `λ = EulerBendingError.lam`
(`Re λ = v_E/4`), the rescaled bending pair `W t = exp (λ t) z t` converges
(`exists_bendingLimit`); its limit `Z∞` is the slow bending component of the orbit.

* (S1) `transport_tail`, `W_step`, `limit_error`: the transport estimate on a tail, the Cauchy
  estimate for `W` and the error of the limit;
  `bending_small_of_limit_zero`, `bending_rate_of_limit_zero`: if `Z∞ = 0` the bending pair is
  dominated by the angular momentum and decays at the rate `v_E/2`.
* (S2) `fast_decay_of_limit_zero`: if `Z∞ = 0` the orbit tends to `E⁺` faster than `exp (-t)`.
* (S3) `bending_dominates_of_limit_ne_zero`: if `Z∞ ≠ 0` then for all large times the bending
  pair is nonzero, at least `(‖Z∞‖/2) exp (-(v_E/4) t)`, and dominates `η |ℓ|` for any `η > 0`.
  `slow_connecting_bending`: for a connecting orbit with `SlowApproach`, the limit is nonzero,
  hence the conclusions of (S3) along the orbit and along every shift of it.

Numerics: `v_E² = 5 √2 ≈ 7.071`, `v_E ≈ 2.659`, `v_E/4 ≈ 0.665 < 1 < v_E/2 ≈ 1.330`, and
`lamM < -(v_E/2)`.
-/

namespace CollinearScattering.SlowBending

open Set Filter Topology
open CollinearScattering.Reduced
open CollinearScattering.Reduced.EulerBendingNative

noncomputable section

/-! ## Notation along a curve -/

/-- The bending pair along the curve `y`. -/
def zb (y : ℝ → Fin 6 → ℝ) (t : ℝ) : ℂ := bendP (State.ofVec (y t))

/-- The scaled angular momentum along the curve `y`. -/
def el (y : ℝ → Fin 6 → ℝ) (t : ℝ) : ℝ := (State.ofVec (y t)).ell

/-- The rescaled bending pair `exp (λ t) z t`. -/
def W (y : ℝ → Fin 6 → ℝ) (t : ℝ) : ℂ :=
  Complex.exp (EulerBendingError.lam * (t : ℂ)) * zb y t

/-- The rescaled angular momentum `exp ((v_E/4) t) |ℓ t|`. -/
def e (y : ℝ → Fin 6 → ℝ) (t : ℝ) : ℝ := Real.exp (vE / 4 * t) * |el y t|

lemma norm_exp_lam (t : ℝ) :
    ‖Complex.exp (EulerBendingError.lam * (t : ℂ))‖ = Real.exp (vE / 4 * t) := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im]
  show Real.exp (vE / 4 * t - _ * 0) = _
  rw [mul_zero, sub_zero]

lemma norm_W (y : ℝ → Fin 6 → ℝ) (t : ℝ) : ‖W y t‖ = Real.exp (vE / 4 * t) * ‖zb y t‖ := by
  unfold W
  rw [norm_mul, norm_exp_lam]

lemma e_nonneg (y : ℝ → Fin 6 → ℝ) (t : ℝ) : 0 ≤ e y t :=
  mul_nonneg (Real.exp_pos _).le (abs_nonneg _)

lemma W_sub (y : ℝ → Fin 6 → ℝ) (t t' : ℝ) :
    W y t' - W y t = Complex.exp (EulerBendingError.lam * (t : ℂ)) *
      (Complex.exp (EulerBendingError.lam * ((t' - t : ℝ) : ℂ)) * zb y t' - zb y t) := by
  unfold W
  have h : Complex.exp (EulerBendingError.lam * (t' : ℂ)) =
      Complex.exp (EulerBendingError.lam * (t : ℂ)) *
        Complex.exp (EulerBendingError.lam * ((t' - t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h]
  ring

/-! ## Tails of an orbit that tends to `E⁺` -/

/-- An orbit that tends to `E⁺` is eventually in every ball of the adapted coordinates. -/
lemma tail_ball {y : ℝ → Fin 6 → ℝ} (hlim : Tendsto y atTop (𝓝 Eplus.toVec)) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ t₀ ≥ (0 : ℝ), ∀ t ≥ t₀, EulerFrame.frame (y t - Eplus.toVec) ∈
      Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ := by
  have h1 : Tendsto (fun t => EulerFrame.frame (y t - Eplus.toVec)) atTop
      (𝓝 (EulerFrame.frame (Eplus.toVec - Eplus.toVec))) :=
    (EulerFrame.frame.continuous.tendsto _).comp (hlim.sub_const _)
  rw [sub_self, map_zero] at h1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.eventually (Metric.closedBall_mem_nhds 0 hρ))
  exact ⟨max N 0, le_max_right _ _, fun t ht => hN t ((le_max_left _ _).trans ht)⟩

/-- The shifted curve `s ↦ y (t₀ + s)` is again a solution. -/
lemma shift_deriv {y : ℝ → Fin 6 → ℝ} (hy : ∀ t ≥ 0, HasDerivAt y (fieldVec (y t)) t)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    ∀ s ≥ 0, HasDerivAt (fun s => y (t₀ + s)) (fieldVec (y (t₀ + s))) s := by
  intro s hs
  have h := (hy (t₀ + s) (by linarith)).scomp s ((hasDerivAt_id s).const_add t₀)
  rw [one_smul] at h
  exact h

/-! ## (S1) The transport estimate on a tail and the limit of the rescaled bending -/

/-- **(S1a) Transport on a tail.** For every `ε > 0`, from some time on,
`‖exp (λ (t' - t)) z t' - z t‖ ≤ ε max (‖z t‖, |ℓ t|)` for all `t ≤ t'`. -/
theorem transport_tail {y : ℝ → Fin 6 → ℝ} (hy : ∀ t ≥ 0, HasDerivAt y (fieldVec (y t)) t)
    (hlim : Tendsto y atTop (𝓝 Eplus.toVec)) {ε : ℝ} (hε : 0 < ε) :
    ∃ tε ≥ (0 : ℝ), ∀ t t', tε ≤ t → t ≤ t' →
      ‖Complex.exp (EulerBendingError.lam * ((t' - t : ℝ) : ℂ)) * zb y t' - zb y t‖ ≤
        ε * max ‖zb y t‖ |el y t| := by
  obtain ⟨ρ₁, hρ₁, H⟩ := passage_bending_Eplus_ball hε
  obtain ⟨t₀, ht₀, hb⟩ := tail_ball hlim hρ₁
  refine ⟨t₀, ht₀, fun t t' ht htt' => ?_⟩
  have h := H ρ₁ hρ₁ le_rfl (y := fun s => y (t + s)) (T := t' - t) (sub_nonneg.mpr htt')
    (fun s hs => shift_deriv hy (by linarith) s hs.1)
    (fun s hs => hb (t + s) (by linarith [hs.1]))
  have e1 : t + (t' - t) = t' := by ring
  simp only [e1, add_zero] at h
  exact h

/-- **(S1a) for the rescaled pair.** `‖W t' - W t‖ ≤ ε max (‖W t‖, e t)` on a tail. -/
theorem W_step {y : ℝ → Fin 6 → ℝ} (hy : ∀ t ≥ 0, HasDerivAt y (fieldVec (y t)) t)
    (hlim : Tendsto y atTop (𝓝 Eplus.toVec)) {ε : ℝ} (hε : 0 < ε) :
    ∃ tε ≥ (0 : ℝ), ∀ t t', tε ≤ t → t ≤ t' → ‖W y t' - W y t‖ ≤ ε * max ‖W y t‖ (e y t) := by
  obtain ⟨tε, htε, H⟩ := transport_tail hy hlim hε
  refine ⟨tε, htε, fun t t' ht htt' => ?_⟩
  have hE := (Real.exp_pos (vE / 4 * t)).le
  rw [W_sub, norm_mul, norm_exp_lam, norm_W]
  unfold e
  rw [← mul_max_of_nonneg _ _ hE]
  calc Real.exp (vE / 4 * t) *
        ‖Complex.exp (EulerBendingError.lam * ((t' - t : ℝ) : ℂ)) * zb y t' - zb y t‖
      ≤ Real.exp (vE / 4 * t) * (ε * max ‖zb y t‖ |el y t|) :=
        mul_le_mul_of_nonneg_left (H t t' ht htt') hE
    _ = _ := by ring

/-- The rescaled angular momentum is nonincreasing on a tail. -/
lemma e_bounded {y : ℝ → Fin 6 → ℝ} (hy : ∀ t ≥ 0, HasDerivAt y (fieldVec (y t)) t)
    (hlim : Tendsto y atTop (𝓝 Eplus.toVec)) :
    ∃ t₁ ≥ (0 : ℝ), ∀ t ≥ t₁, e y t ≤ e y t₁ := by
  obtain ⟨ρ₂, hρ₂, H⟩ := ell_decay_Eplus_ball
  obtain ⟨t₁, ht₁, hb⟩ := tail_ball hlim hρ₂
  refine ⟨t₁, ht₁, fun t ht => ?_⟩
  have h := H ρ₂ hρ₂ le_rfl (y := fun s => y (t₁ + s)) (T := t - t₁) (by linarith)
    (fun s hs => shift_deriv hy ht₁ s hs.1) (fun s hs => hb (t₁ + s) (by linarith [hs.1]))
  have e1 : t₁ + (t - t₁) = t := by ring
  simp only [e1, add_zero] at h
  have hx : Real.exp (vE / 4 * t) * Real.exp (-(vE / 4) * (t - t₁)) = Real.exp (vE / 4 * t₁) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold e el
  calc Real.exp (vE / 4 * t) * |(State.ofVec (y t)).ell|
      ≤ Real.exp (vE / 4 * t) * (|(State.ofVec (y t₁)).ell| * Real.exp (-(vE / 4) * (t - t₁))) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = |(State.ofVec (y t₁)).ell| * (Real.exp (vE / 4 * t) * Real.exp (-(vE / 4) * (t - t₁))) := by
        ring
    _ = _ := by rw [hx]; ring

/-- **The angular momentum decays at the rate `v_E/2`** on a tail. -/
lemma ell_rate {y : ℝ → Fin 6 → ℝ} (hy : ∀ t ≥ 0, HasDerivAt y (fieldVec (y t)) t)
    (hlim : Tendsto y atTop (𝓝 Eplus.toVec)) :
    ∃ t₁ ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ t ≥ t₁, |el y t| ≤ C * Real.exp (-(vE / 2) * t) := by
  obtain ⟨ρ₂, hρ₂, K, hK, H⟩ := EllSharp.ell_decay_Eplus_sharp
  obtain ⟨t₁, ht₁, hb⟩ := tail_ball hlim hρ₂
  refine ⟨t₁, ht₁, |el y t₁| * Real.exp (vE / 2 * t₁ + K * ρ₂), by positivity, fun t ht => ?_⟩
  have h := (H ρ₂ hρ₂ le_rfl (y := fun s => y (t₁ + s)) (T := t - t₁) (by linarith)
    (fun s hs => shift_deriv hy ht₁ s hs.1) (fun s hs => hb (t₁ + s) (by linarith [hs.1]))).1
  have e1 : t₁ + (t - t₁) = t := by ring
  simp only [e1, add_zero] at h
  have hx : Real.exp (-(vE / 2) * (t - t₁) + K * ρ₂) =
      Real.exp (vE / 2 * t₁ + K * ρ₂) * Real.exp (-(vE / 2) * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold el
  rw [hx] at h
  calc |(State.ofVec (y t)).ell| ≤ _ := h
    _ = _ := by ring

/-- The rescaled angular momentum tends to `0`. -/
lemma e_tendsto_zero {y : ℝ → Fin 6 → ℝ} (hy : ∀ t ≥ 0, HasDerivAt y (fieldVec (y t)) t)
    (hlim : Tendsto y atTop (𝓝 Eplus.toVec)) : Tendsto (e y) atTop (𝓝 0) := by
  obtain ⟨t₁, -, C, hC, H⟩ := ell_rate hy hlim
  have hv := vE_pos
  have h1 : Tendsto (fun t : ℝ => C * Real.exp (-(vE / 4 * t))) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < vE / 4))).const_mul C
  rw [mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun t => e_nonneg y t) ?_ h1
  filter_upwards [eventually_ge_atTop t₁] with t ht
  have hx : Real.exp (vE / 4 * t) * Real.exp (-(vE / 2) * t) = Real.exp (-(vE / 4 * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold e
  calc Real.exp (vE / 4 * t) * |el y t| ≤ Real.exp (vE / 4 * t) * (C * Real.exp (-(vE / 2) * t)) :=
        mul_le_mul_of_nonneg_left (H t ht) (Real.exp_pos _).le
    _ = C * (Real.exp (vE / 4 * t) * Real.exp (-(vE / 2) * t)) := by ring
    _ = _ := by rw [hx]

/-- **(S1b) The limit of the rescaled bending pair exists.** -/
theorem exists_bendingLimit {y : ℝ → Fin 6 → ℝ} (hy : ∀ t ≥ 0, HasDerivAt y (fieldVec (y t)) t)
    (hlim : Tendsto y atTop (𝓝 Eplus.toVec)) : ∃ Z : ℂ, Tendsto (W y) atTop (𝓝 Z) := by
  obtain ⟨t₁, ht₁, hM⟩ := e_bounded hy hlim
  obtain ⟨t₂, ht₂, H2⟩ := W_step hy hlim (ε := 1 / 2) (by norm_num)
  obtain ⟨T, hT⟩ : ∃ T, T = max t₁ t₂ := ⟨_, rfl⟩
  have hT1 : t₁ ≤ T := hT ▸ le_max_left _ _
  have hT2 : t₂ ≤ T := hT ▸ le_max_right _ _
  obtain ⟨R, hR⟩ : ∃ R, R = ‖W y T‖ + max ‖W y T‖ (e y t₁) := ⟨_, rfl⟩
  have hmax : ∀ t ≥ T, max ‖W y t‖ (e y t) ≤ R := by
    intro t ht
    have h1 := H2 T t hT2 ht
    have h2 : ‖W y t‖ ≤ R := by
      have h3 : ‖W y t‖ ≤ ‖W y T‖ + ‖W y t - W y T‖ := by
        have := norm_add_le (W y T) (W y t - W y T)
        rwa [add_sub_cancel] at this
      have h4 : max ‖W y T‖ (e y T) ≤ max ‖W y T‖ (e y t₁) :=
        max_le_max le_rfl (hM T hT1)
      have h5 : 0 ≤ max ‖W y T‖ (e y T) := le_max_of_le_left (norm_nonneg _)
      rw [hR]
      nlinarith
    have h6 : e y t ≤ R := by
      have := hM t (hT1.trans ht)
      rw [hR]
      have := le_max_right ‖W y T‖ (e y t₁)
      linarith [norm_nonneg (W y T)]
    exact max_le h2 h6
  have hR0 : 0 ≤ R := (le_max_left _ _).trans (hmax T le_rfl) |>.trans' (norm_nonneg _)
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro η hη
  obtain ⟨t₃, -, H3⟩ := W_step hy hlim (ε := η / (2 * (R + 1))) (by positivity)
  refine ⟨max T t₃, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have h1 := H3 (max T t₃) n (le_max_right _ _) hn
  have h2 := hmax (max T t₃) (le_max_left _ _)
  have h3 : η / (2 * (R + 1)) * max ‖W y (max T t₃)‖ (e y (max T t₃)) ≤ η / (2 * (R + 1)) * R :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : η / (2 * (R + 1)) * R < η := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **(S1b) The error of the limit.** On a tail, `‖Z∞ - W t‖ ≤ ε max (‖W t‖, e t)`, that is
`‖Z∞ - exp (λ t) z t‖ ≤ ε exp ((v_E/4) t) max (‖z t‖, |ℓ t|)`. -/
theorem limit_error {y : ℝ → Fin 6 → ℝ} (hy : ∀ t ≥ 0, HasDerivAt y (fieldVec (y t)) t)
    (hlim : Tendsto y atTop (𝓝 Eplus.toVec)) {Z : ℂ} (hZ : Tendsto (W y) atTop (𝓝 Z))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ tε ≥ (0 : ℝ), ∀ t ≥ tε, ‖Z - W y t‖ ≤ ε * max ‖W y t‖ (e y t) := by
  obtain ⟨tε, htε, H⟩ := W_step hy hlim hε
  refine ⟨tε, htε, fun t ht => ?_⟩
  have h1 : Tendsto (fun t' => ‖W y t' - W y t‖) atTop (𝓝 ‖Z - W y t‖) :=
    (hZ.sub_const (W y t)).norm
  refine le_of_tendsto h1 ?_
  filter_upwards [eventually_ge_atTop t] with t' ht'
  exact H t t' ht ht'

/-- **(S1c) A vanishing limit.** If `Z∞ = 0`, then for every `0 < ε < 1`, on a tail,
`‖z t‖ ≤ ε |ℓ t|`. -/
theorem bending_small_of_limit_zero {y : ℝ → Fin 6 → ℝ}
    (hy : ∀ t ≥ 0, HasDerivAt y (fieldVec (y t)) t)
    (hlim : Tendsto y atTop (𝓝 Eplus.toVec)) (hZ : Tendsto (W y) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ tε ≥ (0 : ℝ), ∀ t ≥ tε, ‖zb y t‖ ≤ ε * |el y t| := by
  obtain ⟨tε, htε, H⟩ := limit_error hy hlim hZ hε
  refine ⟨tε, htε, fun t ht => ?_⟩
  have h := H t ht
  rw [zero_sub, norm_neg] at h
  have hW : ‖W y t‖ ≤ ε * e y t := by
    rcases le_total (e y t) ‖W y t‖ with h1 | h1
    · rw [max_eq_left h1] at h
      have h2 : ‖W y t‖ = 0 := by
        have := norm_nonneg (W y t)
        nlinarith
      rw [h2]
      exact mul_nonneg hε.le (e_nonneg y t)
    · rwa [max_eq_right h1] at h
  rw [norm_W] at hW
  unfold e at hW
  have hE := Real.exp_pos (vE / 4 * t)
  have h3 : Real.exp (vE / 4 * t) * ‖zb y t‖ ≤ Real.exp (vE / 4 * t) * (ε * |el y t|) := by
    linarith
  exact le_of_mul_le_mul_left h3 hE

/-- **(S1c) Rate of the bending pair for a vanishing limit.** -/
theorem bending_rate_of_limit_zero {y : ℝ → Fin 6 → ℝ}
    (hy : ∀ t ≥ 0, HasDerivAt y (fieldVec (y t)) t)
    (hlim : Tendsto y atTop (𝓝 Eplus.toVec)) (hZ : Tendsto (W y) atTop (𝓝 0)) :
    ∃ t₀ ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ t ≥ t₀,
      ‖zb y t‖ ≤ C * Real.exp (-(vE / 2) * t) ∧ |el y t| ≤ C * Real.exp (-(vE / 2) * t) := by
  obtain ⟨t₁, ht₁, H1⟩ := bending_small_of_limit_zero hy hlim hZ (ε := 1 / 2) (by norm_num)
    (by norm_num)
  obtain ⟨t₂, ht₂, C, hC, H2⟩ := ell_rate hy hlim
  refine ⟨max t₁ t₂, le_max_of_le_left ht₁, C, hC, fun t ht => ?_⟩
  have h2 := H2 t ((le_max_right _ _).trans ht)
  have h1 := H1 t ((le_max_left _ _).trans ht)
  have hE := (Real.exp_pos (-(vE / 2) * t)).le
  refine ⟨?_, h2⟩
  have := abs_nonneg (el y t)
  nlinarith

/-! ## (S3) A nonvanishing limit -/

/-- **(S3) A nonvanishing limit.** If `Z∞ ≠ 0`, then for every `η > 0` and all large `t`: the
bending pair is nonzero, at least `(‖Z∞‖/2) exp (-(v_E/4) t)`, and `|ℓ t| ≤ η ‖z t‖`. -/
theorem bending_dominates_of_limit_ne_zero {y : ℝ → Fin 6 → ℝ}
    (hy : ∀ t ≥ 0, HasDerivAt y (fieldVec (y t)) t)
    (hlim : Tendsto y atTop (𝓝 Eplus.toVec)) {Z : ℂ} (hZ : Tendsto (W y) atTop (𝓝 Z))
    (hZ0 : Z ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in atTop, zb y t ≠ 0 ∧ ‖Z‖ / 2 * Real.exp (-(vE / 4) * t) ≤ ‖zb y t‖ ∧
      |el y t| ≤ η * ‖zb y t‖ := by
  have hZn : 0 < ‖Z‖ := norm_pos_iff.mpr hZ0
  have h1 : ∀ᶠ t in atTop, ‖Z‖ / 2 < ‖W y t‖ :=
    hZ.norm.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ t in atTop, e y t < η * (‖Z‖ / 2) :=
    (e_tendsto_zero hy hlim).eventually (gt_mem_nhds (by positivity))
  filter_upwards [h1, h2] with t ht1 ht2
  rw [norm_W] at ht1
  unfold e at ht2
  have hE := Real.exp_pos (vE / 4 * t)
  have hEE : Real.exp (vE / 4 * t) * Real.exp (-(vE / 4) * t) = 1 := by
    rw [← Real.exp_add]
    have : vE / 4 * t + -(vE / 4) * t = 0 := by ring
    rw [this, Real.exp_zero]
  have hz : ‖Z‖ / 2 * Real.exp (-(vE / 4) * t) ≤ ‖zb y t‖ := by
    have h3 : Real.exp (vE / 4 * t) * (‖Z‖ / 2 * Real.exp (-(vE / 4) * t)) = ‖Z‖ / 2 := by
      calc _ = ‖Z‖ / 2 * (Real.exp (vE / 4 * t) * Real.exp (-(vE / 4) * t)) := by ring
        _ = _ := by rw [hEE, mul_one]
    refine le_of_mul_le_mul_left ?_ hE
    rw [h3]
    exact ht1.le
  refine ⟨?_, hz, ?_⟩
  · intro h0
    rw [h0, norm_zero, mul_zero] at ht1
    linarith
  · have h4 : Real.exp (vE / 4 * t) * |el y t| ≤ Real.exp (vE / 4 * t) * (η * ‖zb y t‖) := by
      have := mul_le_mul_of_nonneg_left ht1.le hη.le
      nlinarith
    exact le_of_mul_le_mul_left h4 hE

/-! ## (S2) Fast decay for a vanishing limit -/

/-- The adapted coordinates of a point of the curve. -/
abbrev pf (y : ℝ → Fin 6 → ℝ) (t : ℝ) : EulerFrame.E2 × EulerFrame.E4 :=
  EulerFrame.frame (y t - Eplus.toVec)

lemma sqrt_two_ge : (7 / 5 : ℝ) ≤ √2 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-- `v_E > 16/7`; in particular `v_E > 2`, so `v_E/2 > 1`. -/
lemma vE_gt : 16 / 7 < vE := by
  nlinarith [vE_sq, vE_pos, sqrt_two_ge]

lemma fs0 (w : Fin 6 → ℝ) : (EulerFrame.frame (w - Eplus.toVec)).2 0 = w 1 := by
  rw [EulerFrame.frame_snd]
  show w 1 - 0 = w 1
  ring

lemma fs1 (w : Fin 6 → ℝ) :
    (EulerFrame.frame (w - Eplus.toVec)).2 1 = (w 5 - 3 * vE / 4 * w 1) / RestMargins.omega := by
  rw [EulerFrame.frame_snd]
  show ((w 5 - 0) - 3 * vE / 4 * (w 1 - 0)) / RestMargins.omega = _
  ring

lemma fs2 (w : Fin 6 → ℝ) : (EulerFrame.frame (w - Eplus.toVec)).2 2 = w 3 := by
  rw [EulerFrame.frame_snd]
  show w 3 - 0 = w 3
  ring

/-- The first two stable coordinates are the bending pair (up to a sign). -/
lemma s01_le (w : Fin 6 → ℝ) :
    |(EulerFrame.frame (w - Eplus.toVec)).2 0| ≤ ‖bendP (State.ofVec w)‖ ∧
    |(EulerFrame.frame (w - Eplus.toVec)).2 1| ≤ ‖bendP (State.ofVec w)‖ := by
  constructor
  · rw [fs0]
    exact Complex.abs_re_le_norm (bendP (State.ofVec w))
  · have e1 : (EulerFrame.frame (w - Eplus.toVec)).2 1 = -(bendP (State.ofVec w)).im := by
      rw [fs1]
      show _ = -((-(w 5) + EulerBendingError.shift * w 1) / RestMargins.omega)
      unfold EulerBendingError.shift
      ring
    rw [e1, abs_neg]
    exact Complex.abs_im_le_norm (bendP (State.ofVec w))

/-- The radial velocity coordinate `d` is controlled by the bending pair. -/
lemma abs_d_le (w : Fin 6 → ℝ) :
    |w 5| ≤ (EulerBendingError.shift + RestMargins.omega) * ‖bendP (State.ofVec w)‖ := by
  have ho := RestMargins.omega_pos
  have hs : 0 ≤ EulerBendingError.shift := by
    unfold EulerBendingError.shift; have := vE_pos; positivity
  have hre : |w 1| ≤ ‖bendP (State.ofVec w)‖ := by
    exact Complex.abs_re_le_norm (bendP (State.ofVec w))
  have him : |(bendP (State.ofVec w)).im| ≤ ‖bendP (State.ofVec w)‖ := by
    exact Complex.abs_im_le_norm _
  have e1 : w 5 = EulerBendingError.shift * w 1 - RestMargins.omega * (bendP (State.ofVec w)).im := by
    show _ = EulerBendingError.shift * w 1 - RestMargins.omega *
      ((-(w 5) + EulerBendingError.shift * w 1) / RestMargins.omega)
    field_simp
    ring
  rw [e1]
  calc |EulerBendingError.shift * w 1 - RestMargins.omega * (bendP (State.ofVec w)).im|
      ≤ |EulerBendingError.shift * w 1| + |RestMargins.omega * (bendP (State.ofVec w)).im| :=
        abs_sub _ _
    _ = EulerBendingError.shift * |w 1| + RestMargins.omega * |(bendP (State.ofVec w)).im| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_pos ho]
    _ ≤ _ := by nlinarith

/-- The coordinate `b` is controlled by the angular momentum and the bending pair. -/
lemma abs_b_le (w : Fin 6 → ℝ) (hw : ‖w - Eplus.toVec‖ ≤ 1) :
    |w 3| ≤ 3 * |(State.ofVec w).ell|
      + (1 + EulerBendingError.shift + RestMargins.omega) * ‖bendP (State.ofVec w)‖ := by
  have hc : ∀ i, |w i - Eplus.toVec i| ≤ 1 := fun i => by
    have := (norm_le_pi_norm (w - Eplus.toVec) i).trans hw
    rwa [Pi.sub_apply, Real.norm_eq_abs] at this
  have h0 : |w 0| ≤ 1 := by simpa [State.toVec, Eplus] using hc 0
  have h1 : |w 1| ≤ 1 := by simpa [State.toVec, Eplus] using hc 1
  have h4 : |w 4| ≤ 1 := by simpa [State.toVec, Eplus] using hc 4
  have hN := (State.N_pos (State.ofVec w)).ne'
  have hb : (State.ofVec w).N * (State.ofVec w).ell
      = (State.ofVec w).b + (State.ofVec w).x * (State.ofVec w).d
        - (State.ofVec w).y * (State.ofVec w).c := by
    unfold State.ell; field_simp
  have hNe : (State.ofVec w).N = 1 + w 0 ^ 2 + w 1 ^ 2 := rfl
  have e3 : w 3 = (1 + w 0 ^ 2 + w 1 ^ 2) * (State.ofVec w).ell - w 0 * w 5 + w 1 * w 4 := by
    rw [← hNe, hb]
    show _ = w 3 + w 0 * w 5 - w 1 * w 4 - w 0 * w 5 + w 1 * w 4
    ring
  have hd := abs_d_le w
  have hre : |w 1| ≤ ‖bendP (State.ofVec w)‖ := by
    exact Complex.abs_re_le_norm (bendP (State.ofVec w))
  have hNle : 1 + w 0 ^ 2 + w 1 ^ 2 ≤ 3 := by
    have a0 : w 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 0)]
    have a1 : w 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 1)]
    linarith
  have hN0 : 0 ≤ 1 + w 0 ^ 2 + w 1 ^ 2 := by positivity
  rw [e3]
  have t1 : |(1 + w 0 ^ 2 + w 1 ^ 2) * (State.ofVec w).ell| ≤ 3 * |(State.ofVec w).ell| := by
    rw [abs_mul, abs_of_nonneg hN0]
    exact mul_le_mul_of_nonneg_right hNle (abs_nonneg _)
  have t2 : |w 0 * w 5| ≤ |w 5| := by
    rw [abs_mul]; nlinarith [abs_nonneg (w 0), abs_nonneg (w 5)]
  have t3 : |w 1 * w 4| ≤ |w 1| := by
    rw [abs_mul]; nlinarith [abs_nonneg (w 1), abs_nonneg (w 4)]
  calc |(1 + w 0 ^ 2 + w 1 ^ 2) * (State.ofVec w).ell - w 0 * w 5 + w 1 * w 4|
      ≤ |(1 + w 0 ^ 2 + w 1 ^ 2) * (State.ofVec w).ell| + |w 0 * w 5| + |w 1 * w 4| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := by nlinarith

lemma norm_le_sum4 (v : EulerFrame.E4) : ‖v‖ ≤ |v 0| + |v 1| + |v 2| + |v 3| := by
  have h := EulerFrame.norm4 v
  have hS : 0 ≤ |v 0| + |v 1| + |v 2| + |v 3| := by positivity
  have h2 : ‖v‖ ^ 2 ≤ (|v 0| + |v 1| + |v 2| + |v 3|) ^ 2 := by
    rw [h]
    nlinarith [sq_abs (v 0), sq_abs (v 1), sq_abs (v 2), sq_abs (v 3),
      mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1)), mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 2)),
      mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 3)), mul_nonneg (abs_nonneg (v 1)) (abs_nonneg (v 2)),
      mul_nonneg (abs_nonneg (v 1)) (abs_nonneg (v 3)), mul_nonneg (abs_nonneg (v 2)) (abs_nonneg (v 3))]
  have := Real.sqrt_le_sqrt h2
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hS] at this

lemma abs3_le (v : EulerFrame.E4) : |v 3| ≤ ‖v‖ := by
  have h := EulerFrame.norm4 v
  have h2 : v 3 ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [h]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have := Real.sqrt_le_sqrt h2
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at this

/-- **(S2) Fast decay for a vanishing limit.** If the limit `Z∞` of the rescaled bending pair
vanishes, the orbit tends to `E⁺` at least like `exp (-t)`. -/
theorem fast_decay_of_limit_zero {y : ℝ → Fin 6 → ℝ}
    (hy : ∀ t ≥ 0, HasDerivAt y (fieldVec (y t)) t)
    (hlim : Tendsto y atTop (𝓝 Eplus.toVec)) (hZ : Tendsto (W y) atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ t ≥ 0, ‖y t - Eplus.toVec‖ ≤ C * Real.exp (-t) := by
  have hv := vE_pos
  have hv7 := vE_gt
  have ho := RestMargins.omega_pos
  have hsh : 0 ≤ EulerBendingError.shift := by unfold EulerBendingError.shift; positivity
  -- the bending pair and the angular momentum
  obtain ⟨ta, hta, Ca, hCa, Ha⟩ := bending_rate_of_limit_zero hy hlim hZ
  -- the passage hypothesis on a ball
  obtain ⟨ρ₀, hρ₀, HR⟩ := EulerFrame.exists_restData_Eplus (ℓ := vE / 16) (by positivity)
    (by linarith)
  have hyp := (HR ρ₀ hρ₀.le le_rfl).1.hyp
  obtain ⟨tb, htb, hball⟩ := tail_ball hlim hρ₀
  obtain ⟨tc, hc⟩ : ∃ tc, ∀ t ≥ tc, ‖y t - Eplus.toVec‖ ≤ 1 := by
    have h1 : Tendsto (fun t => ‖y t - Eplus.toVec‖) atTop (𝓝 0) := by
      have := (hlim.sub_const Eplus.toVec).norm
      rwa [sub_self, norm_zero] at this
    exact eventually_atTop.mp (h1.eventually (eventually_le_nhds one_pos))
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = max (max ta tb) (max tc 0) := ⟨_, rfl⟩
  have hta' : ta ≤ t₀ := by rw [ht₀]; exact (le_max_left _ _).trans (le_max_left _ _)
  have htb' : tb ≤ t₀ := by rw [ht₀]; exact (le_max_right _ _).trans (le_max_left _ _)
  have htc' : tc ≤ t₀ := by rw [ht₀]; exact (le_max_left _ _).trans (le_max_right _ _)
  have ht00 : 0 ≤ t₀ := by rw [ht₀]; exact (le_max_right _ _).trans (le_max_right _ _)
  -- the first three stable coordinates
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = (6 + EulerBendingError.shift + RestMargins.omega) * Ca :=
    ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have hG : ∀ t ≥ t₀, |(pf y t).2 0| + |(pf y t).2 1| + |(pf y t).2 2| ≤
      C₁ * Real.exp (-t) := by
    intro t ht
    obtain ⟨hz, hl⟩ := Ha t (hta'.trans ht)
    have hE : Real.exp (-(vE / 2) * t) ≤ Real.exp (-t) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hz' : ‖zb y t‖ ≤ Ca * Real.exp (-t) := hz.trans (mul_le_mul_of_nonneg_left hE hCa)
    have hl' : |el y t| ≤ Ca * Real.exp (-t) := hl.trans (mul_le_mul_of_nonneg_left hE hCa)
    obtain ⟨h0, h1⟩ := s01_le (y t)
    have h2 := abs_b_le (y t) (hc t (htc'.trans ht))
    rw [← fs2 (y t)] at h2
    have hzz : ‖bendP (State.ofVec (y t))‖ = ‖zb y t‖ := rfl
    have hll : (State.ofVec (y t)).ell = el y t := rfl
    rw [hzz] at h0 h1 h2
    rw [hll] at h2
    rw [hC₁]
    have hzn := norm_nonneg (zb y t)
    nlinarith
  -- the cone: the unstable coordinates are dominated by the stable ones
  have hcone : ∀ t ≥ t₀, ‖(pf y t).1‖ ≤ ‖(pf y t).2‖ := by
    intro t ht
    have o := OrbitsInBalls.forwardOrbit_of_ball (F := fieldVec) (p := Eplus.toVec)
      EulerFrame.frame (y := y) (τ₁ := t) (ρ := ρ₀) (fun τ hτ => hy τ (by linarith))
      (fun τ hτ => mem_closedBall_zero_iff.mp (hball τ (by linarith)))
    have eu : (fun z : EulerFrame.E2 × EulerFrame.E4 => EulerFrame.A z.1
        + (adaptedU fieldVec Eplus.toVec EulerFrame.frame z - EulerFrame.A z.1))
        = adaptedU fieldVec Eplus.toVec EulerFrame.frame := by funext z; abel
    have es : (fun z : EulerFrame.E2 × EulerFrame.E4 => EulerFrame.D z.2
        + (adaptedS fieldVec Eplus.toVec EulerFrame.frame z - EulerFrame.D z.2))
        = adaptedS fieldVec Eplus.toVec EulerFrame.frame := by funext z; abel
    rw [← eu, ← es] at o
    have h := PassageRotation.forward_orbit_decay hyp (by linarith) (by linarith) o le_rfl
    simp only [zero_add, mul_zero, Real.exp_zero, mul_one] at h
    exact (norm_fst_le _).trans h
  -- the last stable coordinate: a barrier argument
  have hσd : ∀ t ≥ t₀, HasDerivAt (fun τ => (pf y τ).2 3)
      (EulerFrame.lamM * (pf y t).2 3 + (adaptedS fieldVec Eplus.toVec EulerFrame.frame (pf y t)
        - EulerFrame.D (pf y t).2) 3) t := by
    intro t ht
    have h := (adapted_orbit (F := fieldVec) (p := Eplus.toVec) EulerFrame.frame EulerFrame.A
      EulerFrame.D (hy t (by linarith))).2
    have h2 := (EuclideanSpace.proj (3 : Fin 4) : EulerFrame.E4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      t h
    convert h2 using 1
    all_goals try rfl
  have hNb : ∀ t ≥ t₀, |(adaptedS fieldVec Eplus.toVec EulerFrame.frame (pf y t)
      - EulerFrame.D (pf y t).2) 3| ≤ vE / 16 * (C₁ * Real.exp (-t) + |(pf y t).2 3|) := by
    intro t ht
    have hmem := hball t (htb'.trans ht)
    have h : ‖(adaptedS fieldVec Eplus.toVec EulerFrame.frame (pf y t) - EulerFrame.D (pf y t).2)
        - (adaptedS fieldVec Eplus.toVec EulerFrame.frame 0
          - EulerFrame.D (0 : EulerFrame.E2 × EulerFrame.E4).2)‖ ≤
        vE / 16 * ‖pf y t - 0‖ := hyp.hNs _ hmem 0 hyp.zero_mem
    have h0 : adaptedS fieldVec Eplus.toVec EulerFrame.frame 0
        - EulerFrame.D (0 : EulerFrame.E2 × EulerFrame.E4).2 = 0 := hyp.hNs0
    rw [h0, sub_zero, sub_zero] at h
    have h3 : ‖pf y t‖ ≤ ‖(pf y t).2‖ := by
      rw [Prod.norm_def]; exact max_le (hcone t ht) le_rfl
    have h4 := norm_le_sum4 (pf y t).2
    have h5 := hG t ht
    calc _ ≤ ‖adaptedS fieldVec Eplus.toVec EulerFrame.frame (pf y t) - EulerFrame.D (pf y t).2‖ :=
          abs3_le _
      _ ≤ vE / 16 * ‖pf y t‖ := h
      _ ≤ vE / 16 * ‖(pf y t).2‖ := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = -(EulerFrame.lamM + vE / 16 + 1) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; linarith [EulerFrame.lamM_lt]
  obtain ⟨M, hM⟩ : ∃ M, M = (vE / 16 * C₁ + 1) / κ + |(pf y t₀).2 3| * Real.exp t₀ := ⟨_, rfl⟩
  have hκM : vE / 16 * C₁ + 1 ≤ κ * M := by
    rw [hM, mul_add, mul_div_cancel₀ _ hκ0.ne']
    have := mul_nonneg hκ0.le (mul_nonneg (abs_nonneg ((pf y t₀).2 3)) (Real.exp_pos t₀).le)
    linarith
  have hM0 : 0 ≤ M := by
    rw [hM]
    have := mul_nonneg (abs_nonneg ((pf y t₀).2 3)) (Real.exp_pos t₀).le
    have : 0 ≤ (vE / 16 * C₁ + 1) / κ := by positivity
    linarith
  have hstart : |(pf y t₀).2 3| ≤ M * Real.exp (-t₀) := by
    have e1 : Real.exp t₀ * Real.exp (-t₀) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1 : |(pf y t₀).2 3| = |(pf y t₀).2 3| * Real.exp t₀ * Real.exp (-t₀) := by
      rw [mul_assoc, e1, mul_one]
    have h2 : |(pf y t₀).2 3| * Real.exp t₀ ≤ M := by
      rw [hM]; have : 0 ≤ (vE / 16 * C₁ + 1) / κ := by positivity
      linarith
    rw [h1]
    exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have hB : ∀ x, HasDerivAt (fun x => M * Real.exp (-x)) (-(M * Real.exp (-x))) x := by
    intro x
    have h := ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_mul M
    convert h using 1
    all_goals try rfl
    ring
  -- the key inequality at a touching point
  have hkey : ∀ x ≥ t₀, ∀ N : ℝ, |N| ≤ vE / 16 * (C₁ * Real.exp (-x) + M * Real.exp (-x)) →
      EulerFrame.lamM * (M * Real.exp (-x)) + N < -(M * Real.exp (-x)) := by
    intro x _ N hN
    have he := Real.exp_pos (-x)
    have k1 := mul_le_mul_of_nonneg_left hκM he.le
    have k2 : vE / 16 * C₁ * Real.exp (-x) + Real.exp (-x) ≤ Real.exp (-x) * (κ * M) := by
      nlinarith
    have k3 : Real.exp (-x) * (κ * M) = -(EulerFrame.lamM + vE / 16 + 1) * (M * Real.exp (-x)) := by
      rw [hκ]; ring
    have k4 := le_abs_self N
    nlinarith
  have hσ : ∀ t ≥ t₀, |(pf y t).2 3| ≤ M * Real.exp (-t) := by
    intro t ht
    have hcont : ContinuousOn (fun τ => (pf y τ).2 3) (Icc t₀ t) :=
      fun x hx => (hσd x hx.1).continuousAt.continuousWithinAt
    have up := image_le_of_deriv_right_lt_deriv_boundary hcont
      (fun x hx => (hσd x hx.1).hasDerivWithinAt) ((le_abs_self _).trans hstart) hB
      (fun x hx hxe => by
        have hN := hNb x hx.1
        have hpos : |(pf y x).2 3| = M * Real.exp (-x) := by
          rw [hxe]; exact abs_of_nonneg (mul_nonneg hM0 (Real.exp_pos _).le)
        rw [hpos] at hN
        rw [hxe]
        exact hkey x hx.1 _ hN)
      ⟨ht, le_rfl⟩
    have hcont' : ContinuousOn (fun τ => -(pf y τ).2 3) (Icc t₀ t) := hcont.neg
    have lo := image_le_of_deriv_right_lt_deriv_boundary hcont'
      (fun x hx => (hσd x hx.1).neg.hasDerivWithinAt) ((neg_le_abs _).trans hstart) hB
      (fun x hx hxe => by
        have hN := hNb x hx.1
        have hpos : |(pf y x).2 3| = M * Real.exp (-x) := by
          rw [← abs_neg, hxe]; exact abs_of_nonneg (mul_nonneg hM0 (Real.exp_pos _).le)
        rw [hpos] at hN
        have hN' : |-(adaptedS fieldVec Eplus.toVec EulerFrame.frame (pf y x)
            - EulerFrame.D (pf y x).2) 3| ≤ vE / 16 * (C₁ * Real.exp (-x) + M * Real.exp (-x)) := by
          rwa [abs_neg]
        have := hkey x hx.1 _ hN'
        have e2 : (pf y x).2 3 = -(M * Real.exp (-x)) := by linarith
        show -(EulerFrame.lamM * (pf y x).2 3 + _) < _
        rw [e2]
        linarith)
      ⟨ht, le_rfl⟩
    exact abs_le.mpr ⟨by linarith, up⟩
  -- assembling
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ‖(EulerFrame.frame.symm :
      EulerFrame.E2 × EulerFrame.E4 →L[ℝ] (Fin 6 → ℝ))‖ := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := by rw [hn]; positivity
  have hnorm : ∀ t, ‖y t - Eplus.toVec‖ ≤ n * ‖pf y t‖ := by
    intro t
    have h : ‖EulerFrame.frame.symm (EulerFrame.frame (y t - Eplus.toVec))‖
        ≤ ‖(EulerFrame.frame.symm : EulerFrame.E2 × EulerFrame.E4 →L[ℝ] (Fin 6 → ℝ))‖
          * ‖EulerFrame.frame (y t - Eplus.toVec)‖ :=
      EulerFrame.frame.symm.toContinuousLinearMap.le_opNorm _
    rw [ContinuousLinearEquiv.symm_apply_apply] at h
    rw [hn]
    exact h
  have hlate : ∀ t ≥ t₀, ‖y t - Eplus.toVec‖ ≤ n * (C₁ + M) * Real.exp (-t) := by
    intro t ht
    have h3 : ‖pf y t‖ ≤ ‖(pf y t).2‖ := by
      rw [Prod.norm_def]; exact max_le (hcone t ht) le_rfl
    have h4 := norm_le_sum4 (pf y t).2
    have h5 := hG t ht
    have h6 := hσ t ht
    calc ‖y t - Eplus.toVec‖ ≤ n * ‖pf y t‖ := hnorm t
      _ ≤ n * ((C₁ + M) * Real.exp (-t)) := by
          apply mul_le_mul_of_nonneg_left _ hn0
          linarith
      _ = _ := by ring
  -- the initial segment
  have hcont : ContinuousOn (fun t => y t - Eplus.toVec) (Icc 0 t₀) :=
    fun t ht => ((hy t ht.1).continuousAt.sub continuousAt_const).continuousWithinAt
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨n * (C₁ + M) + |B₀| * Real.exp t₀, fun t ht => ?_⟩
  have hE := (Real.exp_pos (-t)).le
  have hc1 : 0 ≤ n * (C₁ + M) := mul_nonneg hn0 (by linarith)
  have hc2 : 0 ≤ |B₀| * Real.exp t₀ := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  rcases le_total t₀ t with h | h
  · have := hlate t h
    have := mul_nonneg hc2 hE
    rw [add_mul]
    linarith
  · have h1 := hB₀ t ⟨ht, h⟩
    have h2 : 1 ≤ Real.exp t₀ * Real.exp (-t) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have h3 : B₀ ≤ |B₀| * (Real.exp t₀ * Real.exp (-t)) :=
      (le_abs_self B₀).trans (le_mul_of_one_le_right (abs_nonneg _) h2)
    have h4 : |B₀| * (Real.exp t₀ * Real.exp (-t)) = |B₀| * Real.exp t₀ * Real.exp (-t) := by ring
    have := mul_nonneg hc1 hE
    rw [add_mul]
    linarith

/-! ## (S3) The connecting orbit -/

/-- **(S3) The slow bending of a connecting orbit.** For a connecting orbit with `SlowApproach`,
the limit `Z∞` of `exp (λ t) z t` exists and is nonzero; consequently, for every `η > 0` and all
large `τ`, the bending pair `bendP (q τ)` is nonzero, at least `(‖Z∞‖/2) exp (-(v_E/4) τ)`, and
`|(q τ).ell| ≤ η ‖bendP (q τ)‖`. -/
theorem slow_connecting_bending {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (hq : IsConnecting q ψ Δ)
    (hslow : SlowApproach q) :
    ∃ Z : ℂ, Z ≠ 0 ∧ Tendsto (W fun t => (q t).toVec) atTop (𝓝 Z) ∧
      ∀ η > 0, ∀ᶠ τ in atTop, bendP (q τ) ≠ 0 ∧
        ‖Z‖ / 2 * Real.exp (-(vE / 4) * τ) ≤ ‖bendP (q τ)‖ ∧
        |(q τ).ell| ≤ η * ‖bendP (q τ)‖ := by
  have hy : ∀ t ≥ 0, HasDerivAt (fun t => (q t).toVec) (fieldVec ((fun t => (q t).toVec) t)) t :=
    fun t _ => hq.sol.hasDerivAt_toVec t
  have hlim : Tendsto (fun t => (q t).toVec) atTop (𝓝 Eplus.toVec) :=
    OrbitsInBalls.tendsto_toVec hq.right
  obtain ⟨Z, hZ⟩ := exists_bendingLimit hy hlim
  have hZ0 : Z ≠ 0 := by
    rintro rfl
    exact hslow (fast_decay_of_limit_zero hy hlim hZ)
  refine ⟨Z, hZ0, hZ, fun η hη => ?_⟩
  filter_upwards [bending_dominates_of_limit_ne_zero hy hlim hZ hZ0 hη] with τ hτ
  have e1 : zb (fun t => (q t).toVec) τ = bendP (q τ) := by
    unfold zb
    rw [State.ofVec_toVec]
  have e2 : el (fun t => (q t).toVec) τ = (q τ).ell := by
    unfold el
    rw [State.ofVec_toVec]
  rw [e1, e2] at hτ
  exact hτ

/-- **(S3) along the shifted orbit** of `FutureEnd` (times `τ + τE`), and in the form used by the
matching scheme: for every `η > 0` and every `t₁` there is `τ ≥ t₁` at which the bending pair is
nonzero and dominates `|ℓ| / η`; in fact this holds for all large `τ`. -/
theorem slow_connecting_bending_shift {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ}
    (hq : IsConnecting q ψ Δ) (hslow : SlowApproach q) (τE : ℝ) {η : ℝ} (hη : 0 < η) :
    (∀ᶠ τ in atTop, bendP (q (τ + τE)) ≠ 0 ∧ |(q (τ + τE)).ell| ≤ η * ‖bendP (q (τ + τE))‖) ∧
    ∀ t₁ : ℝ, ∃ τ ≥ t₁, bendP (q (τ + τE)) ≠ 0 ∧ |(q (τ + τE)).ell| ≤ ‖bendP (q (τ + τE))‖ := by
  obtain ⟨Z, -, -, H⟩ := slow_connecting_bending hq hslow
  have hs : Tendsto (fun τ => τ + τE) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have h1 : ∀ η > 0, ∀ᶠ τ in atTop,
      bendP (q (τ + τE)) ≠ 0 ∧ |(q (τ + τE)).ell| ≤ η * ‖bendP (q (τ + τE))‖ := by
    intro η hη
    filter_upwards [hs.eventually (H η hη)] with τ hτ
    exact ⟨hτ.1, hτ.2.2⟩
  refine ⟨h1 η hη, fun t₁ => ?_⟩
  obtain ⟨τ, hτ⟩ := ((h1 1 one_pos).and (eventually_ge_atTop t₁)).exists
  have h2 := hτ.1.2
  rw [one_mul] at h2
  exact ⟨τ, hτ.2, hτ.1.1, h2⟩

end

end CollinearScattering.SlowBending
