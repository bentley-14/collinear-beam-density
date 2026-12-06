import CollinearScattering.EulerBendingNative
import CollinearScattering.PassageEnergy

/-!
# The sharp decay of the angular momentum through the ejection passage

Along an orbit segment in a ball of radius `ρ` of the adapted coordinates at `E⁺`, the scaled
angular momentum satisfies `ℓ(T) = ℓ(0) exp (-(v_E/2) T + O(ρ))`, uniformly in the duration `T`.
-/

namespace CollinearScattering.Reduced.EllSharp

open Set Filter Topology
open CollinearScattering.Reduced.EulerBendingNative

noncomputable section

/-- The radial velocity is Lipschitz at `E⁺`: within distance `δ ≤ 1` it differs from `v_E` by at
most `(3 + 2 v_E) δ`. -/
lemma abs_v_sub_vE {w : Fin 6 → ℝ} {δ : ℝ} (h : ‖w - Eplus.toVec‖ ≤ δ) (hδ : δ ≤ 1) :
    |(State.ofVec w).v - vE| ≤ (3 + 2 * vE) * δ := by
  have hv := vE_pos
  have hc : ∀ i, |w i - Eplus.toVec i| ≤ δ := fun i => by
    have := (norm_le_pi_norm (w - Eplus.toVec) i).trans h
    rwa [Pi.sub_apply, Real.norm_eq_abs] at this
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hc 0)
  have h0 : |w 0| ≤ δ := by simpa [State.toVec, Eplus] using hc 0
  have h1 : |w 1| ≤ δ := by simpa [State.toVec, Eplus] using hc 1
  have h2 : |w 2 - vE| ≤ δ := by
    have e : Eplus.toVec 2 = vE := rfl
    have := hc 2
    rwa [e] at this
  have h4 : |w 4| ≤ δ := by simpa [State.toVec, Eplus] using hc 4
  have h5 : |w 5| ≤ δ := by
    have e : Eplus.toVec 5 = 0 := rfl
    have := hc 5
    rwa [e, sub_zero] at this
  have hN : 1 ≤ 1 + w 0 ^ 2 + w 1 ^ 2 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have e : (State.ofVec w).v - vE
      = (w 2 - vE + w 0 * w 4 + w 1 * w 5 - vE * (w 0 ^ 2 + w 1 ^ 2)) / (1 + w 0 ^ 2 + w 1 ^ 2) := by
    simp only [State.v, State.N, State.ofVec]
    field_simp
    try ring
  have m04 : |w 0 * w 4| ≤ δ := by
    rw [abs_mul]; nlinarith [abs_nonneg (w 0), abs_nonneg (w 4)]
  have m15 : |w 1 * w 5| ≤ δ := by
    rw [abs_mul]; nlinarith [abs_nonneg (w 1), abs_nonneg (w 5)]
  have s0 : w 0 ^ 2 ≤ δ := by
    have : w 0 ^ 2 = |w 0| ^ 2 := (sq_abs _).symm
    nlinarith [abs_nonneg (w 0)]
  have s1 : w 1 ^ 2 ≤ δ := by
    have : w 1 ^ 2 = |w 1| ^ 2 := (sq_abs _).symm
    nlinarith [abs_nonneg (w 1)]
  have hnum : |w 2 - vE + w 0 * w 4 + w 1 * w 5 - vE * (w 0 ^ 2 + w 1 ^ 2)| ≤ (3 + 2 * vE) * δ := by
    have hq : |vE * (w 0 ^ 2 + w 1 ^ 2)| ≤ 2 * vE * δ := by
      rw [abs_of_nonneg (by positivity)]; nlinarith
    calc _ ≤ |w 2 - vE + w 0 * w 4 + w 1 * w 5| + |vE * (w 0 ^ 2 + w 1 ^ 2)| := abs_sub _ _
      _ ≤ (|w 2 - vE| + |w 0 * w 4|) + |w 1 * w 5| + |vE * (w 0 ^ 2 + w 1 ^ 2)| := by
          gcongr
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by linarith
  rw [e, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 + w 0 ^ 2 + w 1 ^ 2)]
  exact (div_le_self (abs_nonneg _) hN).trans hnum

/-- The angular momentum law along a forward solution of the reduced field. -/
lemma hasDerivAt_ell_forward {y : ℝ → Fin 6 → ℝ} {t : ℝ}
    (h : HasDerivAt y (fieldVec (y t)) t) :
    HasDerivAt (fun t => (State.ofVec (y t)).ell)
      (-((State.ofVec (y t)).v / 2) * (State.ofVec (y t)).ell) t := by
  have hc : ∀ i, HasDerivAt (fun t => y t i) (fieldVec (y t) i) t :=
    fun i => hasDerivAt_pi.mp h i
  have h1 := hasDerivAt_ell_of_components (q := fun t => State.ofVec (y t))
    (hc 0) (hc 1) (hc 3) (hc 4) (hc 5)
  have e : (State.ofVec (y t)).elldot (fieldVec (y t) 0) (fieldVec (y t) 1) (fieldVec (y t) 3)
      (fieldVec (y t) 4) (fieldVec (y t) 5) = -((State.ofVec (y t)).v / 2) * (State.ofVec (y t)).ell :=
    State.elldot_field _
  rwa [e] at h1

/-- **Sharp decay of the angular momentum through the ejection passage.** -/
theorem ell_decay_Eplus_sharp :
    ∃ ρ₁ > 0, ∃ K ≥ 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₁ → ∀ {y : ℝ → Fin 6 → ℝ} {T : ℝ}, 0 ≤ T →
      (∀ t ∈ Icc 0 T, HasDerivAt y (fieldVec (y t)) t) →
      (∀ t ∈ Icc 0 T, EulerFrame.frame (y t - Eplus.toVec) ∈
        Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ) →
      |(State.ofVec (y T)).ell| ≤ |(State.ofVec (y 0)).ell| * Real.exp (-(vE / 2) * T + K * ρ) ∧
      |(State.ofVec (y 0)).ell| * Real.exp (-(vE / 2) * T - K * ρ) ≤ |(State.ofVec (y T)).ell| := by
  obtain ⟨n, ρ₀, hn0, hρ₀, Htail⟩ := exists_tail_bound_Eplus
  have hv := vE_pos
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (3 + 2 * vE) * n / 2 * (8 / vE + 8 / (7 * vE)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨min ρ₀ (1 / (n + 1)), lt_min hρ₀ (by positivity), K, hK0, ?_⟩
  intro ρ hρ hρle y T hT hy hball
  have htail := Htail ρ (hρle.trans (min_le_left _ _)) hy hball
  have hnρ : n * ρ ≤ 1 := by
    have h1 : ρ * (n + 1) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp (hρle.trans (min_le_right _ _))
    nlinarith
  have hvc : Continuous (fun u : Fin 6 → ℝ => (State.ofVec u).v) := by
    show Continuous fun u : Fin 6 → ℝ => (u 2 + u 0 * u 4 + u 1 * u 5) / (1 + u 0 ^ 2 + u 1 ^ 2)
    exact Continuous.div (by fun_prop) (by fun_prop) (fun u => by positivity)
  have hμ : ContinuousOn (fun t => -((State.ofVec (y t)).v / 2)) (Icc 0 T) := by
    have hyc : ContinuousOn y (Icc 0 T) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
    exact ((hvc.comp_continuousOn hyc).div_const 2).neg
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (3 + 2 * vE) * (n * ρ) / 2 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; have := mul_nonneg hn0 hρ.le; positivity
  have hb : ∀ t ∈ Icc 0 T, |-((State.ofVec (y t)).v / 2) - -(vE / 2)| ≤
      c * Real.exp (-(vE / 8) * t) + c * Real.exp (-(7 * vE / 8) * (T - t)) := by
    intro t ht
    have h1 := abs_v_sub_vE (htail t ht).1 hnρ
    have h2 := (htail t ht).2
    have e : -((State.ofVec (y t)).v / 2) - -(vE / 2) = -(((State.ofVec (y t)).v - vE) / 2) := by
      ring
    rw [e, abs_neg, abs_div, abs_two]
    have h3 : |(State.ofVec (y t)).v - vE| ≤ (3 + 2 * vE) * ‖y t - Eplus.toVec‖ :=
      abs_v_sub_vE le_rfl ((htail t ht).1.trans hnρ)
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 3 + 2 * vE)
    rw [hc]
    clear h1
    nlinarith
  have hsum : c / (vE / 8) + c / (7 * vE / 8) = K * ρ := by
    rw [hc, hK]
    field_simp
    try ring
  have hg : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => (State.ofVec (y t)).ell)
      (-((State.ofVec (y t)).v / 2) * (State.ofVec (y t)).ell) t :=
    fun t ht => hasDerivAt_ell_forward (hy t ht)
  rcases le_or_gt 0 (State.ofVec (y 0)).ell with h0 | h0
  · obtain ⟨lo, hi⟩ := growth_of_two_exp (g := fun t => (State.ofVec (y t)).ell)
      (lam := -(vE / 2)) hT hμ hg (by positivity) (by positivity) hc0 hc0 hb h0
    rw [hsum] at lo hi
    have hT0 : 0 ≤ (State.ofVec (y T)).ell :=
      le_trans (mul_nonneg h0 (Real.exp_pos _).le) lo
    rw [abs_of_nonneg h0, abs_of_nonneg hT0]
    exact ⟨hi, lo⟩
  · have hg' : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => -(State.ofVec (y t)).ell)
        (-((State.ofVec (y t)).v / 2) * -(State.ofVec (y t)).ell) t := fun t ht => by
      have := (hg t ht).neg
      convert this using 1
      all_goals try rfl
      ring
    obtain ⟨lo, hi⟩ := growth_of_two_exp (g := fun t => -(State.ofVec (y t)).ell)
      (lam := -(vE / 2)) hT hμ hg' (by positivity) (by positivity) hc0 hc0 hb
      (by show 0 ≤ -(State.ofVec (y 0)).ell; linarith)
    rw [hsum] at lo hi
    try simp only at lo hi
    have hT0 : 0 ≤ -(State.ofVec (y T)).ell :=
      le_trans (mul_nonneg (by linarith) (Real.exp_pos _).le) lo
    rw [abs_of_neg h0, abs_of_nonpos (by linarith)]
    exact ⟨hi, lo⟩

end

end CollinearScattering.Reduced.EllSharp
