import CollinearScattering.SlowBending
import CollinearScattering.ConnectingData

/-!
# The slow bending, uniformly over a compact family

`SlowBending.slow_connecting_bending` gives, for one connecting orbit with `SlowApproach`, a
nonzero limit `Z∞ = lim exp (λ t) bendP (q t)` (`exists_bendingLimit`, nonzero by
`fast_decay_of_limit_zero`) and only an `Eventually` time after which the bending pair dominates.
Here the same is done for a family `y θ` over a compact parameter set `K`, with one time.

The estimates of `SlowBending` are already uniform over tails in a fixed ball around `E⁺`
(`passage_bending_Eplus_ball`, `EllSharp.ell_decay_Eplus_sharp`); what a family needs in
addition is

* a uniform tail entry: for every `ρ > 0` one time after which every `y θ` is in the `ρ` ball
  (`future_ball_unif` derives it from a box at `E⁺` and the `FutureEnd` of each member, by the
  exponential contraction `Box.Ψuniq`);
* continuity of `θ ↦ y θ t` for each fixed `t`.

Then `W (y θ) t → Z θ` uniformly on `K`, so `Z` is continuous; it is nonzero, hence bounded
below on `K`, and one time works for all members.

* `W_step_unif`, `e_decay_unif`: the uniform versions of `W_step`, `ell_rate`.
* `uniform_slow_bending`: the main statement.
* `future_ball_unif`: the uniform tail entry from a box and `FutureEnd`.
* `window_slow_bending`: the statement for connecting orbits with `SlowApproach`.
-/

open Set Filter Topology Metric

namespace CollinearScattering.SlowBendingUniform

open CollinearScattering.Reduced
open CollinearScattering.Reduced.EulerBendingNative
open CollinearScattering.SlowBending
open CollinearScattering.ConnectingData

noncomputable section

lemma continuous_bendP_vec : Continuous fun w : Fin 6 → ℝ => bendP (State.ofVec w) := by
  have h : (fun w : Fin 6 → ℝ => bendP (State.ofVec w)) = fun w =>
      ((State.ofVec w).y : ℂ) + (((-(State.ofVec w).d + EulerBendingError.shift *
        (State.ofVec w).y) / RestMargins.omega : ℝ) : ℂ) * Complex.I := by
    funext w
    rw [bendP_eq]
    apply Complex.ext <;> simp [EulerBendingError.frame]
  rw [h]
  unfold State.ofVec
  fun_prop

lemma continuous_ell_vec : Continuous fun w : Fin 6 → ℝ => (State.ofVec w).ell := by
  have h : (fun w : Fin 6 → ℝ => (State.ofVec w).ell) =
      fun w => (w 3 + w 0 * w 5 - w 1 * w 4) / (1 + w 0 ^ 2 + w 1 ^ 2) := rfl
  rw [h]
  exact Continuous.div (by fun_prop) (by fun_prop) (fun w => by positivity)

variable {Θ : Type*} [TopologicalSpace Θ] {K : Set Θ} {y : Θ → ℝ → Fin 6 → ℝ}

omit [TopologicalSpace Θ] in
/-- Uniform transport of the rescaled pair: one threshold for all members. -/
theorem W_step_unif (hy : ∀ θ ∈ K, ∀ t ≥ 0, HasDerivAt (y θ) (fieldVec (y θ t)) t)
    (hball : ∀ ρ > 0, ∃ T ≥ (0 : ℝ), ∀ θ ∈ K, ∀ t ≥ T, EulerFrame.frame (y θ t - Eplus.toVec) ∈
      closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T ≥ (0 : ℝ), ∀ θ ∈ K, ∀ t t', T ≤ t → t ≤ t' →
      ‖W (y θ) t' - W (y θ) t‖ ≤ ε * max ‖W (y θ) t‖ (e (y θ) t) := by
  obtain ⟨ρ₁, hρ₁, H⟩ := passage_bending_Eplus_ball hε
  obtain ⟨T, hT, hb⟩ := hball ρ₁ hρ₁
  refine ⟨T, hT, fun θ hθ t t' ht htt' => ?_⟩
  have h := H ρ₁ hρ₁ le_rfl (y := fun s => y θ (t + s)) (T := t' - t) (sub_nonneg.mpr htt')
    (fun s hs => shift_deriv (hy θ hθ) (by linarith) s hs.1)
    (fun s hs => hb θ hθ (t + s) (by linarith [hs.1]))
  have e1 : t + (t' - t) = t' := by ring
  simp only [e1, add_zero] at h
  have hE := (Real.exp_pos (vE / 4 * t)).le
  rw [W_sub, norm_mul, norm_exp_lam, norm_W]
  unfold e
  rw [← mul_max_of_nonneg _ _ hE]
  calc Real.exp (vE / 4 * t) *
        ‖Complex.exp (EulerBendingError.lam * ((t' - t : ℝ) : ℂ)) * zb (y θ) t' - zb (y θ) t‖
      ≤ Real.exp (vE / 4 * t) * (ε * max ‖zb (y θ) t‖ |el (y θ) t|) :=
        mul_le_mul_of_nonneg_left h hE
    _ = _ := by ring

/-- Uniform decay of the rescaled angular momentum: `e (y θ) t ≤ C exp (-(v_E/4) t)`. -/
theorem e_decay_unif (hK : IsCompact K)
    (hy : ∀ θ ∈ K, ∀ t ≥ 0, HasDerivAt (y θ) (fieldVec (y θ t)) t)
    (hball : ∀ ρ > 0, ∃ T ≥ (0 : ℝ), ∀ θ ∈ K, ∀ t ≥ T, EulerFrame.frame (y θ t - Eplus.toVec) ∈
      closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ)
    (hc : ∀ t, ContinuousOn (fun θ => y θ t) K) :
    ∃ C ≥ (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ θ ∈ K, ∀ t ≥ T,
      e (y θ) t ≤ C * Real.exp (-(vE / 4) * t) := by
  obtain ⟨ρ₂, hρ₂, Kc, hKc, H⟩ := EllSharp.ell_decay_Eplus_sharp
  obtain ⟨T, hT, hb⟩ := hball ρ₂ hρ₂
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (f := fun θ => el (y θ) T) (continuous_ell_vec.comp_continuousOn (hc T))
  refine ⟨max M 0 * Real.exp (vE / 2 * T + Kc * ρ₂), by positivity, T, hT,
    fun θ hθ t ht => ?_⟩
  have h := (H ρ₂ hρ₂ le_rfl (y := fun s => y θ (T + s)) (T := t - T) (by linarith)
    (fun s hs => shift_deriv (hy θ hθ) hT s hs.1)
    (fun s hs => hb θ hθ (T + s) (by linarith [hs.1]))).1
  have e1 : T + (t - T) = t := by ring
  simp only [e1, add_zero] at h
  have hMθ : |el (y θ) T| ≤ max M 0 := by
    have := hM θ hθ
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  have hx : Real.exp (vE / 4 * t) * Real.exp (-(vE / 2) * (t - T) + Kc * ρ₂) =
      Real.exp (vE / 2 * T + Kc * ρ₂) * Real.exp (-(vE / 4) * t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  unfold e
  have hE := (Real.exp_pos (vE / 4 * t)).le
  calc Real.exp (vE / 4 * t) * |el (y θ) t|
      ≤ Real.exp (vE / 4 * t) * (|el (y θ) T| * Real.exp (-(vE / 2) * (t - T) + Kc * ρ₂)) :=
        mul_le_mul_of_nonneg_left h hE
    _ = |el (y θ) T| * (Real.exp (vE / 4 * t) * Real.exp (-(vE / 2) * (t - T) + Kc * ρ₂)) := by
        ring
    _ = |el (y θ) T| * Real.exp (vE / 2 * T + Kc * ρ₂) * Real.exp (-(vE / 4) * t) := by
        rw [hx]; ring
    _ ≤ max M 0 * Real.exp (vE / 2 * T + Kc * ρ₂) * Real.exp (-(vE / 4) * t) := by
        gcongr

lemma continuousOn_W (hc : ∀ t, ContinuousOn (fun θ => y θ t) K) (t : ℝ) :
    ContinuousOn (fun θ => W (y θ) t) K := by
  unfold W zb
  exact continuousOn_const.mul (continuous_bendP_vec.comp_continuousOn (hc t))

/-- **The slow bending, uniformly.** For a family over a compact set, with a uniform tail entry
into every ball around `E⁺`, continuous in the parameter at each time, and with a nonzero limit
of the rescaled bending pair for every member: there is `m > 0` such that for every `η > 0` one
time `T` works for all members and all `t ≥ T`: `(m/2) exp (-(v_E/4) t) ≤ ‖z‖` and
`|ℓ| ≤ η ‖z‖`. -/
theorem uniform_slow_bending (hK : IsCompact K)
    (hy : ∀ θ ∈ K, ∀ t ≥ 0, HasDerivAt (y θ) (fieldVec (y θ t)) t)
    (hlim : ∀ θ ∈ K, Tendsto (y θ) atTop (𝓝 Eplus.toVec))
    (hball : ∀ ρ > 0, ∃ T ≥ (0 : ℝ), ∀ θ ∈ K, ∀ t ≥ T, EulerFrame.frame (y θ t - Eplus.toVec) ∈
      closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ)
    (hc : ∀ t, ContinuousOn (fun θ => y θ t) K)
    (hslow : ∀ θ ∈ K, ∀ Z : ℂ, Tendsto (W (y θ)) atTop (𝓝 Z) → Z ≠ 0) :
    ∃ m > (0 : ℝ), ∀ η > (0 : ℝ), ∃ T : ℝ, ∀ t ≥ T, ∀ θ ∈ K,
      m / 2 * Real.exp (-(vE / 4) * t) ≤ ‖zb (y θ) t‖ ∧ |el (y θ) t| ≤ η * ‖zb (y θ) t‖ := by
  have hv := vE_pos
  rcases K.eq_empty_or_nonempty with hK0 | hKne
  · exact ⟨1, one_pos, fun η _ => ⟨0, fun t _ θ hθ => by simp [hK0] at hθ⟩⟩
  -- the limits
  have hZex : ∀ θ, ∃ Z : ℂ, θ ∈ K → Tendsto (W (y θ)) atTop (𝓝 Z) := by
    intro θ
    by_cases hθ : θ ∈ K
    · obtain ⟨Z, hZ⟩ := exists_bendingLimit (hy θ hθ) (hlim θ hθ)
      exact ⟨Z, fun _ => hZ⟩
    · exact ⟨0, fun h => absurd h hθ⟩
  choose Z hZ using hZex
  -- uniform bounds
  obtain ⟨Ce, hCe, T₁, hT₁, He⟩ := e_decay_unif hK hy hball hc
  obtain ⟨T₂, hT₂, H2⟩ := W_step_unif hy hball (ε := 1 / 2) (by norm_num)
  obtain ⟨T, hT⟩ : ∃ T, T = max T₁ T₂ := ⟨_, rfl⟩
  have hT1 : T₁ ≤ T := hT ▸ le_max_left _ _
  have hT2 : T₂ ≤ T := hT ▸ le_max_right _ _
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuousOn_W hc T)
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * max B 0 + Ce + 1 := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; positivity
  have heC : ∀ θ ∈ K, ∀ t ≥ T, e (y θ) t ≤ Ce := by
    intro θ hθ t ht
    have h1 := He θ hθ t (hT1.trans ht)
    have h2 : Real.exp (-(vE / 4) * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ t := (hT₁.trans hT1).trans ht
      nlinarith
    nlinarith
  have hmax : ∀ θ ∈ K, ∀ t ≥ T, max ‖W (y θ) t‖ (e (y θ) t) ≤ R := by
    intro θ hθ t ht
    have hBθ : ‖W (y θ) T‖ ≤ max B 0 := (hB θ hθ).trans (le_max_left _ _)
    have h1 := H2 θ hθ T t hT2 ht
    have h3 : ‖W (y θ) t‖ ≤ ‖W (y θ) T‖ + ‖W (y θ) t - W (y θ) T‖ := by
      have := norm_add_le (W (y θ) T) (W (y θ) t - W (y θ) T)
      rwa [add_sub_cancel] at this
    have h4 : max ‖W (y θ) T‖ (e (y θ) T) ≤ max B 0 + Ce :=
      max_le (by linarith [hCe]) (by linarith [heC θ hθ T le_rfl, le_max_right B 0])
    refine max_le ?_ ?_
    · rw [hR]; nlinarith [le_max_right B 0]
    · rw [hR]; linarith [heC θ hθ t ht, le_max_right B 0]
  -- the uniform error of the limit
  have herr : ∀ ε > (0 : ℝ), ∃ Tε, ∀ θ ∈ K, ∀ t ≥ Tε, ‖Z θ - W (y θ) t‖ ≤ ε * R := by
    intro ε hε
    obtain ⟨T₃, -, H3⟩ := W_step_unif hy hball hε
    refine ⟨max T T₃, fun θ hθ t ht => ?_⟩
    have h1 : Tendsto (fun t' => ‖W (y θ) t' - W (y θ) t‖) atTop (𝓝 ‖Z θ - W (y θ) t‖) :=
      ((hZ θ hθ).sub_const (W (y θ) t)).norm
    refine le_of_tendsto h1 ?_
    filter_upwards [eventually_ge_atTop t] with t' ht'
    calc ‖W (y θ) t' - W (y θ) t‖ ≤ ε * max ‖W (y θ) t‖ (e (y θ) t) :=
          H3 θ hθ t t' ((le_max_right _ _).trans ht) ht'
      _ ≤ ε * R := mul_le_mul_of_nonneg_left (hmax θ hθ t ((le_max_left _ _).trans ht)) hε.le
  -- continuity of the limit
  have hunif : TendstoUniformlyOn (fun t θ => W (y θ) t) Z atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨Tε, H⟩ := herr (ε / (2 * R)) (by positivity)
    filter_upwards [eventually_ge_atTop Tε] with t ht θ hθ
    rw [dist_eq_norm]
    have h1 := H θ hθ t ht
    have h2 : ε / (2 * R) * R = ε / 2 := by field_simp
    linarith
  have hZc : ContinuousOn Z K :=
    hunif.continuousOn (Frequently.of_forall fun t => continuousOn_W hc t)
  obtain ⟨θm, hθm, hmin⟩ := hK.exists_isMinOn hKne hZc.norm
  obtain ⟨m, hm⟩ : ∃ m, m = ‖Z θm‖ := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact norm_pos_iff.mpr (hslow θm hθm _ (hZ θm hθm))
  have hmZ : ∀ θ ∈ K, m ≤ ‖Z θ‖ := fun θ hθ => by rw [hm]; exact hmin hθ
  refine ⟨m, hm0, fun η hη => ?_⟩
  obtain ⟨T₃, H3⟩ := herr (m / (4 * R)) (by positivity)
  have hdec : Tendsto (fun t : ℝ => Ce * Real.exp (-(vE / 4 * t))) atTop (𝓝 (Ce * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < vE / 4))).const_mul Ce
  rw [mul_zero] at hdec
  obtain ⟨T₄, H4⟩ := eventually_atTop.mp (hdec.eventually (ge_mem_nhds
    (by positivity : (0 : ℝ) < η * (m / 2))))
  refine ⟨max (max T T₃) T₄, fun t ht θ hθ => ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht3 : T₃ ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have ht4 : T₄ ≤ t := (le_max_right _ _).trans ht
  -- `‖W‖ ≥ 3m/4`
  have hW : 3 * m / 4 ≤ ‖W (y θ) t‖ := by
    have h1 := H3 θ hθ t ht3
    have h2 : m / (4 * R) * R = m / 4 := by field_simp
    have h3 : ‖Z θ‖ ≤ ‖W (y θ) t‖ + ‖Z θ - W (y θ) t‖ := by
      have := norm_add_le (W (y θ) t) (Z θ - W (y θ) t)
      rwa [add_sub_cancel] at this
    linarith [hmZ θ hθ]
  -- `e ≤ η m / 2`
  have he : e (y θ) t ≤ η * (m / 2) := by
    have h1 := He θ hθ t (hT1.trans htT)
    have h2 := H4 t ht4
    have e2 : -(vE / 4) * t = -(vE / 4 * t) := by ring
    rw [e2] at h1
    linarith
  rw [norm_W] at hW
  unfold e at he
  have hE := Real.exp_pos (vE / 4 * t)
  have hEE : Real.exp (vE / 4 * t) * Real.exp (-(vE / 4) * t) = 1 := by
    rw [← Real.exp_add]
    have : vE / 4 * t + -(vE / 4) * t = 0 := by ring
    rw [this, Real.exp_zero]
  refine ⟨?_, ?_⟩
  · have h3 : Real.exp (vE / 4 * t) * (m / 2 * Real.exp (-(vE / 4) * t)) = m / 2 := by
      calc _ = m / 2 * (Real.exp (vE / 4 * t) * Real.exp (-(vE / 4) * t)) := by ring
        _ = _ := by rw [hEE, mul_one]
    refine le_of_mul_le_mul_left ?_ hE
    rw [h3]
    linarith
  · have h4 : Real.exp (vE / 4 * t) * |el (y θ) t| ≤
        Real.exp (vE / 4 * t) * (η * ‖zb (y θ) t‖) := by
      have : η * (m / 2) ≤ η * (Real.exp (vE / 4 * t) * ‖zb (y θ) t‖) :=
        mul_le_mul_of_nonneg_left (by linarith) hη.le
      nlinarith
    exact le_of_mul_le_mul_left h4 hE

omit [TopologicalSpace Θ] in
/-- **Uniform tail entry from a box at `E⁺`.** If every member has a `FutureEnd` at the common
time `τE` in a box at `E⁺` with the same constants, then every member is in the `r` ball of the
adapted coordinates after one common time: the contraction of `Box.Ψuniq` is uniform,
`‖frame (y θ (τ + τE) - E⁺)‖ ≤ max 1 L ρ exp (-(b - ℓ - ℓ L) τ)`. -/
theorem future_ball_unif {ℓ L ρ : ℝ} {Φ : EulerFrame.E2 → EulerFrame.E4}
    {Ψ : EulerFrame.E4 → EulerFrame.E2}
    (hbox : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      vE (vE / 4) ℓ L ρ Φ Ψ)
    {τE : ℝ} {B₀ : Θ → EulerFrame.E4 →L[ℝ] EulerFrame.E2}
    (hF : ∀ θ ∈ K, ConnectingData.FutureEnd fieldVec (y θ) Eplus.toVec EulerFrame.frame (vE / 4) ℓ ρ L Ψ τE
      (B₀ θ)) :
    ∀ r > 0, ∃ T ≥ (0 : ℝ), ∀ θ ∈ K, ∀ t ≥ T, EulerFrame.frame (y θ t - Eplus.toVec) ∈
      closedBall (0 : EulerFrame.E2 × EulerFrame.E4) r := by
  intro r hr
  have hc : 0 < vE / 4 - ℓ - ℓ * L := by linarith [hbox.hLs2]
  have hρ := hbox.hρ
  have hL := hbox.hL
  obtain ⟨M, hM⟩ : ∃ M, M = max 1 L * ρ := ⟨_, rfl⟩
  have hdec : Tendsto (fun τ : ℝ => M * Real.exp (-((vE / 4 - ℓ - ℓ * L) * τ))) atTop
      (𝓝 (M * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).const_mul M
  rw [mul_zero] at hdec
  obtain ⟨τ₀, hτ₀⟩ := ((hdec.eventually (ge_mem_nhds hr)).and
    (eventually_ge_atTop (0 : ℝ))).exists
  refine ⟨max 0 (τE + τ₀), le_max_left _ _, fun θ hθ t ht => ?_⟩
  have htτ : τ₀ ≤ t - τE := by linarith [le_max_right 0 (τE + τ₀)]
  have hτ0 : 0 ≤ t - τE := hτ₀.2.trans htτ
  have o := (hF θ hθ).orbit
  have hs0 : ‖(EulerFrame.frame (y θ (0 + τE) - Eplus.toVec)).2‖ + ℓ * ρ / (vE / 4) ≤ ρ := by
    rw [zero_add]; exact (hF θ hθ).strict.le
  obtain ⟨-, hu, hs⟩ := hbox.Ψuniq _ _ o hs0
  have hs0' : ‖(EulerFrame.frame (y θ (0 + τE) - Eplus.toVec)).2‖ ≤ ρ := by
    have : 0 ≤ ℓ * ρ / (vE / 4) := by
      have := vE_pos
      exact div_nonneg (mul_nonneg hbox.hℓ.le hρ.le) (by positivity)
    linarith
  have h1 := hs (t - τE) hτ0
  have h2 := hu (t - τE) hτ0
  have e1 : t - τE + τE = t := by ring
  simp only [e1] at h1 h2
  have hexp : Real.exp (-(vE / 4 - ℓ - ℓ * L) * (t - τE)) ≤
      Real.exp (-((vE / 4 - ℓ - ℓ * L) * τ₀)) := by
    rw [Real.exp_le_exp]
    nlinarith
  have hE0 := (Real.exp_pos (-(vE / 4 - ℓ - ℓ * L) * (t - τE))).le
  have hsn : ‖(EulerFrame.frame (y θ t - Eplus.toVec)).2‖ ≤
      ρ * Real.exp (-((vE / 4 - ℓ - ℓ * L) * τ₀)) := by
    calc _ ≤ _ := h1
      _ ≤ ρ * Real.exp (-(vE / 4 - ℓ - ℓ * L) * (t - τE)) :=
          mul_le_mul_of_nonneg_right hs0' hE0
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp hρ.le
  have hfin : M * Real.exp (-((vE / 4 - ℓ - ℓ * L) * τ₀)) ≤ r := hτ₀.1
  have hE1 := (Real.exp_pos (-((vE / 4 - ℓ - ℓ * L) * τ₀))).le
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  refine max_le ?_ ?_
  · calc _ ≤ L * ‖(EulerFrame.frame (y θ t - Eplus.toVec)).2‖ := h2
      _ ≤ L * (ρ * Real.exp (-((vE / 4 - ℓ - ℓ * L) * τ₀))) :=
          mul_le_mul_of_nonneg_left hsn hL.le
      _ ≤ M * Real.exp (-((vE / 4 - ℓ - ℓ * L) * τ₀)) := by
          rw [hM]
          have := le_max_right 1 L
          nlinarith [mul_nonneg hρ.le hE1]
      _ ≤ r := hfin
  · calc _ ≤ ρ * Real.exp (-((vE / 4 - ℓ - ℓ * L) * τ₀)) := hsn
      _ ≤ M * Real.exp (-((vE / 4 - ℓ - ℓ * L) * τ₀)) := by
          rw [hM]
          have := le_max_left 1 L
          nlinarith [mul_nonneg hρ.le hE1]
      _ ≤ r := hfin

/-- **The slow bending of a window of connecting orbits, at one time.** For connecting orbits
`q θ`, `θ ∈ [θ₀, θ₁]`, all with `SlowApproach`, continuous in `θ` at each time, with a `FutureEnd`
at a common time in one box at `E⁺`: there are `m > 0` and, for every `η > 0`, a time `T` such
that for all `τ ≥ T` and all `θ`: `(m/2) exp (-(v_E/4) τ) ≤ ‖bendP (q θ τ)‖` and
`|(q θ τ).ell| ≤ η ‖bendP (q θ τ)‖`. -/
theorem window_slow_bending {θ₀ θ₁ : ℝ} {q : ℝ → ℝ → State} {ψ : ℝ → ℝ → ℝ} {Δ : ℝ → ℝ}
    (hq : ∀ θ ∈ Icc θ₀ θ₁, IsConnecting (q θ) (ψ θ) (Δ θ))
    (hslow : ∀ θ ∈ Icc θ₀ θ₁, SlowApproach (q θ))
    (hc : ∀ t, ContinuousOn (fun θ => (q θ t).toVec) (Icc θ₀ θ₁))
    {ℓ L ρ : ℝ} {Φ : EulerFrame.E2 → EulerFrame.E4} {Ψ : EulerFrame.E4 → EulerFrame.E2}
    (hbox : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      vE (vE / 4) ℓ L ρ Φ Ψ)
    {τE : ℝ} {B₀ : ℝ → EulerFrame.E4 →L[ℝ] EulerFrame.E2}
    (hF : ∀ θ ∈ Icc θ₀ θ₁, ConnectingData.FutureEnd fieldVec (fun t => (q θ t).toVec) Eplus.toVec
      EulerFrame.frame (vE / 4) ℓ ρ L Ψ τE (B₀ θ)) :
    ∃ m > (0 : ℝ), ∀ η > (0 : ℝ), ∃ T : ℝ, ∀ τ ≥ T, ∀ θ ∈ Icc θ₀ θ₁,
      m / 2 * Real.exp (-(vE / 4) * τ) ≤ ‖bendP (q θ τ)‖ ∧
      |(q θ τ).ell| ≤ η * ‖bendP (q θ τ)‖ := by
  have hy : ∀ θ ∈ Icc θ₀ θ₁, ∀ t ≥ 0, HasDerivAt (fun t => (q θ t).toVec)
      (fieldVec ((fun t => (q θ t).toVec) t)) t :=
    fun θ hθ t _ => (hq θ hθ).sol.hasDerivAt_toVec t
  have hlim : ∀ θ ∈ Icc θ₀ θ₁, Tendsto (fun t => (q θ t).toVec) atTop (𝓝 Eplus.toVec) :=
    fun θ hθ => OrbitsInBalls.tendsto_toVec (hq θ hθ).right
  obtain ⟨m, hm, H⟩ := uniform_slow_bending (y := fun θ t => (q θ t).toVec) isCompact_Icc hy hlim
    (future_ball_unif hbox hF) hc (fun θ hθ Z hZ hZ0 => by
      subst hZ0
      exact hslow θ hθ (fast_decay_of_limit_zero (hy θ hθ) (hlim θ hθ) hZ))
  refine ⟨m, hm, fun η hη => ?_⟩
  obtain ⟨T, HT⟩ := H η hη
  refine ⟨T, fun τ hτ θ hθ => ?_⟩
  have h := HT τ hτ θ hθ
  simp only [zb, el, State.ofVec_toVec] at h
  exact h

/-- **One common time with the constants of `ChainFamily.WindowFamily`** (`bend_lower`,
`ell_le`): for every `T₀` there is a time `τ ≥ T₀` and `cz > 0` with `cz ≤ ‖bendP (q θ τ)‖` and
`|(q θ τ).ell| ≤ ‖bendP (q θ τ)‖ / 2` for all `θ` of the window; in fact every `τ ≥ T` works. -/
theorem window_common_time {θ₀ θ₁ : ℝ} {q : ℝ → ℝ → State} {ψ : ℝ → ℝ → ℝ} {Δ : ℝ → ℝ}
    (hq : ∀ θ ∈ Icc θ₀ θ₁, IsConnecting (q θ) (ψ θ) (Δ θ))
    (hslow : ∀ θ ∈ Icc θ₀ θ₁, SlowApproach (q θ))
    (hc : ∀ t, ContinuousOn (fun θ => (q θ t).toVec) (Icc θ₀ θ₁))
    {ℓ L ρ : ℝ} {Φ : EulerFrame.E2 → EulerFrame.E4} {Ψ : EulerFrame.E4 → EulerFrame.E2}
    (hbox : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      vE (vE / 4) ℓ L ρ Φ Ψ)
    {τE : ℝ} {B₀ : ℝ → EulerFrame.E4 →L[ℝ] EulerFrame.E2}
    (hF : ∀ θ ∈ Icc θ₀ θ₁, ConnectingData.FutureEnd fieldVec (fun t => (q θ t).toVec) Eplus.toVec
      EulerFrame.frame (vE / 4) ℓ ρ L Ψ τE (B₀ θ)) :
    ∃ T : ℝ, ∀ τ ≥ T, ∃ cz > (0 : ℝ), ∀ θ ∈ Icc θ₀ θ₁,
      cz ≤ ‖bendP (q θ τ)‖ ∧ |(q θ τ).ell| ≤ (1 / 2) * ‖bendP (q θ τ)‖ := by
  obtain ⟨m, hm, H⟩ := window_slow_bending hq hslow hc hbox hF
  obtain ⟨T, HT⟩ := H (1 / 2) (by norm_num)
  exact ⟨T, fun τ hτ => ⟨m / 2 * Real.exp (-(vE / 4) * τ), by positivity,
    fun θ hθ => HT τ hτ θ hθ⟩⟩

end

end CollinearScattering.SlowBendingUniform
