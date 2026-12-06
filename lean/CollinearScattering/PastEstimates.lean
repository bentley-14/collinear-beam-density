/-
Estimates on the past half-line.
* `past_diff`: two half-line solutions with the same incoming velocities: the velocities at
  time 0 differ by at most `2 lipK β / R`, with `β` the distance of the configurations at 0.
* `past_angular`: the angular momentum of a pair at time 0 is `u ⟨perp r₀, e⟩` up to
  `O(1/S) + O(1/T)`, where `S` is the scale of the pair and `T` the distance of the third body.
-/
import CollinearScattering.Encounter2
import CollinearScattering.Dependence

open Filter Topology Set
open scoped BoundedContinuousFunction

namespace CollinearScattering

section Decay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_le_of_deriv_decay_past {W w : ℝ → E} {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R)
    (hW : ∀ t, t ≤ 0 → HasDerivAt W (w t) t)
    (hw : ∀ t, t ≤ 0 → ‖w t‖ ≤ c * ((R + |t|) ^ 2)⁻¹)
    (hlim : Tendsto W atBot (𝓝 0)) {t : ℝ} (ht : t ≤ 0) : ‖W t‖ ≤ c * R⁻¹ := by
  have hl : Tendsto (fun s => ‖W t - W s‖) atBot (𝓝 ‖W t - 0‖) :=
    (tendsto_const_nhds.sub hlim).norm
  rw [sub_zero] at hl
  refine le_of_tendsto hl ?_
  filter_upwards [eventually_le_atBot t] with s hs
  have key := norm_sub_le_of_norm_deriv_le (f := W) (f' := w)
    (B := fun x => c * (R - x)⁻¹) (B' := fun x => c * ((R - x) ^ 2)⁻¹) hs
    (fun x hx => hW x (hx.2.trans ht))
    (fun x hx => (hasDerivAt_inv_sub (by linarith [hx.2] : R - x ≠ 0)).const_mul _)
    (fun x hx => by
      have := hw x (hx.2.trans ht)
      rwa [abs_of_nonpos (le_trans hx.2 ht), ← sub_eq_add_neg] at this)
  have h1 : 0 ≤ (R - s)⁻¹ := by
    have : 0 < R - s := by linarith
    positivity
  have h2 : (R - t)⁻¹ ≤ R⁻¹ := inv_anti₀ hR (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h1 hc
  have h4 := mul_le_mul_of_nonneg_left h2 hc
  linarith

/-- Mixed decay on the past half-line. -/
theorem norm_le_of_deriv_mixed_past {W w : ℝ → E} {c₁ c₂ S T : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hS : 0 < S) (hT : 0 < T) (hW : ∀ t, t ≤ 0 → HasDerivAt W (w t) t)
    (hw : ∀ t, t ≤ 0 → ‖w t‖ ≤ c₁ * (|t| * ((S + |t|) ^ 3)⁻¹) + c₂ * ((T + |t|) ^ 2)⁻¹)
    (hlim : Tendsto W atBot (𝓝 0)) : ‖W 0‖ ≤ c₁ * (1 / (2 * S)) + c₂ * T⁻¹ := by
  have hl : Tendsto (fun s => ‖W 0 - W s‖) atBot (𝓝 ‖W 0 - 0‖) :=
    (tendsto_const_nhds.sub hlim).norm
  rw [sub_zero] at hl
  refine le_of_tendsto hl ?_
  filter_upwards [eventually_le_atBot 0] with s hs
  have key := norm_sub_le_of_norm_deriv_le (f := W) (f' := w)
    (B := fun y => c₁ * ((S - y)⁻¹ - S / 2 * ((S - y) ^ 2)⁻¹) + c₂ * (T - y)⁻¹)
    (B' := fun x => c₁ * (-x * ((S - x) ^ 3)⁻¹) + c₂ * ((T - x) ^ 2)⁻¹) hs
    (fun x hx => hW x hx.2)
    (fun x hx => ((hasDerivAt_cubic_backward (by linarith [hx.2] : S - x ≠ 0)).const_mul c₁).add
      ((hasDerivAt_inv_sub (by linarith [hx.2] : T - x ≠ 0)).const_mul c₂))
    (fun x hx => by
      have := hw x hx.2
      rwa [abs_of_nonpos hx.2, ← sub_eq_add_neg, ← sub_eq_add_neg] at this)
  have hposs : 0 < S - s := by linarith
  have es : (S - s)⁻¹ - S / 2 * ((S - s) ^ 2)⁻¹ = (S / 2 - s) * ((S - s) ^ 2)⁻¹ := by
    have : S - s ≠ 0 := hposs.ne'
    field_simp; ring
  have e0 : (S - 0)⁻¹ - S / 2 * ((S - 0) ^ 2)⁻¹ = 1 / (2 * S) := by
    have : S ≠ 0 := hS.ne'
    field_simp; ring
  have h1 : 0 ≤ (S / 2 - s) * ((S - s) ^ 2)⁻¹ := by
    have : 0 ≤ S / 2 - s := by linarith
    positivity
  have h2 : 0 ≤ (T - s)⁻¹ := by
    have : 0 < T - s := by linarith
    positivity
  rw [es, e0, sub_zero] at key
  have h3 := mul_nonneg hc₁ h1
  have h4 := mul_nonneg hc₂ h2
  linarith

end Decay

variable {n : ℕ} {G κ R : ℝ} {m : Fin n → ℝ}

/-- **Lipschitz dependence on the past half-line.** -/
theorem past_diff {q p q' p' : ℝ → Fin n → Pt} {a : Fin n → Pt}
    (hq : ∀ t, t ≤ 0 → HasDerivAt q (p t) t) (hp : ∀ t, t ≤ 0 → HasDerivAt p (accel G m (q t)) t)
    (hq' : ∀ t, t ≤ 0 → HasDerivAt q' (p' t) t)
    (hp' : ∀ t, t ≤ 0 → HasDerivAt p' (accel G m (q' t)) t)
    (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 1 ≤ R)
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hsep' : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q' t j - q' t i‖)
    (hlim : Tendsto p atBot (𝓝 a)) (hlim' : Tendsto p' atBot (𝓝 a))
    {Vb : ℝ} (hvb : ∀ t, t ≤ 0 → ‖p t - a‖ ≤ Vb) (hvb' : ∀ t, t ≤ 0 → ‖p' t - a‖ ≤ Vb)
    (hL : 4 * lipK G κ m ≤ R) :
    ‖p 0 - p' 0‖ ≤ 2 * lipK G κ m * ‖q 0 - q' 0‖ / R := by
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
  -- growth of the position difference, given a velocity bound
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
  have h0 := hW 0 le_rfl
  calc ‖p 0 - p' 0‖ ≤ lipK G κ m * M * R⁻¹ := h0
    _ ≤ lipK G κ m * (2 * β) * R⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hM2 hLk
    _ = 2 * lipK G κ m * β / R := by rw [div_eq_mul_inv]; ring

theorem past_ang_alg1 {μ K₁ κ₁ S τ : ℝ} (hκ : κ₁ ≠ 0) (hP : S + τ ≠ 0) :
    μ * (((κ₁ * (S + τ)) ^ 3)⁻¹ * (τ * K₁)) = μ * K₁ / κ₁ ^ 3 * (τ * ((S + τ) ^ 3)⁻¹) := by
  field_simp

theorem past_ang_alg2 {g c₂ κ₃ T τ : ℝ} (hκ : κ₃ ≠ 0) (hP : T + τ ≠ 0) :
    g * (4 * (c₂ * (T + τ)) / (κ₃ * (T + τ)) ^ 3) = g * (4 * c₂ / κ₃ ^ 3) * ((T + τ) ^ 2)⁻¹ := by
  field_simp

set_option maxHeartbeats 1600000 in
/-- **Angular momentum of a pair at the end of the past half-line.** Here `r₀` is the relative
position at time 0, `u` the relative incoming speed and `μ = G (m_α + m_β)`. -/
theorem past_angular {G rc : ℝ} {m : Fin 3 → ℝ} {X : ℝ → PS 3} {α β γ : Fin 3}
    (hX : IsCutSolution G m rc X) (hαβ : α ≠ β) (hβγ : β ≠ γ) (hαγ : α ≠ γ)
    (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) {e : Pt} (he : ‖e‖ = 1) {v : Fin 3 → ℝ}
    {κ₁ κ₃ S T εv c₂ : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₃ : 0 < κ₃) (hS : 0 < S) (hST : S ≤ T)
    (hrc1 : rc ≤ κ₁ * S) (hrc3 : rc ≤ κ₃ * T)
    (hsep : ∀ t, t ≤ 0 → Sep3 (X t).1 (κ₁ * (S + |t|)) (κ₃ * (T + |t|)) α β γ)
    (hv : ∀ t, t ≤ 0 → ‖(X t).2 - beam e v‖ ≤ εv)
    (hlim : ∀ i, Tendsto (fun t => (X t).2 i) atBot (𝓝 (beam e v i)))
    {r₀ : Pt} {u μ : ℝ} (hr₀ : r₀ = relPos X α β 0) (hu : u = v β - v α)
    (hμ : μ = G * (m α + m β))
    (hr0 : ‖r₀‖ ≤ c₂ * S) (hc₂ : |u| + 2 * εv ≤ c₂) :
    |kAng r₀ (relVel X α β 0) - u * (inner ℝ (perp r₀) e : ℝ)|
      ≤ μ * (|u| * |(inner ℝ (perp r₀) e : ℝ)| + 2 * εv * ‖r₀‖) / κ₁ ^ 3 * (1 / (2 * S))
        + ‖r₀‖ * (G * m γ) * (4 * c₂ / κ₃ ^ 3) * T⁻¹ := by
  have hT : 0 < T := lt_of_lt_of_le hS hST
  have hεv0 : 0 ≤ εv := (norm_nonneg _).trans (hv 0 le_rfl)
  have hμ0 : 0 ≤ μ := by rw [hμ]; have := hm α; have := hm β; positivity
  have hc₂0 : 0 ≤ c₂ := le_trans (by positivity) hc₂
  have hGm : 0 ≤ G * m γ := mul_nonneg hG (hm γ)
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = |u| * |(inner ℝ (perp r₀) e : ℝ)| + 2 * εv * ‖r₀‖ := ⟨_, rfl⟩
  rw [← hK₁]
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hD : ∀ t, t ≤ 0 → HasDerivAt
      (fun s => (inner ℝ (perp r₀) (relVel X α β s - u • e) : ℝ))
      (inner ℝ (perp r₀) (-μ • pairKernel (relPos X α β t) + tidal G m (X t).1 α β γ) : ℝ) t := by
    intro t ht
    have ht' : 0 ≤ |t| := abs_nonneg t
    have h1 : rc ≤ κ₁ * (S + |t|) := hrc1.trans (by nlinarith)
    have h2 : rc ≤ κ₃ * (T + |t|) := hrc3.trans (by nlinarith)
    have h := (hasDerivAt_relVel hX hαβ hβγ hαγ h1 h2 (hsep t ht)).sub_const (u • e)
    rw [← hμ] at h
    have h3 := (hasDerivAt_const t (perp r₀)).inner ℝ h
    simpa using h3
  have hDlim : Tendsto (fun s => (inner ℝ (perp r₀) (relVel X α β s - u • e) : ℝ)) atBot (𝓝 0) := by
    have h1 : Tendsto (relVel X α β) atBot (𝓝 (beam e v β - beam e v α)) := (hlim β).sub (hlim α)
    have e1 : beam e v β - beam e v α = u • e := by rw [hu]; unfold beam; rw [sub_smul]
    rw [e1] at h1
    have h2 := Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := perp r₀))
      (h1.sub_const (u • e))
    simpa using h2
  have hw : ∀ t, t ≤ 0 →
      ‖(inner ℝ (perp r₀) (-μ • pairKernel (relPos X α β t) + tidal G m (X t).1 α β γ) : ℝ)‖
        ≤ μ * K₁ / κ₁ ^ 3 * (|t| * ((S + |t|) ^ 3)⁻¹)
          + ‖r₀‖ * (G * m γ) * (4 * c₂ / κ₃ ^ 3) * ((T + |t|) ^ 2)⁻¹ := by
    intro t ht
    have ht' : 0 ≤ |t| := abs_nonneg t
    have hS' : 0 < S + |t| := by linarith
    have hT' : 0 < T + |t| := by linarith
    obtain ⟨hs1, hs2, hs3⟩ := hsep t ht
    obtain ⟨ζ, hζ⟩ : ∃ ζ : Pt, ζ = relPos X α β t - (r₀ + t • (u • e)) := ⟨_, rfl⟩
    have hζn : ‖ζ‖ ≤ 2 * (εv * |t|) := by
      have hdev := past_pos_dev hX hv ht
      have h4 := norm_coord_sub_le ((X t).1 - ((X 0).1 + t • beam e v)) α β
      have e2 : ((X t).1 - ((X 0).1 + t • beam e v)) β - ((X t).1 - ((X 0).1 + t • beam e v)) α
          = ζ := by
        rw [hζ, hr₀, hu]
        simp only [relPos, beam, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, sub_smul, smul_sub]
        abel
      rw [e2] at h4
      linarith
    have hrt : relPos X α β t = r₀ + t • (u • e) + ζ := by rw [hζ]; abel
    have hin : |(inner ℝ (perp r₀) (relPos X α β t) : ℝ)| ≤ |t| * K₁ := by
      rw [hrt, inner_add_right, inner_add_right, inner_perp_self, zero_add, inner_smul_right,
        inner_smul_right]
      have a1 : |t * (u * (inner ℝ (perp r₀) e : ℝ))| = |t| * (|u| * |(inner ℝ (perp r₀) e : ℝ)|) := by
        rw [abs_mul, abs_mul]
      have a2 : |(inner ℝ (perp r₀) ζ : ℝ)| ≤ ‖r₀‖ * (2 * (εv * |t|)) := by
        have := abs_real_inner_le_norm (perp r₀) ζ
        rw [norm_perp] at this
        exact this.trans (mul_le_mul_of_nonneg_left hζn (norm_nonneg _))
      refine (abs_add_le _ _).trans ?_
      rw [a1, hK₁]
      nlinarith
    have hrn : ‖relPos X α β t‖ ≤ c₂ * (S + |t|) := by
      rw [hrt]
      have b1 : ‖t • (u • e)‖ = |t| * |u| := by
        rw [norm_smul, norm_smul, he, Real.norm_eq_abs, Real.norm_eq_abs, mul_one]
      have b2 : ‖r₀ + t • (u • e) + ζ‖ ≤ ‖r₀‖ + ‖t • (u • e)‖ + ‖ζ‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      rw [b1] at b2
      have b3 : |t| * |u| + 2 * (εv * |t|) ≤ c₂ * |t| := by nlinarith
      nlinarith
    rw [Real.norm_eq_abs, inner_add_right]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · -- two-body term
      have e3 : (inner ℝ (perp r₀) (-μ • pairKernel (relPos X α β t)) : ℝ)
          = -μ * ((‖relPos X α β t‖ ^ 3)⁻¹ * (inner ℝ (perp r₀) (relPos X α β t) : ℝ)) := by
        unfold pairKernel
        rw [inner_smul_right, inner_smul_right]
      have hr3 : (‖relPos X α β t‖ ^ 3)⁻¹ ≤ ((κ₁ * (S + |t|)) ^ 3)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hs1 3)
      rw [e3, abs_mul, abs_neg, abs_of_nonneg hμ0, abs_mul,
        abs_of_nonneg (by positivity : (0:ℝ) ≤ (‖relPos X α β t‖ ^ 3)⁻¹),
        ← past_ang_alg1 hκ₁.ne' hS'.ne']
      apply mul_le_mul_of_nonneg_left _ hμ0
      exact mul_le_mul hr3 hin (abs_nonneg _) (by positivity)
    · -- tidal term
      have a := abs_real_inner_le_norm (perp r₀) (tidal G m (X t).1 α β γ)
      rw [norm_perp] at a
      refine a.trans ?_
      have hr : 0 < κ₃ * (T + |t|) := by positivity
      have hk := pairKernel_sub_le hr hs3 hs2
      have e4 : (X t).1 γ - (X t).1 β - ((X t).1 γ - (X t).1 α) = -relPos X α β t := by
        unfold relPos; abel
      rw [e4, norm_neg] at hk
      have hr3 : 0 < (κ₃ * (T + |t|)) ^ 3 := by positivity
      have htid : ‖tidal G m (X t).1 α β γ‖
          ≤ G * m γ * (4 * (c₂ * (T + |t|)) / (κ₃ * (T + |t|)) ^ 3) := by
        unfold tidal
        rw [norm_smul, Real.norm_of_nonneg hGm]
        apply mul_le_mul_of_nonneg_left _ hGm
        refine hk.trans (div_le_div_of_nonneg_right ?_ hr3.le)
        have : c₂ * (S + |t|) ≤ c₂ * (T + |t|) :=
          mul_le_mul_of_nonneg_left (by linarith) hc₂0
        linarith
      rw [past_ang_alg2 hκ₃.ne' hT'.ne'] at htid
      calc ‖r₀‖ * ‖tidal G m (X t).1 α β γ‖
          ≤ ‖r₀‖ * (G * m γ * (4 * c₂ / κ₃ ^ 3) * ((T + |t|) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left htid (norm_nonneg _)
        _ = _ := by ring
  have key := norm_le_of_deriv_mixed_past
    (W := fun s => (inner ℝ (perp r₀) (relVel X α β s - u • e) : ℝ))
    (c₁ := μ * K₁ / κ₁ ^ 3) (c₂ := ‖r₀‖ * (G * m γ) * (4 * c₂ / κ₃ ^ 3))
    (by positivity) (by positivity) hS hT hD hw hDlim
  beta_reduce at key
  rw [Real.norm_eq_abs, inner_sub_right, inner_smul_right] at key
  exact key

end CollinearScattering
