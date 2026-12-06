/-
Forward global existence near a hyperbolic reference motion.

Let `(q, p)` be a collision-free Newtonian motion on `[ts, ∞)` whose velocities tend to pairwise
distinct limits `b`. Every state close enough to `(q ts, p ts)` starts a solution of the
truncated system of `CutSystem.lean` (which exists for all time) that never comes closer than the
truncation radius at nonnegative times, so it is a Newtonian motion there; its separations grow
linearly, uniformly in the initial state, and its velocities converge to limits close to `b`.

The proof uses the truncated system (`exists_cutSolution`), the Gronwall comparison of
`OutgoingGeneral.transport_forward` and the free flight bootstrap of
`outgoing_of_free_flight`, in the form for truncated solutions (no global Newtonian solution
is a hypothesis).
-/
import CollinearScattering.OutgoingContinuity
import CollinearScattering.GlobalGluing

open Filter Topology Set

namespace CollinearScattering.ForwardGlobal

open CollinearScattering

set_option maxHeartbeats 1600000 in
/-- **Free flight for truncated solutions.** -/
theorem cut_free_flight {G : ℝ} {m : Fin 3 → ℝ} (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    {rc : ℝ} {X : ℝ → PS 3} (hX : IsCutSolution G m rc X) {s : ℝ} {b : Fin 3 → Pt}
    {g κ R η : ℝ} (hg : 0 < g) (hgb : ∀ i j, i ≠ j → g ≤ ‖b j - b i‖) (hκ : 0 < κ)
    (hκg : 2 * κ ≤ g) (hR : 0 < R) (hrc : rc ≤ κ * R)
    (hpos : ∀ i j, i ≠ j →
      κ * R * ‖b j - b i‖ ≤ (inner ℝ ((X s).1 j - (X s).1 i) (b j - b i) : ℝ))
    (hηg : 8 * η ≤ g) (hvel : ‖(X s).2 - b‖ ≤ η)
    (hd : G * (∑ j, m j) / (κ ^ 2 * R) < η) :
    (∀ σ, s ≤ σ → ∀ i j, i ≠ j → κ * (R + (σ - s)) ≤ ‖(X σ).1 j - (X σ).1 i‖) ∧
    ∃ b' : Fin 3 → Pt, Tendsto (fun t => (X t).2) atTop (𝓝 b') ∧
      ‖b' - (X s).2‖ ≤ G * (∑ j, m j) / (κ ^ 2 * R) := by
  set Q : ℝ → Fin 3 → Pt := fun t => (X t).1 with hQdef
  set P : ℝ → Fin 3 → Pt := fun t => (X t).2 with hPdef
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = G * (∑ j, m j) / κ ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hKdef]
    exact div_nonneg (mul_nonneg hG (Finset.sum_nonneg fun j _ => hm j)) (by positivity)
  have hdK : G * (∑ j, m j) / (κ ^ 2 * R) = K / R := by rw [hKdef, div_div]
  rw [hdK] at hd ⊢
  have hKR : 0 ≤ K / R := div_nonneg hK0 hR.le
  have hQd : ∀ t, HasDerivAt Q (P t) t := fun t => hX.hasDerivAt_fst t
  have hPd : ∀ t, HasDerivAt P (accelCut G m rc (Q t)) t := fun t => hX.hasDerivAt_snd t
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hPd t).continuousAt
  have hsep : ∀ t, (∀ σ ∈ Icc s t, ‖P σ - P s‖ ≤ η) →
      ∀ σ ∈ Icc s t, ∀ i j, i ≠ j → κ * (R + (σ - s)) ≤ ‖Q σ j - Q σ i‖ := by
    intro t hpre σ hσ i j hij
    have hc := hgb i j hij
    have hcpos : 0 < ‖b j - b i‖ := lt_of_lt_of_le hg hc
    have hh : ∀ τ, HasDerivAt (fun τ => (inner ℝ (Q τ j - Q τ i) (b j - b i) : ℝ))
        (inner ℝ (P τ j - P τ i) (b j - b i)) τ := by
      intro τ
      have h1 := (hasDerivAt_pi.1 (hQd τ) j).sub (hasDerivAt_pi.1 (hQd τ) i)
      have h2 := HasDerivAt.inner ℝ h1 (hasDerivAt_const τ (b j - b i))
      simpa using h2
    have hlow : ∀ τ ∈ Icc s σ,
        ‖b j - b i‖ * (g / 2) ≤ (inner ℝ (P τ j - P τ i) (b j - b i) : ℝ) := by
      intro τ hτ
      have hτ' : τ ∈ Icc s t := ⟨hτ.1, le_trans hτ.2 hσ.2⟩
      have hv : ‖P τ - b‖ ≤ 2 * η := by
        have e : P τ - b = (P τ - P s) + (P s - b) := by abel
        rw [e]
        exact le_trans (norm_add_le _ _) (by linarith [hpre τ hτ'])
      exact inner_rel_vel_ge hv hηg hc hg
    have hmono := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc s σ)
      (f := fun τ => (inner ℝ (Q τ j - Q τ i) (b j - b i) : ℝ)) (C := ‖b j - b i‖ * (g / 2))
      (fun τ _ => (hh τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hh τ).differentiableAt.differentiableWithinAt)
      (fun τ hτ => by rw [(hh τ).deriv]; exact hlow τ (interior_subset hτ))
      s (left_mem_Icc.mpr hσ.1) σ (right_mem_Icc.mpr hσ.1) hσ.1
    have hcs : (inner ℝ (Q σ j - Q σ i) (b j - b i) : ℝ) ≤ ‖Q σ j - Q σ i‖ * ‖b j - b i‖ :=
      real_inner_le_norm _ _
    have hp := hpos i j hij
    have h6 : 0 ≤ σ - s := sub_nonneg.mpr hσ.1
    have h7 : κ * (σ - s) * ‖b j - b i‖ ≤ ‖b j - b i‖ * (g / 2) * (σ - s) := by
      have h8 : κ ≤ g / 2 := by linarith
      nlinarith [mul_nonneg h6 hcpos.le]
    have h5 : κ * (R + (σ - s)) * ‖b j - b i‖ ≤ ‖Q σ j - Q σ i‖ * ‖b j - b i‖ := by
      nlinarith
    exact le_of_mul_le_mul_right h5 hcpos
  have hBd : ∀ τ, s ≤ τ → HasDerivAt (fun τ => -(K * (R + (τ - s))⁻¹))
      (K * ((R + (τ - s)) ^ 2)⁻¹) τ := by
    intro τ hτ
    have hne : R + (τ - s) ≠ 0 := by
      have : 0 < R + (τ - s) := by linarith [sub_nonneg.mpr hτ]
      exact this.ne'
    have h1 : HasDerivAt (fun τ : ℝ => R + (τ - s)) 1 τ := by
      simpa using ((hasDerivAt_id τ).sub_const s).const_add R
    have h2 := ((h1.inv hne).const_mul K).neg
    convert h2 using 1
    all_goals try rfl
    field_simp
  have hstep : ∀ t, (∀ σ ∈ Icc s t, ‖P σ - P s‖ ≤ η) → ∀ t₁ ∈ Icc s t, ∀ t₂ ∈ Icc s t,
      t₁ ≤ t₂ → ‖P t₂ - P t₁‖ ≤ K * (R + (t₁ - s))⁻¹ - K * (R + (t₂ - s))⁻¹ := by
    intro t hpre t₁ ht₁ t₂ ht₂ h12
    have hs' := hsep t hpre
    have hb := norm_sub_le_of_norm_deriv_le (f := P) (f' := fun τ => accelCut G m rc (Q τ))
      (B := fun τ => -(K * (R + (τ - s))⁻¹)) (B' := fun τ => K * ((R + (τ - s)) ^ 2)⁻¹) h12
      (fun x _ => hPd x) (fun x hx => hBd x (le_trans ht₁.1 hx.1))
      (fun x hx => by
        have hx' : x ∈ Icc s t := ⟨le_trans ht₁.1 hx.1, le_trans hx.2 ht₂.2⟩
        have hX0 : 0 < R + (x - s) := by linarith [sub_nonneg.mpr hx'.1]
        have hr : 0 < κ * (R + (x - s)) := mul_pos hκ hX0
        have hcut : accelCut G m rc (Q x) = accel G m (Q x) := accelCut_eq fun i j hij =>
          le_trans (le_trans hrc (by nlinarith [sub_nonneg.mpr hx'.1])) (hs' x hx' i j hij)
        have h1 := norm_accel_pi_le hG hm hr (fun i j hij => hs' x hx' i j hij)
        have hκne : κ ≠ 0 := hκ.ne'
        have hXne : R + (x - s) ≠ 0 := hX0.ne'
        have e : G * (∑ j, m j) / (κ * (R + (x - s))) ^ 2 = K * ((R + (x - s)) ^ 2)⁻¹ := by
          rw [hKdef]
          field_simp
        rw [e] at h1
        show ‖accelCut G m rc (Q x)‖ ≤ K * ((R + (x - s)) ^ 2)⁻¹
        rw [hcut]
        exact h1)
    linarith
  have hdrift : ∀ t, s ≤ t → ‖P t - P s‖ ≤ K / R := by
    intro t hst
    refine bootstrap_le (f := fun τ => ‖P τ - P s‖) ((hPc.sub continuous_const).norm) hd
      (by show ‖P s - P s‖ ≤ K / R; rw [sub_self, norm_zero]; exact hKR)
      (fun t' ht' hpre => ?_) t ⟨hst, le_rfl⟩
    show ‖P t' - P s‖ ≤ K / R
    have h1 := hstep t' hpre s ⟨le_rfl, ht'.1⟩ t' ⟨ht'.1, le_rfl⟩ ht'.1
    have h2 : 0 ≤ K * (R + (t' - s))⁻¹ :=
      mul_nonneg hK0 (inv_nonneg.mpr (by linarith [sub_nonneg.mpr ht'.1]))
    rw [sub_self, add_zero] at h1
    rw [div_eq_mul_inv]
    linarith
  have hpre_all : ∀ t, ∀ σ ∈ Icc s t, ‖P σ - P s‖ ≤ η := fun t σ hσ =>
    le_trans (hdrift σ hσ.1) hd.le
  have hcauchy : Cauchy (map P atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨by infer_instance, fun ε hε => ?_⟩
    refine ⟨P '' Ici (s + K / ε), image_mem_map (Ici_mem_atTop _), ?_⟩
    have key : ∀ t₁ t₂, s + K / ε ≤ t₁ → t₁ ≤ t₂ → dist (P t₁) (P t₂) < ε := by
      intro t₁ t₂ h1 h12
      have hs1 : s ≤ t₁ := by linarith [div_nonneg hK0 hε.le]
      have h3 := hstep t₂ (hpre_all t₂) t₁ ⟨hs1, h12⟩ t₂ ⟨le_trans hs1 h12, le_rfl⟩ h12
      have h4 : 0 ≤ K * (R + (t₂ - s))⁻¹ :=
        mul_nonneg hK0 (inv_nonneg.mpr (by linarith))
      have h5 : K * (R + (t₁ - s))⁻¹ < ε := by
        have hpos' : 0 < R + (t₁ - s) := by linarith
        rw [← div_eq_mul_inv, div_lt_iff₀ hpos']
        have h6 : K ≤ ε * (t₁ - s) := by
          have h7 : K / ε ≤ t₁ - s := by linarith
          rw [div_le_iff₀ hε] at h7
          linarith
        nlinarith [mul_pos hε hR]
      rw [dist_comm, dist_eq_norm]
      linarith
    rintro x ⟨t₁, ht₁, rfl⟩ y ⟨t₂, ht₂, rfl⟩
    rcases le_total t₁ t₂ with h | h
    · exact key t₁ t₂ ht₁ h
    · rw [dist_comm]; exact key t₂ t₁ ht₂ h
  obtain ⟨b', hb'⟩ := cauchy_map_iff_exists_tendsto.mp hcauchy
  refine ⟨fun σ hσ => hsep σ (hpre_all σ) σ ⟨hσ, le_rfl⟩, b', hb', ?_⟩
  have hlim : Tendsto (fun t => ‖P t - P s‖) atTop (𝓝 ‖b' - P s‖) :=
    (hb'.sub_const (P s)).norm
  exact le_of_tendsto hlim ((eventually_ge_atTop s).mono fun t ht => hdrift t ht)

/-- A truncated solution that stays farther apart than the truncation radius on an open set of
times is a Newtonian motion there. -/
theorem newtonOn_of_cut {G : ℝ} {m : Fin 3 → ℝ} {rc : ℝ} {X : ℝ → PS 3}
    (hX : IsCutSolution G m rc X) (hrc : 0 ≤ rc) {W : Set ℝ}
    (hW : ∀ u ∈ W, ∀ i j, i ≠ j → rc < ‖(X u).1 j - (X u).1 i‖) :
    GlobalGluing.NewtonOn G m (fun u => (X u).1) (fun u => (X u).2) W := by
  intro u hu
  have hs := hW u hu
  refine ⟨fun i j hij h => ?_, fun i => hasDerivAt_pi.1 (hX.hasDerivAt_fst u) i, fun i => ?_⟩
  · have h' : (X u).1 i = (X u).1 j := h
    have h3 := hs i j hij
    rw [h', sub_self, norm_zero] at h3
    linarith
  · have h3 := hasDerivAt_pi.1 (hX.hasDerivAt_snd u) i
    rwa [accelCut_eq fun i j hij => (hs i j hij).le] at h3

set_option maxHeartbeats 3200000 in
/-- **Forward global existence near a hyperbolic reference.** States close to the reference
state at time `ts` start truncated solutions (time measured from `ts`) that stay farther apart
than the truncation radius at all nonnegative times, separate linearly from the time `s₁` on,
uniformly in the state, and have outgoing velocities within `ε` of `b`. -/
theorem forward_global {G : ℝ} {m : Fin 3 → ℝ} (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    {q p : ℝ → Fin 3 → Pt} {b : Fin 3 → Pt} {ts : ℝ}
    (hfree : ∀ t, ts ≤ t → ∀ i j, i ≠ j → q t i ≠ q t j)
    (hv : ∀ t, ts ≤ t → HasDerivAt q (p t) t)
    (hn : ∀ t, ts ≤ t → HasDerivAt p (accel G m (q t)) t)
    (hout : Tendsto p atTop (𝓝 b)) (hb : ∀ i j, i ≠ j → b i ≠ b j) {ε : ℝ} (hε : 0 < ε) :
    ∃ rc > 0, ∃ δ > 0, ∃ κ > 0, ∃ R > 0, ∃ s₁ ≥ 0, ∀ x : PS 3, ‖x - (q ts, p ts)‖ < δ →
      ∃ X : ℝ → PS 3, X 0 = x ∧ IsCutSolution G m rc X ∧
        (∀ u, 0 ≤ u → ∀ i j, i ≠ j → rc < ‖(X u).1 j - (X u).1 i‖) ∧
        (∀ u, s₁ ≤ u → ∀ i j, i ≠ j → κ * (R + (u - s₁)) ≤ ‖(X u).1 j - (X u).1 i‖) ∧
        ∃ b' : Fin 3 → Pt, Tendsto (fun u => (X u).2) atTop (𝓝 b') ∧ ‖b' - b‖ < ε := by
  -- constants of the free flight
  obtain ⟨g, hg, hgb0⟩ := exists_pos_le_of_finite (ι := Fin 3 × Fin 3) (fun k => k.1 ≠ k.2)
    (fun k => ‖b k.2 - b k.1‖)
    (fun k hk => norm_pos_iff.mpr (sub_ne_zero.mpr (hb k.1 k.2 hk).symm))
  have hgb : ∀ i j, i ≠ j → g ≤ ‖b j - b i‖ := fun i j hij => hgb0 (i, j) hij
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min (g / 8) (ε / 4) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hηdef]; exact lt_min (by positivity) (by positivity)
  have hηg : 8 * η ≤ g := by
    have h := min_le_left (g / 8) (ε / 4)
    rw [← hηdef] at h
    linarith
  have hηε : 4 * η ≤ ε := by
    have h := min_le_right (g / 8) (ε / 4)
    rw [← hηdef] at h
    linarith
  have hκ0 : 0 < g / 4 := by positivity
  have hM0 : 0 ≤ G * ∑ j, m j := mul_nonneg hG (Finset.sum_nonneg fun j _ => hm j)
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = G * (∑ j, m j) / ((g / 4) ^ 2 * η) + 1 := ⟨_, rfl⟩
  have h2 : 0 < (g / 4) ^ 2 * η := by positivity
  have hR0 : 0 < R := by
    have h := div_nonneg hM0 h2.le
    rw [hRdef]
    linarith
  have hd : G * (∑ j, m j) / ((g / 4) ^ 2 * R) < η := by
    have hden : 0 < (g / 4) ^ 2 * R := by positivity
    have h1 : (R - 1) * ((g / 4) ^ 2 * η) = G * ∑ j, m j := by
      rw [hRdef, add_sub_cancel_right, div_mul_cancel₀ _ h2.ne']
    rw [div_lt_iff₀ hden]
    nlinarith [h1, h2]
  -- a time `t₀` from which the reference is aligned with `b`
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hout (η / 2) (by positivity)
  obtain ⟨T₁, hT₁def⟩ : ∃ T₁ : ℝ, T₁ = max T₀ ts := ⟨_, rfl⟩
  have hT₁T : ts ≤ T₁ := by rw [hT₁def]; exact le_max_right _ _
  have hT₁ : ∀ t, T₁ ≤ t → ‖p t - b‖ ≤ η / 2 := fun t ht => by
    have h := hT₀ t (le_trans (by rw [hT₁def]; exact le_max_left _ _) ht)
    rw [dist_eq_norm] at h
    exact h.le
  obtain ⟨t₀, ht₀def⟩ : ∃ t₀ : ℝ, t₀ = T₁ + 2 / g * (2 * ‖q T₁‖ + g / 4 * R + 2) := ⟨_, rfl⟩
  have hX0 : 0 ≤ 2 * ‖q T₁‖ + g / 4 * R + 2 := by positivity
  have ht₀T : T₁ ≤ t₀ := by
    have h : 0 ≤ 2 / g * (2 * ‖q T₁‖ + g / 4 * R + 2) := mul_nonneg (by positivity) hX0
    rw [ht₀def]
    linarith
  have hspan : g / 2 * (t₀ - T₁) = 2 * ‖q T₁‖ + g / 4 * R + 2 := by
    have h1 : t₀ - T₁ = 2 / g * (2 * ‖q T₁‖ + g / 4 * R + 2) := by rw [ht₀def]; ring
    have h3 : g / 2 * (2 / g) = 1 := by field_simp
    rw [h1, ← mul_assoc, h3, one_mul]
  have halign : ∀ i j, i ≠ j →
      (g / 4 * R + 2) * ‖b j - b i‖ ≤ (inner ℝ (q t₀ j - q t₀ i) (b j - b i) : ℝ) := by
    intro i j hij
    have hc := hgb i j hij
    have hcpos : 0 < ‖b j - b i‖ := lt_of_lt_of_le hg hc
    have hh : ∀ τ ∈ Icc T₁ t₀, HasDerivAt
        (fun τ => (inner ℝ (q τ j - q τ i) (b j - b i) : ℝ))
        (inner ℝ (p τ j - p τ i) (b j - b i)) τ := by
      intro τ hτ
      have hτT : ts ≤ τ := le_trans hT₁T hτ.1
      have h1 := (hasDerivAt_pi.1 (hv τ hτT) j).sub (hasDerivAt_pi.1 (hv τ hτT) i)
      have h3 := HasDerivAt.inner ℝ h1 (hasDerivAt_const τ (b j - b i))
      simpa using h3
    have hlow : ∀ τ ∈ Icc T₁ t₀,
        ‖b j - b i‖ * (g / 2) ≤ (inner ℝ (p τ j - p τ i) (b j - b i) : ℝ) := fun τ hτ =>
      inner_rel_vel_ge (le_trans (hT₁ τ hτ.1) (by linarith)) hηg hc hg
    have hmono := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc T₁ t₀)
      (f := fun τ => (inner ℝ (q τ j - q τ i) (b j - b i) : ℝ)) (C := ‖b j - b i‖ * (g / 2))
      (fun τ hτ => (hh τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => (hh τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
      (fun τ hτ => by
        rw [(hh τ (interior_subset hτ)).deriv]
        exact hlow τ (interior_subset hτ))
      T₁ (left_mem_Icc.mpr ht₀T) t₀ (right_mem_Icc.mpr ht₀T) ht₀T
    have h0 : -(‖q T₁ j - q T₁ i‖ * ‖b j - b i‖)
        ≤ (inner ℝ (q T₁ j - q T₁ i) (b j - b i) : ℝ) :=
      neg_le_of_abs_le (abs_real_inner_le_norm _ _)
    have h1 : ‖q T₁ j - q T₁ i‖ ≤ 2 * ‖q T₁‖ := by
      calc ‖q T₁ j - q T₁ i‖ ≤ ‖q T₁ j‖ + ‖q T₁ i‖ := norm_sub_le _ _
        _ ≤ 2 * ‖q T₁‖ := by
          linarith [norm_le_pi_norm (q T₁) j, norm_le_pi_norm (q T₁) i]
    have h3 := mul_le_mul_of_nonneg_right h1 hcpos.le
    have h4 : ‖b j - b i‖ * (g / 2) * (t₀ - T₁)
        = ‖b j - b i‖ * (2 * ‖q T₁‖ + g / 4 * R + 2) := by rw [mul_assoc, hspan]
    nlinarith
  -- the minimal separation of the reference on `[ts, t₀]`
  have htst₀ : ts ≤ t₀ := le_trans hT₁T ht₀T
  have hqc : ∀ i, ContinuousOn (fun t => q t i) (Icc ts t₀) := fun i t ht =>
    (hasDerivAt_pi.1 (hv t ht.1) i).continuousAt.continuousWithinAt
  have hmin : ∀ k : Fin 3 × Fin 3, ∃ r : ℝ, 0 < r ∧
      (k.1 ≠ k.2 → ∀ t ∈ Icc ts t₀, r ≤ ‖q t k.2 - q t k.1‖) := by
    intro k
    by_cases hk : k.1 = k.2
    · exact ⟨1, one_pos, fun h => (h hk).elim⟩
    · have hc : ContinuousOn (fun t => ‖q t k.2 - q t k.1‖) (Icc ts t₀) :=
        ((hqc k.2).sub (hqc k.1)).norm
      obtain ⟨τ, hτ, hτmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr htst₀) hc
      exact ⟨‖q τ k.2 - q τ k.1‖, norm_pos_iff.mpr (sub_ne_zero.mpr
        (hfree τ hτ.1 k.1 k.2 hk).symm),
        fun _ t ht => isMinOn_iff.mp hτmin t ht⟩
  choose rr hrr0 hrr using hmin
  obtain ⟨r0, hr0, hr0le⟩ := exists_pos_le_of_finite (ι := Fin 3 × Fin 3) (fun _ => True) rr
    (fun k _ => hrr0 k)
  have hsepq : ∀ t ∈ Icc ts t₀, ∀ i j, i ≠ j → r0 ≤ ‖q t j - q t i‖ := fun t ht i j hij =>
    le_trans (hr0le (i, j) trivial) (hrr (i, j) hij t ht)
  -- the truncation radius and the Gronwall constants
  obtain ⟨rc, hrcdef⟩ : ∃ rc : ℝ, rc = min (r0 / 4) (g / 4 * R / 2) := ⟨_, rfl⟩
  have hrc0 : 0 < rc := by rw [hrcdef]; exact lt_min (by positivity) (by positivity)
  have hrcr : rc ≤ r0 / 4 := by rw [hrcdef]; exact min_le_left _ _
  have hrcR : rc ≤ g / 4 * R / 2 := by rw [hrcdef]; exact min_le_right _ _
  obtain ⟨T, hTdef⟩ : ∃ T, T = t₀ - ts := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hTdef]; linarith
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = Real.exp (cutK G m rc * T) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hEdef]; exact Real.exp_pos _
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min (r0 / 4) (min 1 (η / 2)) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρdef]; exact lt_min (by positivity) (lt_min one_pos (by positivity))
  have hρr : ρ ≤ r0 / 4 := by rw [hρdef]; exact min_le_left _ _
  have hρ1 : ρ ≤ 1 := by rw [hρdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hρη : ρ ≤ η / 2 := by rw [hρdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨rc, hrc0, ρ / E, div_pos hρ0 hE0, g / 4, hκ0, R, hR0, T, hT0, fun x hx => ?_⟩
  obtain ⟨X, hX0', hX⟩ := exists_cutSolution (n := 3) (G := G) (m := m) hG hm hrc0 x
  -- comparison with the reference on `[0, T]`
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ → PS 3, Y = fun t => (q (ts + t), p (ts + t)) := ⟨_, rfl⟩
  have hY1 : ∀ t, (Y t).1 = q (ts + t) := fun t => by rw [hYdef]
  have hY2 : ∀ t, (Y t).2 = p (ts + t) := fun t => by rw [hYdef]
  have hYd : ∀ t ∈ Icc 0 T, HasDerivAt Y (cutField G m rc (Y t)) t := by
    intro t ht
    have hmem : ts + t ∈ Icc ts t₀ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hq2 : HasDerivAt (fun τ => q (ts + τ)) (p (ts + t)) t :=
      (hv _ hmem.1).comp_const_add ts t
    have hp2 : HasDerivAt (fun τ => p (ts + τ)) (accel G m (q (ts + t))) t :=
      (hn _ hmem.1).comp_const_add ts t
    have hcut : accelCut G m rc (q (ts + t)) = accel G m (q (ts + t)) :=
      accelCut_eq fun i j hij => le_trans (by linarith) (hsepq _ hmem i j hij)
    rw [hYdef]
    show HasDerivAt (fun τ => ((q (ts + τ), p (ts + τ)) : PS 3))
      (p (ts + t), accelCut G m rc (q (ts + t))) t
    rw [hcut]
    exact hq2.prodMk hp2
  have hlip : ∀ _ : ℝ, LipschitzWith ⟨cutK G m rc, (cutK_pos hG hm hrc0).le⟩
      (cutField G m rc) := fun _ =>
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm]
      exact cutField_lipschitz hG hm hrc0 x y
  have h0 : ‖X 0 - Y 0‖ ≤ ρ / E := by
    rw [hX0', hYdef]
    show ‖x - (q (ts + 0), p (ts + 0))‖ ≤ ρ / E
    rw [add_zero]
    exact hx.le
  have hgron : ∀ t ∈ Icc 0 T, ‖X t - Y t‖ ≤ ρ := by
    intro t ht
    have key := dist_le_of_trajectories_ODE (v := fun _ => cutField G m rc) (f := X) (g := Y)
      (a := 0) (b := T) (δ := ρ / E) hlip
      (fun s _ => (hX s).continuousAt.continuousWithinAt)
      (fun s _ => (hX s).hasDerivWithinAt)
      (fun s hs => (hYd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hYd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
      (by rw [dist_eq_norm]; exact h0) t ht
    rw [dist_eq_norm] at key
    have h1 : Real.exp (cutK G m rc * (t - 0)) ≤ E := by
      rw [hEdef]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) (cutK_pos hG hm hrc0).le
    calc ‖X t - Y t‖ ≤ ρ / E * Real.exp (cutK G m rc * (t - 0)) := key
      _ ≤ ρ / E * E := mul_le_mul_of_nonneg_left h1 (div_pos hρ0 hE0).le
      _ = ρ := div_mul_cancel₀ _ hE0.ne'
  have hXq : ∀ t ∈ Icc 0 T, ‖(X t).1 - q (ts + t)‖ ≤ ρ := fun t ht => by
    have h := norm_fst_le (X t - Y t)
    rw [Prod.fst_sub, hY1] at h
    exact le_trans h (hgron t ht)
  have hXp : ∀ t ∈ Icc 0 T, ‖(X t).2 - p (ts + t)‖ ≤ ρ := fun t ht => by
    have h := norm_snd_le (X t - Y t)
    rw [Prod.snd_sub, hY2] at h
    exact le_trans h (hgron t ht)
  have hsepX : ∀ t ∈ Icc 0 T, ∀ i j, i ≠ j → r0 / 2 ≤ ‖(X t).1 j - (X t).1 i‖ := by
    intro t ht i j hij
    have hmem : ts + t ∈ Icc ts t₀ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := hsepq _ hmem i j hij
    have hj : ‖(X t).1 j - q (ts + t) j‖ ≤ ρ :=
      le_trans (norm_le_pi_norm ((X t).1 - q (ts + t)) j) (hXq t ht)
    have hi : ‖(X t).1 i - q (ts + t) i‖ ≤ ρ :=
      le_trans (norm_le_pi_norm ((X t).1 - q (ts + t)) i) (hXq t ht)
    have e : q (ts + t) j - q (ts + t) i = ((X t).1 j - (X t).1 i)
        - (((X t).1 j - q (ts + t) j) - ((X t).1 i - q (ts + t) i)) := by abel
    have h3 : ‖q (ts + t) j - q (ts + t) i‖ ≤ ‖(X t).1 j - (X t).1 i‖
        + (‖(X t).1 j - q (ts + t) j‖ + ‖(X t).1 i - q (ts + t) i‖) := by
      rw [e]
      exact le_trans (norm_sub_le _ _) (add_le_add le_rfl (norm_sub_le _ _))
    linarith
  -- the state at `T` is close to the reference state at `t₀`
  have hTm : T ∈ Icc 0 T := ⟨hT0, le_rfl⟩
  have ht0 : ts + T = t₀ := by rw [hTdef]; ring
  have hQT : ‖(X T).1 - q t₀‖ ≤ 1 := by
    have := hXq T hTm; rw [ht0] at this; linarith
  have hPT : ‖(X T).2 - p t₀‖ ≤ η / 2 := by
    have := hXp T hTm; rw [ht0] at this; linarith
  have hpos : ∀ i j, i ≠ j →
      g / 4 * R * ‖b j - b i‖ ≤ (inner ℝ ((X T).1 j - (X T).1 i) (b j - b i) : ℝ) := by
    intro i j hij
    have hcpos : 0 < ‖b j - b i‖ := lt_of_lt_of_le hg (hgb i j hij)
    have ha := halign i j hij
    have e : (X T).1 j - (X T).1 i =
        (q t₀ j - q t₀ i) + (((X T).1 j - q t₀ j) - ((X T).1 i - q t₀ i)) := by abel
    rw [e, inner_add_left]
    have h3 : -(‖((X T).1 j - q t₀ j) - ((X T).1 i - q t₀ i)‖ * ‖b j - b i‖)
        ≤ (inner ℝ (((X T).1 j - q t₀ j) - ((X T).1 i - q t₀ i)) (b j - b i) : ℝ) :=
      neg_le_of_abs_le (abs_real_inner_le_norm _ _)
    have hj : ‖(X T).1 j - q t₀ j‖ ≤ 1 := le_trans (norm_le_pi_norm ((X T).1 - q t₀) j) hQT
    have hi : ‖(X T).1 i - q t₀ i‖ ≤ 1 := le_trans (norm_le_pi_norm ((X T).1 - q t₀) i) hQT
    have h4 : ‖((X T).1 j - q t₀ j) - ((X T).1 i - q t₀ i)‖ ≤ 2 := by
      calc ‖((X T).1 j - q t₀ j) - ((X T).1 i - q t₀ i)‖
          ≤ ‖(X T).1 j - q t₀ j‖ + ‖(X T).1 i - q t₀ i‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith
    have h5 := mul_le_mul_of_nonneg_right h4 hcpos.le
    nlinarith
  have hvel' : ‖(X T).2 - b‖ ≤ η := by
    have e : (X T).2 - b = ((X T).2 - p t₀) + (p t₀ - b) := by abel
    rw [e]
    exact le_trans (norm_add_le _ _) (by linarith [hT₁ t₀ ht₀T])
  obtain ⟨hsepF, b', hb', hbd⟩ := cut_free_flight hG hm hX hg hgb hκ0 (by linarith) hR0
    (by linarith) hpos hηg hvel' hd
  refine ⟨X, hX0', hX, fun u hu i j hij => ?_, hsepF, b', hb', ?_⟩
  · rcases le_total u T with h | h
    · have := hsepX u ⟨hu, h⟩ i j hij
      linarith
    · have := hsepF u h i j hij
      have h1 : g / 4 * R ≤ g / 4 * (R + (u - T)) := by
        have : 0 ≤ u - T := by linarith
        nlinarith
      linarith
  · have e : b' - b = (b' - (X T).2) + ((X T).2 - b) := by abel
    rw [e]
    calc ‖(b' - (X T).2) + ((X T).2 - b)‖ ≤ ‖b' - (X T).2‖ + ‖(X T).2 - b‖ := norm_add_le _ _
      _ < ε := by linarith

end CollinearScattering.ForwardGlobal
