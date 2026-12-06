import CollinearScattering.ShadowingSplit
import CollinearScattering.Dependence
import CollinearScattering.Symmetry

/-!
# Continuity of the outgoing velocities at a hyperbolic ejection orbit

This file proves the proposition `OutgoingContinuity` of `ShadowingSplit.lean`, for every
`G ≥ 0` and nonnegative masses. It is one of the two parts of the special-paths input (input III,
`ShadowingOneSided`); the other part is `BeamAccumulation`, and
`shadowingOneSided_of_beamAccumulation` derives input III from it.

The argument is the free-flight estimate. Let `b` be velocities with pairwise distances at least
`g`. If at some time `s` a solution has velocities within `η ≤ g/8` of `b` and every relative
position has a component at least `κ R` along the corresponding relative velocity `b_j - b_i`,
with `R` large, then (`outgoing_of_free_flight`):

* as long as the velocities have moved by at most `η`, the bodies separate at least like
  `κ (R + (t - s))`, so the forces are at most `G M / (κ (R + (t - s)))²`;
* hence the velocities move by at most `G M / (κ² R) < η` in all, which closes the argument by
  continuity (`bootstrap_le`);
* the velocities converge, and the limit is within `G M / (κ² R)` of the velocities at time `s`.

Along a hyperbolic ejection the hypotheses hold at a late time with a margin, because the
velocities converge to `b` and the positions then grow along `b_j - b_i`; a solution close to the
ejection at that time inherits them (`outgoingContinuity`).
-/

namespace CollinearScattering

open Filter Topology Set

/-- **Continuity bootstrap.** If `f a ≤ m < M` and, at every `t` of `[a, b]`, the bound `f ≤ M`
on `[a, t]` implies `f t ≤ m`, then `f ≤ m` on `[a, b]`. -/
lemma bootstrap_le {f : ℝ → ℝ} (hf : Continuous f) {a b m M : ℝ} (hmM : m < M) (ha : f a ≤ m)
    (hstep : ∀ t ∈ Icc a b, (∀ σ ∈ Icc a t, f σ ≤ M) → f t ≤ m) :
    ∀ t ∈ Icc a b, f t ≤ m := by
  have hsub : Icc a b ⊆ {t | ∀ σ ∈ Icc a t, f σ ≤ m} := by
    apply IsClosed.Icc_subset_of_forall_exists_gt
    · apply IsSeqClosed.isClosed
      intro u t hu hut
      have htab : t ∈ Icc a b :=
        isClosed_Icc.mem_of_tendsto hut (Eventually.of_forall fun n => (hu n).2)
      refine ⟨fun σ hσ => ?_, htab⟩
      rcases lt_or_eq_of_le hσ.2 with hlt | heq
      · have hev : ∀ᶠ n in atTop, σ < u n := hut.eventually (lt_mem_nhds hlt)
        obtain ⟨n, hn⟩ := hev.exists
        exact (hu n).1 σ ⟨hσ.1, hn.le⟩
      · rw [heq]
        have hlim : Tendsto (fun n => f (u n)) atTop (𝓝 (f t)) := (hf.tendsto t).comp hut
        exact le_of_tendsto' hlim (fun n => (hu n).1 (u n) ⟨(hu n).2.1, le_rfl⟩)
    · intro σ hσ
      have e : σ = a := le_antisymm hσ.2 hσ.1
      rw [e]; exact ha
    · intro x hx y hy
      obtain ⟨hxS, hxab⟩ := hx
      have hfx : f x < M := lt_of_le_of_lt (hxS x ⟨hxab.1, le_rfl⟩) hmM
      have hnb : ∀ᶠ z in 𝓝 x, f z < M := (hf.tendsto x).eventually (gt_mem_nhds hfx)
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hnb
      have hxz : x < min (min y b) (x + ε / 2) := lt_min (lt_min hy hxab.2) (by linarith)
      have hzy : min (min y b) (x + ε / 2) ≤ y := le_trans (min_le_left _ _) (min_le_left _ _)
      have hzb : min (min y b) (x + ε / 2) ≤ b := le_trans (min_le_left _ _) (min_le_right _ _)
      have hzε : min (min y b) (x + ε / 2) ≤ x + ε / 2 := min_le_right _ _
      refine ⟨min (min y b) (x + ε / 2), ?_, hxz, hzy⟩
      intro σ hσ
      rcases le_or_gt σ x with h1 | h1
      · exact hxS σ ⟨hσ.1, h1⟩
      · apply hstep σ ⟨hσ.1, le_trans hσ.2 hzb⟩
        intro τ hτ
        rcases le_or_gt τ x with h2 | h2
        · exact le_trans (hxS τ ⟨hτ.1, h2⟩) hmM.le
        · have hd : dist τ x < ε := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h2)]
            linarith [hτ.2, hσ.2]
          exact (hball hd).le
  intro t ht
  exact hsub ht t ⟨ht.1, le_rfl⟩

variable {n : ℕ}

/-- If all velocities are within `2 η` of `b`, `8 η ≤ g` and `|b_j - b_i| ≥ g`, the relative
velocity of `i`, `j` has a component at least `g / 2` along `b_j - b_i`. -/
lemma inner_rel_vel_ge {x b : Fin n → Pt} {g η : ℝ} (hx : ‖x - b‖ ≤ 2 * η) (hηg : 8 * η ≤ g)
    {i j : Fin n} (hc : g ≤ ‖b j - b i‖) (hg : 0 < g) :
    ‖b j - b i‖ * (g / 2) ≤ (inner ℝ (x j - x i) (b j - b i) : ℝ) := by
  have hcpos : 0 < ‖b j - b i‖ := lt_of_lt_of_le hg hc
  have hj : ‖x j - b j‖ ≤ 2 * η := le_trans (norm_le_pi_norm (x - b) j) hx
  have hi : ‖x i - b i‖ ≤ 2 * η := le_trans (norm_le_pi_norm (x - b) i) hx
  have e : x j - x i = (b j - b i) + ((x j - b j) - (x i - b i)) := by abel
  rw [e, inner_add_left, real_inner_self_eq_norm_sq]
  have h3 : -(‖(x j - b j) - (x i - b i)‖ * ‖b j - b i‖)
      ≤ (inner ℝ ((x j - b j) - (x i - b i)) (b j - b i) : ℝ) :=
    neg_le_of_abs_le (abs_real_inner_le_norm _ _)
  have h4 : ‖(x j - b j) - (x i - b i)‖ ≤ 4 * η := by
    calc ‖(x j - b j) - (x i - b i)‖ ≤ ‖x j - b j‖ + ‖x i - b i‖ := norm_sub_le _ _
      _ ≤ 4 * η := by linarith
  have h5 := mul_le_mul_of_nonneg_right h4 hcpos.le
  have h6 := mul_le_mul_of_nonneg_right hc hcpos.le
  have h7 := mul_le_mul_of_nonneg_right hηg hcpos.le
  nlinarith

/-- **Free flight.** See the header. -/
theorem outgoing_of_free_flight {G : ℝ} {m : Fin n → ℝ} (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    {Q P : ℝ → Fin n → Pt} (hsol : IsSolution G m Q P) {s : ℝ} {b : Fin n → Pt}
    {g κ R η : ℝ} (hg : 0 < g) (hgb : ∀ i j, i ≠ j → g ≤ ‖b j - b i‖) (hκ : 0 < κ)
    (hκg : 2 * κ ≤ g) (hR : 0 < R)
    (hpos : ∀ i j, i ≠ j → κ * R * ‖b j - b i‖ ≤ (inner ℝ (Q s j - Q s i) (b j - b i) : ℝ))
    (hηg : 8 * η ≤ g) (hvel : ‖P s - b‖ ≤ η)
    (hd : G * (∑ j, m j) / (κ ^ 2 * R) < η) :
    ∃ b' : Fin n → Pt, (∀ i, Tendsto (fun t => P t i) atTop (𝓝 (b' i))) ∧
      ‖b' - P s‖ ≤ G * (∑ j, m j) / (κ ^ 2 * R) := by
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = G * (∑ j, m j) / κ ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hKdef]
    exact div_nonneg (mul_nonneg hG (Finset.sum_nonneg fun j _ => hm j)) (by positivity)
  have hdK : G * (∑ j, m j) / (κ ^ 2 * R) = K / R := by rw [hKdef, div_div]
  rw [hdK] at hd ⊢
  have hKR : 0 ≤ K / R := div_nonneg hK0 hR.le
  have hη : 0 < η := lt_of_le_of_lt hKR hd
  have hPd : ∀ t, HasDerivAt P (accel G m (Q t)) t := hsol.hasDerivAt_p
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hPd t).continuousAt
  -- separation as long as the velocities have moved by at most `η`
  have hsep : ∀ t, (∀ σ ∈ Icc s t, ‖P σ - P s‖ ≤ η) →
      ∀ σ ∈ Icc s t, ∀ i j, i ≠ j → κ * (R + (σ - s)) ≤ ‖Q σ j - Q σ i‖ := by
    intro t hpre σ hσ i j hij
    have hc := hgb i j hij
    have hcpos : 0 < ‖b j - b i‖ := lt_of_lt_of_le hg hc
    have hh : ∀ τ, HasDerivAt (fun τ => (inner ℝ (Q τ j - Q τ i) (b j - b i) : ℝ))
        (inner ℝ (P τ j - P τ i) (b j - b i)) τ := by
      intro τ
      have h1 := (hsol.velocity τ j).sub (hsol.velocity τ i)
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
  -- a primitive of the force bound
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
  -- the velocities between two times, under the same assumption
  have hstep : ∀ t, (∀ σ ∈ Icc s t, ‖P σ - P s‖ ≤ η) → ∀ t₁ ∈ Icc s t, ∀ t₂ ∈ Icc s t,
      t₁ ≤ t₂ → ‖P t₂ - P t₁‖ ≤ K * (R + (t₁ - s))⁻¹ - K * (R + (t₂ - s))⁻¹ := by
    intro t hpre t₁ ht₁ t₂ ht₂ h12
    have hs' := hsep t hpre
    have hb := norm_sub_le_of_norm_deriv_le (f := P) (f' := fun τ => accel G m (Q τ))
      (B := fun τ => -(K * (R + (τ - s))⁻¹)) (B' := fun τ => K * ((R + (τ - s)) ^ 2)⁻¹) h12
      (fun x _ => hPd x) (fun x hx => hBd x (le_trans ht₁.1 hx.1))
      (fun x hx => by
        have hx' : x ∈ Icc s t := ⟨le_trans ht₁.1 hx.1, le_trans hx.2 ht₂.2⟩
        have hX : 0 < R + (x - s) := by linarith [sub_nonneg.mpr hx'.1]
        have hr : 0 < κ * (R + (x - s)) := mul_pos hκ hX
        have h1 := norm_accel_pi_le hG hm hr (fun i j hij => hs' x hx' i j hij)
        have hκne : κ ≠ 0 := hκ.ne'
        have hXne : R + (x - s) ≠ 0 := hX.ne'
        have e : G * (∑ j, m j) / (κ * (R + (x - s))) ^ 2 = K * ((R + (x - s)) ^ 2)⁻¹ := by
          rw [hKdef]
          field_simp
        rw [e] at h1
        exact h1)
    linarith
  -- the bootstrap: the velocities never move by more than `K / R`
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
  -- the velocities converge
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
  refine ⟨b', fun i => (tendsto_pi_nhds.mp hb') i, ?_⟩
  have hlim : Tendsto (fun t => ‖P t - P s‖) atTop (𝓝 ‖b' - P s‖) :=
    (hb'.sub_const (P s)).norm
  exact le_of_tendsto hlim ((eventually_ge_atTop s).mono fun t ht => hdrift t ht)

set_option maxHeartbeats 1600000 in
/-- **The outgoing velocities are continuous at hyperbolic ejection orbits.** -/
theorem outgoingContinuity {G : ℝ} {m : Fin 3 → ℝ} (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) :
    OutgoingContinuity G m := by
  unfold OutgoingContinuity
  intro q p L b hej hb ε hε
  obtain ⟨g, hg, hgb0⟩ := exists_pos_le_of_finite (ι := Fin 3 × Fin 3) (fun k => k.1 ≠ k.2)
    (fun k => ‖b k.2 - b k.1‖)
    (fun k hk => norm_pos_iff.mpr (sub_ne_zero.mpr (hb k.1 k.2 hk).symm))
  have hgb : ∀ i j, i ≠ j → g ≤ ‖b j - b i‖ := fun i j hij => hgb0 (i, j) hij
  have hgne : g ≠ 0 := hg.ne'
  -- the tolerance for the velocities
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
  -- the scale of the separations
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
  -- a time after which the velocities of the ejection are within `η / 2` of `b`
  have hp_lim : Tendsto p atTop (𝓝 b) := tendsto_pi_nhds.mpr hej.outgoing
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hp_lim (η / 2) (by positivity)
  obtain ⟨T₁, hT₁def⟩ : ∃ T₁ : ℝ, T₁ = max T₀ 1 := ⟨_, rfl⟩
  have hT₁pos : 0 < T₁ := by rw [hT₁def]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  have hT₁ : ∀ t, T₁ ≤ t → ‖p t - b‖ ≤ η / 2 := fun t ht => by
    have h := hT₀ t (le_trans (by rw [hT₁def]; exact le_max_left _ _) ht)
    rw [dist_eq_norm] at h
    exact h.le
  -- a later time at which the relative positions are well aligned with `b_j - b_i`
  obtain ⟨t₀, ht₀def⟩ : ∃ t₀ : ℝ, t₀ = T₁ + 2 / g * (2 * ‖q T₁‖ + g / 4 * R + 2) := ⟨_, rfl⟩
  have hX0 : 0 ≤ 2 * ‖q T₁‖ + g / 4 * R + 2 := by positivity
  have ht₀T : T₁ ≤ t₀ := by
    have h : 0 ≤ 2 / g * (2 * ‖q T₁‖ + g / 4 * R + 2) := mul_nonneg (by positivity) hX0
    rw [ht₀def]
    linarith
  have ht₀pos : 0 < t₀ := lt_of_lt_of_le hT₁pos ht₀T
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
      have hτpos : 0 < τ := lt_of_lt_of_le hT₁pos hτ.1
      have h1 := (hej.velocity τ hτpos j).sub (hej.velocity τ hτpos i)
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
  -- every solution close to the ejection at time `t₀` is in free flight
  refine ⟨t₀, ht₀pos, min 1 (η / 2), lt_min one_pos (by positivity), ?_⟩
  intro Q P s hsol hQ hP
  have hδ1 : ‖Q s - q t₀‖ < 1 := lt_of_lt_of_le hQ (min_le_left _ _)
  have hδ2 : ‖P s - p t₀‖ < η / 2 := lt_of_lt_of_le hP (min_le_right _ _)
  have hpos : ∀ i j, i ≠ j →
      g / 4 * R * ‖b j - b i‖ ≤ (inner ℝ (Q s j - Q s i) (b j - b i) : ℝ) := by
    intro i j hij
    have hcpos : 0 < ‖b j - b i‖ := lt_of_lt_of_le hg (hgb i j hij)
    have ha := halign i j hij
    have e : Q s j - Q s i = (q t₀ j - q t₀ i) + ((Q s j - q t₀ j) - (Q s i - q t₀ i)) := by
      abel
    rw [e, inner_add_left]
    have h3 : -(‖(Q s j - q t₀ j) - (Q s i - q t₀ i)‖ * ‖b j - b i‖)
        ≤ (inner ℝ ((Q s j - q t₀ j) - (Q s i - q t₀ i)) (b j - b i) : ℝ) :=
      neg_le_of_abs_le (abs_real_inner_le_norm _ _)
    have hj : ‖Q s j - q t₀ j‖ ≤ 1 := le_trans (norm_le_pi_norm (Q s - q t₀) j) hδ1.le
    have hi : ‖Q s i - q t₀ i‖ ≤ 1 := le_trans (norm_le_pi_norm (Q s - q t₀) i) hδ1.le
    have h4 : ‖(Q s j - q t₀ j) - (Q s i - q t₀ i)‖ ≤ 2 := by
      calc ‖(Q s j - q t₀ j) - (Q s i - q t₀ i)‖
          ≤ ‖Q s j - q t₀ j‖ + ‖Q s i - q t₀ i‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith
    have h5 := mul_le_mul_of_nonneg_right h4 hcpos.le
    nlinarith
  have hvel : ‖P s - b‖ ≤ η := by
    have e : P s - b = (P s - p t₀) + (p t₀ - b) := by abel
    rw [e]
    exact le_trans (norm_add_le _ _) (by linarith [hT₁ t₀ ht₀T])
  obtain ⟨b', hb', hbd⟩ := outgoing_of_free_flight hG hm hsol hg hgb hκ0 (by linarith) hR0 hpos
    hηg hvel hd
  refine ⟨b', hb', ?_⟩
  have e : b' - b = (b' - P s) + (P s - b) := by abel
  rw [e]
  calc ‖(b' - P s) + (P s - b)‖ ≤ ‖b' - P s‖ + ‖P s - b‖ := norm_add_le _ _
    _ < ε := by linarith

/-- **Input III from accumulation of the beam in phase space alone.** -/
theorem shadowingOneSided_of_beamAccumulation {G : ℝ} {m : Fin 3 → ℝ} {a : Fin 3 → Pt}
    (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hacc : BeamAccumulation G m a) :
    ShadowingOneSided G m a :=
  shadowingOneSided_of_accumulation hacc (outgoingContinuity hG hm)

end CollinearScattering
