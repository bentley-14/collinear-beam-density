import CollinearScattering.OutgoingContinuity
import CollinearScattering.CutSystem

/-!
# Forward solutions near a hyperbolic ejection orbit

Every state close to a point of a hyperbolic ejection orbit (with pairwise distinct outgoing
velocities) is the initial state of a collision-free solution of Newton's equations for all later
times, and the outgoing velocities of that solution exist and are close to those of the ejection.

* `free_flight_of_cut`: the free-flight estimate of `OutgoingContinuity.lean` for a solution of the
  equation with the kernel truncated inside radius `rc`. If at a time `s` the velocities are
  within `η` of `b` and every relative position has a component at least `κ R` along
  `b_j - b_i`, with `R` large and `rc ≤ κ R`, then for all `t ≥ s` the bodies are separated by at
  least `κ (R + (t - s))` (so the truncation is never active) and the velocities converge.
* `exists_forward_solution_near_ejection_outgoing`: the main statement, with the outgoing
  velocities within a prescribed `ε` of those of the ejection.
* `exists_forward_solution_near_ejection`: the same without the statement on the outgoing
  velocities.

The proof of the main statement follows the solution of the truncated equation through the given
state. On a compact piece `[t₀, T₁]` of the ejection orbit the separations are bounded below, the
orbit is a solution of the truncated equation there, and Grönwall's inequality keeps the truncated
solution close to it, hence separated. At the time `T₁` the ejection is in free flight with a
margin, which the nearby solution inherits, and `free_flight_of_cut` covers all later times.
-/

namespace CollinearScattering

open Filter Topology Set

variable {n : ℕ}

/-- **Free flight for the truncated equation.** See the header. -/
theorem free_flight_of_cut {G rc : ℝ} {m : Fin n → ℝ} (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    {Q P : ℝ → Fin n → Pt} (hQd : ∀ t, HasDerivAt Q (P t) t)
    (hPd : ∀ t, HasDerivAt P (accelCut G m rc (Q t)) t) {s : ℝ} {b : Fin n → Pt}
    {g κ R η : ℝ} (hg : 0 < g) (hgb : ∀ i j, i ≠ j → g ≤ ‖b j - b i‖) (hκ : 0 < κ)
    (hκg : 2 * κ ≤ g) (hR : 0 < R) (hrc : rc ≤ κ * R)
    (hpos : ∀ i j, i ≠ j → κ * R * ‖b j - b i‖ ≤ (inner ℝ (Q s j - Q s i) (b j - b i) : ℝ))
    (hηg : 8 * η ≤ g) (hvel : ‖P s - b‖ ≤ η)
    (hd : G * (∑ j, m j) / (κ ^ 2 * R) < η) :
    (∀ t, s ≤ t → ∀ i j, i ≠ j → κ * (R + (t - s)) ≤ ‖Q t j - Q t i‖) ∧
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
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hPd t).continuousAt
  have hvelc : ∀ t i, HasDerivAt (fun τ => Q τ i) (P t i) t := fun t i =>
    hasDerivAt_pi.1 (hQd t) i
  -- separation as long as the velocities have moved by at most `η`
  have hsep : ∀ t, (∀ σ ∈ Icc s t, ‖P σ - P s‖ ≤ η) →
      ∀ σ ∈ Icc s t, ∀ i j, i ≠ j → κ * (R + (σ - s)) ≤ ‖Q σ j - Q σ i‖ := by
    intro t hpre σ hσ i j hij
    have hc := hgb i j hij
    have hcpos : 0 < ‖b j - b i‖ := lt_of_lt_of_le hg hc
    have hh : ∀ τ, HasDerivAt (fun τ => (inner ℝ (Q τ j - Q τ i) (b j - b i) : ℝ))
        (inner ℝ (P τ j - P τ i) (b j - b i)) τ := by
      intro τ
      have h1 := (hvelc τ j).sub (hvelc τ i)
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
    have hb := norm_sub_le_of_norm_deriv_le (f := P) (f' := fun τ => accelCut G m rc (Q τ))
      (B := fun τ => -(K * (R + (τ - s))⁻¹)) (B' := fun τ => K * ((R + (τ - s)) ^ 2)⁻¹) h12
      (fun x _ => hPd x) (fun x hx => hBd x (le_trans ht₁.1 hx.1))
      (fun x hx => by
        have hx' : x ∈ Icc s t := ⟨le_trans ht₁.1 hx.1, le_trans hx.2 ht₂.2⟩
        have hX : 0 < R + (x - s) := by linarith [sub_nonneg.mpr hx'.1]
        have hr : 0 < κ * (R + (x - s)) := mul_pos hκ hX
        have hrcx : rc ≤ κ * (R + (x - s)) := by
          have h9 : 0 ≤ κ * (x - s) := mul_nonneg hκ.le (sub_nonneg.mpr hx'.1)
          have h10 : κ * (R + (x - s)) = κ * R + κ * (x - s) := by ring
          linarith
        have hcut : accelCut G m rc (Q x) = accel G m (Q x) :=
          accelCut_eq fun i j hij => le_trans hrcx (hs' x hx' i j hij)
        have h1 := norm_accel_pi_le hG hm hr (fun i j hij => hs' x hx' i j hij)
        have hκne : κ ≠ 0 := hκ.ne'
        have hXne : R + (x - s) ≠ 0 := hX.ne'
        have e : G * (∑ j, m j) / (κ * (R + (x - s))) ^ 2 = K * ((R + (x - s)) ^ 2)⁻¹ := by
          rw [hKdef]
          field_simp
        rw [e, ← hcut] at h1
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
  refine ⟨fun t hst i j hij => hsep t (hpre_all t) t ⟨hst, le_rfl⟩ i j hij,
    b', fun i => (tendsto_pi_nhds.mp hb') i, ?_⟩
  have hlim : Tendsto (fun t => ‖P t - P s‖) atTop (𝓝 ‖b' - P s‖) :=
    (hb'.sub_const (P s)).norm
  exact le_of_tendsto hlim ((eventually_ge_atTop s).mono fun t ht => hdrift t ht)

set_option maxHeartbeats 1600000 in
/-- **Forward solutions near a hyperbolic ejection orbit, with their outgoing velocities.** Let
`(q, p)` be a hyperbolic ejection with pairwise distinct outgoing velocities `b`, let `t₀ > 0` and
`ε > 0`. Every state within some `δ > 0` of the state of the ejection at time `t₀` is the state at
time `0` of a collision-free solution of Newton's equations on an interval `(-η, ∞)`, whose
velocities converge as `t → ∞` to a limit within `ε` of `b`. -/
theorem exists_forward_solution_near_ejection_outgoing {G : ℝ} {m : Fin 3 → ℝ} (hG : 0 ≤ G)
    (hm : ∀ j, 0 ≤ m j) {q p : ℝ → Fin 3 → Pt} {L b : Fin 3 → Pt}
    (hej : IsEjection G m q p L b) (hb : ∀ i j, i ≠ j → b i ≠ b j) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ Q₀ P₀ : Fin 3 → Pt, ‖Q₀ - q t₀‖ < δ → ‖P₀ - p t₀‖ < δ →
      ∃ (Q P : ℝ → Fin 3 → Pt) (η : ℝ) (b' : Fin 3 → Pt), 0 < η ∧ Q 0 = Q₀ ∧ P 0 = P₀ ∧
        (∀ t, -η < t → (∀ i j, i ≠ j → Q t i ≠ Q t j) ∧
          (∀ i, HasDerivAt (fun s => Q s i) (P t i) t) ∧
          (∀ i, HasDerivAt (fun s => P s i) (accel G m (Q t) i) t)) ∧
        (∀ i, Tendsto (fun t => P t i) atTop (𝓝 (b' i))) ∧ ‖b' - b‖ < ε := by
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
  -- a time after `t₀` after which the velocities of the ejection are within `η / 2` of `b`
  have hp_lim : Tendsto p atTop (𝓝 b) := tendsto_pi_nhds.mpr hej.outgoing
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hp_lim (η / 2) (by positivity)
  obtain ⟨Ta, hTadef⟩ : ∃ Ta : ℝ, Ta = max T₀ t₀ := ⟨_, rfl⟩
  have hTat : t₀ ≤ Ta := by rw [hTadef]; exact le_max_right _ _
  have hTapos : 0 < Ta := lt_of_lt_of_le ht₀ hTat
  have hTa : ∀ t, Ta ≤ t → ‖p t - b‖ ≤ η / 2 := fun t ht => by
    have h := hT₀ t (le_trans (by rw [hTadef]; exact le_max_left _ _) ht)
    rw [dist_eq_norm] at h
    exact h.le
  -- a later time at which the relative positions are well aligned with `b_j - b_i`
  obtain ⟨T₁, hT₁def⟩ : ∃ T₁ : ℝ, T₁ = Ta + 2 / g * (2 * ‖q Ta‖ + g / 4 * R + 2) := ⟨_, rfl⟩
  have hX0 : 0 ≤ 2 * ‖q Ta‖ + g / 4 * R + 2 := by positivity
  have hT₁a : Ta ≤ T₁ := by
    have h : 0 ≤ 2 / g * (2 * ‖q Ta‖ + g / 4 * R + 2) := mul_nonneg (by positivity) hX0
    rw [hT₁def]
    linarith
  have ht₀T : t₀ ≤ T₁ := le_trans hTat hT₁a
  have hspan : g / 2 * (T₁ - Ta) = 2 * ‖q Ta‖ + g / 4 * R + 2 := by
    have h1 : T₁ - Ta = 2 / g * (2 * ‖q Ta‖ + g / 4 * R + 2) := by rw [hT₁def]; ring
    have h3 : g / 2 * (2 / g) = 1 := by field_simp
    rw [h1, ← mul_assoc, h3, one_mul]
  have halign : ∀ i j, i ≠ j →
      (g / 4 * R + 2) * ‖b j - b i‖ ≤ (inner ℝ (q T₁ j - q T₁ i) (b j - b i) : ℝ) := by
    intro i j hij
    have hc := hgb i j hij
    have hcpos : 0 < ‖b j - b i‖ := lt_of_lt_of_le hg hc
    have hh : ∀ τ ∈ Icc Ta T₁, HasDerivAt
        (fun τ => (inner ℝ (q τ j - q τ i) (b j - b i) : ℝ))
        (inner ℝ (p τ j - p τ i) (b j - b i)) τ := by
      intro τ hτ
      have hτpos : 0 < τ := lt_of_lt_of_le hTapos hτ.1
      have h1 := (hej.velocity τ hτpos j).sub (hej.velocity τ hτpos i)
      have h3 := HasDerivAt.inner ℝ h1 (hasDerivAt_const τ (b j - b i))
      simpa using h3
    have hlow : ∀ τ ∈ Icc Ta T₁,
        ‖b j - b i‖ * (g / 2) ≤ (inner ℝ (p τ j - p τ i) (b j - b i) : ℝ) := fun τ hτ =>
      inner_rel_vel_ge (le_trans (hTa τ hτ.1) (by linarith)) hηg hc hg
    have hmono := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc Ta T₁)
      (f := fun τ => (inner ℝ (q τ j - q τ i) (b j - b i) : ℝ)) (C := ‖b j - b i‖ * (g / 2))
      (fun τ hτ => (hh τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => (hh τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
      (fun τ hτ => by
        rw [(hh τ (interior_subset hτ)).deriv]
        exact hlow τ (interior_subset hτ))
      Ta (left_mem_Icc.mpr hT₁a) T₁ (right_mem_Icc.mpr hT₁a) hT₁a
    have h0 : -(‖q Ta j - q Ta i‖ * ‖b j - b i‖)
        ≤ (inner ℝ (q Ta j - q Ta i) (b j - b i) : ℝ) :=
      neg_le_of_abs_le (abs_real_inner_le_norm _ _)
    have h1 : ‖q Ta j - q Ta i‖ ≤ 2 * ‖q Ta‖ := by
      calc ‖q Ta j - q Ta i‖ ≤ ‖q Ta j‖ + ‖q Ta i‖ := norm_sub_le _ _
        _ ≤ 2 * ‖q Ta‖ := by
          linarith [norm_le_pi_norm (q Ta) j, norm_le_pi_norm (q Ta) i]
    have h3 := mul_le_mul_of_nonneg_right h1 hcpos.le
    have h4 : ‖b j - b i‖ * (g / 2) * (T₁ - Ta)
        = ‖b j - b i‖ * (2 * ‖q Ta‖ + g / 4 * R + 2) := by rw [mul_assoc, hspan]
    nlinarith
  -- the separations of the ejection orbit on the compact interval `[t₀, T₁]`
  have hqc : ∀ i, ContinuousOn (fun t => q t i) (Icc t₀ T₁) := fun i t ht =>
    (hej.velocity t (lt_of_lt_of_le ht₀ ht.1) i).continuousAt.continuousWithinAt
  have hmin : ∀ k : Fin 3 × Fin 3, ∃ r : ℝ, 0 < r ∧
      (k.1 ≠ k.2 → ∀ t ∈ Icc t₀ T₁, r ≤ ‖q t k.2 - q t k.1‖) := by
    intro k
    by_cases hk : k.1 = k.2
    · exact ⟨1, one_pos, fun h => (h hk).elim⟩
    · have hc : ContinuousOn (fun t => ‖q t k.2 - q t k.1‖) (Icc t₀ T₁) :=
        ((hqc k.2).sub (hqc k.1)).norm
      obtain ⟨τ, hτ, hτmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht₀T) hc
      exact ⟨‖q τ k.2 - q τ k.1‖, norm_pos_iff.mpr (sub_ne_zero.mpr
        (hej.collisionFree τ (lt_of_lt_of_le ht₀ hτ.1) k.1 k.2 hk).symm),
        fun _ t ht => isMinOn_iff.mp hτmin t ht⟩
  choose rr hrr0 hrr using hmin
  obtain ⟨r0, hr0, hr0le⟩ := exists_pos_le_of_finite (ι := Fin 3 × Fin 3) (fun _ => True) rr
    (fun k _ => hrr0 k)
  have hsepq : ∀ t ∈ Icc t₀ T₁, ∀ i j, i ≠ j → r0 ≤ ‖q t j - q t i‖ := fun t ht i j hij =>
    le_trans (hr0le (i, j) trivial) (hrr (i, j) hij t ht)
  -- the radius of the truncation
  obtain ⟨rc, hrcdef⟩ : ∃ rc : ℝ, rc = min (r0 / 4) (g / 4 * R) := ⟨_, rfl⟩
  have hrc0 : 0 < rc := by rw [hrcdef]; exact lt_min (by positivity) (by positivity)
  have hrcr : rc ≤ r0 / 4 := by rw [hrcdef]; exact min_le_left _ _
  have hrcR : rc ≤ g / 4 * R := by rw [hrcdef]; exact min_le_right _ _
  -- the Grönwall factor and the admissible deviation on `[t₀, T₁]`
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = Real.exp (cutK G m rc * (T₁ - t₀)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hEdef]; exact Real.exp_pos _
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min (min (r0 / 4) 1) (η / 2) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρdef]; exact lt_min (lt_min (by positivity) one_pos) (by positivity)
  have hρr : ρ ≤ r0 / 4 := by
    rw [hρdef]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hρ1 : ρ ≤ 1 := by
    rw [hρdef]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hρη : ρ ≤ η / 2 := by rw [hρdef]; exact min_le_right _ _
  refine ⟨ρ / E, div_pos hρ0 hE0, ?_⟩
  intro Q₀ P₀ hQ₀ hP₀
  -- the solution of the truncated equation through the given state
  obtain ⟨X, hX0, hX⟩ := exists_cutSolution (n := 3) (G := G) (m := m) hG hm hrc0
    ((Q₀, P₀) : PS 3)
  -- the ejection orbit, shifted by `t₀`, solves the truncated equation on `[0, T₁ - t₀]`
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ → PS 3, Y = fun t => (q (t₀ + t), p (t₀ + t)) := ⟨_, rfl⟩
  have hY1 : ∀ t, (Y t).1 = q (t₀ + t) := fun t => by rw [hYdef]
  have hY2 : ∀ t, (Y t).2 = p (t₀ + t) := fun t => by rw [hYdef]
  have hYd : ∀ t ∈ Icc 0 (T₁ - t₀), HasDerivAt Y (cutField G m rc (Y t)) t := by
    intro t ht
    have htpos : 0 < t₀ + t := by linarith [ht.1]
    have hmem : t₀ + t ∈ Icc t₀ T₁ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hq1 : HasDerivAt q (p (t₀ + t)) (t₀ + t) := hasDerivAt_pi.2 (hej.velocity _ htpos)
    have hp1 : HasDerivAt p (accel G m (q (t₀ + t))) (t₀ + t) :=
      hasDerivAt_pi.2 (hej.newton _ htpos)
    have hq2 : HasDerivAt (fun τ => q (t₀ + τ)) (p (t₀ + t)) t := hq1.comp_const_add t₀ t
    have hp2 : HasDerivAt (fun τ => p (t₀ + τ)) (accel G m (q (t₀ + t))) t :=
      hp1.comp_const_add t₀ t
    have hcut : accelCut G m rc (q (t₀ + t)) = accel G m (q (t₀ + t)) :=
      accelCut_eq fun i j hij => le_trans (by linarith) (hsepq _ hmem i j hij)
    rw [hYdef]
    show HasDerivAt (fun τ => ((q (t₀ + τ), p (t₀ + τ)) : PS 3))
      (p (t₀ + t), accelCut G m rc (q (t₀ + t))) t
    rw [hcut]
    exact hq2.prodMk hp2
  -- Grönwall: the truncated solution stays within `ρ` of the ejection orbit on `[0, T₁ - t₀]`
  have hlip : ∀ _ : ℝ, LipschitzWith ⟨cutK G m rc, (cutK_pos hG hm hrc0).le⟩
      (cutField G m rc) := fun _ =>
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm]
      exact cutField_lipschitz hG hm hrc0 x y
  have h0 : ‖X 0 - Y 0‖ ≤ ρ / E := by
    rw [hX0, hYdef]
    show ‖((Q₀, P₀) : PS 3) - (q (t₀ + 0), p (t₀ + 0))‖ ≤ ρ / E
    rw [add_zero, Prod.mk_sub_mk, Prod.norm_def]
    exact max_le hQ₀.le hP₀.le
  have hgron : ∀ t ∈ Icc 0 (T₁ - t₀), ‖X t - Y t‖ ≤ ρ := by
    intro t ht
    have key := dist_le_of_trajectories_ODE (v := fun _ => cutField G m rc) (f := X) (g := Y)
      (a := 0) (b := T₁ - t₀) (δ := ρ / E) hlip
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
  have hXq : ∀ t ∈ Icc 0 (T₁ - t₀), ‖(X t).1 - q (t₀ + t)‖ ≤ ρ := fun t ht => by
    have h := norm_fst_le (X t - Y t)
    rw [Prod.fst_sub, hY1] at h
    exact le_trans h (hgron t ht)
  have hXp : ∀ t ∈ Icc 0 (T₁ - t₀), ‖(X t).2 - p (t₀ + t)‖ ≤ ρ := fun t ht => by
    have h := norm_snd_le (X t - Y t)
    rw [Prod.snd_sub, hY2] at h
    exact le_trans h (hgron t ht)
  -- hence it is separated there
  have hsepX1 : ∀ t ∈ Icc 0 (T₁ - t₀), ∀ i j, i ≠ j →
      r0 / 2 ≤ ‖(X t).1 j - (X t).1 i‖ := by
    intro t ht i j hij
    have hmem : t₀ + t ∈ Icc t₀ T₁ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := hsepq _ hmem i j hij
    have hj : ‖(X t).1 j - q (t₀ + t) j‖ ≤ ρ :=
      le_trans (norm_le_pi_norm ((X t).1 - q (t₀ + t)) j) (hXq t ht)
    have hi : ‖(X t).1 i - q (t₀ + t) i‖ ≤ ρ :=
      le_trans (norm_le_pi_norm ((X t).1 - q (t₀ + t)) i) (hXq t ht)
    have e : q (t₀ + t) j - q (t₀ + t) i = ((X t).1 j - (X t).1 i)
        - (((X t).1 j - q (t₀ + t) j) - ((X t).1 i - q (t₀ + t) i)) := by abel
    have h3 : ‖q (t₀ + t) j - q (t₀ + t) i‖ ≤ ‖(X t).1 j - (X t).1 i‖
        + (‖(X t).1 j - q (t₀ + t) j‖ + ‖(X t).1 i - q (t₀ + t) i‖) := by
      rw [e]
      exact le_trans (norm_sub_le _ _) (add_le_add le_rfl (norm_sub_le _ _))
    linarith
  -- at the time `T₁ - t₀` it is in free flight
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = T₁ - t₀ := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hsdef]; linarith
  have hsmem : s ∈ Icc 0 (T₁ - t₀) := ⟨hs0, by rw [hsdef]⟩
  have hts : t₀ + s = T₁ := by rw [hsdef]; ring
  have hδ1 : ‖(X s).1 - q T₁‖ ≤ 1 := by
    have h := hXq s hsmem
    rw [hts] at h
    linarith
  have hδ2 : ‖(X s).2 - p T₁‖ ≤ η / 2 := by
    have h := hXp s hsmem
    rw [hts] at h
    linarith
  have hpos : ∀ i j, i ≠ j →
      g / 4 * R * ‖b j - b i‖ ≤ (inner ℝ ((X s).1 j - (X s).1 i) (b j - b i) : ℝ) := by
    intro i j hij
    have hcpos : 0 < ‖b j - b i‖ := lt_of_lt_of_le hg (hgb i j hij)
    have ha := halign i j hij
    have e : (X s).1 j - (X s).1 i
        = (q T₁ j - q T₁ i) + (((X s).1 j - q T₁ j) - ((X s).1 i - q T₁ i)) := by
      abel
    rw [e, inner_add_left]
    have h3 : -(‖((X s).1 j - q T₁ j) - ((X s).1 i - q T₁ i)‖ * ‖b j - b i‖)
        ≤ (inner ℝ (((X s).1 j - q T₁ j) - ((X s).1 i - q T₁ i)) (b j - b i) : ℝ) :=
      neg_le_of_abs_le (abs_real_inner_le_norm _ _)
    have hj : ‖(X s).1 j - q T₁ j‖ ≤ 1 := le_trans (norm_le_pi_norm ((X s).1 - q T₁) j) hδ1
    have hi : ‖(X s).1 i - q T₁ i‖ ≤ 1 := le_trans (norm_le_pi_norm ((X s).1 - q T₁) i) hδ1
    have h4 : ‖((X s).1 j - q T₁ j) - ((X s).1 i - q T₁ i)‖ ≤ 2 := by
      calc ‖((X s).1 j - q T₁ j) - ((X s).1 i - q T₁ i)‖
          ≤ ‖(X s).1 j - q T₁ j‖ + ‖(X s).1 i - q T₁ i‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith
    have h5 := mul_le_mul_of_nonneg_right h4 hcpos.le
    nlinarith
  have hvel : ‖(X s).2 - b‖ ≤ η := by
    have e : (X s).2 - b = ((X s).2 - p T₁) + (p T₁ - b) := by abel
    rw [e]
    exact le_trans (norm_add_le _ _) (by linarith [hTa T₁ hT₁a])
  obtain ⟨hsepX2, b', hb', hbd⟩ := free_flight_of_cut (Q := fun t => (X t).1)
    (P := fun t => (X t).2) hG hm hX.hasDerivAt_fst hX.hasDerivAt_snd hg hgb hκ0
    (by linarith) hR0 hrcR hpos hηg hvel hd
  -- separation just before time `0`, by continuity
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, i ≠ j → rc ≤ ‖(X t).1 j - (X t).1 i‖ := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun t h => (h hij).elim
    · have hc1 : ContinuousAt (fun t => (X t).1) 0 := (hX.hasDerivAt_fst 0).continuousAt
      have hc : ContinuousAt (fun t => ‖(X t).1 j - (X t).1 i‖) 0 :=
        ((continuousAt_pi.1 hc1 j).sub (continuousAt_pi.1 hc1 i)).norm
      have hlt : rc < ‖(X 0).1 j - (X 0).1 i‖ := by
        have h := hsepX1 0 ⟨le_rfl, by linarith⟩ i j hij
        linarith
      exact (hc.eventually (lt_mem_nhds hlt)).mono fun t ht _ => ht.le
  obtain ⟨η', hη', hball⟩ := Metric.eventually_nhds_iff.mp hnear
  have hsepall : ∀ t, -η' < t → ∀ i j, i ≠ j → rc ≤ ‖(X t).1 j - (X t).1 i‖ := by
    intro t ht i j hij
    rcases le_or_gt 0 t with h | h
    · rcases le_or_gt t s with h' | h'
      · have h3 := hsepX1 t ⟨h, by rw [← hsdef]; exact h'⟩ i j hij
        linarith
      · have h3 := hsepX2 t h'.le i j hij
        have h4 : 0 ≤ g / 4 * (t - s) := mul_nonneg hκ0.le (sub_nonneg.mpr h'.le)
        have h5 : g / 4 * (R + (t - s)) = g / 4 * R + g / 4 * (t - s) := by ring
        linarith
    · have hdist : dist t 0 < η' := by
        rw [Real.dist_eq, sub_zero, abs_of_neg h]
        linarith
      exact hball hdist i j hij
  refine ⟨fun t => (X t).1, fun t => (X t).2, η', b', hη', congrArg Prod.fst hX0,
    congrArg Prod.snd hX0, ?_, hb', ?_⟩
  · intro t ht
    have hs := hsepall t ht
    refine ⟨fun i j hij h => ?_, fun i => hasDerivAt_pi.1 (hX.hasDerivAt_fst t) i, fun i => ?_⟩
    · have h' : (X t).1 i = (X t).1 j := h
      have h3 := hs i j hij
      rw [h', sub_self, norm_zero] at h3
      linarith
    · have h3 := hasDerivAt_pi.1 (hX.hasDerivAt_snd t) i
      rwa [accelCut_eq hs] at h3
  · have e : b' - b = (b' - (X s).2) + ((X s).2 - b) := by abel
    rw [e]
    calc ‖(b' - (X s).2) + ((X s).2 - b)‖ ≤ ‖b' - (X s).2‖ + ‖(X s).2 - b‖ := norm_add_le _ _
      _ < ε := by linarith

/-- **Forward solutions near a hyperbolic ejection orbit.** Every state close to a point of a
hyperbolic ejection orbit with pairwise distinct outgoing velocities is the state at time `0` of a
collision-free solution of Newton's equations on an interval `(-η, ∞)`. -/
theorem exists_forward_solution_near_ejection {G : ℝ} {m : Fin 3 → ℝ} (hG : 0 ≤ G)
    (hm : ∀ j, 0 ≤ m j) {q p : ℝ → Fin 3 → Pt} {L b : Fin 3 → Pt}
    (hej : IsEjection G m q p L b) (hb : ∀ i j, i ≠ j → b i ≠ b j) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ δ > 0, ∀ Q₀ P₀ : Fin 3 → Pt, ‖Q₀ - q t₀‖ < δ → ‖P₀ - p t₀‖ < δ →
      ∃ (Q P : ℝ → Fin 3 → Pt) (η : ℝ), 0 < η ∧ Q 0 = Q₀ ∧ P 0 = P₀ ∧
        ∀ t, -η < t → (∀ i j, i ≠ j → Q t i ≠ Q t j) ∧
          (∀ i, HasDerivAt (fun s => Q s i) (P t i) t) ∧
          (∀ i, HasDerivAt (fun s => P s i) (accel G m (Q t) i) t) := by
  obtain ⟨δ, hδ, h⟩ := exists_forward_solution_near_ejection_outgoing hG hm hej hb ht₀ one_pos
  refine ⟨δ, hδ, fun Q₀ P₀ hQ hP => ?_⟩
  obtain ⟨Q, P, η, b', hη, hQ0, hP0, hsol, -, -⟩ := h Q₀ P₀ hQ hP
  exact ⟨Q, P, η, hη, hQ0, hP0, hsol⟩

end CollinearScattering
