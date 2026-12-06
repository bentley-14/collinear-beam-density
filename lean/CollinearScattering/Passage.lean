/-
A generic binary passage. On a window of length `W` a pair `(α, β)` approaches with relative
velocity near `z` and angular momentum near `Ls`, while the third body stays at distance of
order `Dh`. All hypotheses are plain inequalities with one smallness parameter `η`. The
conclusion gives the separations on the window and the state at its end: the relative velocity
is within `Kturn * η` of `turnMap Ls (μ / ‖z‖) z`, the pair is separating and far apart, and the
pair momentum and the third body have moved by at most `η`.
-/
import CollinearScattering.Turn

open Filter Topology Set

namespace CollinearScattering

/-- Constant in the passage lemma. -/
noncomputable def Kturn (μ ζ Ls wcap : ℝ) : ℝ :=
  (2 + 2 * (|Ls| + 2) / ζ + 4 * (|Ls| + 1) / ζ + 2 * wcap + μ * (8 / ζ + 1) / ζ + (|Ls| + 1) + ζ
    + 4 * μ / ζ) * (ζ / μ)

theorem Kturn_nonneg {μ ζ Ls wcap : ℝ} (hμ : 0 < μ) (hζ : 0 < ζ) (hw : 0 ≤ wcap) :
    0 ≤ Kturn μ ζ Ls wcap := by
  unfold Kturn; positivity

set_option maxHeartbeats 800000 in
/-- The drift budget of a passage, as plain real arithmetic. -/
theorem passage_budget {G Mab mγ wcap W Dh η ζ nr rmax pbar aγ ac : ℝ}
    (hG : 0 < G) (hMab : 0 < Mab) (hmγ : 0 < mγ) (hwcap1 : 1 ≤ wcap) (hW : 1 ≤ W)
    (hDh0 : 0 < Dh)
    (hdrift : 4 * G * (Mab + mγ) * wcap ^ 2 * W ^ 2 ≤ η * Dh ^ 2)
    (hζw : ζ ≤ wcap) (hnr0 : 0 ≤ nr) (hnrζ : nr ≤ ζ * W / 8)
    (hp : pbar = G * mγ * (2 * (Dh ^ 2)⁻¹)) (hrm : rmax = nr + wcap * W)
    (haγ : aγ = G * Mab * (Dh ^ 2)⁻¹) (hac : ac = G * mγ * (Mab * (Dh ^ 2)⁻¹)) :
    0 ≤ pbar ∧ 0 ≤ rmax ∧ rmax ≤ 2 * wcap * W ∧ wcap * pbar * W ≤ η / 2 ∧
    rmax * pbar * W ≤ η ∧ rmax * wcap * pbar * W ≤ η ∧ rmax * pbar ≤ η ∧ aγ * W ≤ η ∧
    aγ * W * W ≤ η ∧ ac * W ≤ Mab * η ∧ ac * W * W ≤ Mab * η ∧
    aγ * W * W + Mab⁻¹ * (ac * W * W) ≤ η / 2 := by
  have hW0 : 0 < W := by linarith
  have hwc0 : 0 < wcap := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (Dh ^ 2)⁻¹ := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = G * mγ * q := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = G * Mab * q := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = wcap * W := ⟨_, rfl⟩
  have hu1 : 1 ≤ u := by rw [hu]; exact one_le_mul_of_one_le_of_one_le hwcap1 hW
  have hWu : W ≤ u := by rw [hu]; exact le_mul_of_one_le_left hW0.le hwcap1
  have hbase : (A + B) * u ^ 2 ≤ η / 4 := by
    have e : (A + B) * u ^ 2 = (4 * G * (Mab + mγ) * wcap ^ 2 * W ^ 2) * q / 4 := by
      rw [hA, hB, hu]; ring
    rw [e]
    have : 4 * G * (Mab + mγ) * wcap ^ 2 * W ^ 2 * q ≤ η := by
      rw [hq, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; exact hdrift
    linarith
  have hu2 : 0 ≤ u ^ 2 := by positivity
  have hAu2 : A * u ^ 2 ≤ η / 4 := by linarith only [hbase, mul_nonneg hB0 hu2]
  have hBu2 : B * u ^ 2 ≤ η / 4 := by linarith only [hbase, mul_nonneg hA0 hu2]
  have hη0 : 0 ≤ η := by linarith only [hAu2, mul_nonneg hA0 hu2]
  have huu : u ≤ u ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hu1
  have hW2u : W ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hW0.le hWu 2
  have hWW : W ≤ W ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hW0.le hW
  have hAu : A * u ≤ η / 4 := (mul_le_mul_of_nonneg_left huu hA0).trans hAu2
  have hAuW : A * (u * W) ≤ η / 4 := by
    have : u * W ≤ u ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hWu (by linarith)
    exact (mul_le_mul_of_nonneg_left this hA0).trans hAu2
  have hAW2 : A * W ^ 2 ≤ η / 4 := (mul_le_mul_of_nonneg_left hW2u hA0).trans hAu2
  have hBW2 : B * W ^ 2 ≤ η / 4 := (mul_le_mul_of_nonneg_left hW2u hB0).trans hBu2
  have hBW : B * W ≤ η / 4 := (mul_le_mul_of_nonneg_left hWW hB0).trans hBW2
  have hAW : A * W ≤ η / 4 := (mul_le_mul_of_nonneg_left hWW hA0).trans hAW2
  have hpA : pbar = 2 * A := by rw [hp, hA, hq]; ring
  have haB : aγ = B := by rw [haγ, hB, hq]
  have hacA : ac = Mab * A := by rw [hac, hA, hq]; ring
  have hp0 : 0 ≤ pbar := by rw [hpA]; positivity
  have hrm2 : rmax ≤ 2 * u := by
    rw [hrm, hu]
    have : ζ * W ≤ wcap * W := mul_le_mul_of_nonneg_right hζw hW0.le
    linarith
  have hrm0 : 0 ≤ rmax := by rw [hrm]; positivity
  have d2 : rmax * pbar * W ≤ η := by
    have h1 : rmax * (pbar * W) ≤ 2 * u * (pbar * W) :=
      mul_le_mul_of_nonneg_right hrm2 (by positivity)
    have e : 2 * u * (pbar * W) = 4 * (A * (u * W)) := by rw [hpA]; ring
    have e' : rmax * pbar * W = rmax * (pbar * W) := by ring
    linarith
  refine ⟨hp0, hrm0, by rw [hu] at hrm2; linarith, ?_, d2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : wcap * pbar * W = 2 * (A * u) := by rw [hpA, hu]; ring
    rw [e]; linarith
  · have h1 : rmax * (wcap * pbar * W) ≤ 2 * u * (wcap * pbar * W) :=
      mul_le_mul_of_nonneg_right hrm2 (by positivity)
    have e : 2 * u * (wcap * pbar * W) = 4 * (A * u ^ 2) := by rw [hpA, hu]; ring
    have e' : rmax * wcap * pbar * W = rmax * (wcap * pbar * W) := by ring
    linarith
  · have h0 : 0 ≤ rmax * pbar := by positivity
    have : rmax * pbar ≤ rmax * pbar * W := le_mul_of_one_le_right h0 hW
    linarith
  · rw [haB]; linarith
  · rw [haB]; have : B * W * W = B * W ^ 2 := by ring
    linarith
  · rw [hacA]
    have : Mab * A * W = Mab * (A * W) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) hMab.le
  · rw [hacA]
    have : Mab * A * W * W = Mab * (A * W ^ 2) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) hMab.le
  · have e : Mab⁻¹ * (ac * W * W) = A * W ^ 2 := by
      rw [hacA]; field_simp
    rw [e, haB]
    have : B * W * W = B * W ^ 2 := by ring
    linarith

set_option maxHeartbeats 3200000 in
theorem passage {G rc : ℝ} {m : Fin 3 → ℝ} {X : ℝ → PS 3} {α β γ : Fin 3}
    (hX : IsCutSolution G m rc X) (hαβ : α ≠ β) (hβγ : β ≠ γ) (hαγ : α ≠ γ)
    (hG : 0 < G) (hm : ∀ l, 0 < m l)
    {z : Pt} {μ Ls ρ₁ wcap η t₀ W ρs rbar Dh : ℝ}
    (hμ : μ = G * (m α + m β)) (hz : z ≠ 0)
    (hρ₁ : 0 < ρ₁) (hrc : rc ≤ ρ₁)
    (hρinv : ((‖z‖ + 1) ^ 2 + 3) * ρ₁ ^ 2 + 2 * μ * ρ₁ < (|Ls| / 2) ^ 2)
    (hwcap : (‖z‖ + 1) ^ 2 + 3 + 2 * μ * ρ₁⁻¹ < wcap ^ 2) (hwcap1 : 1 ≤ wcap)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hη2 : η ≤ ‖z‖ / 4) (hη3 : η ≤ ‖z‖ ^ 2 / 64)
    (hη4 : η ≤ |Ls| / 4) (hW : 1 ≤ W)
    (hw0 : ‖relVel X α β t₀ - z‖ ≤ η)
    (hL0 : |kAng (relPos X α β t₀) (relVel X α β t₀) - Ls| ≤ η)
    (happ : (inner ℝ (relPos X α β t₀) (relVel X α β t₀) : ℝ) ≤ 0)
    (hρs : ρs ≤ ‖relPos X α β t₀‖) (hρ1s : ρ₁ < ρs) (hμρ : μ ≤ η * ρs)
    (hrbar : ‖relPos X α β t₀‖ ≤ rbar) (hWr : 8 * rbar ≤ ‖z‖ * W)
    (hrcD : rc ≤ Dh)
    (hdrift : 4 * G * (m α + m β + m γ) * wcap ^ 2 * W ^ 2 ≤ η * Dh ^ 2)
    (hDh : 2 + 2 * wcap * W ≤ Dh)
    (hpred : ∀ τ ∈ Icc t₀ (t₀ + W), 2 * Dh ≤ ‖((X t₀).1 γ + (τ - t₀) • (X t₀).2 γ)
      - (m α + m β)⁻¹ • (pairPos m X α β t₀ + (τ - t₀) • pairMom m X α β t₀)‖) :
    (∀ t ∈ Icc t₀ (t₀ + W), ∀ p q, p ≠ q → rc ≤ ‖(X t).1 q - (X t).1 p‖) ∧
    ‖relVel X α β (t₀ + W) - turnMap Ls (μ / ‖z‖) z‖ ≤ Kturn μ ‖z‖ Ls wcap * η ∧
    0 ≤ (inner ℝ (relPos X α β (t₀ + W)) (relVel X α β (t₀ + W)) : ℝ) ∧
    ‖z‖ * W / 4 ≤ ‖relPos X α β (t₀ + W)‖ ∧ ‖relPos X α β (t₀ + W)‖ ≤ 2 * wcap * W ∧
    ‖(X (t₀ + W)).2 γ - (X t₀).2 γ‖ ≤ η ∧
    ‖(X (t₀ + W)).1 γ - ((X t₀).1 γ + W • (X t₀).2 γ)‖ ≤ η ∧
    ‖pairMom m X α β (t₀ + W) - pairMom m X α β t₀‖ ≤ (m α + m β) * η ∧
    ‖pairPos m X α β (t₀ + W) - (pairPos m X α β t₀ + W • pairMom m X α β t₀)‖
      ≤ (m α + m β) * η := by
  have hM : 0 < m α + m β := add_pos (hm α) (hm β)
  have hμ0 : 0 < μ := by rw [hμ]; exact mul_pos hG hM
  have hζ0' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = ‖z‖ := ⟨_, rfl⟩
  rw [← hζ] at hρinv hwcap hη2 hη3 hWr hζ0' ⊢
  have hζ0 : 0 < ζ := hζ0'
  have hW0 : 0 < W := by linarith
  have hwc0 : 0 < wcap := by linarith
  have hDh0 : 0 < Dh := by linarith only [hDh, mul_pos hwc0 hW0]
  have hζw : ζ + 1 < wcap := by
    by_contra hcon
    push_neg at hcon
    have h1 : wcap ^ 2 ≤ (ζ + 1) ^ 2 := pow_le_pow_left₀ hwc0.le hcon 2
    have h2 : 0 ≤ 2 * μ * ρ₁⁻¹ := by positivity
    linarith
  obtain ⟨pbar, hp⟩ : ∃ pbar : ℝ, pbar = G * m γ * (2 * (Dh ^ 2)⁻¹) := ⟨_, rfl⟩
  obtain ⟨rmax, hrm⟩ : ∃ rmax : ℝ, rmax = ‖relPos X α β t₀‖ + wcap * W := ⟨_, rfl⟩
  obtain ⟨aγ, haγ⟩ : ∃ aγ : ℝ, aγ = G * (m α + m β) * (Dh ^ 2)⁻¹ := ⟨_, rfl⟩
  obtain ⟨ac, hac⟩ : ∃ ac : ℝ, ac = G * m γ * ((m α + m β) * (Dh ^ 2)⁻¹) := ⟨_, rfl⟩
  obtain ⟨nr, hnr⟩ : ∃ nr : ℝ, nr = ‖relPos X α β t₀‖ := ⟨_, rfl⟩
  obtain ⟨nw, hnw⟩ : ∃ nw : ℝ, nw = ‖relVel X α β t₀‖ := ⟨_, rfl⟩
  have hnw0 : 0 ≤ nw := by rw [hnw]; exact norm_nonneg _
  have hρs' : ρs ≤ nr := by rw [hnr]; exact hρs
  have hrbar' : nr ≤ rbar := by rw [hnr]; exact hrbar
  have hrm' : rmax = nr + wcap * W := by rw [hrm, hnr]
  have hnr0 : 0 < nr := by linarith
  have hnrζ : nr ≤ ζ * W / 8 := by linarith
  obtain ⟨hp0, hrm0, hrm2, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ :=
    passage_budget hG hM (hm γ) hwcap1 hW hDh0 hdrift (by linarith : ζ ≤ wcap) hnr0.le hnrζ
      hp hrm' haγ hac
  have hnw1 : nw ≤ ζ + η := by
    rw [hnw, hζ]
    have := norm_le_insert' (relVel X α β t₀) z
    linarith
  have hnw2 : ζ - η ≤ nw := by
    rw [hnw, hζ]
    have := norm_sub_norm_le z (relVel X α β t₀)
    rw [norm_sub_rev] at this
    linarith
  -- energy and angular momentum at the start
  obtain ⟨E0, hE0⟩ : ∃ E0 : ℝ, E0 = kEnergy μ (relPos X α β t₀) (relVel X α β t₀) := ⟨_, rfl⟩
  obtain ⟨L0, hL0d⟩ : ∃ L0 : ℝ, L0 = kAng (relPos X α β t₀) (relVel X α β t₀) := ⟨_, rfl⟩
  have hE0v : E0 = nw ^ 2 - 2 * μ * nr⁻¹ := by rw [hE0, hnr, hnw]; rfl
  have hμnr : μ * nr⁻¹ ≤ η := by
    rw [← div_eq_mul_inv, div_le_iff₀ hnr0]
    exact hμρ.trans (mul_le_mul_of_nonneg_left hρs' hη0.le)
  have hμnr0 : 0 ≤ μ * nr⁻¹ := by positivity
  have hnwsq : nw ^ 2 ≤ (ζ + 1) ^ 2 := pow_le_pow_left₀ hnw0 (by linarith) 2
  have hnwsq2 : (3 * ζ / 4) ^ 2 ≤ nw ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hEabs : |E0| ≤ (ζ + 1) ^ 2 + 2 := by
    rw [abs_le, hE0v]
    constructor
    · linarith only [sq_nonneg nw, hμnr, hη1, sq_nonneg (ζ + 1)]
    · linarith only [hnwsq, hμnr0]
  have hElow : 9 * ζ ^ 2 / 16 - 2 * η ≤ E0 := by
    rw [hE0v]
    have e : (3 * ζ / 4) ^ 2 = 9 * ζ ^ 2 / 16 := by ring
    linarith only [hnwsq2, e, hμnr]
  have hEup : E0 ≤ (ζ + 1) ^ 2 := by rw [hE0v]; linarith
  rw [← hL0d] at hL0
  have hL0abs : |Ls| - η ≤ |L0| := by
    have := abs_sub_abs_le_abs_sub Ls L0
    rw [abs_sub_comm] at this
    linarith
  have hLs0 : 0 ≤ |Ls| := abs_nonneg _
  have H : EncHyp G rc m X α β γ t₀ W ρ₁ Dh (2 * Dh) wcap μ pbar rmax aγ ac :=
    { hX := hX, hαβ := hαβ, hβγ := hβγ, hαγ := hαγ, hG := hG.le, hm := fun l => (hm l).le,
      hM := hM, hρ := hρ₁, hD := hDh0, h1 := hrc, h2 := hrcD, hW := hW0.le, hμ := hμ,
      hp := hp, hrm := hrm, haγ := haγ, hac := hac,
      hr0 := by rw [← hnr]; linarith
      hw0 := by rw [← hnw]; linarith
      hpred := hpred
      hmargin := by linarith only [d9, hrm2, hDh, hη1]
      hL := by rw [← hL0d]; linarith
      hinv := by
        rw [← hE0, ← hL0d]
        have hc : |E0| + 2 * wcap * pbar * W ≤ (ζ + 1) ^ 2 + 3 := by linarith
        have h1 : (|E0| + 2 * wcap * pbar * W) * ρ₁ ^ 2 ≤ ((ζ + 1) ^ 2 + 3) * ρ₁ ^ 2 :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        have h2 : (|Ls| / 2) ^ 2 ≤ (|L0| - rmax * pbar * W) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        linarith
      hcapE := by rw [← hE0]; linarith }
  have ht1 : t₀ + W ∈ Icc t₀ (t₀ + W) := ⟨by linarith, le_rfl⟩
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8⟩ := H.bounds ht1
  have hrad := H.radial rfl ht1
  rw [add_sub_cancel_left] at hrad hb6 hb8
  rw [← hE0, ← hnr] at hrad
  rw [← hE0] at hb2
  obtain ⟨ip, hip⟩ : ∃ ip : ℝ, ip = (inner ℝ (relPos X α β t₀) (relVel X α β t₀) : ℝ) := ⟨_, rfl⟩
  rw [← hip] at hrad
  have hiplow : -(5 * ζ ^ 2 * W / 32) ≤ ip := by
    have h1 : -(nr * nw) ≤ ip := by
      rw [hip, hnr, hnw]; exact neg_le_of_abs_le (abs_real_inner_le_norm _ _)
    have h2 : nr * nw ≤ ζ * W / 8 * (5 * ζ / 4) :=
      mul_le_mul hnrζ (by linarith) hnw0 (by positivity)
    have e : ζ * W / 8 * (5 * ζ / 4) = 5 * ζ ^ 2 * W / 32 := by ring
    linarith
  obtain ⟨emin, hemin⟩ : ∃ emin : ℝ, emin = E0 - 2 * wcap * pbar * W - rmax * pbar := ⟨_, rfl⟩
  rw [← hemin] at hrad
  have hemin' : ζ ^ 2 / 2 ≤ emin := by rw [hemin]; linarith
  have heW : ζ ^ 2 / 2 * W ≤ emin * W := mul_le_mul_of_nonneg_right hemin' hW0.le
  have heW2 : ζ ^ 2 / 2 * W ^ 2 ≤ emin * W ^ 2 := mul_le_mul_of_nonneg_right hemin' (by positivity)
  have hrec : 0 ≤ (inner ℝ (relPos X α β (t₀ + W)) (relVel X α β (t₀ + W)) : ℝ) := by
    have h1 := hrad.1
    have : 0 ≤ ζ ^ 2 * W := by positivity
    linarith
  have hr1sq : (ζ * W / 4) ^ 2 ≤ ‖relPos X α β (t₀ + W)‖ ^ 2 := by
    have h1 := hrad.2
    have h2 : -(5 * ζ ^ 2 * W / 32) * W ≤ ip * W := mul_le_mul_of_nonneg_right hiplow hW0.le
    have h3 : 0 ≤ nr ^ 2 := by positivity
    have h4 : 0 ≤ ζ ^ 2 * W ^ 2 := by positivity
    linarith only [h1, h2, heW2, h3, h4]
  have hr1 : ζ * W / 4 ≤ ‖relPos X α β (t₀ + W)‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hr1sq
  have hρe0 : 0 < ζ * W / 4 := by positivity
  have hw1lo : ζ / 2 ≤ ‖relVel X α β (t₀ + W)‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    have h1 := (abs_le.mp hb2).1
    have h2 : kEnergy μ (relPos X α β (t₀ + W)) (relVel X α β (t₀ + W))
        ≤ ‖relVel X α β (t₀ + W)‖ ^ 2 := by
      unfold kEnergy
      have : 0 ≤ 2 * μ * ‖relPos X α β (t₀ + W)‖⁻¹ := by positivity
      linarith
    linarith only [h1, h2, hElow, d1, hη3, sq_nonneg ζ]
  have hturn := H.turn hμ0 (z := z) (Ls := Ls) (dw := η) (dL := η) (wlo := ζ / 2) (ρs := ρs)
    (ρe := ζ * W / 4) (by positivity) (by rw [hζ]; linarith [hζ0]) hw0
    (by rw [← hL0d]; exact hL0) happ hrec (by linarith) hρs hρe0 hr1
    (by rw [← hnw]; linarith) hw1lo
  rw [← hζ] at hturn
  have hρs0 : 0 < ρs := by linarith
  -- the numerator of the turn bound
  have hx : μ / (ζ * W / 4) ≤ η / 2 := by
    rw [div_le_iff₀ hρe0]
    have := mul_le_mul_of_nonneg_left (hρs'.trans hnrζ) hη0.le
    linarith only [this, hμρ]
  have hy : μ / ρs ≤ η := by rw [div_le_iff₀ hρs0]; exact hμρ
  obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = μ / (ζ * W / 4) := ⟨_, rfl⟩
  obtain ⟨y, hyd⟩ : ∃ y : ℝ, y = μ / ρs := ⟨_, rfl⟩
  rw [← hxd] at hx
  rw [← hyd] at hy
  have hx0 : 0 ≤ x := by rw [hxd]; positivity
  have hy0 : 0 ≤ y := by rw [hyd]; positivity
  have hd2 : 0 ≤ rmax * pbar * W := by positivity
  have T2 : 2 * μ * (|Ls| + η + rmax * pbar * W) / (ζ * W / 4 * (ζ / 2))
      ≤ 2 * (|Ls| + 2) / ζ * η := by
    have e : 2 * μ * (|Ls| + η + rmax * pbar * W) / (ζ * W / 4 * (ζ / 2))
        = x * (4 * (|Ls| + η + rmax * pbar * W) / ζ) := by
      rw [hxd]; field_simp; ring
    rw [e]
    have h1 : x * (4 * (|Ls| + η + rmax * pbar * W) / ζ) ≤ η / 2 * (4 * (|Ls| + 2) / ζ) :=
      mul_le_mul hx (div_le_div_of_nonneg_right (by linarith) hζ0.le) (by positivity)
        (by positivity)
    have e2 : η / 2 * (4 * (|Ls| + 2) / ζ) = 2 * (|Ls| + 2) / ζ * η := by ring
    linarith
  have T3 : 2 * μ * (|Ls| + η) / (ρs * (ζ / 2)) ≤ 4 * (|Ls| + 1) / ζ * η := by
    have e : 2 * μ * (|Ls| + η) / (ρs * (ζ / 2)) = y * (4 * (|Ls| + η) / ζ) := by
      rw [hyd]; field_simp; ring
    rw [e]
    have h1 : y * (4 * (|Ls| + η) / ζ) ≤ η * (4 * (|Ls| + 1) / ζ) :=
      mul_le_mul hy (div_le_div_of_nonneg_right (by linarith) hζ0.le) (by positivity) hη0.le
    have e2 : η * (4 * (|Ls| + 1) / ζ) = 4 * (|Ls| + 1) / ζ * η := by ring
    linarith
  have T4 : (η + rmax * pbar * W) * wcap ≤ 2 * wcap * η := by
    have : (η + rmax * pbar * W) * wcap ≤ (2 * η) * wcap :=
      mul_le_mul_of_nonneg_right (by linarith) hwc0.le
    linarith
  have T5 : μ * ((2 * wcap * pbar * W + 2 * μ / (ζ * W / 4) + 2 * μ / ρs) / (ζ / 2) + η) / ζ
      ≤ μ * (8 / ζ + 1) / ζ * η := by
    have e : 2 * μ / (ζ * W / 4) = 2 * x := by rw [hxd]; ring
    have e' : 2 * μ / ρs = 2 * y := by rw [hyd]; ring
    rw [e, e']
    have h1 : (2 * wcap * pbar * W + 2 * x + 2 * y) / (ζ / 2) + η ≤ (4 * η) / (ζ / 2) + η := by
      have : (2 * wcap * pbar * W + 2 * x + 2 * y) / (ζ / 2) ≤ (4 * η) / (ζ / 2) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    have h2 : μ * ((2 * wcap * pbar * W + 2 * x + 2 * y) / (ζ / 2) + η) / ζ
        ≤ μ * ((4 * η) / (ζ / 2) + η) / ζ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hμ0.le) hζ0.le
    have e2 : μ * ((4 * η) / (ζ / 2) + η) / ζ = μ * (8 / ζ + 1) / ζ * η := by
      field_simp; ring
    linarith
  have T6 : (|Ls| + η) * η ≤ (|Ls| + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη0.le
  have T8 : 2 * μ * η / (ζ / 2) = 4 * μ / ζ * η := by field_simp; ring
  have hnum : 2 * rmax * wcap * pbar * W
      + 2 * μ * (|Ls| + η + rmax * pbar * W) / (ζ * W / 4 * (ζ / 2))
      + 2 * μ * (|Ls| + η) / (ρs * (ζ / 2))
      + (η + rmax * pbar * W) * wcap
      + μ * ((2 * wcap * pbar * W + 2 * μ / (ζ * W / 4) + 2 * μ / ρs) / (ζ / 2) + η) / ζ
      + (|Ls| + η) * η + η * ζ + 2 * μ * η / (ζ / 2)
      ≤ η * (2 + 2 * (|Ls| + 2) / ζ + 4 * (|Ls| + 1) / ζ + 2 * wcap + μ * (8 / ζ + 1) / ζ
          + (|Ls| + 1) + ζ + 4 * μ / ζ) := by
    rw [T8]
    linarith
  have hκ : 0 < μ / ζ := by positivity
  refine ⟨?_, ?_, hrec, hr1, ?_, hb5.trans d5, hb6.trans d6, hb7.trans d7, hb8.trans d8⟩
  · intro t ht
    exact (H.good ht).weak.1.all hαβ hβγ hαγ hrc hrcD
  · refine hturn.trans ?_
    refine (div_le_div_of_nonneg_right hnum hκ.le).trans (le_of_eq ?_)
    unfold Kturn
    rw [div_eq_mul_inv, inv_div]; ring
  · exact hb1.trans hrm2
