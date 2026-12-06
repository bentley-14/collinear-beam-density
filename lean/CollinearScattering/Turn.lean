/-
The turn lemma: on an encounter window (`EncHyp`), if the pair starts approaching with relative
velocity close to `z` and angular momentum close to `Ls`, and ends separating, then its final
relative velocity is close to `turnMap Ls (μ/‖z‖) z`.
-/
import CollinearScattering.Encounter2
import CollinearScattering.Geometry

open Filter Topology Set

namespace CollinearScattering

/-- Difference of norms from a difference of squares. -/
theorem abs_norm_sub_le_of_sq {x y d lo : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hlo : 0 < lo)
    (hxl : lo ≤ x) (h : |x ^ 2 - y ^ 2| ≤ d) : |x - y| ≤ d / lo := by
  have hsum : lo ≤ x + y := by linarith
  have e : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
  rw [e, abs_mul, abs_of_pos (by linarith : 0 < x + y)] at h
  rw [le_div_iff₀ hlo]
  calc |x - y| * lo ≤ |x - y| * (x + y) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ ≤ d := h

variable {G rc : ℝ} {m : Fin 3 → ℝ} {X : ℝ → PS 3} {α β γ : Fin 3}
variable {t₀ W ρ₁ Dh Dfree wcap μ pbar rmax aγ ac : ℝ}

set_option maxHeartbeats 3200000 in
theorem EncHyp.turn (H : EncHyp G rc m X α β γ t₀ W ρ₁ Dh Dfree wcap μ pbar rmax aγ ac)
    (hμpos : 0 < μ) {z : Pt} {Ls dw dL wlo ρs ρe : ℝ} (hwlo : 0 < wlo) (hz : wlo ≤ ‖z‖)
    (hw0 : ‖relVel X α β t₀ - z‖ ≤ dw)
    (hL0 : |kAng (relPos X α β t₀) (relVel X α β t₀) - Ls| ≤ dL)
    (happ : (inner ℝ (relPos X α β t₀) (relVel X α β t₀) : ℝ) ≤ 0)
    (hrec : 0 ≤ (inner ℝ (relPos X α β (t₀ + W)) (relVel X α β (t₀ + W)) : ℝ))
    (hρs0 : 0 < ρs) (hρs : ρs ≤ ‖relPos X α β t₀‖)
    (hρe0 : 0 < ρe) (hρe : ρe ≤ ‖relPos X α β (t₀ + W)‖)
    (hw0lo : wlo ≤ ‖relVel X α β t₀‖) (hw1lo : wlo ≤ ‖relVel X α β (t₀ + W)‖) :
    ‖relVel X α β (t₀ + W) - turnMap Ls (μ / ‖z‖) z‖
      ≤ (2 * rmax * wcap * pbar * W
          + 2 * μ * (|Ls| + dL + rmax * pbar * W) / (ρe * wlo)
          + 2 * μ * (|Ls| + dL) / (ρs * wlo)
          + (dL + rmax * pbar * W) * wcap
          + μ * ((2 * wcap * pbar * W + 2 * μ / ρe + 2 * μ / ρs) / wlo + dw) / ‖z‖
          + (|Ls| + dL) * dw + dL * ‖z‖ + 2 * μ * dw / wlo) / (μ / ‖z‖) := by
  have hzn : 0 < ‖z‖ := lt_of_lt_of_le hwlo hz
  have hκ : 0 < μ / ‖z‖ := by positivity
  have ht1 : t₀ + W ∈ Icc t₀ (t₀ + W) := ⟨by linarith [H.hW], le_rfl⟩
  have ht0 : t₀ ∈ Icc t₀ (t₀ + W) := ⟨le_rfl, by linarith [H.hW]⟩
  obtain ⟨-, hE, hLd, hA, -, -, -, -⟩ := H.bounds ht1
  have hcap1 := (H.good ht1).weak.2
  obtain ⟨r0, hr0⟩ : ∃ r0 : Pt, r0 = relPos X α β t₀ := ⟨_, rfl⟩
  obtain ⟨w0, hw0d⟩ : ∃ w0 : Pt, w0 = relVel X α β t₀ := ⟨_, rfl⟩
  obtain ⟨r1, hr1⟩ : ∃ r1 : Pt, r1 = relPos X α β (t₀ + W) := ⟨_, rfl⟩
  obtain ⟨w1, hw1d⟩ : ∃ w1 : Pt, w1 = relVel X α β (t₀ + W) := ⟨_, rfl⟩
  rw [← hr0, ← hw0d] at hL0 happ hE hLd hA
  rw [← hr1, ← hw1d] at hrec hE hLd hA
  rw [← hw0d] at hw0 hw0lo
  rw [← hr0] at hρs
  rw [← hr1] at hρe
  rw [← hw1d] at hw1lo hcap1 ⊢
  have hr0n : r0 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hρs0 hρs)
  have hr1n : r1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hρe0 hρe)
  have hw0n : w0 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hwlo hw0lo)
  have hw1n : w1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hwlo hw1lo)
  obtain ⟨L0, hL0d⟩ : ∃ L0, L0 = kAng r0 w0 := ⟨_, rfl⟩
  obtain ⟨L1, hL1d⟩ : ∃ L1, L1 = kAng r1 w1 := ⟨_, rfl⟩
  rw [← hL0d] at hL0 hLd
  rw [← hL1d] at hLd
  have hwc0 : 0 ≤ wcap := (norm_nonneg _).trans hcap1
  have hrm0 : 0 ≤ rmax := by rw [H.hrm]; have := H.hW; positivity
  have hp0 : 0 ≤ pbar := by rw [H.hp]; have := H.hG; have := H.hm γ; positivity
  have hdL0 : 0 ≤ dL := (abs_nonneg _).trans hL0
  have hdw0 : 0 ≤ dw := (norm_nonneg _).trans hw0
  have hεL0 : 0 ≤ rmax * pbar * W := by have := H.hW; positivity
  have hL0abs : |L0| ≤ |Ls| + dL := by
    have := abs_sub_abs_le_abs_sub L0 Ls; linarith
  have hL1Ls : |Ls - L1| ≤ dL + rmax * pbar * W := by
    have e : Ls - L1 = -(L1 - L0) - (L0 - Ls) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]; linarith
  have hL1abs : |L1| ≤ |Ls| + dL + rmax * pbar * W := by
    have := abs_sub_abs_le_abs_sub L1 Ls
    rw [abs_sub_comm L1 Ls] at this
    linarith
  -- far-state forms of the eccentricity vector
  have hf0 := norm_eccV_sub_le (μ := μ) hμpos.le hr0n hw0n (σ := -1) (by norm_num)
    (by linarith)
  have hf1 := norm_eccV_sub_le (μ := μ) hμpos.le hr1n hw1n (σ := 1) (by norm_num)
    (by linarith)
  rw [← hL0d] at hf0
  rw [← hL1d] at hf1
  have hb0 : 2 * μ * |L0| / (‖r0‖ * ‖w0‖) ≤ 2 * μ * (|Ls| + dL) / (ρs * wlo) := by
    apply div_le_div₀ (by positivity) _ (by positivity) (mul_le_mul hρs hw0lo hwlo.le
      (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left hL0abs (by positivity)
  have hb1 : 2 * μ * |L1| / (‖r1‖ * ‖w1‖)
      ≤ 2 * μ * (|Ls| + dL + rmax * pbar * W) / (ρe * wlo) := by
    apply div_le_div₀ (by positivity) _ (by positivity) (mul_le_mul hρe hw1lo hwlo.le
      (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left hL1abs (by positivity)
  -- the speed at the end
  have hsp : |‖w1‖ - ‖w0‖| ≤ (2 * wcap * pbar * W + 2 * μ / ρe + 2 * μ / ρs) / wlo := by
    refine abs_norm_sub_le_of_sq (norm_nonneg _) (norm_nonneg _) hwlo hw1lo ?_
    have e1 : ‖w1‖ ^ 2 = kEnergy μ r1 w1 + 2 * μ * ‖r1‖⁻¹ := by unfold kEnergy; ring
    have e0 : ‖w0‖ ^ 2 = kEnergy μ r0 w0 + 2 * μ * ‖r0‖⁻¹ := by unfold kEnergy; ring
    have i1 : 2 * μ * ‖r1‖⁻¹ ≤ 2 * μ / ρe := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hρe0 hρe) (by positivity)
    have i0 : 2 * μ * ‖r0‖⁻¹ ≤ 2 * μ / ρs := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hρs0 hρs) (by positivity)
    have n1 : 0 ≤ 2 * μ * ‖r1‖⁻¹ := by positivity
    have n0 : 0 ≤ 2 * μ * ‖r0‖⁻¹ := by positivity
    rw [e1, e0, abs_le]
    have hE' := abs_le.mp hE
    constructor <;> linarith [hE'.1, hE'.2]
  have hspz : |‖w1‖ - ‖z‖| ≤ (2 * wcap * pbar * W + 2 * μ / ρe + 2 * μ / ρs) / wlo + dw := by
    have h1 : |‖w0‖ - ‖z‖| ≤ dw := (abs_norm_sub_norm_le w0 z).trans hw0
    have e : ‖w1‖ - ‖z‖ = (‖w1‖ - ‖w0‖) + (‖w0‖ - ‖z‖) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add hsp h1)
  -- the main comparison
  have hunit : ‖unitVec w0 - unitVec z‖ ≤ 2 * dw / wlo :=
    (norm_unitVec_sub_le hwlo hw0lo hz).trans
      (div_le_div_of_nonneg_right (by linarith) hwlo.le)
  have key : ‖(Ls • perp w1 + (μ / ‖z‖) • w1) - (Ls • perp z - (μ / ‖z‖) • z)‖
      ≤ 2 * rmax * wcap * pbar * W
          + 2 * μ * (|Ls| + dL + rmax * pbar * W) / (ρe * wlo)
          + 2 * μ * (|Ls| + dL) / (ρs * wlo)
          + (dL + rmax * pbar * W) * wcap
          + μ * ((2 * wcap * pbar * W + 2 * μ / ρe + 2 * μ / ρs) / wlo + dw) / ‖z‖
          + (|Ls| + dL) * dw + dL * ‖z‖ + 2 * μ * dw / wlo := by
    have split : (Ls • perp w1 + (μ / ‖z‖) • w1) - (Ls • perp z - (μ / ‖z‖) • z)
        = ((Ls - L1) • perp w1 + ((μ / ‖z‖) * (‖w1‖ - ‖z‖)) • unitVec w1)
          - (eccV μ r1 w1 - (L1 • perp w1 + (1 * μ / ‖w1‖) • w1))
          + (eccV μ r1 w1 - eccV μ r0 w0)
          + (eccV μ r0 w0 - (L0 • perp w0 + (-1 * μ / ‖w0‖) • w0))
          + (L0 • perp (w0 - z) + (L0 - Ls) • perp z - μ • (unitVec w0 - unitVec z)) := by
      have hw1' : ‖w1‖ ≠ 0 := norm_ne_zero_iff.mpr hw1n
      have hw0' : ‖w0‖ ≠ 0 := norm_ne_zero_iff.mpr hw0n
      have hz' : ‖z‖ ≠ 0 := hzn.ne'
      have a1 : (1 * μ / ‖w1‖) • w1 = μ • unitVec w1 := by
        unfold unitVec; rw [smul_smul]; congr 1; field_simp
      have a2 : (-1 * μ / ‖w0‖) • w0 = -(μ • unitVec w0) := by
        unfold unitVec; rw [smul_smul, ← neg_smul]; congr 1; field_simp
      have a3 : (μ / ‖z‖) • w1 = ((μ / ‖z‖) * ‖w1‖) • unitVec w1 := by
        unfold unitVec; rw [smul_smul, mul_assoc, mul_inv_cancel₀ hw1', mul_one]
      have a4 : (μ / ‖z‖) • z = μ • unitVec z := by
        unfold unitVec; rw [smul_smul, div_eq_mul_inv]
      have a5 : ((μ / ‖z‖) * (‖w1‖ - ‖z‖)) • unitVec w1
          = ((μ / ‖z‖) * ‖w1‖) • unitVec w1 - μ • unitVec w1 := by
        rw [← sub_smul, mul_sub, div_mul_cancel₀ μ hz']
      rw [a1, a2, a3, a4, a5, perp_sub]
      module
    rw [split]
    have t1 : ‖(Ls - L1) • perp w1 + ((μ / ‖z‖) * (‖w1‖ - ‖z‖)) • unitVec w1‖
        ≤ (dL + rmax * pbar * W) * wcap
          + μ * ((2 * wcap * pbar * W + 2 * μ / ρe + 2 * μ / ρs) / wlo + dw) / ‖z‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, norm_perp, Real.norm_eq_abs]
        exact mul_le_mul hL1Ls hcap1 (norm_nonneg _) (by positivity)
      · rw [norm_smul, norm_unitVec hw1n, mul_one, Real.norm_eq_abs, abs_mul,
          abs_of_pos hκ]
        calc μ / ‖z‖ * |‖w1‖ - ‖z‖|
            ≤ μ / ‖z‖ * ((2 * wcap * pbar * W + 2 * μ / ρe + 2 * μ / ρs) / wlo + dw) :=
              mul_le_mul_of_nonneg_left hspz hκ.le
          _ = _ := by ring
    have t5 : ‖L0 • perp (w0 - z) + (L0 - Ls) • perp z - μ • (unitVec w0 - unitVec z)‖
        ≤ (|Ls| + dL) * dw + dL * ‖z‖ + 2 * μ * dw / wlo := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_smul, norm_perp, Real.norm_eq_abs]
        exact mul_le_mul hL0abs hw0 (norm_nonneg _) (by positivity)
      · rw [norm_smul, norm_perp, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hL0 (norm_nonneg _)
      · rw [norm_smul, Real.norm_of_nonneg hμpos.le]
        calc μ * ‖unitVec w0 - unitVec z‖ ≤ μ * (2 * dw / wlo) :=
              mul_le_mul_of_nonneg_left hunit hμpos.le
          _ = 2 * μ * dw / wlo := by ring
    have habs5 : ∀ p q r s u : Pt, ‖p - q + r + s + u‖ ≤ ‖p‖ + ‖q‖ + ‖r‖ + ‖s‖ + ‖u‖ := by
      intro p q r s u
      calc ‖p - q + r + s + u‖ ≤ ‖p - q + r + s‖ + ‖u‖ := norm_add_le _ _
        _ ≤ ‖p - q + r‖ + ‖s‖ + ‖u‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ‖p - q‖ + ‖r‖ + ‖s‖ + ‖u‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ‖p‖ + ‖q‖ + ‖r‖ + ‖s‖ + ‖u‖ := by gcongr; exact norm_sub_le _ _
    refine (habs5 _ _ _ _ _).trans ?_
    linarith [hf0.trans hb0, hf1.trans hb1]
  exact norm_sub_turnMap_le hκ key

end CollinearScattering
