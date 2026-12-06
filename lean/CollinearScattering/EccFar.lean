/-
For a relative state that is far out and separating (`σ = 1`) or approaching
(`σ = -1`), the eccentricity vector is `L perp w + σ (μ/|w|) w` up to `2 μ |L| / (|r| |w|)`.
Also the algebra that turns equality of eccentricity vectors into the rotation formula.
-/
import CollinearScattering.Osculating

open Filter Topology Set

namespace CollinearScattering

theorem norm_perp_unit {z : Pt} (hz : z ≠ 0) : ‖perp (unitVec z)‖ = 1 := by
  rw [norm_perp, norm_unitVec hz]

/-- Unit vectors that are nearly parallel: `‖x - σ y‖ ≤ 2 |⟨perp x, y⟩|` when
`0 ≤ σ ⟨x, y⟩`. -/
theorem norm_unit_sub_le {x y : Pt} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hs : 0 ≤ σ * (inner ℝ x y : ℝ)) : ‖x - σ • y‖ ≤ 2 * |(inner ℝ (perp x) y : ℝ)| := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = σ * (inner ℝ x y : ℝ) := ⟨_, rfl⟩
  obtain ⟨s, hsd⟩ : ∃ s : ℝ, s = (inner ℝ (perp x) y : ℝ) := ⟨_, rfl⟩
  rw [← hsd]
  rw [← hc] at hs
  have hfr := norm_sq_frame hx y
  rw [hy, ← hsd] at hfr
  have hc2 : c ^ 2 = (inner ℝ x y : ℝ) ^ 2 := by rw [hc, mul_pow, hσ, one_mul]
  have hcs : c ^ 2 + s ^ 2 = 1 := by rw [hc2]; linarith
  have hc1 : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hsq : ‖x - σ • y‖ ^ 2 = 2 - 2 * c := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx, hy, real_inner_comm x y]
    simp only [conj_trivial]
    rw [hc]
    nlinarith
  have h1 : ‖x - σ • y‖ ^ 2 ≤ (2 * |s|) ^ 2 := by
    rw [hsq, mul_pow, sq_abs]
    nlinarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1

/-- **Eccentricity vector of a far state.** -/
theorem norm_eccV_sub_le {μ : ℝ} (hμ : 0 ≤ μ) {r w : Pt} (hr : r ≠ 0) (hw : w ≠ 0) {σ : ℝ}
    (hσ : σ ^ 2 = 1) (hs : 0 ≤ σ * (inner ℝ r w : ℝ)) :
    ‖eccV μ r w - (kAng r w • perp w + (σ * μ / ‖w‖) • w)‖
      ≤ 2 * μ * |kAng r w| / (‖r‖ * ‖w‖) := by
  have hrn : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have e1 : eccV μ r w - (kAng r w • perp w + (σ * μ / ‖w‖) • w)
      = μ • (unitVec r - σ • unitVec w) := by
    unfold eccV unitVec
    have : σ * μ / ‖w‖ = μ * (σ * ‖w‖⁻¹) := by rw [div_eq_mul_inv]; ring
    rw [this]; module
  have hs' : 0 ≤ σ * (inner ℝ (unitVec r) (unitVec w) : ℝ) := by
    unfold unitVec
    rw [inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    have : 0 ≤ ‖r‖⁻¹ * ‖w‖⁻¹ := by positivity
    calc (0:ℝ) ≤ ‖r‖⁻¹ * ‖w‖⁻¹ * (σ * (inner ℝ r w : ℝ)) := mul_nonneg this hs
      _ = _ := by ring
  have h2 := norm_unit_sub_le (norm_unitVec hr) (norm_unitVec hw) hσ hs'
  have e2 : (inner ℝ (perp (unitVec r)) (unitVec w) : ℝ) = kAng r w / (‖r‖ * ‖w‖) := by
    unfold unitVec kAng
    rw [perp_smul, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    field_simp
  rw [e1, norm_smul, Real.norm_of_nonneg hμ]
  rw [e2, abs_div, abs_of_pos (by positivity : 0 < ‖r‖ * ‖w‖)] at h2
  calc μ * ‖unitVec r - σ • unitVec w‖ ≤ μ * (2 * (|kAng r w| / (‖r‖ * ‖w‖))) :=
        mul_le_mul_of_nonneg_left h2 hμ
    _ = _ := by ring

/-- The operator `z ↦ L perp z + κ z` multiplies norms by `√(L² + κ²)`; in particular it is
bounded below by `κ`. -/
theorem norm_ecc_op_ge {L κ : ℝ} (hκ : 0 ≤ κ) (z : Pt) : κ * ‖z‖ ≤ ‖L • perp z + κ • z‖ := by
  have h0 : (inner ℝ (L • perp z) (κ • z) : ℝ) = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_perp_self]; simp
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
  rw [norm_smul, norm_smul, norm_perp, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hκ] at h1
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  have : (κ * ‖z‖) ^ 2 ≤ ‖L • perp z + κ • z‖ * ‖L • perp z + κ • z‖ := by
    rw [h1]; nlinarith [mul_nonneg (abs_nonneg L) (norm_nonneg z)]
  rw [sq ‖L • perp z + κ • z‖]; exact this

/-- The rotation produced by a passage with angular momentum `L` and `κ = μ / speed`. -/
noncomputable def turnMap (L κ : ℝ) (z : Pt) : Pt :=
  (L ^ 2 + κ ^ 2)⁻¹ • ((L ^ 2 - κ ^ 2) • z + (2 * L * κ) • perp z)

theorem ecc_op_turnMap {L κ : ℝ} (hκ : 0 < κ) (z : Pt) :
    L • perp (turnMap L κ z) + κ • turnMap L κ z = L • perp z - κ • z := by
  have hpos : 0 < L ^ 2 + κ ^ 2 := by positivity
  unfold turnMap
  rw [perp_smul, perp_add, perp_smul, perp_smul, perp_perp]
  have h : (L ^ 2 + κ ^ 2)⁻¹ * (L ^ 2 + κ ^ 2) = 1 := inv_mul_cancel₀ hpos.ne'
  have e : L • (L ^ 2 + κ ^ 2)⁻¹ • ((L ^ 2 - κ ^ 2) • perp z + (2 * L * κ) • -z)
      + κ • (L ^ 2 + κ ^ 2)⁻¹ • ((L ^ 2 - κ ^ 2) • z + (2 * L * κ) • perp z)
      = ((L ^ 2 + κ ^ 2)⁻¹ * (L ^ 2 + κ ^ 2)) • (L • perp z - κ • z) := by
    module
  rw [e, h, one_smul]

/-- Stability: if `L perp w + κ w` is within `ε` of `L perp z - κ z`, then `w` is within `ε/κ`
of the turned vector. -/
theorem norm_sub_turnMap_le {L κ ε : ℝ} (hκ : 0 < κ) {w z : Pt}
    (h : ‖(L • perp w + κ • w) - (L • perp z - κ • z)‖ ≤ ε) : ‖w - turnMap L κ z‖ ≤ ε / κ := by
  have h1 := norm_ecc_op_ge (L := L) hκ.le (w - turnMap L κ z)
  have e : L • perp (w - turnMap L κ z) + κ • (w - turnMap L κ z)
      = (L • perp w + κ • w) - (L • perp z - κ • z) := by
    rw [← ecc_op_turnMap hκ z, perp_sub]; module
  rw [e] at h1
  rw [le_div_iff₀ hκ]
  linarith

end CollinearScattering
