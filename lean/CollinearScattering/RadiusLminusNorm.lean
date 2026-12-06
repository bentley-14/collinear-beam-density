import CollinearScattering.RadiusEplusNorm

/-!
# Operator norms of 3 × 3 matrices from entrywise bounds (Frobenius norm)

The analogue of `RadiusEplusNorm.lean` for the explicit radius at `L⁻` (`RadiusLminus*.lean`), where the
unstable and the stable coordinates are both three-dimensional.
-/

namespace CollinearScattering.RadiusLminus

open CollinearScattering.RadiusEplus

lemma eNorm3 (x : EuclideanSpace ℝ (Fin 3)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

lemma cs3 (m0 m1 m2 x0 x1 x2 : ℝ) :
    (m0 * x0 + m1 * x1 + m2 * x2) ^ 2 ≤ (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) := by
  nlinarith [sq_nonneg (m0 * x1 - m1 * x0), sq_nonneg (m0 * x2 - m2 * x0),
    sq_nonneg (m1 * x2 - m2 * x1)]

lemma op33 {v x : EuclideanSpace ℝ (Fin 3)}
    {m00 m01 m02 m10 m11 m12 m20 m21 m22 F : ℝ} (hF : 0 ≤ F)
    (h0 : v 0 = m00 * x 0 + m01 * x 1 + m02 * x 2)
    (h1 : v 1 = m10 * x 0 + m11 * x 1 + m12 * x 2)
    (h2 : v 2 = m20 * x 0 + m21 * x 1 + m22 * x 2)
    (hm : m00 ^ 2 + m01 ^ 2 + m02 ^ 2 + m10 ^ 2 + m11 ^ 2 + m12 ^ 2
      + m20 ^ 2 + m21 ^ 2 + m22 ^ 2 ≤ F ^ 2) :
    ‖v‖ ≤ F * ‖x‖ := by
  apply norm_le_of_sq (norm_nonneg _) (norm_nonneg _) hF
  rw [eNorm3, eNorm3, h0, h1, h2]
  have c0 := cs3 m00 m01 m02 (x 0) (x 1) (x 2)
  have c1 := cs3 m10 m11 m12 (x 0) (x 1) (x 2)
  have c2 := cs3 m20 m21 m22 (x 0) (x 1) (x 2)
  have hx : 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by positivity
  calc _ ≤ (m00 ^ 2 + m01 ^ 2 + m02 ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)
        + (m10 ^ 2 + m11 ^ 2 + m12 ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)
        + (m20 ^ 2 + m21 ^ 2 + m22 ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by linarith
    _ = (m00 ^ 2 + m01 ^ 2 + m02 ^ 2 + m10 ^ 2 + m11 ^ 2 + m12 ^ 2
        + m20 ^ 2 + m21 ^ 2 + m22 ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hm hx

/-- Components are bounded by the Euclidean norm. -/
lemma abs_le_of_norm3 {x : EuclideanSpace ℝ (Fin 3)} {ρ : ℝ} (h : ‖x‖ ≤ ρ) (i : Fin 3) :
    |x i| ≤ ρ := by
  have e := eNorm3 x
  have hsq : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have := (sq_le_sq.mp hsq).trans_eq (abs_norm x)
  linarith

end CollinearScattering.RadiusLminus
