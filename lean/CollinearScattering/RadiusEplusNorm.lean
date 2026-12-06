import Mathlib

/-!
# Operator norms of small matrices from entrywise bounds (Frobenius norm)

Used for the explicit radius at `E⁺` (`RadiusEplus*.lean`): a linear map between `ℝ²` and `ℝ⁴`
(Euclidean norms) given by its matrix has operator norm at most `F` once the squares of the entries
sum to at most `F²`; and the entrywise bounds `|m| ≤ e + k ρ` give such an `F` of the form
`E + K ρ`.
-/

namespace CollinearScattering.RadiusEplus

lemma eNorm2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

lemma eNorm4 (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]

lemma cs2 (m0 m1 x0 x1 : ℝ) : (m0 * x0 + m1 * x1) ^ 2 ≤ (m0 ^ 2 + m1 ^ 2) * (x0 ^ 2 + x1 ^ 2) := by
  nlinarith [sq_nonneg (m0 * x1 - m1 * x0)]

lemma cs4 (m0 m1 m2 m3 x0 x1 x2 x3 : ℝ) :
    (m0 * x0 + m1 * x1 + m2 * x2 + m3 * x3) ^ 2
      ≤ (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by
  nlinarith [sq_nonneg (m0 * x1 - m1 * x0), sq_nonneg (m0 * x2 - m2 * x0),
    sq_nonneg (m0 * x3 - m3 * x0), sq_nonneg (m1 * x2 - m2 * x1),
    sq_nonneg (m1 * x3 - m3 * x1), sq_nonneg (m2 * x3 - m3 * x2)]

lemma norm_le_of_sq {u v F : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hF : 0 ≤ F)
    (h : u ^ 2 ≤ F ^ 2 * v ^ 2) : u ≤ F * v := by
  have h2 : u ^ 2 ≤ (F * v) ^ 2 := by rw [mul_pow]; exact h
  exact le_of_sq_le_sq h2 (mul_nonneg hF hv)

lemma op22 {v x : EuclideanSpace ℝ (Fin 2)} {m00 m01 m10 m11 F : ℝ} (hF : 0 ≤ F)
    (h0 : v 0 = m00 * x 0 + m01 * x 1) (h1 : v 1 = m10 * x 0 + m11 * x 1)
    (hm : m00 ^ 2 + m01 ^ 2 + m10 ^ 2 + m11 ^ 2 ≤ F ^ 2) : ‖v‖ ≤ F * ‖x‖ := by
  apply norm_le_of_sq (norm_nonneg _) (norm_nonneg _) hF
  rw [eNorm2, eNorm2, h0, h1]
  have c0 := cs2 m00 m01 (x 0) (x 1)
  have c1 := cs2 m10 m11 (x 0) (x 1)
  have hx : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
  calc _ ≤ (m00 ^ 2 + m01 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) + (m10 ^ 2 + m11 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by linarith
    _ = (m00 ^ 2 + m01 ^ 2 + m10 ^ 2 + m11 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hm hx

lemma op24 {v : EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 4)}
    {m00 m01 m02 m03 m10 m11 m12 m13 F : ℝ} (hF : 0 ≤ F)
    (h0 : v 0 = m00 * x 0 + m01 * x 1 + m02 * x 2 + m03 * x 3)
    (h1 : v 1 = m10 * x 0 + m11 * x 1 + m12 * x 2 + m13 * x 3)
    (hm : m00 ^ 2 + m01 ^ 2 + m02 ^ 2 + m03 ^ 2 + m10 ^ 2 + m11 ^ 2 + m12 ^ 2 + m13 ^ 2 ≤ F ^ 2) :
    ‖v‖ ≤ F * ‖x‖ := by
  apply norm_le_of_sq (norm_nonneg _) (norm_nonneg _) hF
  rw [eNorm2, eNorm4, h0, h1]
  have c0 := cs4 m00 m01 m02 m03 (x 0) (x 1) (x 2) (x 3)
  have c1 := cs4 m10 m11 m12 m13 (x 0) (x 1) (x 2) (x 3)
  have hx : 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by positivity
  calc _ ≤ (m00 ^ 2 + m01 ^ 2 + m02 ^ 2 + m03 ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) + (m10 ^ 2 + m11 ^ 2 + m12 ^ 2 + m13 ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by linarith
    _ = (m00 ^ 2 + m01 ^ 2 + m02 ^ 2 + m03 ^ 2 + m10 ^ 2 + m11 ^ 2 + m12 ^ 2 + m13 ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hm hx

lemma op42 {v : EuclideanSpace ℝ (Fin 4)} {x : EuclideanSpace ℝ (Fin 2)}
    {m00 m01 m10 m11 m20 m21 m30 m31 F : ℝ} (hF : 0 ≤ F)
    (h0 : v 0 = m00 * x 0 + m01 * x 1) (h1 : v 1 = m10 * x 0 + m11 * x 1)
    (h2 : v 2 = m20 * x 0 + m21 * x 1) (h3 : v 3 = m30 * x 0 + m31 * x 1)
    (hm : m00 ^ 2 + m01 ^ 2 + m10 ^ 2 + m11 ^ 2 + m20 ^ 2 + m21 ^ 2 + m30 ^ 2 + m31 ^ 2 ≤ F ^ 2) :
    ‖v‖ ≤ F * ‖x‖ := by
  apply norm_le_of_sq (norm_nonneg _) (norm_nonneg _) hF
  rw [eNorm4, eNorm2, h0, h1, h2, h3]
  have c0 := cs2 m00 m01 (x 0) (x 1)
  have c1 := cs2 m10 m11 (x 0) (x 1)
  have c2 := cs2 m20 m21 (x 0) (x 1)
  have c3 := cs2 m30 m31 (x 0) (x 1)
  have hx : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
  calc _ ≤ (m00 ^ 2 + m01 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) + (m10 ^ 2 + m11 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) + (m20 ^ 2 + m21 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) + (m30 ^ 2 + m31 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by linarith
    _ = (m00 ^ 2 + m01 ^ 2 + m10 ^ 2 + m11 ^ 2 + m20 ^ 2 + m21 ^ 2 + m30 ^ 2 + m31 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hm hx

lemma op44 {v x : EuclideanSpace ℝ (Fin 4)}
    {m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33 F : ℝ} (hF : 0 ≤ F)
    (h0 : v 0 = m00 * x 0 + m01 * x 1 + m02 * x 2 + m03 * x 3)
    (h1 : v 1 = m10 * x 0 + m11 * x 1 + m12 * x 2 + m13 * x 3)
    (h2 : v 2 = m20 * x 0 + m21 * x 1 + m22 * x 2 + m23 * x 3)
    (h3 : v 3 = m30 * x 0 + m31 * x 1 + m32 * x 2 + m33 * x 3)
    (hm : m00 ^ 2 + m01 ^ 2 + m02 ^ 2 + m03 ^ 2 + m10 ^ 2 + m11 ^ 2 + m12 ^ 2 + m13 ^ 2
      + m20 ^ 2 + m21 ^ 2 + m22 ^ 2 + m23 ^ 2 + m30 ^ 2 + m31 ^ 2 + m32 ^ 2 + m33 ^ 2 ≤ F ^ 2) :
    ‖v‖ ≤ F * ‖x‖ := by
  apply norm_le_of_sq (norm_nonneg _) (norm_nonneg _) hF
  rw [eNorm4, eNorm4, h0, h1, h2, h3]
  have c0 := cs4 m00 m01 m02 m03 (x 0) (x 1) (x 2) (x 3)
  have c1 := cs4 m10 m11 m12 m13 (x 0) (x 1) (x 2) (x 3)
  have c2 := cs4 m20 m21 m22 m23 (x 0) (x 1) (x 2) (x 3)
  have c3 := cs4 m30 m31 m32 m33 (x 0) (x 1) (x 2) (x 3)
  have hx : 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by positivity
  calc _ ≤ (m00 ^ 2 + m01 ^ 2 + m02 ^ 2 + m03 ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) + (m10 ^ 2 + m11 ^ 2 + m12 ^ 2 + m13 ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) + (m20 ^ 2 + m21 ^ 2 + m22 ^ 2 + m23 ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) + (m30 ^ 2 + m31 ^ 2 + m32 ^ 2 + m33 ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by linarith
    _ = (m00 ^ 2 + m01 ^ 2 + m02 ^ 2 + m03 ^ 2 + m10 ^ 2 + m11 ^ 2 + m12 ^ 2 + m13 ^ 2 + m20 ^ 2 + m21 ^ 2 + m22 ^ 2 + m23 ^ 2 + m30 ^ 2 + m31 ^ 2 + m32 ^ 2 + m33 ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hm hx

/-- From `|m| ≤ e + k ρ` to a bound on `m²`. -/
lemma sq_le_of_abs {m e k ρ : ℝ} (h : |m| ≤ e + k * ρ) : m ^ 2 ≤ (e + k * ρ) ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  exact sq_le_sq' h1 h2

/-- Components are bounded by the Euclidean norm. -/
lemma abs_le_of_norm2 {x : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} (h : ‖x‖ ≤ ρ) (i : Fin 2) :
    |x i| ≤ ρ := by
  have e := eNorm2 x
  have hsq : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have := (sq_le_sq.mp hsq).trans_eq (abs_norm x)
  linarith

lemma abs_le_of_norm4 {x : EuclideanSpace ℝ (Fin 4)} {ρ : ℝ} (h : ‖x‖ ≤ ρ) (i : Fin 4) :
    |x i| ≤ ρ := by
  have e := eNorm4 x
  have hsq : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
      sq_nonneg (x 3)]
  have := (sq_le_sq.mp hsq).trans_eq (abs_norm x)
  linarith

end CollinearScattering.RadiusEplus
