/-
A Lipschitz bound for the pair kernel on the region `‖x‖ ≥ r`, with constant 4. The two points
are arbitrary points of the region: the segment between them may pass near the origin.
-/
import CollinearScattering.Kernel

namespace CollinearScattering

theorem inv_cube_sub_aux {a b r d : ℝ} (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b)
    (hd : |a - b| ≤ d) : |(a ^ 3)⁻¹ - (b ^ 3)⁻¹| * b ≤ 3 * d / r ^ 3 := by
  have ha0 : 0 < a := lt_of_lt_of_le hr ha
  have hb0 : 0 < b := lt_of_lt_of_le hr hb
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hd
  have eq : (a ^ 3)⁻¹ - (b ^ 3)⁻¹
      = (b - a) * (1 / (a * b ^ 3) + 1 / (a ^ 2 * b ^ 2) + 1 / (a ^ 3 * b)) := by
    field_simp
    ring
  have hS : 0 < 1 / (a * b ^ 3) + 1 / (a ^ 2 * b ^ 2) + 1 / (a ^ 3 * b) := by positivity
  have eq2 : (1 / (a * b ^ 3) + 1 / (a ^ 2 * b ^ 2) + 1 / (a ^ 3 * b)) * b
      = 1 / (a * b ^ 2) + 1 / (a ^ 2 * b) + 1 / a ^ 3 := by
    field_simp
  have r2 : r ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hr.le ha 2
  have r2b : r ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hr.le hb 2
  have h1 : r ^ 3 ≤ a * b ^ 2 := by
    calc r ^ 3 = r * r ^ 2 := by ring
      _ ≤ a * b ^ 2 := mul_le_mul ha r2b (by positivity) ha0.le
  have h2 : r ^ 3 ≤ a ^ 2 * b := by
    calc r ^ 3 = r ^ 2 * r := by ring
      _ ≤ a ^ 2 * b := mul_le_mul r2 hb hr.le (by positivity)
  have h3 : r ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hr.le ha 3
  have hr3 : 0 < r ^ 3 := by positivity
  have t1 : 1 / (a * b ^ 2) ≤ 1 / r ^ 3 := one_div_le_one_div_of_le hr3 h1
  have t2 : 1 / (a ^ 2 * b) ≤ 1 / r ^ 3 := one_div_le_one_div_of_le hr3 h2
  have t3 : 1 / a ^ 3 ≤ 1 / r ^ 3 := one_div_le_one_div_of_le hr3 h3
  have hsum : (1 / (a * b ^ 3) + 1 / (a ^ 2 * b ^ 2) + 1 / (a ^ 3 * b)) * b ≤ 3 / r ^ 3 := by
    rw [eq2]
    have : (3 : ℝ) / r ^ 3 = 1 / r ^ 3 + 1 / r ^ 3 + 1 / r ^ 3 := by ring
    rw [this]
    linarith
  have hba : |b - a| ≤ d := by rw [abs_sub_comm]; exact hd
  rw [eq, abs_mul, abs_of_pos hS, mul_assoc]
  calc |b - a| * ((1 / (a * b ^ 3) + 1 / (a ^ 2 * b ^ 2) + 1 / (a ^ 3 * b)) * b)
      ≤ d * (3 / r ^ 3) := mul_le_mul hba hsum (by positivity) hd0
    _ = 3 * d / r ^ 3 := by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- (E2): on `‖x‖, ‖y‖ ≥ r > 0` the pair kernel is Lipschitz with constant
`4 / r³`. -/
theorem pairKernel_sub_le {x y : E} {r : ℝ} (hr : 0 < r) (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖) :
    ‖pairKernel x - pairKernel y‖ ≤ 4 * ‖x - y‖ / r ^ 3 := by
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le hr hx
  have hr3 : 0 < r ^ 3 := by positivity
  have split : pairKernel x - pairKernel y
      = (‖x‖ ^ 3)⁻¹ • (x - y) + ((‖x‖ ^ 3)⁻¹ - (‖y‖ ^ 3)⁻¹) • y := by
    unfold pairKernel
    rw [smul_sub, sub_smul]
    abel
  have b1 : ‖(‖x‖ ^ 3)⁻¹ • (x - y)‖ ≤ ‖x - y‖ / r ^ 3 := by
    rw [norm_smul, norm_inv, norm_pow, norm_norm, div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact inv_anti₀ hr3 (pow_le_pow_left₀ hr.le hx 3)
  have b2 : ‖((‖x‖ ^ 3)⁻¹ - (‖y‖ ^ 3)⁻¹) • y‖ ≤ 3 * ‖x - y‖ / r ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact inv_cube_sub_aux hr hx hy (abs_norm_sub_norm_le x y)
  calc ‖pairKernel x - pairKernel y‖
      ≤ ‖(‖x‖ ^ 3)⁻¹ • (x - y)‖ + ‖((‖x‖ ^ 3)⁻¹ - (‖y‖ ^ 3)⁻¹) • y‖ := by
        rw [split]; exact norm_add_le _ _
    _ ≤ ‖x - y‖ / r ^ 3 + 3 * ‖x - y‖ / r ^ 3 := add_le_add b1 b2
    _ = 4 * ‖x - y‖ / r ^ 3 := by ring

end CollinearScattering
