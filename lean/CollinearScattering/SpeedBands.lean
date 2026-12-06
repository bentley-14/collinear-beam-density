import Mathlib

namespace CollinearScattering

/-- For equal masses, the median outgoing speed is in the first-turn speed band.
The three incoming magnitudes are sorted as p ≤ q ≤ p+q by collinearity and
zero momentum. The outgoing magnitudes x ≤ y ≤ z satisfy the triangle inequality. -/
theorem equal_mass_median_speed_band {p q x y z : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (htri : z ≤ x + y)
    (energy : x^2 + y^2 + z^2 = p^2 + q^2 + (p+q)^2) :
    p ≤ y ∧ y ≤ p+q := by
  have hy : 0 ≤ y := le_trans hx hxy
  have hz : 0 ≤ z := le_trans hy hyz
  have hq : 0 ≤ q := le_trans hp hpq
  constructor
  · by_contra! bad
    have hxp : x*x < p*p := mul_self_lt_mul_self hx (lt_of_le_of_lt hxy bad)
    have hyq : y*y < q*q := mul_self_lt_mul_self hy (lt_of_lt_of_le bad hpq)
    have hzp : z*z ≤ (p+q)*(p+q) := mul_self_le_mul_self hz (by linarith)
    nlinarith
  · by_contra! bad
    have hsum : 0 ≤ p+q := by positivity
    have hyy := mul_self_lt_mul_self hsum bad
    have hzz := mul_self_lt_mul_self hsum (lt_of_lt_of_le bad hyz)
    nlinarith [mul_nonneg hp hq, sq_nonneg x]

/-- Strict slack when all three sorted incident magnitudes are different and nonzero. -/
theorem equal_mass_median_speed_interior {p q x y z : ℝ}
    (hp : 0 < p) (hpq : p < q) (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (htri : z ≤ x + y)
    (energy : x^2 + y^2 + z^2 = p^2 + q^2 + (p+q)^2) :
    p < y ∧ y < p+q := by
  have hy : 0 ≤ y := le_trans hx hxy
  have hz : 0 ≤ z := le_trans hy hyz
  have hq : 0 < q := lt_trans hp hpq
  constructor
  · by_contra! bad
    have hxp := mul_self_le_mul_self hx (le_trans hxy bad)
    have hyq := mul_self_lt_mul_self hy (lt_of_le_of_lt bad hpq)
    have hzp : z*z ≤ (p+q)*(p+q) := mul_self_le_mul_self hz (by linarith)
    nlinarith
  · by_contra! bad
    have hsum : 0 ≤ p+q := by positivity
    have hyy := mul_self_le_mul_self hsum bad
    have hzz := mul_self_le_mul_self hsum (le_trans bad hyz)
    nlinarith [mul_pos hp hq, sq_nonneg x]

end CollinearScattering
