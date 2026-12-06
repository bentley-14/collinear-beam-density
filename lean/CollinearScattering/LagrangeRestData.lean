import CollinearScattering.LagrangeLinearization
import CollinearScattering.EulerRestData

/-!
# The hypotheses of the manifold theorems at the Lagrange collision point

The derivative of the reduced field at `L⁻` (`fderiv_Lminus`) is diagonalizable over the reals.
Its eigenvalues are `√6/2` (angular momentum), `-√6` (the direction off the collision manifold),
and `lamP = √6 (1 + √13)/4 > 0`, `lamM = √6 (1 - √13)/4 < 0`, each twice (the shape). With
`s = √6`, `t = √13` the eigenvectors, in the coordinates `(x, y, a, b, c, d)`, are

* `√6/2`: `e_b + e_c`;  `-√6`: `-e_a + e_d`;
* `lamP`: `-s(7+t) e_x + (15+6t) e_b + 27 e_c` and `-s(7+t) e_y - (15+6t) e_a + 27 e_d`;
* `lamM`: the same with `t` replaced by `-t`.

`frame` is the change of coordinates to the eigencoordinates, three unstable and three stable.
In these coordinates the linear part is `A ⊕ D` with `A = diag(√6/2, lamP, lamP)` and
`D = diag(-√6, lamM, lamM)` (`linear_part`), so `⟨x, A x⟩ ≥ (√6/2) |x|²` and
`⟨y, D y⟩ ≤ -bL |y|²` with `bL = √6 (√13 - 1)/4`.

`exists_restData_Lminus`: for every `ℓ` with `0 < ℓ < √6/2` there is `ρ₀ > 0` such that the
hypotheses `RestData` of the manifold theorems hold at `L⁻` in the coordinates `frame`, with
constants `a = √6/2`, `b = bL` and remainder `ℓ`, on every ball of radius `ρ ≤ ρ₀`, and no state of
the ball has a collision of body 2. The radius is not explicit.
-/

namespace CollinearScattering.Reduced.LagrangeFrame

open RestMargins
open scoped RealInnerProductSpace

noncomputable section

lemma sqrt_thirteen_sq : (√13 : ℝ) ^ 2 = 13 := Real.sq_sqrt (by norm_num)

lemma three_lt_sqrt_thirteen : (3 : ℝ) < √13 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

lemma sqrt_thirteen_le_five : (√13 : ℝ) ≤ 5 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

def lamP : ℝ := √6 * (1 + √13) / 4
def lamM : ℝ := √6 * (1 - √13) / 4
def bL : ℝ := √6 * (√13 - 1) / 4

lemma sqrt_six_pos : (0 : ℝ) < √6 := Real.sqrt_pos.mpr (by norm_num)

lemma lamM_eq : lamM = -bL := by unfold lamM bL; ring

lemma half_lt_bL : √6 / 2 < bL := by
  unfold bL
  nlinarith [mul_pos sqrt_six_pos (sub_pos.mpr three_lt_sqrt_thirteen)]

lemma bL_le : bL ≤ √6 := by
  unfold bL
  nlinarith [mul_nonneg sqrt_six_pos.le (sub_nonneg.mpr sqrt_thirteen_le_five)]

lemma half_le_lamP : √6 / 2 ≤ lamP := by
  unfold lamP
  nlinarith [mul_pos sqrt_six_pos (sub_pos.mpr three_lt_sqrt_thirteen), sqrt_six_pos]

/-! ## The frame -/

/-- The eigencoordinates at `L⁻` on plain coordinate spaces: unstable, then stable. -/
def frame₀ : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) × (Fin 3 → ℝ) where
  toFun w := (![(w 4 + w 3 + √6 * w 0) / 2,
      (w 4 - w 3 - √6 * w 0) / 108 - √13 * (2 * √6 * w 0 + 7 * (w 4 - w 3)) / 1404,
      (w 5 + w 2 - √6 * w 1) / 108 - √13 * (2 * √6 * w 1 + 7 * (w 5 + w 2)) / 1404],
    ![(w 5 - w 2 + √6 * w 1) / 2,
      (w 4 - w 3 - √6 * w 0) / 108 + √13 * (2 * √6 * w 0 + 7 * (w 4 - w 3)) / 1404,
      (w 5 + w 2 - √6 * w 1) / 108 + √13 * (2 * √6 * w 1 + 7 * (w 5 + w 2)) / 1404])
  invFun z := ![-(√6 * (7 + √13)) * z.1 1 - √6 * (7 - √13) * z.2 1,
    -(√6 * (7 + √13)) * z.1 2 - √6 * (7 - √13) * z.2 2,
    -z.2 0 - (15 + 6 * √13) * z.1 2 - (15 - 6 * √13) * z.2 2,
    z.1 0 + (15 + 6 * √13) * z.1 1 + (15 - 6 * √13) * z.2 1,
    z.1 0 + 27 * z.1 1 + 27 * z.2 1,
    z.2 0 + 27 * z.1 2 + 27 * z.2 2]
  map_add' w w' := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · fin_cases i
      · show ((w 4 + w' 4) + (w 3 + w' 3) + √6 * (w 0 + w' 0)) / 2
          = ((w 4 + w 3 + √6 * w 0) / 2) + ((w' 4 + w' 3 + √6 * w' 0) / 2)
        ring
      · show ((w 4 + w' 4) - (w 3 + w' 3) - √6 * (w 0 + w' 0)) / 108 - √13 * (2 * √6 * (w 0 + w' 0) + 7 * ((w 4 + w' 4) - (w 3 + w' 3))) / 1404
          = ((w 4 - w 3 - √6 * w 0) / 108 - √13 * (2 * √6 * w 0 + 7 * (w 4 - w 3)) / 1404) + ((w' 4 - w' 3 - √6 * w' 0) / 108 - √13 * (2 * √6 * w' 0 + 7 * (w' 4 - w' 3)) / 1404)
        ring
      · show ((w 5 + w' 5) + (w 2 + w' 2) - √6 * (w 1 + w' 1)) / 108 - √13 * (2 * √6 * (w 1 + w' 1) + 7 * ((w 5 + w' 5) + (w 2 + w' 2))) / 1404
          = ((w 5 + w 2 - √6 * w 1) / 108 - √13 * (2 * √6 * w 1 + 7 * (w 5 + w 2)) / 1404) + ((w' 5 + w' 2 - √6 * w' 1) / 108 - √13 * (2 * √6 * w' 1 + 7 * (w' 5 + w' 2)) / 1404)
        ring
    · fin_cases i
      · show ((w 5 + w' 5) - (w 2 + w' 2) + √6 * (w 1 + w' 1)) / 2
          = ((w 5 - w 2 + √6 * w 1) / 2) + ((w' 5 - w' 2 + √6 * w' 1) / 2)
        ring
      · show ((w 4 + w' 4) - (w 3 + w' 3) - √6 * (w 0 + w' 0)) / 108 + √13 * (2 * √6 * (w 0 + w' 0) + 7 * ((w 4 + w' 4) - (w 3 + w' 3))) / 1404
          = ((w 4 - w 3 - √6 * w 0) / 108 + √13 * (2 * √6 * w 0 + 7 * (w 4 - w 3)) / 1404) + ((w' 4 - w' 3 - √6 * w' 0) / 108 + √13 * (2 * √6 * w' 0 + 7 * (w' 4 - w' 3)) / 1404)
        ring
      · show ((w 5 + w' 5) + (w 2 + w' 2) - √6 * (w 1 + w' 1)) / 108 + √13 * (2 * √6 * (w 1 + w' 1) + 7 * ((w 5 + w' 5) + (w 2 + w' 2))) / 1404
          = ((w 5 + w 2 - √6 * w 1) / 108 + √13 * (2 * √6 * w 1 + 7 * (w 5 + w 2)) / 1404) + ((w' 5 + w' 2 - √6 * w' 1) / 108 + √13 * (2 * √6 * w' 1 + 7 * (w' 5 + w' 2)) / 1404)
        ring
  map_smul' k w := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · fin_cases i
      · show ((k * w 4) + (k * w 3) + √6 * (k * w 0)) / 2
          = k * ((w 4 + w 3 + √6 * w 0) / 2)
        ring
      · show ((k * w 4) - (k * w 3) - √6 * (k * w 0)) / 108 - √13 * (2 * √6 * (k * w 0) + 7 * ((k * w 4) - (k * w 3))) / 1404
          = k * ((w 4 - w 3 - √6 * w 0) / 108 - √13 * (2 * √6 * w 0 + 7 * (w 4 - w 3)) / 1404)
        ring
      · show ((k * w 5) + (k * w 2) - √6 * (k * w 1)) / 108 - √13 * (2 * √6 * (k * w 1) + 7 * ((k * w 5) + (k * w 2))) / 1404
          = k * ((w 5 + w 2 - √6 * w 1) / 108 - √13 * (2 * √6 * w 1 + 7 * (w 5 + w 2)) / 1404)
        ring
    · fin_cases i
      · show ((k * w 5) - (k * w 2) + √6 * (k * w 1)) / 2
          = k * ((w 5 - w 2 + √6 * w 1) / 2)
        ring
      · show ((k * w 4) - (k * w 3) - √6 * (k * w 0)) / 108 + √13 * (2 * √6 * (k * w 0) + 7 * ((k * w 4) - (k * w 3))) / 1404
          = k * ((w 4 - w 3 - √6 * w 0) / 108 + √13 * (2 * √6 * w 0 + 7 * (w 4 - w 3)) / 1404)
        ring
      · show ((k * w 5) + (k * w 2) - √6 * (k * w 1)) / 108 + √13 * (2 * √6 * (k * w 1) + 7 * ((k * w 5) + (k * w 2))) / 1404
          = k * ((w 5 + w 2 - √6 * w 1) / 108 + √13 * (2 * √6 * w 1 + 7 * (w 5 + w 2)) / 1404)
        ring
  left_inv w := by
    funext i
    fin_cases i
    · show -(√6 * (7 + √13)) * ((w 4 - w 3 - √6 * w 0) / 108 - √13 * (2 * √6 * w 0 + 7 * (w 4 - w 3)) / 1404) - √6 * (7 - √13) * ((w 4 - w 3 - √6 * w 0) / 108 + √13 * (2 * √6 * w 0 + 7 * (w 4 - w 3)) / 1404)
        = w 0
      linear_combination (√13^2*w 0/351 + 7*w 0/54) * sqrt_six_sq + (-7*√6*w 3/702 + 7*√6*w 4/702 + 2*w 0/117) * sqrt_thirteen_sq
    · show -(√6 * (7 + √13)) * ((w 5 + w 2 - √6 * w 1) / 108 - √13 * (2 * √6 * w 1 + 7 * (w 5 + w 2)) / 1404) - √6 * (7 - √13) * ((w 5 + w 2 - √6 * w 1) / 108 + √13 * (2 * √6 * w 1 + 7 * (w 5 + w 2)) / 1404)
        = w 1
      linear_combination (√13^2*w 1/351 + 7*w 1/54) * sqrt_six_sq + (7*√6*w 2/702 + 7*√6*w 5/702 + 2*w 1/117) * sqrt_thirteen_sq
    · show -((w 5 - w 2 + √6 * w 1) / 2) - (15 + 6 * √13) * ((w 5 + w 2 - √6 * w 1) / 108 - √13 * (2 * √6 * w 1 + 7 * (w 5 + w 2)) / 1404) - (15 - 6 * √13) * ((w 5 + w 2 - √6 * w 1) / 108 + √13 * (2 * √6 * w 1 + 7 * (w 5 + w 2)) / 1404)
        = w 2
      linear_combination (2*√6*w 1/117 + 7*w 2/117 + 7*w 5/117) * sqrt_thirteen_sq
    · show ((w 4 + w 3 + √6 * w 0) / 2) + (15 + 6 * √13) * ((w 4 - w 3 - √6 * w 0) / 108 - √13 * (2 * √6 * w 0 + 7 * (w 4 - w 3)) / 1404) + (15 - 6 * √13) * ((w 4 - w 3 - √6 * w 0) / 108 + √13 * (2 * √6 * w 0 + 7 * (w 4 - w 3)) / 1404)
        = w 3
      linear_combination (-2*√6*w 0/117 + 7*w 3/117 - 7*w 4/117) * sqrt_thirteen_sq
    · show ((w 4 + w 3 + √6 * w 0) / 2) + 27 * ((w 4 - w 3 - √6 * w 0) / 108 - √13 * (2 * √6 * w 0 + 7 * (w 4 - w 3)) / 1404) + 27 * ((w 4 - w 3 - √6 * w 0) / 108 + √13 * (2 * √6 * w 0 + 7 * (w 4 - w 3)) / 1404)
        = w 4
      ring
    · show ((w 5 - w 2 + √6 * w 1) / 2) + 27 * ((w 5 + w 2 - √6 * w 1) / 108 - √13 * (2 * √6 * w 1 + 7 * (w 5 + w 2)) / 1404) + 27 * ((w 5 + w 2 - √6 * w 1) / 108 + √13 * (2 * √6 * w 1 + 7 * (w 5 + w 2)) / 1404)
        = w 5
      ring
  right_inv z := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · fin_cases i
      · show ((z.1 0 + 27 * z.1 1 + 27 * z.2 1) + (z.1 0 + (15 + 6 * √13) * z.1 1 + (15 - 6 * √13) * z.2 1) + √6 * (-(√6 * (7 + √13)) * z.1 1 - √6 * (7 - √13) * z.2 1)) / 2
          = z.1 0
        linear_combination (-√13*z.1 1/2 + √13*z.2 1/2 - 7*z.1 1/2 - 7*z.2 1/2) * sqrt_six_sq
      · show ((z.1 0 + 27 * z.1 1 + 27 * z.2 1) - (z.1 0 + (15 + 6 * √13) * z.1 1 + (15 - 6 * √13) * z.2 1) - √6 * (-(√6 * (7 + √13)) * z.1 1 - √6 * (7 - √13) * z.2 1)) / 108 - √13 * (2 * √6 * (-(√6 * (7 + √13)) * z.1 1 - √6 * (7 - √13) * z.2 1) + 7 * ((z.1 0 + 27 * z.1 1 + 27 * z.2 1) - (z.1 0 + (15 + 6 * √13) * z.1 1 + (15 - 6 * √13) * z.2 1))) / 1404
          = z.1 1
        linear_combination (√13^2*z.1 1/702 - √13^2*z.2 1/702 + √13*z.1 1/52 + √13*z.2 1/1404 + 7*z.1 1/108 + 7*z.2 1/108) * sqrt_six_sq + (z.1 1/26 - z.2 1/26) * sqrt_thirteen_sq
      · show ((z.2 0 + 27 * z.1 2 + 27 * z.2 2) + (-z.2 0 - (15 + 6 * √13) * z.1 2 - (15 - 6 * √13) * z.2 2) - √6 * (-(√6 * (7 + √13)) * z.1 2 - √6 * (7 - √13) * z.2 2)) / 108 - √13 * (2 * √6 * (-(√6 * (7 + √13)) * z.1 2 - √6 * (7 - √13) * z.2 2) + 7 * ((z.2 0 + 27 * z.1 2 + 27 * z.2 2) + (-z.2 0 - (15 + 6 * √13) * z.1 2 - (15 - 6 * √13) * z.2 2))) / 1404
          = z.1 2
        linear_combination (√13^2*z.1 2/702 - √13^2*z.2 2/702 + √13*z.1 2/52 + √13*z.2 2/1404 + 7*z.1 2/108 + 7*z.2 2/108) * sqrt_six_sq + (z.1 2/26 - z.2 2/26) * sqrt_thirteen_sq
    · fin_cases i
      · show ((z.2 0 + 27 * z.1 2 + 27 * z.2 2) - (-z.2 0 - (15 + 6 * √13) * z.1 2 - (15 - 6 * √13) * z.2 2) + √6 * (-(√6 * (7 + √13)) * z.1 2 - √6 * (7 - √13) * z.2 2)) / 2
          = z.2 0
        linear_combination (-√13*z.1 2/2 + √13*z.2 2/2 - 7*z.1 2/2 - 7*z.2 2/2) * sqrt_six_sq
      · show ((z.1 0 + 27 * z.1 1 + 27 * z.2 1) - (z.1 0 + (15 + 6 * √13) * z.1 1 + (15 - 6 * √13) * z.2 1) - √6 * (-(√6 * (7 + √13)) * z.1 1 - √6 * (7 - √13) * z.2 1)) / 108 + √13 * (2 * √6 * (-(√6 * (7 + √13)) * z.1 1 - √6 * (7 - √13) * z.2 1) + 7 * ((z.1 0 + 27 * z.1 1 + 27 * z.2 1) - (z.1 0 + (15 + 6 * √13) * z.1 1 + (15 - 6 * √13) * z.2 1))) / 1404
          = z.2 1
        linear_combination (-√13^2*z.1 1/702 + √13^2*z.2 1/702 - √13*z.1 1/1404 - √13*z.2 1/52 + 7*z.1 1/108 + 7*z.2 1/108) * sqrt_six_sq + (-z.1 1/26 + z.2 1/26) * sqrt_thirteen_sq
      · show ((z.2 0 + 27 * z.1 2 + 27 * z.2 2) + (-z.2 0 - (15 + 6 * √13) * z.1 2 - (15 - 6 * √13) * z.2 2) - √6 * (-(√6 * (7 + √13)) * z.1 2 - √6 * (7 - √13) * z.2 2)) / 108 + √13 * (2 * √6 * (-(√6 * (7 + √13)) * z.1 2 - √6 * (7 - √13) * z.2 2) + 7 * ((z.2 0 + 27 * z.1 2 + 27 * z.2 2) + (-z.2 0 - (15 + 6 * √13) * z.1 2 - (15 - 6 * √13) * z.2 2))) / 1404
          = z.2 2
        linear_combination (-√13^2*z.1 2/702 + √13^2*z.2 2/702 - √13*z.1 2/1404 - √13*z.2 2/52 + 7*z.1 2/108 + 7*z.2 2/108) * sqrt_six_sq + (-z.1 2/26 + z.2 2/26) * sqrt_thirteen_sq

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **The eigencoordinates at the Lagrange collision point.** -/
def frame : (Fin 6 → ℝ) ≃L[ℝ] E3 × E3 :=
  frame₀.toContinuousLinearEquiv.trans
    (ContinuousLinearEquiv.prodCongr (EuclideanSpace.equiv (Fin 3) ℝ).symm
      (EuclideanSpace.equiv (Fin 3) ℝ).symm)

/-! ## The linear part in the frame -/

/-- The unstable block `diag(√6/2, lamP, lamP)`. -/
def A : E3 →L[ℝ] E3 :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] E3).comp
    ((ContinuousLinearMap.pi fun i : Fin 3 =>
        (![√6 / 2, lamP, lamP] i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
      ((EuclideanSpace.equiv (Fin 3) ℝ) : E3 →L[ℝ] (Fin 3 → ℝ)))

/-- The stable block `diag(-√6, lamM, lamM)`. -/
def D : E3 →L[ℝ] E3 :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] E3).comp
    ((ContinuousLinearMap.pi fun i : Fin 3 =>
        (![-√6, lamM, lamM] i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
      ((EuclideanSpace.equiv (Fin 3) ℝ) : E3 →L[ℝ] (Fin 3 → ℝ)))

lemma A_0 (x : E3) : (A x) 0 = √6 / 2 * x 0 := rfl
lemma A_1 (x : E3) : (A x) 1 = lamP * x 1 := rfl
lemma A_2 (x : E3) : (A x) 2 = lamP * x 2 := rfl
lemma D_0 (y : E3) : (D y) 0 = -√6 * y 0 := rfl
lemma D_1 (y : E3) : (D y) 1 = lamM * y 1 := rfl
lemma D_2 (y : E3) : (D y) 2 = lamM * y 2 := rfl

lemma inner3 (x y : E3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

lemma norm3 (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner3]
  ring

/-- The unstable block expands at the rate `√6/2` at least. -/
theorem A_form (x : E3) : √6 / 2 * ‖x‖ ^ 2 ≤ ⟪x, A x⟫ := by
  rw [norm3, inner3, A_0, A_1, A_2]
  have h1 := mul_nonneg (sub_nonneg.mpr half_le_lamP) (sq_nonneg (x 1))
  have h2 := mul_nonneg (sub_nonneg.mpr half_le_lamP) (sq_nonneg (x 2))
  linarith

/-- The stable block contracts at the rate `bL` at least. -/
theorem D_form (y : E3) : ⟪y, D y⟫ ≤ -bL * ‖y‖ ^ 2 := by
  rw [norm3, inner3, D_0, D_1, D_2, lamM_eq]
  have h1 := mul_nonneg (sub_nonneg.mpr bL_le) (sq_nonneg (y 0))
  linarith

/-- **The linear part of the reduced field at `L⁻` in the frame is `A ⊕ D`.** -/
theorem linear_part (z : E3 × E3) :
    frame (fderiv ℝ fieldVec Lminus.toVec (frame.symm z)) = (A z.1, D z.2) := by
  have h : fderiv ℝ fieldVec Lminus.toVec (frame.symm z) = frame.symm (A z.1, D z.2) := by
    rw [fderiv_Lminus]
    funext i
    fin_cases i
    · show √6 * (-(√6 * (7 + √13)) * z.1 1 - √6 * (7 - √13) * z.2 1) - (z.1 0 + (15 + 6 * √13) * z.1 1 + (15 - 6 * √13) * z.2 1) + (z.1 0 + 27 * z.1 1 + 27 * z.2 1)
        = -(√6 * (7 + √13)) * (√6 * (1 + √13) / 4 * z.1 1) - √6 * (7 - √13) * (√6 * (1 - √13) / 4 * z.2 1)
      linear_combination (√13^2*z.1 1/4 + √13^2*z.2 1/4 + √13*z.1 1 - √13*z.2 1 - 21*z.1 1/4 - 21*z.2 1/4) * sqrt_six_sq + (3*z.1 1/2 + 3*z.2 1/2) * sqrt_thirteen_sq
    · show √6 * (-(√6 * (7 + √13)) * z.1 2 - √6 * (7 - √13) * z.2 2) + (-z.2 0 - (15 + 6 * √13) * z.1 2 - (15 - 6 * √13) * z.2 2) + (z.2 0 + 27 * z.1 2 + 27 * z.2 2)
        = -(√6 * (7 + √13)) * (√6 * (1 + √13) / 4 * z.1 2) - √6 * (7 - √13) * (√6 * (1 - √13) / 4 * z.2 2)
      linear_combination (√13^2*z.1 2/4 + √13^2*z.2 2/4 + √13*z.1 2 - √13*z.2 2 - 21*z.1 2/4 - 21*z.2 2/4) * sqrt_six_sq + (3*z.1 2/2 + 3*z.2 2/2) * sqrt_thirteen_sq
    · show 27 / 4 * (-(√6 * (7 + √13)) * z.1 2 - √6 * (7 - √13) * z.2 2) - √6 / 4 * (-z.2 0 - (15 + 6 * √13) * z.1 2 - (15 - 6 * √13) * z.2 2) + 3 * √6 / 4 * (z.2 0 + 27 * z.1 2 + 27 * z.2 2)
        = -(-√6 * z.2 0) - (15 + 6 * √13) * (√6 * (1 + √13) / 4 * z.1 2) - (15 - 6 * √13) * (√6 * (1 - √13) / 4 * z.2 2)
      linear_combination (3*√6*z.1 2/2 + 3*√6*z.2 2/2) * sqrt_thirteen_sq
    · show -(9 / 4) * (-(√6 * (7 + √13)) * z.1 1 - √6 * (7 - √13) * z.2 1) + √6 / 2 * (z.1 0 + (15 + 6 * √13) * z.1 1 + (15 - 6 * √13) * z.2 1)
        = (√6 / 2 * z.1 0) + (15 + 6 * √13) * (√6 * (1 + √13) / 4 * z.1 1) + (15 - 6 * √13) * (√6 * (1 - √13) / 4 * z.2 1)
      linear_combination (-3*√6*z.1 1/2 - 3*√6*z.2 1/2) * sqrt_thirteen_sq
    · show -(3 / 4) * (-(√6 * (7 + √13)) * z.1 1 - √6 * (7 - √13) * z.2 1) + √6 * (z.1 0 + (15 + 6 * √13) * z.1 1 + (15 - 6 * √13) * z.2 1) - √6 / 2 * (z.1 0 + 27 * z.1 1 + 27 * z.2 1)
        = (√6 / 2 * z.1 0) + 27 * (√6 * (1 + √13) / 4 * z.1 1) + 27 * (√6 * (1 - √13) / 4 * z.2 1)
      ring
    · show -(21 / 4) * (-(√6 * (7 + √13)) * z.1 2 - √6 * (7 - √13) * z.2 2) - √6 / 4 * (-z.2 0 - (15 + 6 * √13) * z.1 2 - (15 - 6 * √13) * z.2 2) - 5 * √6 / 4 * (z.2 0 + 27 * z.1 2 + 27 * z.2 2)
        = (-√6 * z.2 0) + 27 * (√6 * (1 + √13) / 4 * z.1 2) + 27 * (√6 * (1 - √13) / 4 * z.2 2)
      ring
  rw [h]
  exact frame.apply_symm_apply _

/-- **The hypotheses of the manifold theorems at the Lagrange collision point, on small
balls.** -/
theorem exists_restData_Lminus {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓa : ℓ < √6 / 2) :
    ∃ ρ₀ > 0, ∀ ρ, 0 ≤ ρ → ρ ≤ ρ₀ →
      RestData (adaptedU fieldVec Lminus.toVec frame) (adaptedS fieldVec Lminus.toVec frame) A D
        (fun z => (ContinuousLinearMap.fst ℝ E3 E3).comp (adaptedD fieldVec Lminus.toVec frame z))
        (fun z => (ContinuousLinearMap.snd ℝ E3 E3).comp (adaptedD fieldVec Lminus.toVec frame z))
        (√6 / 2) bL ℓ ρ ∧
      ∀ z ∈ Metric.closedBall (0 : E3 × E3) ρ,
        (State.ofVec (Lminus.toVec + frame.symm z)).Regular := by
  have h6 := sqrt_six_pos
  have hb := half_lt_bL
  obtain ⟨ρ₁, hρ₁, h⟩ := exists_restData_of_contDiffAt fieldVec_Lminus frame
    (by positivity : (0 : ℝ) < √6 / 2) (by linarith : (0 : ℝ) < bL) hℓ hℓa (by linarith)
    A_form D_form (contDiffAt_fieldVec Lminus_regular) linear_part
  set n : ℝ := ‖(frame.symm : E3 × E3 →L[ℝ] (Fin 6 → ℝ))‖ with hn
  have hn0 : 0 ≤ n := by positivity
  refine ⟨min ρ₁ (1 / (4 * (n + 1))), lt_min hρ₁ (by positivity), fun ρ h0 hρ =>
    ⟨h ρ h0 (hρ.trans (min_le_left _ _)), ?_⟩⟩
  refine regular_on_adapted_ball Lminus rfl frame ?_
  have h1 : ρ ≤ 1 / (4 * (n + 1)) := hρ.trans (min_le_right _ _)
  calc n * ρ ≤ n * (1 / (4 * (n + 1))) := mul_le_mul_of_nonneg_left h1 hn0
    _ ≤ 1 / 4 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        linarith

end

end CollinearScattering.Reduced.LagrangeFrame
