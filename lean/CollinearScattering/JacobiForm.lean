import CollinearScattering.Blowup
import CollinearScattering.Statement

/-!
# From the solutions of `Statement.lean` to the equations near triple collision

`Statement.lean` states Newton's equations for point masses in the plane `Pt`. This file
identifies the plane with the complex numbers, forms the Jacobi vectors

  `Z₁ = (q₃ - q₁)/√2`,  `Z₂ = √(3/2) q₂`

of a solution with three unit masses, gravitational constant `1` and centre of mass at the
origin, proves that they satisfy the Jacobi form of the equations used in `Blowup.lean`
(`hasDerivAt_jacobiV₁`, `hasDerivAt_jacobiV₂`), and concludes that the reduced state of the
solution moves along the reduced field of `CollisionManifold.lean`, at speed `1/R` in the
physical time (`reduced_of_newton`).

Bodies 1, 2, 3 are the indices `0, 1, 2`.
-/

namespace CollinearScattering

open Complex Reduced

noncomputable section

/-- The plane as the complex numbers. -/
def toC : Pt →ₗ[ℝ] ℂ where
  toFun p := ⟨p 0, p 1⟩
  map_add' p q := by apply Complex.ext <;> simp
  map_smul' c p := by apply Complex.ext <;> simp

/-- The same map as a continuous linear map. -/
def toCL : Pt →L[ℝ] ℂ := LinearMap.toContinuousLinearMap toC

lemma abs_toC (p : Pt) : ‖toC p‖ = ‖p‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply]
  congr 1
  have h0 : (toC p).re = p 0 := rfl
  have h1 : (toC p).im = p 1 := rfl
  rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, _root_.sq_abs, _root_.sq_abs]
  ring

lemma toC_injective : Function.Injective toC := by
  intro p q h
  have h0 : p 0 = q 0 := congrArg Complex.re h
  have h1 : p 1 = q 1 := congrArg Complex.im h
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma hasDerivAt_toC {f : ℝ → Pt} {f' : Pt} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun u => toC (f u)) (toC f') t :=
  toCL.hasFDerivAt.comp_hasDerivAt t hf

/-- The Kepler kernel `w / |w|³`. -/
def pk (w : ℂ) : ℂ := w / ((‖w‖ ^ 3 : ℝ) : ℂ)

lemma pk_neg (w : ℂ) : pk (-w) = -pk w := by
  simp [pk, neg_div]

lemma pk_real_mul {c : ℝ} (hc : 0 < c) (w : ℂ) : pk ((c : ℂ) * w) = pk w / (c : ℂ) ^ 2 := by
  by_cases hw : w = 0
  · simp [pk, hw]
  · have h1 : ((‖w‖ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (norm_pos_iff.mpr hw).ne'
    have h2 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    unfold pk
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    push_cast
    field_simp

lemma jacobiForce₁_eq (Z₁ Z₂ : ℂ) :
    jacobiForce₁ Z₁ Z₂ = -(b0 : ℂ) * pk Z₁ - b0 * (pk (a0 * Z₂ + b0 * Z₁) - pk (a0 * Z₂ - b0 * Z₁)) :=
  rfl

lemma jacobiForce₂_eq (Z₁ Z₂ : ℂ) :
    jacobiForce₂ Z₁ Z₂ = -(a0 : ℂ) * (pk (a0 * Z₂ + b0 * Z₁) + pk (a0 * Z₂ - b0 * Z₁)) :=
  rfl

/-- The attraction of one unit mass on another, in complex notation. -/
lemma toC_pair (u v : Pt) : toC ((1 / ‖u - v‖ ^ 3) • (u - v)) = pk (toC u - toC v) := by
  rw [map_smul, Complex.real_smul, pk, ← map_sub, abs_toC, one_div, Complex.ofReal_inv,
    div_eq_mul_inv, mul_comm]

lemma toC_accel_zero (x : Fin 3 → Pt) :
    toC (accel 1 (fun _ => 1) x 0) = pk (toC (x 1) - toC (x 0)) + pk (toC (x 2) - toC (x 0)) := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  unfold accel
  simp only [Fin.sum_univ_three, if_true, if_neg h10, if_neg h20, one_smul, zero_add, map_add,
    toC_pair]

lemma toC_accel_one (x : Fin 3 → Pt) :
    toC (accel 1 (fun _ => 1) x 1) = pk (toC (x 0) - toC (x 1)) + pk (toC (x 2) - toC (x 1)) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  unfold accel
  simp only [Fin.sum_univ_three, if_true, if_neg h01, if_neg h21, one_smul, add_zero, map_add,
    toC_pair]

lemma toC_accel_two (x : Fin 3 → Pt) :
    toC (accel 1 (fun _ => 1) x 2) = pk (toC (x 0) - toC (x 2)) + pk (toC (x 1) - toC (x 2)) := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  unfold accel
  simp only [Fin.sum_univ_three, if_true, if_neg h02, if_neg h12, one_smul, add_zero, map_add,
    toC_pair]

/-- The first Jacobi vector `(x₃ - x₁)/√2` of a curve of configurations (or of velocities). -/
def jacobiZ₁ (q : ℝ → Fin 3 → Pt) (u : ℝ) : ℂ := (b0 : ℂ) * (toC (q u 2) - toC (q u 0))

/-- The second Jacobi vector `√(3/2) x₂`. -/
def jacobiZ₂ (q : ℝ → Fin 3 → Pt) (u : ℝ) : ℂ := (a0 : ℂ) * toC (q u 1)

lemma a0_sq_c : (a0 : ℂ) ^ 2 = 3 / 2 := by
  rw [← Complex.ofReal_pow, a0_sq]; norm_num

lemma b0_sq_c : (b0 : ℂ) ^ 2 = 1 / 2 := by
  rw [← Complex.ofReal_pow, b0_sq]; norm_num

variable {q p : ℝ → Fin 3 → Pt}

/-- With the centre of mass at the origin, `a0 Z₂ + b0 Z₁ = q₂ - q₁`. -/
lemma jacobi_A (hcm : ∀ t, q t 0 + q t 1 + q t 2 = 0) (t : ℝ) :
    (a0 : ℂ) * jacobiZ₂ q t + b0 * jacobiZ₁ q t = toC (q t 1) - toC (q t 0) := by
  have hc : toC (q t 0) + toC (q t 1) + toC (q t 2) = 0 := by
    rw [← map_add, ← map_add, hcm t, map_zero]
  unfold jacobiZ₁ jacobiZ₂
  linear_combination toC (q t 1) * a0_sq_c + (toC (q t 2) - toC (q t 0)) * b0_sq_c + (1 / 2) * hc

/-- With the centre of mass at the origin, `a0 Z₂ - b0 Z₁ = q₂ - q₃`. -/
lemma jacobi_B (hcm : ∀ t, q t 0 + q t 1 + q t 2 = 0) (t : ℝ) :
    (a0 : ℂ) * jacobiZ₂ q t - b0 * jacobiZ₁ q t = toC (q t 1) - toC (q t 2) := by
  have hc : toC (q t 0) + toC (q t 1) + toC (q t 2) = 0 := by
    rw [← map_add, ← map_add, hcm t, map_zero]
  unfold jacobiZ₁ jacobiZ₂
  linear_combination toC (q t 1) * a0_sq_c - (toC (q t 2) - toC (q t 0)) * b0_sq_c + (1 / 2) * hc

section solution

variable (hsol : IsSolution 1 (fun _ => 1) q p)
include hsol

lemma hasDerivAt_jacobiZ₁ (t : ℝ) : HasDerivAt (jacobiZ₁ q) (jacobiZ₁ p t) t :=
  ((hasDerivAt_toC (hsol.velocity t 2)).sub (hasDerivAt_toC (hsol.velocity t 0))).const_mul _

lemma hasDerivAt_jacobiZ₂ (t : ℝ) : HasDerivAt (jacobiZ₂ q) (jacobiZ₂ p t) t :=
  (hasDerivAt_toC (hsol.velocity t 1)).const_mul _

/-- **Newton's equations in Jacobi form, first vector.** -/
theorem hasDerivAt_jacobiV₁ (hcm : ∀ t, q t 0 + q t 1 + q t 2 = 0) (t : ℝ) :
    HasDerivAt (jacobiZ₁ p) (jacobiForce₁ (jacobiZ₁ q t) (jacobiZ₂ q t)) t := by
  have h := ((hasDerivAt_toC (hsol.newton t 2)).sub (hasDerivAt_toC (hsol.newton t 0))).const_mul
    (b0 : ℂ)
  show HasDerivAt (fun u => (b0 : ℂ) * (toC (p u 2) - toC (p u 0))) _ t
  refine h.congr_deriv ?_
  rw [jacobiForce₁_eq, jacobi_A hcm t, jacobi_B hcm t, toC_accel_two, toC_accel_zero]
  have e1 : pk (jacobiZ₁ q t) = pk (toC (q t 2) - toC (q t 0)) / (b0 : ℂ) ^ 2 :=
    pk_real_mul b0_pos _
  have e2 : pk (toC (q t 0) - toC (q t 2)) = -pk (toC (q t 2) - toC (q t 0)) := by
    rw [← pk_neg]; congr 1; ring
  rw [e1, e2, b0_sq_c]
  ring

/-- **Newton's equations in Jacobi form, second vector.** -/
theorem hasDerivAt_jacobiV₂ (hcm : ∀ t, q t 0 + q t 1 + q t 2 = 0) (t : ℝ) :
    HasDerivAt (jacobiZ₂ p) (jacobiForce₂ (jacobiZ₁ q t) (jacobiZ₂ q t)) t := by
  have h := (hasDerivAt_toC (hsol.newton t 1)).const_mul (a0 : ℂ)
  show HasDerivAt (fun u => (a0 : ℂ) * toC (p u 1)) _ t
  refine h.congr_deriv ?_
  rw [jacobiForce₂_eq, jacobi_A hcm t, jacobi_B hcm t, toC_accel_one]
  have e2 : pk (toC (q t 0) - toC (q t 1)) = -pk (toC (q t 1) - toC (q t 0)) := by
    rw [← pk_neg]; congr 1; ring
  have e3 : pk (toC (q t 2) - toC (q t 1)) = -pk (toC (q t 1) - toC (q t 2)) := by
    rw [← pk_neg]; congr 1; ring
  rw [e2, e3]
  ring

lemma jacobiZ₁_ne_zero (t : ℝ) : jacobiZ₁ q t ≠ 0 := by
  have h := hsol.collisionFree t 2 0 (by decide)
  have h1 : toC (q t 2) - toC (q t 0) ≠ 0 := sub_ne_zero.mpr fun h' => h (toC_injective h')
  have h2 : (b0 : ℂ) ≠ 0 := by exact_mod_cast b0_pos.ne'
  exact mul_ne_zero h2 h1

/-- **The reduced state of a solution of Newton's equations moves along the reduced field.**
Let `q, p` be a collision-free solution of Newton's equations for three unit masses with
gravitational constant `1` and centre of mass at the origin. Let `s u` be its reduced state
(`ζ = Z₂/Z₁`, `β_j = R Z_j'/Z₁` with the Jacobi vectors `Z₁, Z₂`, `R = r^(3/2)`). Then at every
time `t` the derivatives of `ζ, β₁, β₂` are the components of the reduced field of
`CollisionManifold.lean` divided by `R`. -/
theorem reduced_of_newton (hcm : ∀ t, q t 0 + q t 1 + q t 2 = 0) (t : ℝ) :
    HasDerivAt
      (fun u => (toState (jacobiZ₁ q u) (jacobiZ₂ q u) (jacobiZ₁ p u) (jacobiZ₂ p u)).ζ)
      ((toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).field.ζ
        / (bigR (jacobiZ₁ q t) (jacobiZ₂ q t) : ℂ)) t ∧
    HasDerivAt
      (fun u => (toState (jacobiZ₁ q u) (jacobiZ₂ q u) (jacobiZ₁ p u) (jacobiZ₂ p u)).β₁)
      ((toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).field.β₁
        / (bigR (jacobiZ₁ q t) (jacobiZ₂ q t) : ℂ)) t ∧
    HasDerivAt
      (fun u => (toState (jacobiZ₁ q u) (jacobiZ₂ q u) (jacobiZ₁ p u) (jacobiZ₂ p u)).β₂)
      ((toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).field.β₂
        / (bigR (jacobiZ₁ q t) (jacobiZ₂ q t) : ℂ)) t := by
  have hA : (a0 : ℂ) * jacobiZ₂ q t + b0 * jacobiZ₁ q t ≠ 0 := by
    rw [jacobi_A hcm t]
    exact sub_ne_zero.mpr fun h' => hsol.collisionFree t 1 0 (by decide) (toC_injective h')
  have hB : (a0 : ℂ) * jacobiZ₂ q t - b0 * jacobiZ₁ q t ≠ 0 := by
    rw [jacobi_B hcm t]
    exact sub_ne_zero.mpr fun h' => hsol.collisionFree t 1 2 (by decide) (toC_injective h')
  exact hasDerivAt_toState (hasDerivAt_jacobiZ₁ hsol t) (hasDerivAt_jacobiZ₂ hsol t)
    (hasDerivAt_jacobiV₁ hsol hcm t) (hasDerivAt_jacobiV₂ hsol hcm t)
    (jacobiZ₁_ne_zero hsol t) hA hB

end solution

end

end CollinearScattering
