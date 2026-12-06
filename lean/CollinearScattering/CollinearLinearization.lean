import CollinearScattering.BeamDerivative
import CollinearScattering.TransverseJacobi

/-!
# The linearized equations along a rectilinear orbit

`BeamDerivative.lean` describes the derivative of the beam by the Jacobi fields of Newton's
equations, `Y'' = accelD G m q Y`. `TransverseJacobi.lean` and `Longitudinal.lean` are
about two scalar equations with the pair Laplacian `A` of a configuration on a line. This file
proves that on a configuration `q k = x k • e` on the line spanned by a unit vector `e`:

* `accelD_transverse`: for a displacement `y k • f` with `f` orthogonal to `e`,
  `accelD G m q (y • f) = (-A y) • f`;
* `accelD_longitudinal`: for a displacement `J k • e` along the line,
  `accelD G m q (J • e) = (2 A J) • e`;
* `hasDerivAt_transverse_field`: hence a scalar transverse field `y'' = -A y` gives the Jacobi
  field `Y = y • f` of Newton's equations.

So the two scalar equations are the transverse and the longitudinal part of the linearization
of Newton's equations along a rectilinear motion.
-/

namespace CollinearScattering

open TransverseJacobi

section kernel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem pairKernelD_perp {e f : F} (he : ‖e‖ = 1) (hef : (inner ℝ e f : ℝ) = 0) (d c : ℝ) :
    pairKernelD (d • e) (c • f) = (c / |d| ^ 3) • f := by
  unfold pairKernelD unitVec
  have h1 : (inner ℝ (‖d • e‖⁻¹ • d • e) (c • f) : ℝ) = 0 := by
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, hef]
    ring
  rw [h1, mul_zero, zero_smul, sub_zero, norm_smul, he, mul_one, Real.norm_eq_abs, smul_smul]
  congr 1
  rw [div_eq_mul_inv, inv_pow]
  ring

theorem pairKernelD_parallel {e : F} (he : ‖e‖ = 1) {d : ℝ} (hd : d ≠ 0) (c : ℝ) :
    pairKernelD (d • e) (c • e) = (-2 * c / |d| ^ 3) • e := by
  unfold pairKernelD unitVec
  have hee : (inner ℝ e e : ℝ) = 1 := by
    rw [real_inner_self_eq_norm_sq, he]
    norm_num
  have habs : |d| ≠ 0 := abs_ne_zero.mpr hd
  have hsq : (|d|⁻¹ * d) ^ 2 = 1 := by
    rw [mul_pow, inv_pow, sq_abs]
    field_simp
  have h1 : (inner ℝ (‖d • e‖⁻¹ • d • e) (c • e) : ℝ) = |d|⁻¹ * d * c := by
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, hee, norm_smul, he,
      mul_one, Real.norm_eq_abs]
    ring
  rw [h1, norm_smul, he, mul_one, Real.norm_eq_abs]
  have h2 : c • e - (3 * (|d|⁻¹ * d * c)) • (|d|⁻¹ • d • e)
      = (c - 3 * c * (|d|⁻¹ * d) ^ 2) • e := by
    module
  rw [h2, hsq, smul_smul]
  congr 1
  rw [div_eq_mul_inv, inv_pow]
  ring

theorem inner_pairKernelD_perp {e f : F} (he : ‖e‖ = 1) (hef : (inner ℝ e f : ℝ) = 0) (d : ℝ)
    (k : F) : (inner ℝ f (pairKernelD (d • e) k) : ℝ) = (inner ℝ f k : ℝ) / |d| ^ 3 := by
  unfold pairKernelD unitVec
  have hfe : (inner ℝ f e : ℝ) = 0 := by rw [real_inner_comm]; exact hef
  rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, hfe, norm_smul, he, mul_one, Real.norm_eq_abs]
  ring

theorem inner_pairKernelD_parallel {e : F} (he : ‖e‖ = 1) {d : ℝ} (hd : d ≠ 0) (k : F) :
    (inner ℝ e (pairKernelD (d • e) k) : ℝ) = -2 * (inner ℝ e k : ℝ) / |d| ^ 3 := by
  unfold pairKernelD unitVec
  have hee : (inner ℝ e e : ℝ) = 1 := by
    rw [real_inner_self_eq_norm_sq, he]
    norm_num
  have habs : |d| ≠ 0 := abs_ne_zero.mpr hd
  have hsq : (|d|⁻¹ * d) ^ 2 = 1 := by
    rw [mul_pow, inv_pow, sq_abs]
    field_simp
  rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, hee, real_inner_smul_left, real_inner_smul_left, norm_smul, he,
    mul_one, Real.norm_eq_abs]
  linear_combination (-3 * (|d|⁻¹) ^ 3 * (inner ℝ e k : ℝ)) * hsq

end kernel

variable {n : ℕ}

/-- The derivative of the acceleration at a configuration on a line, in a direction
perpendicular to the line. -/
theorem accelD_transverse (G : ℝ) (m x y : Fin n → ℝ) {e f : Pt} (he : ‖e‖ = 1)
    (hef : (inner ℝ e f : ℝ) = 0) (i : Fin n) :
    accelD G m (fun k => x k • e) (fun k => y k • f) i = (-pairLap G m x y i) • f := by
  unfold accelD pairLap
  rw [← mul_neg, mul_smul, ← Finset.sum_neg_distrib, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  beta_reduce
  split_ifs with h
  · simp
  · rw [← sub_smul, ← sub_smul, pairKernelD_perp he hef, smul_smul]
    congr 1
    rw [abs_sub_comm (x j) (x i)]
    ring

/-- The derivative of the acceleration at a configuration on a line, in a direction along the
line. -/
theorem accelD_longitudinal (G : ℝ) (m x J : Fin n → ℝ) {e : Pt} (he : ‖e‖ = 1)
    (hx : ∀ i j, i ≠ j → x i ≠ x j) (i : Fin n) :
    accelD G m (fun k => x k • e) (fun k => J k • e) i = (2 * pairLap G m x J i) • e := by
  unfold accelD pairLap
  rw [show 2 * (G * ∑ j, if j = i then 0 else m j * (J i - J j) / |x i - x j| ^ 3)
      = G * (2 * ∑ j, if j = i then 0 else m j * (J i - J j) / |x i - x j| ^ 3) by ring,
    mul_smul, Finset.mul_sum, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  beta_reduce
  split_ifs with h
  · simp
  · rw [← sub_smul, ← sub_smul, pairKernelD_parallel he (sub_ne_zero.mpr (hx j i h)), smul_smul]
    congr 1
    rw [abs_sub_comm (x j) (x i)]
    ring

/-- The component perpendicular to the line of the linearized force on any displacement is
minus the pair Laplacian of the perpendicular components. -/
theorem inner_accelD_perp (G : ℝ) (m x : Fin n → ℝ) (Y : Fin n → Pt) {e f : Pt} (he : ‖e‖ = 1)
    (hef : (inner ℝ e f : ℝ) = 0) (i : Fin n) :
    (inner ℝ f (accelD G m (fun k => x k • e) Y i) : ℝ)
      = -pairLap G m x (fun k => (inner ℝ f (Y k) : ℝ)) i := by
  unfold accelD pairLap
  rw [real_inner_smul_right, inner_sum, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  beta_reduce
  split_ifs with h
  · simp
  · rw [real_inner_smul_right, ← sub_smul, inner_pairKernelD_perp he hef, inner_sub_right,
      abs_sub_comm (x j) (x i)]
    ring

/-- The component along the line of the linearized force on any displacement is twice the pair
Laplacian of the components along the line. -/
theorem inner_accelD_parallel (G : ℝ) (m x : Fin n → ℝ) (Y : Fin n → Pt) {e : Pt}
    (he : ‖e‖ = 1) (hx : ∀ i j, i ≠ j → x i ≠ x j) (i : Fin n) :
    (inner ℝ e (accelD G m (fun k => x k • e) Y i) : ℝ)
      = 2 * pairLap G m x (fun k => (inner ℝ e (Y k) : ℝ)) i := by
  unfold accelD pairLap
  rw [real_inner_smul_right, inner_sum, mul_left_comm, Finset.mul_sum _ _ (2 : ℝ)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  beta_reduce
  split_ifs with h
  · simp
  · rw [real_inner_smul_right, ← sub_smul,
      inner_pairKernelD_parallel he (sub_ne_zero.mpr (hx j i h)), inner_sub_right,
      abs_sub_comm (x j) (x i)]
    ring

/-- A scalar transverse field gives a Jacobi field of Newton's equations. -/
theorem hasDerivAt_transverse_field {G : ℝ} {m : Fin n → ℝ} {x y y' : ℝ → Fin n → ℝ} {t : ℝ}
    {e f : Pt} (he : ‖e‖ = 1) (hef : (inner ℝ e f : ℝ) = 0)
    (hy : HasDerivAt y (y' t) t)
    (hy' : HasDerivAt y' (fun i => -pairLap G m (x t) (y t) i) t) :
    HasDerivAt (fun t => fun k => y t k • f) (fun k => y' t k • f) t ∧
    HasDerivAt (fun t => fun k => y' t k • f)
      (accelD G m (fun k => x t k • e) (fun k => y t k • f)) t := by
  refine ⟨hasDerivAt_pi.mpr fun k => (hasDerivAt_pi.mp hy k).smul_const f, ?_⟩
  have h : HasDerivAt (fun t => fun k => y' t k • f)
      (fun k => (-pairLap G m (x t) (y t) k) • f) t :=
    hasDerivAt_pi.mpr fun k => (hasDerivAt_pi.mp hy' k).smul_const f
  have e1 : accelD G m (fun k => x t k • e) (fun k => y t k • f)
      = fun k => (-pairLap G m (x t) (y t) k) • f :=
    funext fun k => accelD_transverse G m (x t) (y t) he hef k
  rw [e1]
  exact h

/-- **The transverse part of a Jacobi field of the beam is never a rotation.** Let `x` be a
motion on the line spanned by the unit vector `e`, without collisions for `t ≤ 0`, whose
velocities tend to a nonzero limit in the past. Let `Y` be a Jacobi field of Newton's equations
along it whose velocity tends to zero in the past (the derivative of the beam in a direction
`Y 0`, by `exists_beam_derivative`). If `Y 0` has a nonzero component perpendicular to the
line, then at no time `t ≤ 0` are the perpendicular components of `(Y, Y')` a common multiple
of `(x, x')`. -/
theorem transverse_part_not_rotation {G : ℝ} {m : Fin n → ℝ} {x x' : ℝ → Fin n → ℝ}
    {Y Y' : ℝ → Fin n → Pt} {e f : Pt} (he : ‖e‖ = 1) (hef : (inner ℝ e f : ℝ) = 0)
    (hx : ∀ t ≤ 0, HasDerivAt x (x' t) t)
    (hx' : ∀ t ≤ 0, HasDerivAt x' (fun i => -pairLap G m (x t) (x t) i) t)
    (hd : ∀ t ≤ 0, ∀ i j, i ≠ j → x t i ≠ x t j)
    {a : Fin n → ℝ} (ha : a ≠ 0) (hxa : Filter.Tendsto x' Filter.atBot (nhds a))
    (hY : ∀ t ≤ 0, HasDerivAt Y (Y' t) t)
    (hY' : ∀ t ≤ 0, HasDerivAt Y' (accelD G m (fun k => x t k • e) (Y t)) t)
    (hYl : Filter.Tendsto Y' Filter.atBot (nhds 0))
    (hne : ∃ k, (inner ℝ f (Y 0 k) : ℝ) ≠ 0) :
    ∀ t ≤ 0, ∀ α : ℝ, ¬((∀ k, (inner ℝ f (Y t k) : ℝ) = α * x t k) ∧
      (∀ k, (inner ℝ f (Y' t k) : ℝ) = α * x' t k)) := by
  have hcomp : ∀ {Z : ℝ → Fin n → Pt} {Z' : Fin n → Pt} {t : ℝ}, HasDerivAt Z Z' t →
      HasDerivAt (fun t => fun k => (inner ℝ f (Z t k) : ℝ)) (fun k => (inner ℝ f (Z' k) : ℝ)) t := by
    intro Z Z' t hZ
    refine hasDerivAt_pi.mpr fun k => ?_
    exact (innerSL ℝ f).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp hZ k)
  have hy : ∀ t ≤ 0, HasDerivAt (fun t => fun k => (inner ℝ f (Y t k) : ℝ))
      (fun k => (inner ℝ f (Y' t k) : ℝ)) t := fun t ht => hcomp (hY t ht)
  have hy' : ∀ t ≤ 0, HasDerivAt (fun t => fun k => (inner ℝ f (Y' t k) : ℝ))
      (fun i => -pairLap G m (x t) (fun k => (inner ℝ f (Y t k) : ℝ)) i) t := by
    intro t ht
    have h1 := hcomp (hY' t ht)
    have e1 : (fun k => (inner ℝ f (accelD G m (fun k => x t k • e) (Y t) k) : ℝ))
        = fun i => -pairLap G m (x t) (fun k => (inner ℝ f (Y t k) : ℝ)) i :=
      funext fun k => inner_accelD_perp G m (x t) (Y t) he hef k
    rw [e1] at h1
    exact h1
  have hyl : Filter.Tendsto (fun t => fun k => (inner ℝ f (Y' t k) : ℝ)) Filter.atBot (nhds 0) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    have h1 : Filter.Tendsto (fun t => Y' t k) Filter.atBot (nhds 0) := by
      simpa using tendsto_pi_nhds.mp hYl k
    have h2 := ((innerSL ℝ f).continuous.tendsto 0).comp h1
    simpa [Function.comp_def] using h2
  obtain ⟨k₀, hk₀⟩ := hne
  have key := not_rotation_past (G := G) (m := m) hx hx' hy hy' hd ha hxa hyl
    (Or.inl fun h => hk₀ (congrFun h k₀))
  intro t ht α ⟨h1, h2⟩
  exact key t ht α ⟨funext fun k => by simpa using h1 k, funext fun k => by simpa using h2 k⟩

end CollinearScattering
