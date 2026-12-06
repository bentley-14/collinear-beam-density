import CollinearScattering.EulerLinearization
import CollinearScattering.RestPointMargins

/-!
# The hypotheses of the manifold theorems at the Euler ejection point

The derivative of the reduced field at `E⁺` (`fderiv_Eplus`) splits into four blocks:

* `a`: the eigenvalue `v_E` (the direction off the collision manifold);
* `b`: the eigenvalue `-v_E/2`;
* `(x, c)`: the matrix `[[-v_E, 1], [12√2, v_E/2]]`, with eigenvalues `lamP > v_E` and
  `lamM < -v_E/2`, the roots of `λ² + (v_E/2) λ - (29/2)√2`;
* `(y, d)`: the bending block, a stable focus with real part `-v_E/4` and frequency `ω`
  (`RestMargins.euler_bending_frame`).

`frame` is the linear change of coordinates to `(a, u) ∈ ℝ²` (unstable) and
`(y, z, b, s) ∈ ℝ⁴` (stable), with `u, s` the eigencoordinates of the `(x, c)` block and
`(y, z)` the frame of the bending block. In these coordinates the linear part is `A ⊕ D` with
`⟨x, A x⟩ ≥ v_E |x|²` and `⟨y, D y⟩ ≤ -(v_E/4) |y|²` (`linear_part`, `A_form`, `D_form`).

`exists_restData_Eplus`: for every `ℓ` with `0 < ℓ < v_E/4` there is `ρ₀ > 0` such that the
hypotheses `RestData` of the manifold theorems hold at `E⁺` in the coordinates `frame`, with
constants `a = v_E`, `b = v_E/4` and remainder `ℓ`, on every ball of radius `ρ ≤ ρ₀`, and no
state of the ball has a collision of body 2. The radius is not explicit (continuity of the
derivative).
-/

namespace CollinearScattering.Reduced.EulerFrame

open RestMargins
open scoped RealInnerProductSpace

noncomputable section

/-! ## The collinear block -/

def disc : ℝ := √(vE ^ 2 / 4 + 58 * √2)
def lamP : ℝ := (-(vE / 2) + disc) / 2
def lamM : ℝ := (-(vE / 2) - disc) / 2

lemma disc_sq : disc ^ 2 = vE ^ 2 / 4 + 58 * √2 := Real.sq_sqrt (by positivity)
lemma disc_pos : 0 < disc := Real.sqrt_pos.mpr (by positivity)
lemma lam_gap : lamP - lamM = disc := by unfold lamP lamM; ring
lemma lam_gap_ne : lamP - lamM ≠ 0 := by rw [lam_gap]; exact disc_pos.ne'
lemma lam_sum : lamP + lamM = -(vE / 2) := by unfold lamP lamM; ring
lemma lam_prod : lamP * lamM = -(29 / 2 * √2) := by
  unfold lamP lamM
  linear_combination (-1 / 4 : ℝ) * disc_sq
lemma lamP_quad : lamP ^ 2 + vE / 2 * lamP - 29 / 2 * √2 = 0 := by
  linear_combination lamP * lam_sum - lam_prod
lemma lamM_quad : lamM ^ 2 + vE / 2 * lamM - 29 / 2 * √2 = 0 := by
  linear_combination lamM * lam_sum - lam_prod

lemma vE_lt_lamP : vE < lamP := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h : 5 / 2 * vE < disc := by
    unfold disc
    rw [Real.lt_sqrt (by have := vE_pos; positivity)]
    have e : (5 / 2 * vE) ^ 2 = 25 / 4 * vE ^ 2 := by ring
    rw [e, vE_sq]
    linarith
  unfold lamP
  linarith [vE_pos]

lemma lamM_lt : lamM < -(vE / 2) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h : vE / 2 < disc := by
    unfold disc
    rw [Real.lt_sqrt (by have := vE_pos; positivity)]
    have e : (vE / 2) ^ 2 = vE ^ 2 / 4 := by ring
    rw [e]
    linarith
  unfold lamM
  linarith [vE_pos]

/-- The unstable eigencoordinate of the `(x, c)` block is multiplied by `lamP`. -/
lemma block_u (ξ η : ℝ) :
    (12 * √2 * (ξ + η) + vE / 2 * ((vE + lamP) * ξ + (vE + lamM) * η)
      - (vE + lamM) * (-vE * (ξ + η) + ((vE + lamP) * ξ + (vE + lamM) * η))) / (lamP - lamM)
      = lamP * ξ := by
  rw [div_eq_iff lam_gap_ne]
  linear_combination (-ξ) * lamP_quad + (-η) * lamM_quad + ((ξ + η) / 2) * vE_sq

/-- The stable eigencoordinate of the `(x, c)` block is multiplied by `lamM`. -/
lemma block_s (ξ η : ℝ) :
    ((vE + lamP) * (-vE * (ξ + η) + ((vE + lamP) * ξ + (vE + lamM) * η))
      - (12 * √2 * (ξ + η) + vE / 2 * ((vE + lamP) * ξ + (vE + lamM) * η))) / (lamP - lamM)
      = lamM * η := by
  rw [div_eq_iff lam_gap_ne]
  linear_combination ξ * lamP_quad + η * lamM_quad - ((ξ + η) / 2) * vE_sq

/-- The second coordinate of the bending frame. -/
lemma block_z (y z : ℝ) :
    (-(6 * √2) * y + vE / 2 * (omega * z + 3 * vE / 4 * y)
      - 3 * vE / 4 * (-vE * y + (omega * z + 3 * vE / 4 * y))) / omega
      = -omega * y + -(vE / 4) * z := by
  rw [div_eq_iff omega_pos.ne']
  linear_combination y * omega_sq + (9 / 16 * y) * vE_sq

/-! ## The frame -/

/-- The adapted coordinates at `E⁺` on plain coordinate spaces: `(a, u)` and `(y, z, b, s)`. -/
def frame₀ : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) × (Fin 4 → ℝ) where
  toFun w := (![w 2, (w 4 - (vE + lamM) * w 0) / (lamP - lamM)],
    ![w 1, (w 5 - 3 * vE / 4 * w 1) / omega, w 3, ((vE + lamP) * w 0 - w 4) / (lamP - lamM)])
  invFun z := ![z.1 1 + z.2 3, z.2 0, z.1 0, z.2 2,
    (vE + lamP) * z.1 1 + (vE + lamM) * z.2 3, omega * z.2 1 + 3 * vE / 4 * z.2 0]
  map_add' w w' := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · fin_cases i
      · show w 2 + w' 2 = w 2 + w' 2
        rfl
      · show ((w 4 + w' 4) - (vE + lamM) * (w 0 + w' 0)) / (lamP - lamM)
          = (w 4 - (vE + lamM) * w 0) / (lamP - lamM) + (w' 4 - (vE + lamM) * w' 0) / (lamP - lamM)
        ring
    · fin_cases i
      · show w 1 + w' 1 = w 1 + w' 1
        rfl
      · show ((w 5 + w' 5) - 3 * vE / 4 * (w 1 + w' 1)) / omega
          = (w 5 - 3 * vE / 4 * w 1) / omega + (w' 5 - 3 * vE / 4 * w' 1) / omega
        ring
      · show w 3 + w' 3 = w 3 + w' 3
        rfl
      · show ((vE + lamP) * (w 0 + w' 0) - (w 4 + w' 4)) / (lamP - lamM)
          = ((vE + lamP) * w 0 - w 4) / (lamP - lamM) + ((vE + lamP) * w' 0 - w' 4) / (lamP - lamM)
        ring
  map_smul' k w := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · fin_cases i
      · show k * w 2 = k * w 2
        rfl
      · show (k * w 4 - (vE + lamM) * (k * w 0)) / (lamP - lamM)
          = k * ((w 4 - (vE + lamM) * w 0) / (lamP - lamM))
        ring
    · fin_cases i
      · show k * w 1 = k * w 1
        rfl
      · show (k * w 5 - 3 * vE / 4 * (k * w 1)) / omega = k * ((w 5 - 3 * vE / 4 * w 1) / omega)
        ring
      · show k * w 3 = k * w 3
        rfl
      · show ((vE + lamP) * (k * w 0) - k * w 4) / (lamP - lamM)
          = k * (((vE + lamP) * w 0 - w 4) / (lamP - lamM))
        ring
  left_inv w := by
    have hg := lam_gap_ne
    have ho := omega_pos.ne'
    funext i
    fin_cases i
    · show (w 4 - (vE + lamM) * w 0) / (lamP - lamM) + ((vE + lamP) * w 0 - w 4) / (lamP - lamM)
        = w 0
      field_simp
      try ring
    · show w 1 = w 1
      rfl
    · show w 2 = w 2
      rfl
    · show w 3 = w 3
      rfl
    · show (vE + lamP) * ((w 4 - (vE + lamM) * w 0) / (lamP - lamM))
        + (vE + lamM) * (((vE + lamP) * w 0 - w 4) / (lamP - lamM)) = w 4
      field_simp
      try ring
    · show omega * ((w 5 - 3 * vE / 4 * w 1) / omega) + 3 * vE / 4 * w 1 = w 5
      field_simp
      try ring
  right_inv z := by
    have hg := lam_gap_ne
    have ho := omega_pos.ne'
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · fin_cases i
      · show z.1 0 = z.1 0
        rfl
      · show ((vE + lamP) * z.1 1 + (vE + lamM) * z.2 3 - (vE + lamM) * (z.1 1 + z.2 3))
          / (lamP - lamM) = z.1 1
        field_simp
        try ring
    · fin_cases i
      · show z.2 0 = z.2 0
        rfl
      · show (omega * z.2 1 + 3 * vE / 4 * z.2 0 - 3 * vE / 4 * z.2 0) / omega = z.2 1
        field_simp
        ring
      · show z.2 2 = z.2 2
        rfl
      · show ((vE + lamP) * (z.1 1 + z.2 3) - ((vE + lamP) * z.1 1 + (vE + lamM) * z.2 3))
          / (lamP - lamM) = z.2 3
        field_simp
        try ring

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- **The adapted coordinates at the Euler ejection point.** -/
def frame : (Fin 6 → ℝ) ≃L[ℝ] E2 × E4 :=
  frame₀.toContinuousLinearEquiv.trans
    (ContinuousLinearEquiv.prodCongr (EuclideanSpace.equiv (Fin 2) ℝ).symm
      (EuclideanSpace.equiv (Fin 4) ℝ).symm)

lemma frame_fst (w : Fin 6 → ℝ) (i : Fin 2) : (frame w).1 i = (frame₀ w).1 i := rfl
lemma frame_snd (w : Fin 6 → ℝ) (i : Fin 4) : (frame w).2 i = (frame₀ w).2 i := rfl
lemma frame_symm (z : E2 × E4) :
    frame.symm z = frame₀.symm ((fun i => z.1 i), (fun i => z.2 i)) := rfl

/-! ## The linear part in the frame -/

/-- The unstable block `(a, u) ↦ (v_E a, lamP u)`. -/
def A : E2 →L[ℝ] E2 :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] E2).comp
    ((ContinuousLinearMap.pi fun i : Fin 2 =>
        (![vE, lamP] i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp
      ((EuclideanSpace.equiv (Fin 2) ℝ) : E2 →L[ℝ] (Fin 2 → ℝ)))

/-- The stable block: the bending focus on `(y, z)`, and `(b, s) ↦ (-(v_E/2) b, lamM s)`. -/
def D : E4 →L[ℝ] E4 :=
  ((EuclideanSpace.equiv (Fin 4) ℝ).symm : (Fin 4 → ℝ) →L[ℝ] E4).comp
    ((ContinuousLinearMap.pi (![
        (-(vE / 4)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0
          + omega • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1,
        (-omega) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0
          + (-(vE / 4)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1,
        (-(vE / 2)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2,
        lamM • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3] :
          Fin 4 → ((Fin 4 → ℝ) →L[ℝ] ℝ))).comp
      ((EuclideanSpace.equiv (Fin 4) ℝ) : E4 →L[ℝ] (Fin 4 → ℝ)))

lemma A_0 (x : E2) : (A x) 0 = vE * x 0 := rfl
lemma A_1 (x : E2) : (A x) 1 = lamP * x 1 := rfl
lemma D_0 (y : E4) : (D y) 0 = -(vE / 4) * y 0 + omega * y 1 := rfl
lemma D_1 (y : E4) : (D y) 1 = -omega * y 0 + -(vE / 4) * y 1 := rfl
lemma D_2 (y : E4) : (D y) 2 = -(vE / 2) * y 2 := rfl
lemma D_3 (y : E4) : (D y) 3 = lamM * y 3 := rfl

lemma inner2 (x y : E2) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

lemma inner4 (x y : E4) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four]
  ring

lemma norm2 (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner2]
  ring

lemma norm4 (y : E4) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner4]
  ring

/-- The unstable block expands at the rate `v_E` at least. -/
theorem A_form (x : E2) : vE * ‖x‖ ^ 2 ≤ ⟪x, A x⟫ := by
  rw [norm2, inner2, A_0, A_1]
  have h := mul_nonneg (sub_nonneg.mpr vE_lt_lamP.le) (sq_nonneg (x 1))
  linarith

/-- The stable block contracts at the rate `v_E/4` at least. -/
theorem D_form (y : E4) : ⟪y, D y⟫ ≤ -(vE / 4) * ‖y‖ ^ 2 := by
  rw [norm4, inner4, D_0, D_1, D_2, D_3]
  have hv := vE_pos
  have h1 := mul_nonneg hv.le (sq_nonneg (y 2))
  have h2 := mul_nonneg (by linarith [lamM_lt] : (0 : ℝ) ≤ -(vE / 4) - lamM) (sq_nonneg (y 3))
  linarith

/-- **The linear part of the reduced field at `E⁺` in the frame is `A ⊕ D`.** -/
theorem linear_part (z : E2 × E4) :
    frame (fderiv ℝ fieldVec Eplus.toVec (frame.symm z)) = (A z.1, D z.2) := by
  rw [fderiv_Eplus]
  refine Prod.ext ?_ ?_
  · apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    funext i
    fin_cases i
    · show vE * z.1 0 = vE * z.1 0
      rfl
    · show (12 * √2 * (z.1 1 + z.2 3) + vE / 2 * ((vE + lamP) * z.1 1 + (vE + lamM) * z.2 3)
          - (vE + lamM) * (-vE * (z.1 1 + z.2 3) + ((vE + lamP) * z.1 1 + (vE + lamM) * z.2 3)))
          / (lamP - lamM) = lamP * z.1 1
      exact block_u _ _
  · apply (EuclideanSpace.equiv (Fin 4) ℝ).injective
    funext i
    fin_cases i
    · show -vE * z.2 0 + (omega * z.2 1 + 3 * vE / 4 * z.2 0) = -(vE / 4) * z.2 0 + omega * z.2 1
      ring
    · show (-(6 * √2) * z.2 0 + vE / 2 * (omega * z.2 1 + 3 * vE / 4 * z.2 0)
          - 3 * vE / 4 * (-vE * z.2 0 + (omega * z.2 1 + 3 * vE / 4 * z.2 0))) / omega
          = -omega * z.2 0 + -(vE / 4) * z.2 1
      exact block_z _ _
    · show -(vE / 2) * z.2 2 = -(vE / 2) * z.2 2
      rfl
    · show ((vE + lamP) * (-vE * (z.1 1 + z.2 3) + ((vE + lamP) * z.1 1 + (vE + lamM) * z.2 3))
          - (12 * √2 * (z.1 1 + z.2 3) + vE / 2 * ((vE + lamP) * z.1 1 + (vE + lamM) * z.2 3)))
          / (lamP - lamM) = lamM * z.2 3
      exact block_s _ _

/-- **The hypotheses of the manifold theorems at the Euler ejection point, on small balls.** -/
theorem exists_restData_Eplus {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓb : ℓ < vE / 4) :
    ∃ ρ₀ > 0, ∀ ρ, 0 ≤ ρ → ρ ≤ ρ₀ →
      RestData (adaptedU fieldVec Eplus.toVec frame) (adaptedS fieldVec Eplus.toVec frame) A D
        (fun z => (ContinuousLinearMap.fst ℝ E2 E4).comp (adaptedD fieldVec Eplus.toVec frame z))
        (fun z => (ContinuousLinearMap.snd ℝ E2 E4).comp (adaptedD fieldVec Eplus.toVec frame z))
        vE (vE / 4) ℓ ρ ∧
      ∀ z ∈ Metric.closedBall (0 : E2 × E4) ρ,
        (State.ofVec (Eplus.toVec + frame.symm z)).Regular := by
  have hv := vE_pos
  obtain ⟨ρ₁, hρ₁, h⟩ := exists_restData_of_contDiffAt fieldVec_Eplus frame hv
    (by positivity : (0 : ℝ) < vE / 4) hℓ (by linarith) hℓb A_form D_form
    (contDiffAt_fieldVec Eplus_regular) linear_part
  set n : ℝ := ‖(frame.symm : E2 × E4 →L[ℝ] (Fin 6 → ℝ))‖ with hn
  have hn0 : 0 ≤ n := by positivity
  refine ⟨min ρ₁ (1 / (4 * (n + 1))), lt_min hρ₁ (by positivity), fun ρ h0 hρ =>
    ⟨h ρ h0 (hρ.trans (min_le_left _ _)), ?_⟩⟩
  refine regular_on_adapted_ball Eplus rfl frame ?_
  have h1 : ρ ≤ 1 / (4 * (n + 1)) := hρ.trans (min_le_right _ _)
  calc n * ρ ≤ n * (1 / (4 * (n + 1))) := mul_le_mul_of_nonneg_left h1 hn0
    _ ≤ 1 / 4 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        linarith

end

end CollinearScattering.Reduced.EulerFrame
