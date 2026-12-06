import CollinearScattering.RestPointsC1
import CollinearScattering.SymmetricBeam

/-!
# The linear part of the reduced field at the Euler ejection point

`fderiv_Eplus`: the derivative of the reduced field at `E⁺ = (0, 0, v_E, 0, 0, 0)` is

  `(x, y, a, b, c, d) ↦ (-v_E x + c, -v_E y + d, v_E a, -(v_E/2) b, 12√2 x + (v_E/2) c,
     -6√2 y + (v_E/2) d)`.

It is obtained from the derivatives along the six coordinate lines through `E⁺`. On four of the
lines the field is a polynomial in the parameter. On the other two, two components are even
functions of the parameter (by the symmetries `State.sym` and `State.ex` of the field), two are
derivatives of quotients of square roots, and the rest vanish.
-/

namespace CollinearScattering.Reduced

open Filter Topology Set

/-! ## Three general facts -/

lemma hasDerivAt_affine (c k : ℝ) : HasDerivAt (fun t : ℝ => c + k * t) k 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).const_mul k).const_add c

lemma hasDerivAt_of_affine {f : ℝ → ℝ} {c k : ℝ} (e : ∀ t, f t = c + k * t) :
    HasDerivAt f k 0 := by
  have h : f = fun t => c + k * t := funext e
  rw [h]
  exact hasDerivAt_affine c k

lemma hasDerivAt_of_quad {f : ℝ → ℝ} {c : ℝ} (e : ∀ t, f t = c + t ^ 2) :
    HasDerivAt f 0 0 := by
  have h : f = fun t => c + t ^ 2 := funext e
  rw [h]
  simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_add c

lemma vec6_at5 (a b c d e f : ℝ) : (![a, b, c, d, e, f] : Fin 6 → ℝ) 5 = f := rfl

/-- A differentiable even function has derivative zero at zero. -/
lemma hasDerivAt_zero_of_even {f : ℝ → ℝ} (hd : DifferentiableAt ℝ f 0)
    (he : ∀ t, f (-t) = f t) : HasDerivAt f 0 0 := by
  have h := hd.hasDerivAt
  have h1 : HasDerivAt (fun t : ℝ => f (-t)) (-deriv f 0) 0 := by
    have hn : HasDerivAt f (deriv f 0) (-(0 : ℝ)) := by rw [neg_zero]; exact h
    have h3 := hn.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simp at h3 ⊢
    exact h3
  have h2 : (fun t : ℝ => f (-t)) = f := funext he
  rw [h2] at h1
  have h3 : deriv f 0 = -deriv f 0 := h.unique h1
  have h4 : deriv f 0 = 0 := by linarith
  rw [h4] at h
  exact h

/-- The derivative of a differentiable map in a direction is the derivative along the line. -/
lemma fderiv_eq_of_line {F : (Fin 6 → ℝ) → (Fin 6 → ℝ)} {p v c : Fin 6 → ℝ}
    (hd : DifferentiableAt ℝ F p) (h : HasDerivAt (fun t : ℝ => F (p + t • v)) c 0) :
    fderiv ℝ F p v = c := by
  have hl : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h2 : HasDerivAt (fun t : ℝ => F (p + t • v)) (fderiv ℝ F p v) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  exact h2.unique h

/-! ## The six coordinate lines through the Euler point -/

/-- The coordinate lines through `E⁺`. -/
noncomputable def lineE (j : Fin 6) (t : ℝ) : State :=
  State.ofVec (Eplus.toVec + t • (Pi.single j 1 : Fin 6 → ℝ))

lemma lineE_x (t : ℝ) : lineE 0 t = ⟨t, 0, vE, 0, 0, 0⟩ := by
  ext <;> simp [lineE, State.ofVec, State.toVec, Eplus, vE, vec6_at5]
lemma lineE_y (t : ℝ) : lineE 1 t = ⟨0, t, vE, 0, 0, 0⟩ := by
  ext <;> simp [lineE, State.ofVec, State.toVec, Eplus, vE, vec6_at5]
lemma lineE_a (t : ℝ) : lineE 2 t = ⟨0, 0, vE + t, 0, 0, 0⟩ := by
  ext <;> simp [lineE, State.ofVec, State.toVec, Eplus, vE, vec6_at5]
lemma lineE_b (t : ℝ) : lineE 3 t = ⟨0, 0, vE, t, 0, 0⟩ := by
  ext <;> simp [lineE, State.ofVec, State.toVec, Eplus, vE, vec6_at5]
lemma lineE_c (t : ℝ) : lineE 4 t = ⟨0, 0, vE, 0, t, 0⟩ := by
  ext <;> simp [lineE, State.ofVec, State.toVec, Eplus, vE, vec6_at5]
lemma lineE_d (t : ℝ) : lineE 5 t = ⟨0, 0, vE, 0, 0, t⟩ := by
  ext <;> simp [lineE, State.ofVec, State.toVec, Eplus, vE, vec6_at5]

/-- The derivative of a curve of states, as a curve in `ℝ⁶`, from its six components. -/
lemma hasDerivAt_toVec_of_components {g : ℝ → State} {c : Fin 6 → ℝ}
    (hx : HasDerivAt (fun t => (g t).x) (c 0) 0) (hy : HasDerivAt (fun t => (g t).y) (c 1) 0)
    (ha : HasDerivAt (fun t => (g t).a) (c 2) 0) (hb : HasDerivAt (fun t => (g t).b) (c 3) 0)
    (hc : HasDerivAt (fun t => (g t).c) (c 4) 0) (hd : HasDerivAt (fun t => (g t).d) (c 5) 0) :
    HasDerivAt (fun t => (g t).toVec) c 0 := by
  refine hasDerivAt_pi.mpr fun i => ?_
  fin_cases i
  · exact hx
  · exact hy
  · exact ha
  · exact hb
  · exact hc
  · exact hd

/-- The same for the field along a curve of states. -/
lemma hasDerivAt_field_of_components {s : ℝ → State} {c : Fin 6 → ℝ}
    (hx : HasDerivAt (fun t => (s t).field.x) (c 0) 0)
    (hy : HasDerivAt (fun t => (s t).field.y) (c 1) 0)
    (ha : HasDerivAt (fun t => (s t).field.a) (c 2) 0)
    (hb : HasDerivAt (fun t => (s t).field.b) (c 3) 0)
    (hc : HasDerivAt (fun t => (s t).field.c) (c 4) 0)
    (hd : HasDerivAt (fun t => (s t).field.d) (c 5) 0) :
    HasDerivAt (fun t => (s t).field.toVec) c 0 :=
  hasDerivAt_toVec_of_components (g := fun t => (s t).field) hx hy ha hb hc hd

/-! ## The four polynomial directions -/

theorem colE_a : HasDerivAt (fun t : ℝ => (lineE 2 t).field.toVec) ![0, 0, vE, 0, 0, 0] 0 := by
  have h : ∀ t : ℝ, (lineE 2 t).field = ⟨0, 0, ((vE + t) ^ 2 - 5 * √2) / 2, 0, 0, 0⟩ := by
    intro t
    rw [lineE_a]
    exact field_symState (vE + t)
  simp_rw [h]
  refine hasDerivAt_toVec_of_components
    (g := fun t : ℝ => (⟨0, 0, ((vE + t) ^ 2 - 5 * √2) / 2, 0, 0, 0⟩ : State))
    (c := ![0, 0, vE, 0, 0, 0]) (hasDerivAt_const _ _)
    (hasDerivAt_const _ _) ?_ (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_const _ _)
  show HasDerivAt (fun t : ℝ => ((vE + t) ^ 2 - 5 * √2) / 2) vE 0
  have e : (fun t : ℝ => ((vE + t) ^ 2 - 5 * √2) / 2)
      = fun t => ((vE ^ 2 - 5 * √2) / 2 + vE * t) + (1 / 2) * t ^ 2 := by
    funext t; ring
  rw [e]
  have h2 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * t ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (1 / 2 : ℝ)
  have h3 := (hasDerivAt_affine ((vE ^ 2 - 5 * √2) / 2) vE).add h2
  simp at h3 ⊢
  exact h3

theorem colE_b :
    HasDerivAt (fun t : ℝ => (lineE 3 t).field.toVec) ![0, 0, 0, -(vE / 2), 0, 0] 0 := by
  simp_rw [lineE_b]
  refine hasDerivAt_field_of_components (c := ![0, 0, 0, -(vE / 2), 0, 0]) ?_ ?_ ?_ ?_ ?_ ?_
  · exact hasDerivAt_of_affine (c := 0) (k := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_affine (c := 0) (k := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_quad (c := (⟨0, 0, vE, 0, 0, 0⟩ : State).field.a) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_affine (c := 0) (k := -(vE / 2)) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_affine (c := (⟨0, 0, vE, 0, 0, 0⟩ : State).field.c) (k := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_affine (c := 0) (k := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring

theorem colE_c :
    HasDerivAt (fun t : ℝ => (lineE 4 t).field.toVec) ![1, 0, 0, 0, vE / 2, 0] 0 := by
  simp_rw [lineE_c]
  refine hasDerivAt_field_of_components (c := ![1, 0, 0, 0, vE / 2, 0]) ?_ ?_ ?_ ?_ ?_ ?_
  · exact hasDerivAt_of_affine (c := 0) (k := 1) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_affine (c := 0) (k := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_affine (c := (⟨0, 0, vE, 0, 0, 0⟩ : State).field.a) (k := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_affine (c := 0) (k := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_affine (c := (⟨0, 0, vE, 0, 0, 0⟩ : State).field.c) (k := vE / 2) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_affine (c := 0) (k := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring

theorem colE_d :
    HasDerivAt (fun t : ℝ => (lineE 5 t).field.toVec) ![0, 1, 0, 0, 0, vE / 2] 0 := by
  simp_rw [lineE_d]
  refine hasDerivAt_field_of_components (c := ![0, 1, 0, 0, 0, vE / 2]) ?_ ?_ ?_ ?_ ?_ ?_
  · exact hasDerivAt_of_affine (c := 0) (k := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_affine (c := 0) (k := 1) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_affine (c := (⟨0, 0, vE, 0, 0, 0⟩ : State).field.a) (k := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_affine (c := 0) (k := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_affine (c := (⟨0, 0, vE, 0, 0, 0⟩ : State).field.c) (k := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_affine (c := 0) (k := vE / 2) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring

/-! ## The two remaining directions -/

/-- The components of the field along a coordinate line through `E⁺` are differentiable. -/
lemma differentiableAt_lineE (j i : Fin 6) :
    DifferentiableAt ℝ (fun t : ℝ => (lineE j t).field.toVec i) 0 := by
  have hl : DifferentiableAt ℝ
      (fun t : ℝ => Eplus.toVec + t • (Pi.single j 1 : Fin 6 → ℝ)) 0 :=
    ((differentiableAt_id.smul_const _).const_add _)
  have hF : DifferentiableAt ℝ fieldVec
      (Eplus.toVec + (0 : ℝ) • (Pi.single j 1 : Fin 6 → ℝ)) := by
    rw [zero_smul, add_zero]
    exact differentiableAt_fieldVec Eplus_regular
  exact differentiableAt_pi.mp (hF.comp (0 : ℝ) hl) i

/-- `∂c'/∂x = 12√2` at the Euler point. -/
theorem hasDerivAt_lineE_x_c :
    HasDerivAt (fun t : ℝ => (⟨t, 0, vE, 0, 0, 0⟩ : State).field.c) (12 * √2) 0 := by
  have hu : HasDerivAt (fun t : ℝ => a0 * t + b0) a0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a0).add_const b0
  have hw : HasDerivAt (fun t : ℝ => a0 * t - b0) a0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a0).sub_const b0
  have hP0 : (a0 * (0 : ℝ) + b0) ^ 2 + (a0 * 0) ^ 2 = b0 ^ 2 := by ring
  have hM0 : (a0 * (0 : ℝ) - b0) ^ 2 + (a0 * 0) ^ 2 = b0 ^ 2 := by ring
  have hsP0 : √((a0 * (0 : ℝ) + b0) ^ 2 + (a0 * 0) ^ 2) = b0 := by
    rw [hP0]; exact Real.sqrt_sq b0_pos.le
  have hsM0 : √((a0 * (0 : ℝ) - b0) ^ 2 + (a0 * 0) ^ 2) = b0 := by
    rw [hM0]; exact Real.sqrt_sq b0_pos.le
  have hb := b0_pos.ne'
  have hP : HasDerivAt (fun t : ℝ => (a0 * t + b0) ^ 2 + (a0 * 0) ^ 2) (2 * b0 * a0) 0 := by
    have h := (hu.pow 2).add_const ((a0 * 0) ^ 2)
    convert h using 1
    all_goals try rfl
    simp <;> ring
  have hM : HasDerivAt (fun t : ℝ => (a0 * t - b0) ^ 2 + (a0 * 0) ^ 2) (-(2 * b0 * a0)) 0 := by
    have h := (hw.pow 2).add_const ((a0 * 0) ^ 2)
    convert h using 1
    all_goals try rfl
    simp <;> ring
  have hsP : HasDerivAt (fun t : ℝ => √((a0 * t + b0) ^ 2 + (a0 * 0) ^ 2)) a0 0 := by
    have h := hP.sqrt (by rw [hP0]; exact (pow_pos b0_pos 2).ne')
    convert h using 1
    all_goals try rfl
    show a0 = 2 * b0 * a0 / (2 * √((a0 * 0 + b0) ^ 2 + (a0 * 0) ^ 2))
    rw [hsP0]
    field_simp
  have hsM : HasDerivAt (fun t : ℝ => √((a0 * t - b0) ^ 2 + (a0 * 0) ^ 2)) (-a0) 0 := by
    have h := hM.sqrt (by rw [hM0]; exact (pow_pos b0_pos 2).ne')
    convert h using 1
    all_goals try rfl
    show -a0 = -(2 * b0 * a0) / (2 * √((a0 * 0 - b0) ^ 2 + (a0 * 0) ^ 2))
    rw [hsM0]
    field_simp
    try ring
  have hiP : HasDerivAt (fun t : ℝ => (√((a0 * t + b0) ^ 2 + (a0 * 0) ^ 2))⁻¹)
      (-a0 / b0 ^ 2) 0 := by
    have h := hsP.inv (by rw [hsP0]; exact hb)
    convert h using 1
    all_goals try rfl
    show -a0 / b0 ^ 2 = -a0 / √((a0 * 0 + b0) ^ 2 + (a0 * 0) ^ 2) ^ 2
    rw [hsP0]
  have hiM : HasDerivAt (fun t : ℝ => (√((a0 * t - b0) ^ 2 + (a0 * 0) ^ 2))⁻¹)
      (a0 / b0 ^ 2) 0 := by
    have h := hsM.inv (by rw [hsM0]; exact hb)
    convert h using 1
    all_goals try rfl
    show a0 / b0 ^ 2 = - -a0 / √((a0 * 0 - b0) ^ 2 + (a0 * 0) ^ 2) ^ 2
    rw [hsM0, neg_neg]
  have hφ : HasDerivAt (fun t : ℝ => -a0 *
      ((a0 * t + b0) * (√((a0 * t + b0) ^ 2 + (a0 * 0) ^ 2))⁻¹ ^ 3
        + (a0 * t - b0) * (√((a0 * t - b0) ^ 2 + (a0 * 0) ^ 2))⁻¹ ^ 3))
      (4 * a0 ^ 2 / b0 ^ 3) 0 := by
    have h := ((hu.mul (hiP.pow 3)).add (hw.mul (hiM.pow 3))).const_mul (-a0)
    convert h using 1
    all_goals try rfl
    simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply]
    beta_reduce
    rw [hsP0, hsM0]
    have hb2' : b0 ^ 2 * b0⁻¹ ^ 2 = 1 := by field_simp
    field_simp
    try linear_combination (-6 * a0 ^ 2) * hb2'
  have hN : HasDerivAt (fun t : ℝ => 1 + t ^ 2 + (0 : ℝ) ^ 2) 0 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1).add_const ((0 : ℝ) ^ 2)
    convert h using 1
    all_goals try rfl
    simp
  have hrN : HasDerivAt (fun t : ℝ => √(1 + t ^ 2 + (0 : ℝ) ^ 2)) 0 0 := by
    have h := hN.sqrt (by norm_num)
    convert h using 1
    all_goals try rfl
    simp
  have hfin := (hN.mul hrN).mul hφ
  have hform : ∀ t : ℝ, (⟨t, 0, vE, 0, 0, 0⟩ : State).field.c
      = (1 + t ^ 2 + (0 : ℝ) ^ 2) * √(1 + t ^ 2 + (0 : ℝ) ^ 2) * (-a0 *
        ((a0 * t + b0) * (√((a0 * t + b0) ^ 2 + (a0 * 0) ^ 2))⁻¹ ^ 3
          + (a0 * t - b0) * (√((a0 * t - b0) ^ 2 + (a0 * 0) ^ 2))⁻¹ ^ 3)) := by
    intro t
    simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
    ring
  have hfin' := hfin.congr_of_eventuallyEq (Filter.Eventually.of_forall hform)
  have key : 4 * a0 ^ 2 / b0 ^ 3 = 12 * √2 := by
    have h2 := sqrt_two_sq
    have hb3 : b0 ^ 3 = √2 / 4 := by
      rw [b0_eq]
      linear_combination (√2 / 8) * h2
    rw [hb3, a0_sq, div_eq_iff (by positivity)]
    linear_combination (-3 : ℝ) * h2
  convert hfin' using 1
  all_goals try rfl
  have hs1 : √(1 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = 1 := by norm_num
  simp only [Pi.mul_apply]
  beta_reduce
  rw [← key, hs1]
  try ring
  try (simp; ring)

private lemma sym_lineE_x (t : ℝ) :
    (⟨t, 0, vE, 0, 0, 0⟩ : State).sym = ⟨-t, 0, vE, 0, 0, 0⟩ := by
  ext <;> simp [State.sym]

private lemma ex_lineE_y (t : ℝ) :
    (⟨0, t, vE, 0, 0, 0⟩ : State).ex = ⟨0, -t, vE, 0, 0, 0⟩ := by
  ext <;> simp [State.ex]

theorem colE_x :
    HasDerivAt (fun t : ℝ => (lineE 0 t).field.toVec) ![-vE, 0, 0, 0, 12 * √2, 0] 0 := by
  have hda := differentiableAt_lineE 0 2
  simp_rw [lineE_x] at hda
  simp_rw [lineE_x]
  refine hasDerivAt_field_of_components (c := ![-vE, 0, 0, 0, 12 * √2, 0]) ?_ ?_ ?_ ?_ ?_ ?_
  · exact hasDerivAt_of_affine (c := 0) (k := -vE) fun t => by
      simp only [State.field]
      ring
  · exact hasDerivAt_of_affine (c := 0) (k := 0) fun t => by
      simp only [State.field]
      ring
  · refine hasDerivAt_zero_of_even hda fun t => ?_
    show (⟨-t, 0, vE, 0, 0, 0⟩ : State).field.a = (⟨t, 0, vE, 0, 0, 0⟩ : State).field.a
    rw [← sym_lineE_x, State.field_sym]
    rfl
  · exact hasDerivAt_of_affine (c := 0) (k := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_lineE_x_c
  · exact hasDerivAt_of_affine (c := 0) (k := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring

theorem colE_y :
    HasDerivAt (fun t : ℝ => (lineE 1 t).field.toVec) ![0, -vE, 0, 0, 0, -(6 * √2)] 0 := by
  have hda := differentiableAt_lineE 1 2
  simp_rw [lineE_y] at hda
  simp_rw [lineE_y]
  have hPM : ∀ t : ℝ, (⟨0, t, vE, 0, 0, 0⟩ : State).iP = (⟨0, t, vE, 0, 0, 0⟩ : State).iM := by
    intro t
    have h : (⟨0, t, vE, 0, 0, 0⟩ : State).P = (⟨0, t, vE, 0, 0, 0⟩ : State).M := by
      simp only [State.P, State.M]
      ring
    simp only [State.iP, State.iM, h]
  refine hasDerivAt_field_of_components (c := ![0, -vE, 0, 0, 0, -(6 * √2)]) ?_ ?_ ?_ ?_ ?_ ?_
  · exact hasDerivAt_of_affine (c := 0) (k := 0) fun t => by
      simp only [State.field]
      ring
  · exact hasDerivAt_of_affine (c := 0) (k := -vE) fun t => by
      simp only [State.field]
      ring
  · refine hasDerivAt_zero_of_even hda fun t => ?_
    show (⟨0, -t, vE, 0, 0, 0⟩ : State).field.a = (⟨0, t, vE, 0, 0, 0⟩ : State).field.a
    rw [← ex_lineE_y, State.field_ex]
    rfl
  · exact hasDerivAt_of_affine (c := 0) (k := 0) fun t => by
      simp only [State.field, State.F1i]
      rw [hPM t]
      ring
  · exact hasDerivAt_of_affine (c := 0) (k := 0) fun t => by
      simp only [State.field, State.F2r]
      rw [hPM t]
      ring
  · exact hasDerivAt_bend_dy

/-! ## The derivative -/

lemma fderiv_Eplus_single {j : Fin 6} {c : Fin 6 → ℝ}
    (h : HasDerivAt (fun t : ℝ => (lineE j t).field.toVec) c 0) :
    fderiv ℝ fieldVec Eplus.toVec (Pi.single j 1) = c :=
  fderiv_eq_of_line (differentiableAt_fieldVec Eplus_regular) h

/-- A linear map on `ℝ⁶` is determined by its values on the six coordinate vectors. -/
theorem lin_decomp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : (Fin 6 → ℝ) →L[ℝ] V) (w : Fin 6 → ℝ) :
    L w = w 0 • L (Pi.single 0 1) + w 1 • L (Pi.single 1 1) + w 2 • L (Pi.single 2 1)
      + w 3 • L (Pi.single 3 1) + w 4 • L (Pi.single 4 1) + w 5 • L (Pi.single 5 1) := by
  have e : ∀ i : Fin 6, (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
    intro i
    funext j
    rw [Pi.single_apply]
    by_cases h : i = j
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  have h := LinearMap.pi_apply_eq_sum_univ (L : (Fin 6 → ℝ) →ₗ[ℝ] V) w
  rw [Fin.sum_univ_six] at h
  simp only [e, ContinuousLinearMap.coe_coe] at h
  exact h

/-- **The linear part of the reduced field at the Euler ejection point.** -/
theorem fderiv_Eplus (w : Fin 6 → ℝ) :
    fderiv ℝ fieldVec Eplus.toVec w =
      ![-vE * w 0 + w 4, -vE * w 1 + w 5, vE * w 2, -(vE / 2) * w 3,
        12 * √2 * w 0 + vE / 2 * w 4, -(6 * √2) * w 1 + vE / 2 * w 5] := by
  rw [lin_decomp (fderiv ℝ fieldVec Eplus.toVec) w, fderiv_Eplus_single colE_x,
    fderiv_Eplus_single colE_y, fderiv_Eplus_single colE_a, fderiv_Eplus_single colE_b,
    fderiv_Eplus_single colE_c, fderiv_Eplus_single colE_d]
  funext i
  fin_cases i
  · show w 0 * -vE + w 1 * 0 + w 2 * 0 + w 3 * 0 + w 4 * 1 + w 5 * 0 = -vE * w 0 + w 4
    ring
  · show w 0 * 0 + w 1 * -vE + w 2 * 0 + w 3 * 0 + w 4 * 0 + w 5 * 1 = -vE * w 1 + w 5
    ring
  · show w 0 * 0 + w 1 * 0 + w 2 * vE + w 3 * 0 + w 4 * 0 + w 5 * 0 = vE * w 2
    ring
  · show w 0 * 0 + w 1 * 0 + w 2 * 0 + w 3 * -(vE / 2) + w 4 * 0 + w 5 * 0 = -(vE / 2) * w 3
    ring
  · show w 0 * (12 * √2) + w 1 * 0 + w 2 * 0 + w 3 * 0 + w 4 * (vE / 2) + w 5 * 0
      = 12 * √2 * w 0 + vE / 2 * w 4
    ring
  · show w 0 * 0 + w 1 * -(6 * √2) + w 2 * 0 + w 3 * 0 + w 4 * 0 + w 5 * (vE / 2)
      = -(6 * √2) * w 1 + vE / 2 * w 5
    ring

end CollinearScattering.Reduced
