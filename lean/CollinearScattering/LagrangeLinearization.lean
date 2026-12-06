import CollinearScattering.EulerLinearization

/-!
# The linear part of the reduced field at the Lagrange collision point

`fderiv_Lminus`: the derivative of the reduced field at `L⁻ = (0, -1, -√6, 0, 0, √6)` is

  `(x, y, a, b, c, d) ↦ (√6 x - b + c, √6 y + a + d, (27/4) y - (√6/4) a + (3√6/4) d,
     -(9/4) x + (√6/2) b, -(3/4) x + √6 b - (√6/2) c, -(21/4) y - (√6/4) a - (5√6/4) d)`.

As at the Euler point it is obtained from the derivatives along the six coordinate lines. On the
lines of `a, b, c, d` the field is a polynomial of degree two in the parameter. On the line of
`x` the components `y, a, d` are even (symmetry `State.sym`), and on the line of `y` the
components `x, b, c` vanish. The four remaining entries are derivatives of products of
`N √N`, `P^(-3/2)`, `M^(-3/2)`, all with `N = P = M = 2` at the point.
-/

namespace CollinearScattering.Reduced

open Filter Topology Set

/-! ## General facts -/

lemma hasDerivAt_of_poly {f : ℝ → ℝ} {c k q : ℝ} (e : ∀ t, f t = c + k * t + q * t ^ 2) :
    HasDerivAt f k 0 := by
  have h : f = fun t => c + k * t + q * t ^ 2 := funext e
  rw [h]
  have h2 : HasDerivAt (fun t : ℝ => q * t ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_mul q
  simpa using (hasDerivAt_affine c k).fun_add h2

private lemma div_two_sqrt_two (u' : ℝ) : u' / (2 * √2) = u' * √2 / 4 := by
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  linear_combination (-2 * u') * sqrt_two_sq

/-- The derivative of `u^(-3/2)` at a point where `u = 2`. -/
lemma hasDerivAt_isqrt3 {u : ℝ → ℝ} {u' : ℝ} (h : HasDerivAt u u' 0) (h0 : u 0 = 2) :
    HasDerivAt (fun t => (√(u t))⁻¹ ^ 3) (-(3 * √2 / 16) * u') 0 := by
  have hne : u 0 ≠ 0 := by rw [h0]; norm_num
  have hne' : √(u 0) ≠ 0 := by rw [h0]; positivity
  have hi : HasDerivAt (fun t => (√(u t))⁻¹) (-(u' / (2 * √(u 0))) / √(u 0) ^ 2) 0 :=
    (h.sqrt hne).inv hne'
  have hm := (hi.fun_mul hi).fun_mul hi
  have e : (fun t => (√(u t))⁻¹ ^ 3) = fun t => (√(u t))⁻¹ * (√(u t))⁻¹ * (√(u t))⁻¹ := by
    funext t
    ring
  rw [e]
  refine hm.congr_deriv ?_
  rw [h0, sqrt_two_sq, inv_sqrt_two, div_two_sqrt_two]
  linear_combination (-3 * u' * √2 / 32) * sqrt_two_sq

lemma isqrt3_val {u : ℝ → ℝ} (h0 : u 0 = 2) : (√(u 0))⁻¹ ^ 3 = √2 / 4 := by
  rw [h0, inv_sqrt_two]
  linear_combination (√2 / 8) * sqrt_two_sq

/-- The derivative of `u^(3/2)` at a point where `u = 2`. -/
lemma hasDerivAt_mulSqrt {u : ℝ → ℝ} {u' : ℝ} (h : HasDerivAt u u' 0) (h0 : u 0 = 2) :
    HasDerivAt (fun t => u t * √(u t)) (3 * √2 / 2 * u') 0 := by
  have hne : u 0 ≠ 0 := by rw [h0]; norm_num
  have hs : HasDerivAt (fun t => √(u t)) (u' / (2 * √(u 0))) 0 := h.sqrt hne
  refine (h.fun_mul hs).congr_deriv ?_
  rw [h0, div_two_sqrt_two]
  ring

lemma sqrt_six_sq : (√6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)

/-! ## The six coordinate lines through the Lagrange point -/

/-- The coordinate lines through `L⁻`. -/
noncomputable def lineL (j : Fin 6) (t : ℝ) : State :=
  State.ofVec (Lminus.toVec + t • (Pi.single j 1 : Fin 6 → ℝ))

lemma lineL_x (t : ℝ) : lineL 0 t = ⟨t, -1, -√6, 0, 0, √6⟩ := by
  ext <;> simp [lineL, State.ofVec, State.toVec, Lminus, vec6_at5]
lemma lineL_y (t : ℝ) : lineL 1 t = ⟨0, -1 + t, -√6, 0, 0, √6⟩ := by
  ext <;> simp [lineL, State.ofVec, State.toVec, Lminus, vec6_at5]
lemma lineL_a (t : ℝ) : lineL 2 t = ⟨0, -1, -√6 + t, 0, 0, √6⟩ := by
  ext <;> simp [lineL, State.ofVec, State.toVec, Lminus, vec6_at5]
lemma lineL_b (t : ℝ) : lineL 3 t = ⟨0, -1, -√6, t, 0, √6⟩ := by
  ext <;> simp [lineL, State.ofVec, State.toVec, Lminus, vec6_at5]
lemma lineL_c (t : ℝ) : lineL 4 t = ⟨0, -1, -√6, 0, t, √6⟩ := by
  ext <;> simp [lineL, State.ofVec, State.toVec, Lminus, vec6_at5]
lemma lineL_d (t : ℝ) : lineL 5 t = ⟨0, -1, -√6, 0, 0, √6 + t⟩ := by
  ext <;> simp [lineL, State.ofVec, State.toVec, Lminus, vec6_at5]

/-! ## The four polynomial directions -/

theorem colL_a :
    HasDerivAt (fun t : ℝ => (lineL 2 t).field.toVec) ![0, 1, -(√6 / 4), 0, 0, -(√6 / 4)] 0 := by
  simp_rw [lineL_a]
  refine hasDerivAt_field_of_components (c := ![0, 1, -(√6 / 4), 0, 0, -(√6 / 4)]) ?_ ?_ ?_ ?_ ?_ ?_
  · exact hasDerivAt_of_poly (c := 0) (k := 0) (q := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_poly (c := 0) (k := 1) (q := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_poly (c := (⟨0, -1, -√6, 0, 0, √6⟩ : State).field.a) (k := -(√6 / 4)) (q := -(1 / 4)) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_poly (c := (⟨0, -1, -√6, 0, 0, √6⟩ : State).field.b) (k := 0) (q := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_poly (c := (⟨0, -1, -√6, 0, 0, √6⟩ : State).field.c) (k := 0) (q := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_poly (c := (⟨0, -1, -√6, 0, 0, √6⟩ : State).field.d) (k := -(√6 / 4)) (q := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring

theorem colL_b :
    HasDerivAt (fun t : ℝ => (lineL 3 t).field.toVec) ![-1, 0, 0, √6 / 2, √6, 0] 0 := by
  simp_rw [lineL_b]
  refine hasDerivAt_field_of_components (c := ![-1, 0, 0, √6 / 2, √6, 0]) ?_ ?_ ?_ ?_ ?_ ?_
  · exact hasDerivAt_of_poly (c := 0) (k := -1) (q := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_poly (c := 0) (k := 0) (q := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_poly (c := (⟨0, -1, -√6, 0, 0, √6⟩ : State).field.a) (k := 0) (q := 1) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_poly (c := (⟨0, -1, -√6, 0, 0, √6⟩ : State).field.b) (k := √6 / 2) (q := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_poly (c := (⟨0, -1, -√6, 0, 0, √6⟩ : State).field.c) (k := √6) (q := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_poly (c := (⟨0, -1, -√6, 0, 0, √6⟩ : State).field.d) (k := 0) (q := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring

theorem colL_c :
    HasDerivAt (fun t : ℝ => (lineL 4 t).field.toVec) ![1, 0, 0, 0, -(√6 / 2), 0] 0 := by
  simp_rw [lineL_c]
  refine hasDerivAt_field_of_components (c := ![1, 0, 0, 0, -(√6 / 2), 0]) ?_ ?_ ?_ ?_ ?_ ?_
  · exact hasDerivAt_of_poly (c := 0) (k := 1) (q := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_poly (c := 0) (k := 0) (q := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_poly (c := (⟨0, -1, -√6, 0, 0, √6⟩ : State).field.a) (k := 0) (q := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_poly (c := (⟨0, -1, -√6, 0, 0, √6⟩ : State).field.b) (k := 0) (q := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_poly (c := (⟨0, -1, -√6, 0, 0, √6⟩ : State).field.c) (k := -(√6 / 2)) (q := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_poly (c := (⟨0, -1, -√6, 0, 0, √6⟩ : State).field.d) (k := 0) (q := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring

theorem colL_d :
    HasDerivAt (fun t : ℝ => (lineL 5 t).field.toVec) ![0, 1, 3 * √6 / 4, 0, 0, -(5 * √6 / 4)] 0 := by
  simp_rw [lineL_d]
  refine hasDerivAt_field_of_components (c := ![0, 1, 3 * √6 / 4, 0, 0, -(5 * √6 / 4)]) ?_ ?_ ?_ ?_ ?_ ?_
  · exact hasDerivAt_of_poly (c := 0) (k := 0) (q := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_poly (c := 0) (k := 1) (q := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_poly (c := (⟨0, -1, -√6, 0, 0, √6⟩ : State).field.a) (k := 3 * √6 / 4) (q := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_poly (c := (⟨0, -1, -√6, 0, 0, √6⟩ : State).field.b) (k := 0) (q := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_poly (c := (⟨0, -1, -√6, 0, 0, √6⟩ : State).field.c) (k := 0) (q := 0) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring
  · exact hasDerivAt_of_poly (c := (⟨0, -1, -√6, 0, 0, √6⟩ : State).field.d) (k := -(5 * √6 / 4)) (q := -(3 / 4)) fun t => by
      simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
        State.iM, State.P, State.M]
      ring

/-! ## The two remaining directions -/

/-- The components of the field along a coordinate line through `L⁻` are differentiable. -/
lemma differentiableAt_lineL (j i : Fin 6) :
    DifferentiableAt ℝ (fun t : ℝ => (lineL j t).field.toVec i) 0 := by
  have hl : DifferentiableAt ℝ
      (fun t : ℝ => Lminus.toVec + t • (Pi.single j 1 : Fin 6 → ℝ)) 0 :=
    ((differentiableAt_id.smul_const _).const_add _)
  have hF : DifferentiableAt ℝ fieldVec
      (Lminus.toVec + (0 : ℝ) • (Pi.single j 1 : Fin 6 → ℝ)) := by
    rw [zero_smul, add_zero]
    exact differentiableAt_fieldVec Lminus_regular
  exact differentiableAt_pi.mp (hF.comp (0 : ℝ) hl) i

/-- `∂b'/∂x = -9/4` and `∂c'/∂x = -3/4` at the Lagrange point. -/
theorem hasDerivAt_lineL_x_bc :
    HasDerivAt (fun t : ℝ => (⟨t, -1, -√6, 0, 0, √6⟩ : State).field.b) (-(9 / 4)) 0 ∧
    HasDerivAt (fun t : ℝ => (⟨t, -1, -√6, 0, 0, √6⟩ : State).field.c) (-(3 / 4)) 0 := by
  have hP : HasDerivAt (fun t : ℝ => (a0 * t + b0) ^ 2 + (a0 * -1) ^ 2) (2 * a0 * b0) 0 :=
    hasDerivAt_of_poly (c := b0 ^ 2 + (a0 * -1) ^ 2) (q := a0 ^ 2) fun t => by ring
  have hM : HasDerivAt (fun t : ℝ => (a0 * t - b0) ^ 2 + (a0 * -1) ^ 2) (-(2 * a0 * b0)) 0 :=
    hasDerivAt_of_poly (c := b0 ^ 2 + (a0 * -1) ^ 2) (q := a0 ^ 2) fun t => by ring
  have hN : HasDerivAt (fun t : ℝ => 1 + t ^ 2 + (-1 : ℝ) ^ 2) 0 0 :=
    hasDerivAt_of_poly (c := 1 + (-1 : ℝ) ^ 2) (q := 1) fun t => by ring
  have hP0 : (a0 * (0 : ℝ) + b0) ^ 2 + (a0 * -1) ^ 2 = 2 := by
    linear_combination a0_sq + b0_sq
  have hM0 : (a0 * (0 : ℝ) - b0) ^ 2 + (a0 * -1) ^ 2 = 2 := by
    linear_combination a0_sq + b0_sq
  have hN0 : 1 + (0 : ℝ) ^ 2 + (-1 : ℝ) ^ 2 = 2 := by norm_num
  obtain ⟨IP, hIPd⟩ : ∃ IP : ℝ → ℝ,
      IP = fun t => (√((a0 * t + b0) ^ 2 + (a0 * -1) ^ 2))⁻¹ ^ 3 := ⟨_, rfl⟩
  obtain ⟨IM, hIMd⟩ : ∃ IM : ℝ → ℝ,
      IM = fun t => (√((a0 * t - b0) ^ 2 + (a0 * -1) ^ 2))⁻¹ ^ 3 := ⟨_, rfl⟩
  obtain ⟨NR, hNRd⟩ : ∃ NR : ℝ → ℝ,
      NR = fun t => (1 + t ^ 2 + (-1 : ℝ) ^ 2) * √(1 + t ^ 2 + (-1 : ℝ) ^ 2) := ⟨_, rfl⟩
  obtain ⟨U, hUd⟩ : ∃ U : ℝ → ℝ, U = fun t => a0 * t + b0 := ⟨_, rfl⟩
  obtain ⟨W, hWd⟩ : ∃ W : ℝ → ℝ, W = fun t => a0 * t - b0 := ⟨_, rfl⟩
  have hIP : HasDerivAt IP (-(3 * √2 / 16) * (2 * a0 * b0)) 0 := by
    rw [hIPd]; exact hasDerivAt_isqrt3 hP hP0
  have hIM : HasDerivAt IM (-(3 * √2 / 16) * -(2 * a0 * b0)) 0 := by
    rw [hIMd]; exact hasDerivAt_isqrt3 hM hM0
  have hNR : HasDerivAt NR (3 * √2 / 2 * 0) 0 := by
    rw [hNRd]; exact hasDerivAt_mulSqrt hN hN0
  have hU : HasDerivAt U a0 0 := by
    rw [hUd]; exact hasDerivAt_of_poly (c := b0) (q := 0) fun t => by ring
  have hW : HasDerivAt W a0 0 := by
    rw [hWd]; exact hasDerivAt_of_poly (c := -b0) (q := 0) fun t => by ring
  have hIP0 : IP 0 = √2 / 4 := by
    rw [hIPd]; exact isqrt3_val (u := fun t : ℝ => (a0 * t + b0) ^ 2 + (a0 * -1) ^ 2) hP0
  have hIM0 : IM 0 = √2 / 4 := by
    rw [hIMd]; exact isqrt3_val (u := fun t : ℝ => (a0 * t - b0) ^ 2 + (a0 * -1) ^ 2) hM0
  have hNR0 : NR 0 = 2 * √2 := by
    rw [hNRd]
    show (1 + (0 : ℝ) ^ 2 + (-1 : ℝ) ^ 2) * √(1 + (0 : ℝ) ^ 2 + (-1 : ℝ) ^ 2) = 2 * √2
    rw [hN0]
  have hU0 : U 0 = b0 := by rw [hUd]; ring
  have hW0 : W 0 = -b0 := by rw [hWd]; ring
  constructor
  · have h := hNR.fun_mul (((hIP.const_mul (a0 * -1)).fun_sub (hIM.const_mul (a0 * -1))).const_mul (-b0))
    have hval : HasDerivAt (fun t : ℝ => NR t * (-b0 * (a0 * -1 * IP t - a0 * -1 * IM t)))
        (-(9 / 4)) 0 := by
      refine h.congr_deriv ?_
      rw [hIP0, hIM0, hNR0]
      linear_combination (-3 * a0 ^ 2 * b0 * √2 ^ 2 / 2 - 3 * a0 ^ 2 * √2 ^ 3 / 4) * b0_eq
        + (-3 * a0 ^ 2 * √2 ^ 2 / 8 - 3 * a0 ^ 2 / 4) * sqrt_two_sq + (-3 / 2 : ℝ) * a0_sq
    refine hval.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    rw [hIPd, hIMd, hNRd]
    simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
      State.iM, State.P, State.M]
    ring
  · have h := hNR.fun_mul (((hU.fun_mul hIP).fun_add (hW.fun_mul hIM)).const_mul (-a0))
    have hval : HasDerivAt (fun t : ℝ => NR t * (-a0 * (U t * IP t + W t * IM t)))
        (-(3 / 4)) 0 := by
      refine h.congr_deriv ?_
      rw [hIP0, hIM0, hNR0, hU0, hW0]
      linear_combination (3 * a0 ^ 2 * b0 * √2 ^ 2 / 2 + 3 * a0 ^ 2 * √2 ^ 3 / 4) * b0_eq
        + (3 * a0 ^ 2 * √2 ^ 2 / 8 - a0 ^ 2 / 4) * sqrt_two_sq + (-1 / 2 : ℝ) * a0_sq
    refine hval.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    rw [hIPd, hIMd, hNRd, hUd, hWd]
    simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
      State.iM, State.P, State.M]
    ring

/-- `∂a'/∂y = 27/4` and `∂d'/∂y = -21/4` at the Lagrange point. -/
theorem hasDerivAt_lineL_y_ad :
    HasDerivAt (fun t : ℝ => (⟨0, -1 + t, -√6, 0, 0, √6⟩ : State).field.a) (27 / 4) 0 ∧
    HasDerivAt (fun t : ℝ => (⟨0, -1 + t, -√6, 0, 0, √6⟩ : State).field.d) (-(21 / 4)) 0 := by
  have hP : HasDerivAt (fun t : ℝ => (a0 * 0 + b0) ^ 2 + (a0 * (-1 + t)) ^ 2) (-(2 * a0 ^ 2)) 0 :=
    hasDerivAt_of_poly (c := (a0 * 0 + b0) ^ 2 + a0 ^ 2) (q := a0 ^ 2) fun t => by ring
  have hM : HasDerivAt (fun t : ℝ => (a0 * 0 - b0) ^ 2 + (a0 * (-1 + t)) ^ 2) (-(2 * a0 ^ 2)) 0 :=
    hasDerivAt_of_poly (c := (a0 * 0 - b0) ^ 2 + a0 ^ 2) (q := a0 ^ 2) fun t => by ring
  have hP0 : (a0 * 0 + b0) ^ 2 + (a0 * (-1 + (0 : ℝ))) ^ 2 = 2 := by
    linear_combination a0_sq + b0_sq
  have hM0 : (a0 * 0 - b0) ^ 2 + (a0 * (-1 + (0 : ℝ))) ^ 2 = 2 := by
    linear_combination a0_sq + b0_sq
  obtain ⟨NN, hNNd⟩ : ∃ NN : ℝ → ℝ, NN = fun t => 1 + (0 : ℝ) ^ 2 + (-1 + t) ^ 2 := ⟨_, rfl⟩
  have hNN : HasDerivAt NN (-2) 0 := by
    rw [hNNd]; exact hasDerivAt_of_poly (c := 2) (q := 1) fun t => by ring
  have hNN0 : NN 0 = 2 := by rw [hNNd]; norm_num
  obtain ⟨IP, hIPd⟩ : ∃ IP : ℝ → ℝ,
      IP = fun t => (√((a0 * 0 + b0) ^ 2 + (a0 * (-1 + t)) ^ 2))⁻¹ ^ 3 := ⟨_, rfl⟩
  obtain ⟨IM, hIMd⟩ : ∃ IM : ℝ → ℝ,
      IM = fun t => (√((a0 * 0 - b0) ^ 2 + (a0 * (-1 + t)) ^ 2))⁻¹ ^ 3 := ⟨_, rfl⟩
  obtain ⟨NR, hNRd⟩ : ∃ NR : ℝ → ℝ, NR = fun t => NN t * √(NN t) := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y : ℝ → ℝ, Y = fun t => -1 + t := ⟨_, rfl⟩
  obtain ⟨NUM, hNUMd⟩ : ∃ NUM : ℝ → ℝ, NUM = fun t => -√6 + 0 * 0 + (-1 + t) * √6 := ⟨_, rfl⟩
  have hIP : HasDerivAt IP (-(3 * √2 / 16) * -(2 * a0 ^ 2)) 0 := by
    rw [hIPd]; exact hasDerivAt_isqrt3 hP hP0
  have hIM : HasDerivAt IM (-(3 * √2 / 16) * -(2 * a0 ^ 2)) 0 := by
    rw [hIMd]; exact hasDerivAt_isqrt3 hM hM0
  have hNR : HasDerivAt NR (3 * √2 / 2 * -2) 0 := by
    rw [hNRd]; exact hasDerivAt_mulSqrt hNN hNN0
  have hY : HasDerivAt Y 1 0 := by
    rw [hYd]; exact hasDerivAt_of_poly (c := -1) (q := 0) fun t => by ring
  have hNUM : HasDerivAt NUM √6 0 := by
    rw [hNUMd]; exact hasDerivAt_of_poly (c := -(2 * √6)) (q := 0) fun t => by ring
  have hIP0 : IP 0 = √2 / 4 := by
    rw [hIPd]
    exact isqrt3_val (u := fun t : ℝ => (a0 * 0 + b0) ^ 2 + (a0 * (-1 + t)) ^ 2) hP0
  have hIM0 : IM 0 = √2 / 4 := by
    rw [hIMd]
    exact isqrt3_val (u := fun t : ℝ => (a0 * 0 - b0) ^ 2 + (a0 * (-1 + t)) ^ 2) hM0
  have hNR0 : NR 0 = 2 * √2 := by
    rw [hNRd]
    show NN 0 * √(NN 0) = 2 * √2
    rw [hNN0]
  have hY0 : Y 0 = -1 := by rw [hYd]; ring
  have hNUM0 : NUM 0 = -(2 * √6) := by rw [hNUMd]; ring
  have hV := hNUM.fun_div hNN (by rw [hNN0]; norm_num)
  constructor
  · have hF1 := (((hIP.const_mul (a0 * 0 + b0)).fun_sub (hIM.const_mul (a0 * 0 - b0))).const_mul
      b0).const_sub (-b0)
    have h := ((hNR.fun_mul hF1).fun_add ((hV.const_mul (3 / 2 : ℝ)).mul_const (-√6))).sub_const
      ((-√6) ^ 2 - (0 : ℝ) ^ 2)
    have hval : HasDerivAt (fun t : ℝ =>
        NR t * (-b0 - b0 * ((a0 * 0 + b0) * IP t - (a0 * 0 - b0) * IM t))
          + 3 / 2 * (NUM t / NN t) * -√6 - ((-√6) ^ 2 - (0 : ℝ) ^ 2)) (27 / 4) 0 := by
      refine h.congr_deriv ?_
      rw [hIP0, hIM0, hNR0, hNN0, hNUM0]
      linear_combination (-3 * a0 ^ 2 * b0 * √2 ^ 2 / 2 - 3 * a0 ^ 2 * √2 ^ 3 / 4
          + 3 * b0 * √2 ^ 2 / 2 + 3 * √2 ^ 3 / 4 + 3 * √2) * b0_eq
        + (-3 * a0 ^ 2 * √2 ^ 2 / 8 - 3 * a0 ^ 2 / 4 + 3 * √2 ^ 2 / 8 + 9 / 4) * sqrt_two_sq
        + (3 / 4 : ℝ) * sqrt_six_sq + (-3 / 2 : ℝ) * a0_sq
    refine hval.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    rw [hIPd, hIMd, hNRd, hNUMd, hNNd]
    simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
      State.iM, State.P, State.M]
  · have hF2 := ((((hY.const_mul a0).fun_mul hIP).fun_add ((hY.const_mul a0).fun_mul hIM)).const_mul (-a0))
    have h := ((hNR.fun_mul hF2).fun_add ((hV.const_mul (3 / 2 : ℝ)).mul_const √6)).sub_const
      (0 * 0 + √6 * -√6)
    have hval : HasDerivAt (fun t : ℝ =>
        NR t * (-a0 * (a0 * Y t * IP t + a0 * Y t * IM t))
          + 3 / 2 * (NUM t / NN t) * √6 - (0 * 0 + √6 * -√6)) (-(21 / 4)) 0 := by
      refine h.congr_deriv ?_
      rw [hIP0, hIM0, hNR0, hNN0, hNUM0, hY0]
      linear_combination (3 * a0 ^ 4 / 2 - 5 * a0 ^ 2 / 2) * sqrt_two_sq
        + (-3 / 4 : ℝ) * sqrt_six_sq + (3 * a0 ^ 2 - 1 / 2) * a0_sq
    refine hval.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    rw [hIPd, hIMd, hNRd, hNUMd, hNNd, hYd]
    simp only [State.field, State.N, State.rN, State.F1r, State.F1i, State.F2r, State.F2i, State.v, State.iP,
      State.iM, State.P, State.M]

private lemma sym_lineL_x (t : ℝ) :
    (⟨t, -1, -√6, 0, 0, √6⟩ : State).sym = ⟨-t, -1, -√6, 0, 0, √6⟩ := by
  ext <;> simp [State.sym]

theorem colL_x :
    HasDerivAt (fun t : ℝ => (lineL 0 t).field.toVec) ![√6, 0, 0, -(9 / 4), -(3 / 4), 0] 0 := by
  have hda := differentiableAt_lineL 0 2
  have hdd := differentiableAt_lineL 0 5
  simp_rw [lineL_x] at hda hdd
  simp_rw [lineL_x]
  refine hasDerivAt_field_of_components (c := ![√6, 0, 0, -(9 / 4), -(3 / 4), 0]) ?_ ?_ ?_ ?_ ?_ ?_
  · exact hasDerivAt_of_affine (c := 0) (k := √6) fun t => by
      simp only [State.field]
      ring
  · exact hasDerivAt_of_affine (c := 0) (k := 0) fun t => by
      simp only [State.field]
      ring
  · refine hasDerivAt_zero_of_even hda fun t => ?_
    show (⟨-t, -1, -√6, 0, 0, √6⟩ : State).field.a = (⟨t, -1, -√6, 0, 0, √6⟩ : State).field.a
    rw [← sym_lineL_x, State.field_sym]
    rfl
  · exact hasDerivAt_lineL_x_bc.1
  · exact hasDerivAt_lineL_x_bc.2
  · refine hasDerivAt_zero_of_even hdd fun t => ?_
    show (⟨-t, -1, -√6, 0, 0, √6⟩ : State).field.d = (⟨t, -1, -√6, 0, 0, √6⟩ : State).field.d
    rw [← sym_lineL_x, State.field_sym]
    rfl

theorem colL_y :
    HasDerivAt (fun t : ℝ => (lineL 1 t).field.toVec) ![0, √6, 27 / 4, 0, 0, -(21 / 4)] 0 := by
  simp_rw [lineL_y]
  have hPM : ∀ t : ℝ, (⟨0, -1 + t, -√6, 0, 0, √6⟩ : State).iP
      = (⟨0, -1 + t, -√6, 0, 0, √6⟩ : State).iM := by
    intro t
    have h : (⟨0, -1 + t, -√6, 0, 0, √6⟩ : State).P = (⟨0, -1 + t, -√6, 0, 0, √6⟩ : State).M := by
      simp only [State.P, State.M]
      ring
    simp only [State.iP, State.iM, h]
  refine hasDerivAt_field_of_components (c := ![0, √6, 27 / 4, 0, 0, -(21 / 4)]) ?_ ?_ ?_ ?_ ?_ ?_
  · exact hasDerivAt_of_affine (c := 0) (k := 0) fun t => by
      simp only [State.field]
      ring
  · exact hasDerivAt_of_affine (c := 0) (k := √6) fun t => by
      simp only [State.field]
      ring
  · exact hasDerivAt_lineL_y_ad.1
  · exact hasDerivAt_of_affine (c := 0) (k := 0) fun t => by
      simp only [State.field, State.F1i]
      rw [hPM t]
      ring
  · exact hasDerivAt_of_affine (c := 0) (k := 0) fun t => by
      simp only [State.field, State.F2r]
      rw [hPM t]
      ring
  · exact hasDerivAt_lineL_y_ad.2

/-! ## The derivative -/

lemma fderiv_Lminus_single {j : Fin 6} {c : Fin 6 → ℝ}
    (h : HasDerivAt (fun t : ℝ => (lineL j t).field.toVec) c 0) :
    fderiv ℝ fieldVec Lminus.toVec (Pi.single j 1) = c :=
  fderiv_eq_of_line (differentiableAt_fieldVec Lminus_regular) h

/-- **The linear part of the reduced field at the Lagrange collision point.** -/
theorem fderiv_Lminus (w : Fin 6 → ℝ) :
    fderiv ℝ fieldVec Lminus.toVec w =
      ![√6 * w 0 - w 3 + w 4, √6 * w 1 + w 2 + w 5,
        27 / 4 * w 1 - √6 / 4 * w 2 + 3 * √6 / 4 * w 5, -(9 / 4) * w 0 + √6 / 2 * w 3,
        -(3 / 4) * w 0 + √6 * w 3 - √6 / 2 * w 4,
        -(21 / 4) * w 1 - √6 / 4 * w 2 - 5 * √6 / 4 * w 5] := by
  rw [lin_decomp (fderiv ℝ fieldVec Lminus.toVec) w, fderiv_Lminus_single colL_x,
    fderiv_Lminus_single colL_y, fderiv_Lminus_single colL_a, fderiv_Lminus_single colL_b,
    fderiv_Lminus_single colL_c, fderiv_Lminus_single colL_d]
  funext i
  fin_cases i
  · show w 0 * √6 + w 1 * 0 + w 2 * 0 + w 3 * -1 + w 4 * 1 + w 5 * 0 = √6 * w 0 - w 3 + w 4
    ring
  · show w 0 * 0 + w 1 * √6 + w 2 * 1 + w 3 * 0 + w 4 * 0 + w 5 * 1 = √6 * w 1 + w 2 + w 5
    ring
  · show w 0 * 0 + w 1 * (27 / 4) + w 2 * -(√6 / 4) + w 3 * 0 + w 4 * 0 + w 5 * (3 * √6 / 4)
      = 27 / 4 * w 1 - √6 / 4 * w 2 + 3 * √6 / 4 * w 5
    ring
  · show w 0 * -(9 / 4) + w 1 * 0 + w 2 * 0 + w 3 * (√6 / 2) + w 4 * 0 + w 5 * 0
      = -(9 / 4) * w 0 + √6 / 2 * w 3
    ring
  · show w 0 * -(3 / 4) + w 1 * 0 + w 2 * 0 + w 3 * √6 + w 4 * -(√6 / 2) + w 5 * 0
      = -(3 / 4) * w 0 + √6 * w 3 - √6 / 2 * w 4
    ring
  · show w 0 * 0 + w 1 * -(21 / 4) + w 2 * -(√6 / 4) + w 3 * 0 + w 4 * 0 + w 5 * -(5 * √6 / 4)
      = -(21 / 4) * w 1 - √6 / 4 * w 2 - 5 * √6 / 4 * w 5
    ring

end CollinearScattering.Reduced
