import CollinearScattering.EulerLinearization

/-!
# The derivative of the reduced field at an arbitrary regular state

`jac s v` is the derivative of `State.field` at the state `s` in the direction `v`, written with
the quantities `N`, `√N`, `N⁻¹`, `1/√P`, `1/√M` of `s`. `fderiv_fieldVec_apply`: at every state
without collision of body 2, `fderiv ℝ fieldVec w u = (jac (ofVec w) (ofVec u)).toVec`.

This is the input of the explicit radius at `E⁺` (`RadiusEplus*.lean`).
-/

namespace CollinearScattering.Reduced.RadiusEplusJac

open CollinearScattering.Reduced

noncomputable section

variable (s v : State)

def dN : ℝ := 2 * s.x * v.x + 2 * s.y * v.y
def dP : ℝ := 2 * (a0 * s.x + b0) * (a0 * v.x) + 2 * (a0 * s.y) * (a0 * v.y)
def dM : ℝ := 2 * (a0 * s.x - b0) * (a0 * v.x) + 2 * (a0 * s.y) * (a0 * v.y)
def dNrN : ℝ := 3 / 2 * s.rN * dN s v
def diP3 : ℝ := -(3 / 2) * dP s v * s.iP ^ 5
def diM3 : ℝ := -(3 / 2) * dM s v * s.iM ^ 5
def dF1r : ℝ := -b0 * ((a0 * v.x) * s.iP ^ 3 + (a0 * s.x + b0) * diP3 s v
  - ((a0 * v.x) * s.iM ^ 3 + (a0 * s.x - b0) * diM3 s v))
def dF1i : ℝ := -b0 * ((a0 * v.y) * s.iP ^ 3 + (a0 * s.y) * diP3 s v
  - ((a0 * v.y) * s.iM ^ 3 + (a0 * s.y) * diM3 s v))
def dF2r : ℝ := -a0 * ((a0 * v.x) * s.iP ^ 3 + (a0 * s.x + b0) * diP3 s v
  + ((a0 * v.x) * s.iM ^ 3 + (a0 * s.x - b0) * diM3 s v))
def dF2i : ℝ := -a0 * ((a0 * v.y) * s.iP ^ 3 + (a0 * s.y) * diP3 s v
  + ((a0 * v.y) * s.iM ^ 3 + (a0 * s.y) * diM3 s v))
def dv : ℝ := ((v.a + (v.x * s.c + s.x * v.c) + (v.y * s.d + s.y * v.d)) * s.N
  - (s.a + s.x * s.c + s.y * s.d) * dN s v) * (s.N⁻¹) ^ 2

/-- The derivative of the reduced field at `s` in the direction `v`. -/
def jac : State where
  x := v.c - ((v.x * s.a + s.x * v.a) - (v.y * s.b + s.y * v.b))
  y := v.d - ((v.x * s.b + s.x * v.b) + (v.y * s.a + s.y * v.a))
  a := dNrN s v * s.F1r + s.N * s.rN * dF1r s v + 3 / 2 * (dv s v * s.a + s.v * v.a)
    - (2 * s.a * v.a - 2 * s.b * v.b)
  b := dNrN s v * s.F1i + s.N * s.rN * dF1i s v + 3 / 2 * (dv s v * s.b + s.v * v.b)
    - 2 * (v.a * s.b + s.a * v.b)
  c := dNrN s v * s.F2r + s.N * s.rN * dF2r s v + 3 / 2 * (dv s v * s.c + s.v * v.c)
    - ((v.c * s.a + s.c * v.a) - (v.d * s.b + s.d * v.b))
  d := dNrN s v * s.F2i + s.N * s.rN * dF2i s v + 3 / 2 * (dv s v * s.d + s.v * v.d)
    - ((v.c * s.b + s.c * v.b) + (v.d * s.a + s.d * v.a))

/-- Differentiation of the field along a curve of states without collision of body 2. -/
theorem hasDerivAt_field {q : ℝ → State} {t : ℝ} {u : State}
    (hx : HasDerivAt (fun t => (q t).x) u.x t) (hy : HasDerivAt (fun t => (q t).y) u.y t)
    (ha : HasDerivAt (fun t => (q t).a) u.a t) (hb : HasDerivAt (fun t => (q t).b) u.b t)
    (hc : HasDerivAt (fun t => (q t).c) u.c t) (hd : HasDerivAt (fun t => (q t).d) u.d t)
    (hreg : (q t).Regular) :
    HasDerivAt (fun t => (q t).field.x) (jac (q t) u).x t ∧
    HasDerivAt (fun t => (q t).field.y) (jac (q t) u).y t ∧
    HasDerivAt (fun t => (q t).field.a) (jac (q t) u).a t ∧
    HasDerivAt (fun t => (q t).field.b) (jac (q t) u).b t ∧
    HasDerivAt (fun t => (q t).field.c) (jac (q t) u).c t ∧
    HasDerivAt (fun t => (q t).field.d) (jac (q t) u).d t := by
  obtain ⟨hP, hM⟩ := hreg
  have hN : HasDerivAt (fun t => (q t).N) (dN (q t) u) t := by
    have h1 := ((hx.pow 2).const_add 1).add (hy.pow 2)
    simp only [State.N]
    convert h1 using 1
    all_goals try rfl
    simp only [dN]; norm_num
  have hPd : HasDerivAt (fun t => (q t).P) (dP (q t) u) t := by
    have h1 := (((hx.const_mul a0).add_const b0).pow 2).add ((hy.const_mul a0).pow 2)
    simp only [State.P]
    convert h1 using 1
    all_goals try rfl
    simp only [dP]; norm_num
  have hMd : HasDerivAt (fun t => (q t).M) (dM (q t) u) t := by
    have h1 := (((hx.const_mul a0).sub_const b0).pow 2).add ((hy.const_mul a0).pow 2)
    simp only [State.M]
    convert h1 using 1
    all_goals try rfl
    simp only [dM]; norm_num
  have hrN : HasDerivAt (fun t => (q t).rN) (dN (q t) u / (2 * (q t).rN)) t := by
    have h1 := hN.sqrt (q t).N_pos.ne'
    simpa only [State.rN] using h1
  have hiP : HasDerivAt (fun t => (q t).iP) (-(1 / 2) * dP (q t) u * (q t).iP ^ 3) t := by
    have hw : √(q t).P ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
    have h1 := (hPd.sqrt hP.ne').inv hw
    have h2 : √(q t).P ^ 2 = (q t).P := Real.sq_sqrt hP.le
    simp only [State.iP]
    convert h1 using 1
    all_goals try rfl
    field_simp
  have hiM : HasDerivAt (fun t => (q t).iM) (-(1 / 2) * dM (q t) u * (q t).iM ^ 3) t := by
    have hw : √(q t).M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
    have h1 := (hMd.sqrt hM.ne').inv hw
    have h2 : √(q t).M ^ 2 = (q t).M := Real.sq_sqrt hM.le
    simp only [State.iM]
    convert h1 using 1
    all_goals try rfl
    field_simp
  have hiP3 : HasDerivAt (fun t => (q t).iP ^ 3) (diP3 (q t) u) t := by
    convert hiP.pow 3 using 1
    all_goals try rfl
    simp only [diP3]; push_cast; ring
  have hiM3 : HasDerivAt (fun t => (q t).iM ^ 3) (diM3 (q t) u) t := by
    convert hiM.pow 3 using 1
    all_goals try rfl
    simp only [diM3]; push_cast; ring
  have hNr : HasDerivAt (fun t => (q t).N * (q t).rN) (dNrN (q t) u) t := by
    have h1 := hN.mul hrN
    convert h1 using 1
    all_goals try rfl
    have hr0 : (q t).rN ≠ 0 := (q t).rN_pos.ne'
    simp only [dNrN]
    rw [← (q t).rN_sq]
    field_simp
    try ring
  have hv : HasDerivAt (fun t => (q t).v) (dv (q t) u) t := by
    have h1 := (((ha.add (hx.mul hc)).add (hy.mul hd))).div hN (q t).N_pos.ne'
    simp only [State.v]
    convert h1 using 1
    all_goals try rfl
    have hN0 := (q t).N_pos.ne'
    simp only [dv, Pi.add_apply, Pi.mul_apply]
    field_simp
    try ring
  have hF1r : HasDerivAt (fun t => (q t).F1r) (dF1r (q t) u) t := by
    have h1 := (((((hx.const_mul a0).add_const b0).mul hiP3).sub
      (((hx.const_mul a0).sub_const b0).mul hiM3)).const_mul b0).const_sub (-b0)
    simp only [State.F1r]
    convert h1 using 1
    all_goals (try simp only [dF1r])
    all_goals first | rfl | ring
  have hF1i : HasDerivAt (fun t => (q t).F1i) (dF1i (q t) u) t := by
    have h1 := ((((hy.const_mul a0).mul hiP3).sub ((hy.const_mul a0).mul hiM3))).const_mul (-b0)
    simp only [State.F1i]
    convert h1 using 1
    all_goals try rfl
  have hF2r : HasDerivAt (fun t => (q t).F2r) (dF2r (q t) u) t := by
    have h1 := ((((hx.const_mul a0).add_const b0).mul hiP3).add
      (((hx.const_mul a0).sub_const b0).mul hiM3)).const_mul (-a0)
    simp only [State.F2r]
    convert h1 using 1
    all_goals try rfl
  have hF2i : HasDerivAt (fun t => (q t).F2i) (dF2i (q t) u) t := by
    have h1 := ((((hy.const_mul a0).mul hiP3).add ((hy.const_mul a0).mul hiM3))).const_mul (-a0)
    simp only [State.F2i]
    convert h1 using 1
    all_goals try rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hc.sub ((hx.mul ha).sub (hy.mul hb))
    simp only [State.field]
    convert h1 using 1
    all_goals try rfl
  · have h1 := hd.sub ((hx.mul hb).add (hy.mul ha))
    simp only [State.field]
    convert h1 using 1
    all_goals try rfl
  · have h1 := ((hNr.mul hF1r).add ((hv.const_mul (3 / 2)).mul ha)).sub ((ha.pow 2).sub (hb.pow 2))
    simp only [State.field]
    convert h1 using 1
    all_goals (try simp only [jac])
    all_goals (try push_cast)
    all_goals (try funext t)
    all_goals (try simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply])
    all_goals first | rfl | ring
  · have h1 := ((hNr.mul hF1i).add ((hv.const_mul (3 / 2)).mul hb)).sub ((ha.mul hb).const_mul 2)
    simp only [State.field]
    convert h1 using 1
    all_goals (try simp only [jac])
    all_goals (try push_cast)
    all_goals (try funext t)
    all_goals (try simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply])
    all_goals first | rfl | ring
  · have h1 := ((hNr.mul hF2r).add ((hv.const_mul (3 / 2)).mul hc)).sub ((hc.mul ha).sub (hd.mul hb))
    simp only [State.field]
    convert h1 using 1
    all_goals (try simp only [jac])
    all_goals (try push_cast)
    all_goals (try funext t)
    all_goals (try simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply])
    all_goals first | rfl | ring
  · have h1 := ((hNr.mul hF2i).add ((hv.const_mul (3 / 2)).mul hd)).sub ((hc.mul hb).add (hd.mul ha))
    simp only [State.field]
    convert h1 using 1
    all_goals (try simp only [jac])
    all_goals (try push_cast)
    all_goals (try funext t)
    all_goals (try simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply])
    all_goals first | rfl | ring

/-- **The derivative of the reduced field at a regular state.** -/
theorem fderiv_fieldVec_apply {w : Fin 6 → ℝ} (hreg : (State.ofVec w).Regular) (u : Fin 6 → ℝ) :
    fderiv ℝ fieldVec w u = (jac (State.ofVec w) (State.ofVec u)).toVec := by
  set q : ℝ → State := fun t => State.ofVec (w + t • u) with hq
  have h0 : q 0 = State.ofVec w := by simp [hq]
  have lin : ∀ i : Fin 6, HasDerivAt (fun t : ℝ => w i + t * u i) (u i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u i)).const_add (w i)
  have H := hasDerivAt_field (q := q) (t := 0) (u := State.ofVec u) (lin 0) (lin 1) (lin 2)
    (lin 3) (lin 4) (lin 5) (by rw [h0]; exact hreg)
  rw [h0] at H
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  apply fderiv_eq_of_line (differentiableAt_fieldVec hreg)
  exact hasDerivAt_field_of_components (s := q) h1 h2 h3 h4 h5 h6

end

end CollinearScattering.Reduced.RadiusEplusJac
