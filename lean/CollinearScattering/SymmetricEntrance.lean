import CollinearScattering.EntryChart
import CollinearScattering.EndNodes
import CollinearScattering.Spiral

/-!
# The symmetric line: the rectilinear orbit of the symmetric beam at the Euler point

Entry of the beam (existence of the rectilinear orbit of the beam that ends in total
collision, and its convergence to the Euler point), **in the symmetric case only**: three equal
masses, body 2 at the midpoint of bodies 1 and 3 and at rest there, no rotation. For a general
collinear beam the existence is proved as
`GapCollisionOrbit.exists_collision_orbit`.

In the reduced variables these states form the line `symState a = (ζ = 0, β₁ = a, β₂ = 0)`.

* `field_symState`: the line is invariant; on it the reduced field is `a' = (a² - 5√2) / 2`.
* `G_symState`: the energy function on the line is `(a² - 5√2) / 2`. So the points with positive
  energy are those with `|a| > v_E`, and `a' = G` there.
* `symOrbit`, `hasDerivAt_symOrbit_vec`, `tendsto_symOrbit_vec`, `G_symOrbit_pos`: for
  `0 < u₀ < 1` the curve `a(τ) = v_E (1 + u₀ e^{v_E τ}) / (1 - u₀ e^{v_E τ})`, `τ ≤ 0`, is an
  orbit of the reduced field with positive energy that tends to the Euler ejection point `E⁺`
  in the past. Every point of the line with `a > v_E` lies on one of these orbits
  (`exists_symOrbit_through`). In the time-reversed variables of the density statement this is
  the rectilinear collision orbit of the symmetric beam.
* `toState_symmetric`: the reduced state of a symmetric rectilinear physical state (second
  Jacobi vector and its velocity zero, first Jacobi vector and its velocity real) lies on the
  line.

That the solution of the symmetric beam through a symmetric far configuration is symmetric
(uniqueness and the symmetry of the equations) is proved in `SymmetricBeam.lean`
(`symmetric_beam_velocity`, `symmetric_beam_state`).
-/

namespace CollinearScattering.Reduced

open Filter Topology

/-- The states on the symmetric line. -/
def symState (a : ℝ) : State := ⟨0, 0, a, 0, 0, 0⟩

lemma symState_N (a : ℝ) : (symState a).N = 1 := by norm_num [State.N, symState]
lemma symState_P (a : ℝ) : (symState a).P = b0 ^ 2 := by simp only [State.P, symState]; ring
lemma symState_M (a : ℝ) : (symState a).M = b0 ^ 2 := by simp only [State.M, symState]; ring
lemma symState_rN (a : ℝ) : (symState a).rN = 1 := by simp [State.rN, symState_N]

lemma symState_iP (a : ℝ) : (symState a).iP = √2 := by
  simp only [State.iP, symState_P]
  rw [Real.sqrt_sq b0_pos.le, b0_eq]
  have h : (√2 / 2 : ℝ) * √2 = 1 := by nlinarith [sqrt_two_sq]
  exact inv_eq_of_mul_eq_one_right h

lemma symState_iM (a : ℝ) : (symState a).iM = √2 := by
  simp only [State.iM, symState_M]
  rw [Real.sqrt_sq b0_pos.le, b0_eq]
  have h : (√2 / 2 : ℝ) * √2 = 1 := by nlinarith [sqrt_two_sq]
  exact inv_eq_of_mul_eq_one_right h

lemma symState_v (a : ℝ) : (symState a).v = a := by
  simp only [State.v, symState_N]
  simp only [symState]
  ring

theorem symState_regular (a : ℝ) : (symState a).Regular :=
  ⟨by rw [symState_P]; exact pow_pos b0_pos 2, by rw [symState_M]; exact pow_pos b0_pos 2⟩

/-- **The symmetric line is invariant**, and on it `a' = (a² - 5√2) / 2`. -/
theorem field_symState (a : ℝ) :
    (symState a).field = ⟨0, 0, (a ^ 2 - 5 * √2) / 2, 0, 0, 0⟩ := by
  have hr2 := sqrt_two_sq
  ext
  · simp [State.field, symState]
  · simp [State.field, symState]
  · simp only [State.field, State.F1r, symState_N, symState_rN, symState_iP, symState_iM,
      symState_v, b0_eq]
    simp only [symState]
    linear_combination (-(√2 / 2) * ((√2) ^ 2 + 2)) * hr2
  · simp only [State.field, State.F1i, symState_N, symState_rN, symState_iP, symState_iM,
      symState_v]
    simp only [symState]
    ring
  · simp only [State.field, State.F2r, symState_N, symState_rN, symState_iP, symState_iM,
      symState_v]
    simp only [symState]
    ring
  · simp only [State.field, State.F2i, symState_N, symState_rN, symState_iP, symState_iM,
      symState_v]
    simp only [symState]
    ring

/-- The energy function on the symmetric line. -/
theorem G_symState (a : ℝ) : (symState a).G = (a ^ 2 - 5 * √2) / 2 := by
  simp only [State.G, symState_N, symState_rN, symState_iP, symState_iM, b0_eq]
  simp only [symState]
  ring

lemma symState_vE : symState vE = Eplus := rfl

/-! ## The explicit orbit -/

/-- The orbit on the symmetric line that leaves the Euler ejection point. -/
noncomputable def symOrbit (u₀ τ : ℝ) : ℝ :=
  vE * (1 + u₀ * Real.exp (vE * τ)) / (1 - u₀ * Real.exp (vE * τ))

theorem hasDerivAt_symOrbit {u₀ τ : ℝ} (h : u₀ * Real.exp (vE * τ) < 1) :
    HasDerivAt (symOrbit u₀) ((symOrbit u₀ τ ^ 2 - 5 * √2) / 2) τ := by
  have hne : 1 - u₀ * Real.exp (vE * τ) ≠ 0 := by linarith
  have hw : HasDerivAt (fun τ : ℝ => u₀ * Real.exp (vE * τ)) (u₀ * (Real.exp (vE * τ) * vE)) τ := by
    have h1 : HasDerivAt (fun τ : ℝ => vE * τ) vE τ := by
      simpa using (hasDerivAt_id τ).const_mul vE
    exact (h1.exp).const_mul u₀
  have hnum : HasDerivAt (fun τ : ℝ => vE * (1 + u₀ * Real.exp (vE * τ)))
      (vE * (u₀ * (Real.exp (vE * τ) * vE))) τ := (hw.const_add 1).const_mul vE
  have hden : HasDerivAt (fun τ : ℝ => 1 - u₀ * Real.exp (vE * τ))
      (-(u₀ * (Real.exp (vE * τ) * vE))) τ := hw.const_sub 1
  have hq := hnum.div hden hne
  have hE := vE_sq
  convert hq using 1
  all_goals try rfl
  unfold symOrbit
  field_simp
  linear_combination (1 - u₀ * Real.exp (vE * τ)) ^ 2 * hE

theorem symOrbit_gt {u₀ τ : ℝ} (hu : 0 < u₀) (h : u₀ * Real.exp (vE * τ) < 1) :
    vE < symOrbit u₀ τ := by
  have hw : 0 < u₀ * Real.exp (vE * τ) := mul_pos hu (Real.exp_pos _)
  have hden : 0 < 1 - u₀ * Real.exp (vE * τ) := by linarith
  unfold symOrbit
  rw [lt_div_iff₀ hden]
  nlinarith [vE_pos, mul_pos vE_pos hw]

/-- The orbit as a curve in `ℝ⁶`. -/
noncomputable def symOrbitVec (u₀ τ : ℝ) : Fin 6 → ℝ := (symState (symOrbit u₀ τ)).toVec

/-- **The symmetric orbit is an orbit of the reduced field.** -/
theorem hasDerivAt_symOrbit_vec {u₀ τ : ℝ} (h : u₀ * Real.exp (vE * τ) < 1) :
    HasDerivAt (symOrbitVec u₀) (fieldVec (symOrbitVec u₀ τ)) τ := by
  have hf : fieldVec (symOrbitVec u₀ τ)
      = ![0, 0, (symOrbit u₀ τ ^ 2 - 5 * √2) / 2, 0, 0, 0] := by
    unfold symOrbitVec
    rw [fieldVec_toVec, field_symState]
    rfl
  rw [hf]
  refine hasDerivAt_pi.mpr fun i => ?_
  fin_cases i
  · exact hasDerivAt_const τ (0 : ℝ)
  · exact hasDerivAt_const τ (0 : ℝ)
  · exact hasDerivAt_symOrbit h
  · exact hasDerivAt_const τ (0 : ℝ)
  · exact hasDerivAt_const τ (0 : ℝ)
  · exact hasDerivAt_const τ (0 : ℝ)

theorem symOrbit_regular (u₀ τ : ℝ) : (State.ofVec (symOrbitVec u₀ τ)).Regular :=
  symState_regular _

/-- The energy is positive on the symmetric orbit. -/
theorem G_symOrbit_pos {u₀ τ : ℝ} (hu : 0 < u₀) (h : u₀ * Real.exp (vE * τ) < 1) :
    0 < Gvec (symOrbitVec u₀ τ) := by
  show 0 < (symState (symOrbit u₀ τ)).G
  rw [G_symState]
  have h1 := symOrbit_gt hu h
  have h2 := vE_sq
  have h3 := vE_pos
  nlinarith

/-- **The symmetric orbit comes from the Euler ejection point.** -/
theorem tendsto_symOrbit_vec (u₀ : ℝ) :
    Tendsto (symOrbitVec u₀) atBot (𝓝 Eplus.toVec) := by
  have hexp : Tendsto (fun τ : ℝ => u₀ * Real.exp (vE * τ)) atBot (𝓝 (u₀ * 0)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot vE_pos)).const_mul u₀
  rw [mul_zero] at hexp
  have ha : Tendsto (symOrbit u₀) atBot (𝓝 vE) := by
    have h1 : Tendsto (fun τ : ℝ => vE * (1 + u₀ * Real.exp (vE * τ))
        / (1 - u₀ * Real.exp (vE * τ))) atBot (𝓝 (vE * (1 + 0) / (1 - 0))) :=
      ((hexp.const_add 1).const_mul vE).div (hexp.const_sub 1) (by norm_num)
    have h2 : vE * (1 + 0) / (1 - 0) = vE := by norm_num
    rw [h2] at h1
    exact h1
  refine tendsto_pi_nhds.mpr fun i => ?_
  fin_cases i
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact ha
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds

/-- Every point of the symmetric line beyond the Euler point lies on a symmetric orbit, at
time `0`. -/
theorem exists_symOrbit_through {a : ℝ} (ha : vE < a) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ u₀ < 1 ∧ symOrbit u₀ 0 = a := by
  have h3 := vE_pos
  have hp : 0 < a + vE := by linarith
  refine ⟨(a - vE) / (a + vE), div_pos (by linarith) hp, ?_, ?_⟩
  · rw [div_lt_one hp]
    linarith
  · unfold symOrbit
    rw [mul_zero, Real.exp_zero, mul_one]
    have hne : a + vE ≠ 0 := hp.ne'
    have h4 : (1 : ℝ) - (a - vE) / (a + vE) ≠ 0 := by
      have h5 : (1 : ℝ) - (a - vE) / (a + vE) = 2 * vE / (a + vE) := by
        field_simp
        ring
      rw [h5]
      positivity
    have hv : vE ≠ 0 := h3.ne'
    field_simp
    have e1 : a + vE - (a - vE) = 2 * vE := by ring
    have e2 : a + vE + (a - vE) = 2 * a := by ring
    rw [e1, e2, show vE * (2 * a) = (2 * vE) * a by ring,
      mul_div_cancel_left₀ _ (by positivity)]

/-! ## Symmetric physical states -/

/-- The reduced state of a symmetric rectilinear physical state lies on the symmetric line. -/
theorem toState_symmetric (Z₁ V₁ : ℝ) :
    toState (Z₁ : ℂ) 0 (V₁ : ℂ) 0 = symState (bigR (Z₁ : ℂ) 0 * V₁ / Z₁) := by
  have h1 : ((bigR (Z₁ : ℂ) 0 : ℂ) * (V₁ : ℂ) / (Z₁ : ℂ))
      = ((bigR (Z₁ : ℂ) 0 * V₁ / Z₁ : ℝ) : ℂ) := by
    push_cast
    ring
  ext
  · simp [toState, symState]
  · simp [toState, symState]
  · show ((bigR (Z₁ : ℂ) 0 : ℂ) * (V₁ : ℂ) / (Z₁ : ℂ)).re = _
    rw [h1, Complex.ofReal_re]
    rfl
  · show ((bigR (Z₁ : ℂ) 0 : ℂ) * (V₁ : ℂ) / (Z₁ : ℂ)).im = _
    rw [h1, Complex.ofReal_im]
    rfl
  · simp [toState, symState]
  · simp [toState, symState]

end CollinearScattering.Reduced
