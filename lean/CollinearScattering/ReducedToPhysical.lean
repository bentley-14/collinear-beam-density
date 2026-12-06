import CollinearScattering.ReducedLocal

/-!
# From an orbit of the reduced flow back to a solution of Newton's equations

`JacobiForm.lean`, `TimeChange.lean` and `ReducedLocal.lean` go from Newton's equations to the
reduced field of `CollisionManifold.lean`. This file has the converse.

Let `y` solve `y' = fieldVec y` on an open interval `J`, with regular states, and write
`ζ, β₁, β₂` for its complex components. Fix `τ₀ ∈ J` and `c ≠ 0`. Put

  `Z₁(τ) = c exp(∫_{τ₀}^{τ} β₁)`,  `Z₂ = ζ Z₁`,  `R = r^(3/2)` with `r` the size of `(Z₁, Z₂)`,
  `V₁ = β₁ Z₁ / R`,  `V₂ = β₂ Z₁ / R`.

* `exists_jacobi_of_reduced`: in the time `τ` these satisfy `Z_j' = R V_j` and
  `V_j' = R jacobiForce_j`, and their reduced state is `y`. This is the Jacobi form of Newton's
  equations in the rescaled time.
* `exists_newton_of_reduced`: with the physical time `T(τ) = ∫_{τ₀}^{τ} R` and the positions and
  velocities of the three bodies rebuilt from the Jacobi vectors (centre of mass at the origin),
  `NewtonAt` holds at every `T τ`, the reduced state at the time `T τ` is `y τ`, and `T' = R`.
-/

namespace CollinearScattering

open Set Filter Topology Reduced

noncomputable section

/-! ## Algebra: the physical state with a given reduced state -/

private lemma toVec_ofVec_aux (w : Fin 6 → ℝ) : (State.ofVec w).toVec = w := by
  funext i
  fin_cases i <;> rfl

/-- The reduced state of `(z, ζ z, β₁ z / R, β₂ z / R)` is `(ζ, β₁, β₂)`. -/
lemma toState_of_state (s : State) {z : ℂ} (hz : z ≠ 0) :
    toState z (s.ζ * z) (s.β₁ * z / (bigR z (s.ζ * z) : ℂ))
      (s.β₂ * z / (bigR z (s.ζ * z) : ℂ)) = s := by
  have hR : ((bigR z (s.ζ * z) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (bigR_pos _ hz).ne'
  have e0 : s.ζ * z / z = s.ζ := by field_simp
  have e1 : ((bigR z (s.ζ * z) : ℝ) : ℂ) * (s.β₁ * z / (bigR z (s.ζ * z) : ℂ)) / z = s.β₁ := by
    field_simp
  have e2 : ((bigR z (s.ζ * z) : ℝ) : ℂ) * (s.β₂ * z / (bigR z (s.ζ * z) : ℂ)) / z = s.β₂ := by
    field_simp
  unfold toState
  rw [e0, e1, e2]
  rfl

/-- The radial velocity of the reduced state is homogeneous of degree one in the velocities. -/
lemma toState_v_scale {Z₁ : ℂ} (Z₂ V₁ V₂ : ℂ) (h0 : Z₁ ≠ 0) (k : ℝ) :
    (toState Z₁ Z₂ ((k : ℂ) * V₁) ((k : ℂ) * V₂)).v = k * (toState Z₁ Z₂ V₁ V₂).v := by
  have e : hdot Z₁ Z₂ ((k : ℂ) * V₁) ((k : ℂ) * V₂) = k * hdot Z₁ Z₂ V₁ V₂ := by
    simp only [hdot, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  rw [toState_v Z₂ _ _ h0, toState_v Z₂ V₁ V₂ h0, e]
  ring

lemma toState_v_of_state (s : State) {z : ℂ} (hz : z ≠ 0) :
    (toState z (s.ζ * z) (s.β₁ * z) (s.β₂ * z)).v = bigR z (s.ζ * z) * s.v := by
  have hR : ((bigR z (s.ζ * z) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (bigR_pos _ hz).ne'
  have e1 : s.β₁ * z
      = ((bigR z (s.ζ * z) : ℝ) : ℂ) * (s.β₁ * z / (bigR z (s.ζ * z) : ℂ)) := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hR]
  have e2 : s.β₂ * z
      = ((bigR z (s.ζ * z) : ℝ) : ℂ) * (s.β₂ * z / (bigR z (s.ζ * z) : ℂ)) := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hR]
  calc (toState z (s.ζ * z) (s.β₁ * z) (s.β₂ * z)).v
      = (toState z (s.ζ * z)
          (((bigR z (s.ζ * z) : ℝ) : ℂ) * (s.β₁ * z / (bigR z (s.ζ * z) : ℂ)))
          (((bigR z (s.ζ * z) : ℝ) : ℂ) * (s.β₂ * z / (bigR z (s.ζ * z) : ℂ)))).v := by
        rw [← e1, ← e2]
    _ = bigR z (s.ζ * z) * s.v := by rw [toState_v_scale _ _ _ hz, toState_of_state s hz]

/-- No collision of bodies 1 and 2, from the regularity of the reduced state. -/
lemma A_ne_zero_of_regular {Z₁ Z₂ V₁ V₂ : ℂ} (h0 : Z₁ ≠ 0)
    (hreg : (toState Z₁ Z₂ V₁ V₂).Regular) : (a0 : ℂ) * Z₂ + b0 * Z₁ ≠ 0 := by
  have h := hreg.1
  rw [State.P_eq, toState_ζ] at h
  have h1 : (a0 : ℂ) * (Z₂ / Z₁) + b0 ≠ 0 := Complex.normSq_pos.mp h
  intro hA
  apply h1
  have e : (a0 : ℂ) * (Z₂ / Z₁) + b0 = (a0 * Z₂ + b0 * Z₁) / Z₁ := by field_simp
  rw [e, hA, zero_div]

/-- No collision of bodies 2 and 3, from the regularity of the reduced state. -/
lemma B_ne_zero_of_regular {Z₁ Z₂ V₁ V₂ : ℂ} (h0 : Z₁ ≠ 0)
    (hreg : (toState Z₁ Z₂ V₁ V₂).Regular) : (a0 : ℂ) * Z₂ - b0 * Z₁ ≠ 0 := by
  have h := hreg.2
  rw [State.M_eq, toState_ζ] at h
  have h1 : (a0 : ℂ) * (Z₂ / Z₁) - b0 ≠ 0 := Complex.normSq_pos.mp h
  intro hB
  apply h1
  have e : (a0 : ℂ) * (Z₂ / Z₁) - b0 = (a0 * Z₂ - b0 * Z₁) / Z₁ := by field_simp
  rw [e, hB, zero_div]

/-- Homogeneity of the first force: `R² jacobiForce₁ (z, ζ z) = N^(3/2) F₁(ζ) z`. -/
lemma force₁_of_state (s : State) (hreg : s.Regular) {z : ℂ} (hz : z ≠ 0) :
    ((bigR z (s.ζ * z) : ℝ) : ℂ) ^ 2 * jacobiForce₁ z (s.ζ * z)
      = ((s.N * s.rN : ℝ) : ℂ) * s.F₁ * z := by
  have hr : (toState z (s.ζ * z) (s.β₁ * z / (bigR z (s.ζ * z) : ℂ))
      (s.β₂ * z / (bigR z (s.ζ * z) : ℂ))).Regular := by
    rw [toState_of_state s hz]; exact hreg
  have h := toState_NrN_F₁ (s.ζ * z) (s.β₁ * z / (bigR z (s.ζ * z) : ℂ))
    (s.β₂ * z / (bigR z (s.ζ * z) : ℂ)) hz (A_ne_zero_of_regular hz hr)
    (B_ne_zero_of_regular hz hr)
  rw [toState_of_state s hz] at h
  rw [h, div_mul_cancel₀ _ hz, Complex.ofReal_pow]

/-- Homogeneity of the second force. -/
lemma force₂_of_state (s : State) (hreg : s.Regular) {z : ℂ} (hz : z ≠ 0) :
    ((bigR z (s.ζ * z) : ℝ) : ℂ) ^ 2 * jacobiForce₂ z (s.ζ * z)
      = ((s.N * s.rN : ℝ) : ℂ) * s.F₂ * z := by
  have hr : (toState z (s.ζ * z) (s.β₁ * z / (bigR z (s.ζ * z) : ℂ))
      (s.β₂ * z / (bigR z (s.ζ * z) : ℂ))).Regular := by
    rw [toState_of_state s hz]; exact hreg
  have h := toState_NrN_F₂ (s.ζ * z) (s.β₁ * z / (bigR z (s.ζ * z) : ℂ))
    (s.β₂ * z / (bigR z (s.ζ * z) : ℂ)) hz (A_ne_zero_of_regular hz hr)
    (B_ne_zero_of_regular hz hr)
  rw [toState_of_state s hz] at h
  rw [h, div_mul_cancel₀ _ hz, Complex.ofReal_pow]

/-! ## Calculus: the complex components of a solution, and the linear equation for `Z₁` -/

/-- A curve of complex numbers from its real and imaginary parts. -/
lemma hasDerivAt_mk {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) : HasDerivAt (fun u => (⟨f u, g u⟩ : ℂ)) ⟨f', g'⟩ t := by
  have h := hf.ofReal_comp.add (hg.ofReal_comp.mul_const Complex.I)
  have e : (fun u => (⟨f u, g u⟩ : ℂ)) = fun u => (f u : ℂ) + (g u : ℂ) * Complex.I :=
    funext fun u => Complex.mk_eq_add_mul_I _ _
  rw [e, Complex.mk_eq_add_mul_I]
  exact h

/-- The three complex equations of a solution of `y' = fieldVec y`. -/
lemma hasDerivAt_complex_of_vec {y : ℝ → Fin 6 → ℝ} {τ : ℝ}
    (hy : HasDerivAt y (fieldVec (y τ)) τ) :
    HasDerivAt (fun u => (State.ofVec (y u)).ζ) (State.ofVec (y τ)).field.ζ τ ∧
    HasDerivAt (fun u => (State.ofVec (y u)).β₁) (State.ofVec (y τ)).field.β₁ τ ∧
    HasDerivAt (fun u => (State.ofVec (y u)).β₂) (State.ofVec (y τ)).field.β₂ τ := by
  have h := hasDerivAt_pi.mp hy
  have hx : HasDerivAt (fun u => (State.ofVec (y u)).x) (State.ofVec (y τ)).field.x τ := h 0
  have hy' : HasDerivAt (fun u => (State.ofVec (y u)).y) (State.ofVec (y τ)).field.y τ := h 1
  have ha : HasDerivAt (fun u => (State.ofVec (y u)).a) (State.ofVec (y τ)).field.a τ := h 2
  have hb : HasDerivAt (fun u => (State.ofVec (y u)).b) (State.ofVec (y τ)).field.b τ := h 3
  have hc : HasDerivAt (fun u => (State.ofVec (y u)).c) (State.ofVec (y τ)).field.c τ := h 4
  have hd : HasDerivAt (fun u => (State.ofVec (y u)).d) (State.ofVec (y τ)).field.d τ := h 5
  exact ⟨hasDerivAt_mk hx hy', hasDerivAt_mk ha hb, hasDerivAt_mk hc hd⟩

/-- The linear equation `Z' = β Z` with a continuous coefficient on an open interval:
`Z = c exp(∫ β)`. -/
lemma exists_linear_solution {β : ℝ → ℂ} {J : Set ℝ} (hJ : IsOpen J) (hconv : Convex ℝ J)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ J) (hβ : ContinuousOn β J) {c : ℂ} (hc : c ≠ 0) :
    ∃ Z : ℝ → ℂ, Z τ₀ = c ∧ ∀ τ ∈ J, Z τ ≠ 0 ∧ HasDerivAt Z (β τ * Z τ) τ := by
  have hint : ∀ t ∈ J, IntervalIntegrable β MeasureTheory.volume τ₀ t :=
    fun t ht => (hβ.mono (hconv.ordConnected.uIcc_subset hτ₀ ht)).intervalIntegrable
  have hderiv : ∀ t ∈ J, HasDerivAt (fun t => ∫ σ in τ₀..t, β σ) (β t) t :=
    fun t ht => (intervalIntegral.integral_hasStrictDerivAt_right (hint t ht)
      (hβ.stronglyMeasurableAtFilter hJ t ht) (hβ.continuousAt (hJ.mem_nhds ht))).hasDerivAt
  refine ⟨fun t => c * Complex.exp (∫ σ in τ₀..t, β σ), ?_, fun τ hτ => ⟨?_, ?_⟩⟩
  · show c * Complex.exp (∫ σ in τ₀..τ₀, β σ) = c
    rw [intervalIntegral.integral_same, Complex.exp_zero, mul_one]
  · exact mul_ne_zero hc (Complex.exp_ne_zero _)
  · have h := ((hderiv τ hτ).cexp).const_mul c
    refine h.congr_deriv ?_
    ring

/-- **The Jacobi form at one time.** Along a curve `S` of states that moves along the reduced
field at the time `τ`, and for `Z₁` with `Z₁' = β₁ Z₁`: the vector `Z₂ = ζ Z₁` has derivative
`β₂ Z₁`, the factor `R` has derivative `(3/2) v R`, and `V_j = β_j Z₁ / R` has derivative
`R jacobiForce_j`. -/
theorem jacobi_of_reduced_at {S : ℝ → State} {Z₁ : ℝ → ℂ} {τ : ℝ}
    (hζ : HasDerivAt (fun u => (S u).ζ) (S τ).field.ζ τ)
    (hβ₁ : HasDerivAt (fun u => (S u).β₁) (S τ).field.β₁ τ)
    (hβ₂ : HasDerivAt (fun u => (S u).β₂) (S τ).field.β₂ τ)
    (hreg : (S τ).Regular) (h0 : Z₁ τ ≠ 0)
    (hZ : HasDerivAt Z₁ ((S τ).β₁ * Z₁ τ) τ) :
    HasDerivAt (fun u => (S u).ζ * Z₁ u) ((S τ).β₂ * Z₁ τ) τ ∧
    HasDerivAt (fun u => bigR (Z₁ u) ((S u).ζ * Z₁ u))
      (3 / 2 * (S τ).v * bigR (Z₁ τ) ((S τ).ζ * Z₁ τ)) τ ∧
    HasDerivAt (fun u => (S u).β₁ * Z₁ u / ((bigR (Z₁ u) ((S u).ζ * Z₁ u) : ℝ) : ℂ))
      (((bigR (Z₁ τ) ((S τ).ζ * Z₁ τ) : ℝ) : ℂ) * jacobiForce₁ (Z₁ τ) ((S τ).ζ * Z₁ τ)) τ ∧
    HasDerivAt (fun u => (S u).β₂ * Z₁ u / ((bigR (Z₁ u) ((S u).ζ * Z₁ u) : ℝ) : ℂ))
      (((bigR (Z₁ τ) ((S τ).ζ * Z₁ τ) : ℝ) : ℂ) * jacobiForce₂ (Z₁ τ) ((S τ).ζ * Z₁ τ)) τ := by
  have hZ₂ : HasDerivAt (fun u => (S u).ζ * Z₁ u) ((S τ).β₂ * Z₁ τ) τ := by
    refine (hζ.mul hZ).congr_deriv ?_
    rw [State.field_ζ]
    ring
  have hRd : HasDerivAt (fun u => bigR (Z₁ u) ((S u).ζ * Z₁ u))
      (3 / 2 * (S τ).v * bigR (Z₁ τ) ((S τ).ζ * Z₁ τ)) τ := by
    have h := hasDerivAt_bigR (Z₁ := Z₁) (Z₂ := fun u => (S u).ζ * Z₁ u)
      (V₁ := fun u => (S u).β₁ * Z₁ u) (V₂ := fun u => (S u).β₂ * Z₁ u) hZ hZ₂ h0
    refine h.congr_deriv ?_
    beta_reduce
    rw [toState_v_of_state (S τ) h0]
    ring
  have hR0 : ((bigR (Z₁ τ) ((S τ).ζ * Z₁ τ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (bigR_pos _ h0).ne'
  have hRc : HasDerivAt (fun u => ((bigR (Z₁ u) ((S u).ζ * Z₁ u) : ℝ) : ℂ))
      ((3 / 2 * (S τ).v * bigR (Z₁ τ) ((S τ).ζ * Z₁ τ) : ℝ) : ℂ) τ := hRd.ofReal_comp
  have key : ∀ (β : ℝ → ℂ) (Φ jF : ℂ),
      HasDerivAt β (Φ + ((3 / 2 * (S τ).v : ℝ) : ℂ) * β τ - β τ * (S τ).β₁) τ →
      ((bigR (Z₁ τ) ((S τ).ζ * Z₁ τ) : ℝ) : ℂ) ^ 2 * jF = Φ * Z₁ τ →
      HasDerivAt (fun u => β u * Z₁ u / ((bigR (Z₁ u) ((S u).ζ * Z₁ u) : ℝ) : ℂ))
        (((bigR (Z₁ τ) ((S τ).ζ * Z₁ τ) : ℝ) : ℂ) * jF) τ := by
    intro β Φ jF hβ hF
    have h := (hβ.mul hZ).div hRc hR0
    refine h.congr_deriv ?_
    beta_reduce
    rw [div_eq_iff (pow_ne_zero 2 hR0)]
    push_cast
    simp only [Pi.mul_apply]
    linear_combination (-((bigR (Z₁ τ) ((S τ).ζ * Z₁ τ) : ℝ) : ℂ)) * hF
  have h1 := hβ₁
  rw [State.field_β₁] at h1
  have h2 := hβ₂
  rw [State.field_β₂] at h2
  exact ⟨hZ₂, hRd,
    key (fun u => (S u).β₁) ((((S τ).N * (S τ).rN : ℝ) : ℂ) * (S τ).F₁) _ h1
      (force₁_of_state (S τ) hreg h0),
    key (fun u => (S u).β₂) ((((S τ).N * (S τ).rN : ℝ) : ℂ) * (S τ).F₂) _ h2
      (force₂_of_state (S τ) hreg h0)⟩

/-- **From the reduced flow to the Jacobi form of Newton's equations, in the rescaled time.**
Let `y` solve `y' = fieldVec y` on the open interval `J`, with regular states. For `τ₀ ∈ J` and
`c ≠ 0` there are Jacobi vectors `Z₁, Z₂` and velocities `V₁, V₂` with `Z₁ τ₀ = c`, with reduced
state `y τ` at every `τ ∈ J`, and with `Z_j' = R V_j`, `V_j' = R jacobiForce_j` (`R = r^(3/2)`):
Newton's equations in the time `t` with `dt = R dτ`. -/
theorem exists_jacobi_of_reduced {y : ℝ → Fin 6 → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hconv : Convex ℝ J) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ J)
    (hy : ∀ τ ∈ J, HasDerivAt y (fieldVec (y τ)) τ)
    (hreg : ∀ τ ∈ J, (State.ofVec (y τ)).Regular) {c : ℂ} (hc : c ≠ 0) :
    ∃ Z₁ Z₂ V₁ V₂ : ℝ → ℂ, Z₁ τ₀ = c ∧ ∀ τ ∈ J,
      Z₁ τ ≠ 0 ∧ (toState (Z₁ τ) (Z₂ τ) (V₁ τ) (V₂ τ)).toVec = y τ ∧
      HasDerivAt Z₁ ((bigR (Z₁ τ) (Z₂ τ) : ℂ) * V₁ τ) τ ∧
      HasDerivAt Z₂ ((bigR (Z₁ τ) (Z₂ τ) : ℂ) * V₂ τ) τ ∧
      HasDerivAt V₁ ((bigR (Z₁ τ) (Z₂ τ) : ℂ) * jacobiForce₁ (Z₁ τ) (Z₂ τ)) τ ∧
      HasDerivAt V₂ ((bigR (Z₁ τ) (Z₂ τ) : ℂ) * jacobiForce₂ (Z₁ τ) (Z₂ τ)) τ := by
  have hβc : ContinuousOn (fun τ => (State.ofVec (y τ)).β₁) J := fun τ hτ =>
    (hasDerivAt_complex_of_vec (hy τ hτ)).2.1.continuousAt.continuousWithinAt
  obtain ⟨Z₁, hZ₁0, hZ₁⟩ := exists_linear_solution hJ hconv hτ₀ hβc hc
  refine ⟨Z₁, fun τ => (State.ofVec (y τ)).ζ * Z₁ τ,
    fun τ => (State.ofVec (y τ)).β₁ * Z₁ τ
      / ((bigR (Z₁ τ) ((State.ofVec (y τ)).ζ * Z₁ τ) : ℝ) : ℂ),
    fun τ => (State.ofVec (y τ)).β₂ * Z₁ τ
      / ((bigR (Z₁ τ) ((State.ofVec (y τ)).ζ * Z₁ τ) : ℝ) : ℂ),
    hZ₁0, fun τ hτ => ?_⟩
  obtain ⟨hζ, hβ₁, hβ₂⟩ := hasDerivAt_complex_of_vec (hy τ hτ)
  obtain ⟨h0, hZd⟩ := hZ₁ τ hτ
  obtain ⟨hZ₂, -, hV₁, hV₂⟩ := jacobi_of_reduced_at (S := fun u => State.ofVec (y u))
    hζ hβ₁ hβ₂ (hreg τ hτ) h0 hZd
  have hR0 : ((bigR (Z₁ τ) ((State.ofVec (y τ)).ζ * Z₁ τ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (bigR_pos _ h0).ne'
  refine ⟨h0, ?_, ?_, ?_, hV₁, hV₂⟩
  · show (toState (Z₁ τ) ((State.ofVec (y τ)).ζ * Z₁ τ)
      ((State.ofVec (y τ)).β₁ * Z₁ τ / ((bigR (Z₁ τ) ((State.ofVec (y τ)).ζ * Z₁ τ) : ℝ) : ℂ))
      ((State.ofVec (y τ)).β₂ * Z₁ τ
        / ((bigR (Z₁ τ) ((State.ofVec (y τ)).ζ * Z₁ τ) : ℝ) : ℂ))).toVec = y τ
    rw [toState_of_state _ h0]
    exact toVec_ofVec_aux (y τ)
  · refine hZd.congr_deriv ?_
    show (State.ofVec (y τ)).β₁ * Z₁ τ
      = ((bigR (Z₁ τ) ((State.ofVec (y τ)).ζ * Z₁ τ) : ℝ) : ℂ) * ((State.ofVec (y τ)).β₁ * Z₁ τ
        / ((bigR (Z₁ τ) ((State.ofVec (y τ)).ζ * Z₁ τ) : ℝ) : ℂ))
    rw [mul_div_assoc', mul_div_cancel_left₀ _ hR0]
  · refine hZ₂.congr_deriv ?_
    show (State.ofVec (y τ)).β₂ * Z₁ τ
      = ((bigR (Z₁ τ) ((State.ofVec (y τ)).ζ * Z₁ τ) : ℝ) : ℂ) * ((State.ofVec (y τ)).β₂ * Z₁ τ
        / ((bigR (Z₁ τ) ((State.ofVec (y τ)).ζ * Z₁ τ) : ℝ) : ℂ))
    rw [mul_div_assoc', mul_div_cancel_left₀ _ hR0]

/-! ## The three bodies from the Jacobi vectors -/

/-- The point of the plane with a given complex coordinate: the inverse of `toC`. -/
def ofC : ℂ →ₗ[ℝ] Pt where
  toFun z := !₂[z.re, z.im]
  map_add' z w := by
    ext i
    fin_cases i
    · show (z + w).re = z.re + w.re
      rfl
    · show (z + w).im = z.im + w.im
      rfl
  map_smul' k z := by
    ext i
    fin_cases i
    · show (k • z).re = k * z.re
      simp
    · show (k • z).im = k * z.im
      simp

/-- The same map as a continuous linear map. -/
def ofCL : ℂ →L[ℝ] Pt := LinearMap.toContinuousLinearMap ofC

lemma toC_ofC (z : ℂ) : toC (ofC z) = z := Complex.ext rfl rfl

lemma toC_ofCL (z : ℂ) : toC (ofCL z) = z := toC_ofC z

/-- The coefficients of `Z₁` in the positions of the three bodies. -/
def bodyCoef₁ : Fin 3 → ℂ := ![-(1 / (2 * (b0 : ℂ))), 0, 1 / (2 * (b0 : ℂ))]

/-- The coefficients of `Z₂` in the positions of the three bodies. -/
def bodyCoef₂ : Fin 3 → ℂ := ![-(1 / (2 * (a0 : ℂ))), 1 / (a0 : ℂ), -(1 / (2 * (a0 : ℂ)))]

/-- The three bodies with centre of mass at the origin and Jacobi vectors `z₁, z₂`:
`q₂ = z₂ / a0`, `q₃ - q₁ = z₁ / b0`, `q₁ + q₂ + q₃ = 0`. -/
def bodies (z₁ z₂ : ℂ) (i : Fin 3) : Pt := ofCL (bodyCoef₁ i * z₁ + bodyCoef₂ i * z₂)

lemma toC_bodies (z₁ z₂ : ℂ) (i : Fin 3) :
    toC (bodies z₁ z₂ i) = bodyCoef₁ i * z₁ + bodyCoef₂ i * z₂ := toC_ofCL _

lemma a0_ne_c : (a0 : ℂ) ≠ 0 := by exact_mod_cast a0_pos.ne'

lemma b0_ne_c : (b0 : ℂ) ≠ 0 := by exact_mod_cast b0_pos.ne'

lemma bodies_cm (z₁ z₂ : ℂ) : bodies z₁ z₂ 0 + bodies z₁ z₂ 1 + bodies z₁ z₂ 2 = 0 := by
  apply toC_injective
  rw [map_add, map_add, toC_bodies, toC_bodies, toC_bodies, map_zero]
  show (-(1 / (2 * (b0 : ℂ))) * z₁ + -(1 / (2 * (a0 : ℂ))) * z₂)
      + (0 * z₁ + 1 / (a0 : ℂ) * z₂)
      + (1 / (2 * (b0 : ℂ)) * z₁ + -(1 / (2 * (a0 : ℂ))) * z₂) = 0
  ring

lemma bodies_Z₁ (z₁ z₂ : ℂ) :
    (b0 : ℂ) * (toC (bodies z₁ z₂ 2) - toC (bodies z₁ z₂ 0)) = z₁ := by
  have hb := b0_ne_c
  rw [toC_bodies, toC_bodies]
  show (b0 : ℂ) * ((1 / (2 * (b0 : ℂ)) * z₁ + -(1 / (2 * (a0 : ℂ))) * z₂)
      - (-(1 / (2 * (b0 : ℂ))) * z₁ + -(1 / (2 * (a0 : ℂ))) * z₂)) = z₁
  field_simp
  ring

lemma bodies_Z₂ (z₁ z₂ : ℂ) : (a0 : ℂ) * toC (bodies z₁ z₂ 1) = z₂ := by
  have ha := a0_ne_c
  rw [toC_bodies]
  show (a0 : ℂ) * (0 * z₁ + 1 / (a0 : ℂ) * z₂) = z₂
  field_simp
  ring

lemma jacobiZ₁_bodies (f₁ f₂ : ℝ → ℂ) (u : ℝ) :
    jacobiZ₁ (fun s => bodies (f₁ s) (f₂ s)) u = f₁ u := bodies_Z₁ _ _

lemma jacobiZ₂_bodies (f₁ f₂ : ℝ → ℂ) (u : ℝ) :
    jacobiZ₂ (fun s => bodies (f₁ s) (f₂ s)) u = f₂ u := bodies_Z₂ _ _

lemma bodies_A (z₁ z₂ : ℂ) :
    toC (bodies z₁ z₂ 1) - toC (bodies z₁ z₂ 0) = a0 * z₂ + b0 * z₁ := by
  have h := jacobi_A (q := fun _ : ℝ => bodies z₁ z₂) (fun _ => bodies_cm z₁ z₂) 0
  have e1 : jacobiZ₁ (fun _ : ℝ => bodies z₁ z₂) 0 = z₁ := bodies_Z₁ z₁ z₂
  have e2 : jacobiZ₂ (fun _ : ℝ => bodies z₁ z₂) 0 = z₂ := bodies_Z₂ z₁ z₂
  rw [e1, e2] at h
  exact h.symm

lemma bodies_B (z₁ z₂ : ℂ) :
    toC (bodies z₁ z₂ 1) - toC (bodies z₁ z₂ 2) = a0 * z₂ - b0 * z₁ := by
  have h := jacobi_B (q := fun _ : ℝ => bodies z₁ z₂) (fun _ => bodies_cm z₁ z₂) 0
  have e1 : jacobiZ₁ (fun _ : ℝ => bodies z₁ z₂) 0 = z₁ := bodies_Z₁ z₁ z₂
  have e2 : jacobiZ₂ (fun _ : ℝ => bodies z₁ z₂) 0 = z₂ := bodies_Z₂ z₁ z₂
  rw [e1, e2] at h
  exact h.symm

/-- No two of the three bodies coincide. -/
lemma bodies_free {z₁ z₂ : ℂ} (h0 : z₁ ≠ 0) (hA : (a0 : ℂ) * z₂ + b0 * z₁ ≠ 0)
    (hB : (a0 : ℂ) * z₂ - b0 * z₁ ≠ 0) : ∀ i j, i ≠ j → bodies z₁ z₂ i ≠ bodies z₁ z₂ j := by
  have h10 : bodies z₁ z₂ 1 ≠ bodies z₁ z₂ 0 := by
    intro h
    apply hA
    rw [← bodies_A, h, sub_self]
  have h12 : bodies z₁ z₂ 1 ≠ bodies z₁ z₂ 2 := by
    intro h
    apply hB
    rw [← bodies_B, h, sub_self]
  have h20 : bodies z₁ z₂ 2 ≠ bodies z₁ z₂ 0 := by
    intro h
    apply h0
    rw [← bodies_Z₁ z₁ z₂, h, sub_self, mul_zero]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h10.symm
  · exact h20.symm
  · exact h10
  · exact absurd rfl hij
  · exact h12
  · exact h20
  · exact h12.symm
  · exact absurd rfl hij

lemma bodies_force_zero (z₁ z₂ : ℂ) :
    bodies (jacobiForce₁ z₁ z₂) (jacobiForce₂ z₁ z₂) 0
      = accel 1 (fun _ => 1) (bodies z₁ z₂) 0 := by
  have ha := a0_ne_c
  have hb := b0_ne_c
  apply toC_injective
  have e1 : pk z₁ = pk (toC (bodies z₁ z₂ 2) - toC (bodies z₁ z₂ 0)) / (b0 : ℂ) ^ 2 := by
    rw [← pk_real_mul b0_pos, bodies_Z₁]
  rw [toC_accel_zero, bodies_A, toC_bodies, jacobiForce₁_eq, jacobiForce₂_eq, e1, b0_sq_c]
  show -(1 / (2 * (b0 : ℂ)))
        * (-(b0 : ℂ) * (pk (toC (bodies z₁ z₂ 2) - toC (bodies z₁ z₂ 0)) / (1 / 2))
          - b0 * (pk (a0 * z₂ + b0 * z₁) - pk (a0 * z₂ - b0 * z₁)))
      + -(1 / (2 * (a0 : ℂ))) * (-(a0 : ℂ) * (pk (a0 * z₂ + b0 * z₁) + pk (a0 * z₂ - b0 * z₁)))
      = pk (a0 * z₂ + b0 * z₁) + pk (toC (bodies z₁ z₂ 2) - toC (bodies z₁ z₂ 0))
  field_simp
  ring

lemma bodies_force_one (z₁ z₂ : ℂ) :
    bodies (jacobiForce₁ z₁ z₂) (jacobiForce₂ z₁ z₂) 1
      = accel 1 (fun _ => 1) (bodies z₁ z₂) 1 := by
  have ha := a0_ne_c
  apply toC_injective
  have e2 : pk (toC (bodies z₁ z₂ 0) - toC (bodies z₁ z₂ 1))
      = -pk (toC (bodies z₁ z₂ 1) - toC (bodies z₁ z₂ 0)) := by
    rw [← pk_neg]; congr 1; ring
  have e3 : pk (toC (bodies z₁ z₂ 2) - toC (bodies z₁ z₂ 1))
      = -pk (toC (bodies z₁ z₂ 1) - toC (bodies z₁ z₂ 2)) := by
    rw [← pk_neg]; congr 1; ring
  rw [toC_accel_one, e2, e3, bodies_A, bodies_B, toC_bodies, jacobiForce₂_eq]
  show 0 * jacobiForce₁ z₁ z₂
      + 1 / (a0 : ℂ) * (-(a0 : ℂ) * (pk (a0 * z₂ + b0 * z₁) + pk (a0 * z₂ - b0 * z₁)))
      = -pk (a0 * z₂ + b0 * z₁) + -pk (a0 * z₂ - b0 * z₁)
  field_simp
  ring

lemma bodies_force_two (z₁ z₂ : ℂ) :
    bodies (jacobiForce₁ z₁ z₂) (jacobiForce₂ z₁ z₂) 2
      = accel 1 (fun _ => 1) (bodies z₁ z₂) 2 := by
  have ha := a0_ne_c
  have hb := b0_ne_c
  apply toC_injective
  have e1 : pk z₁ = pk (toC (bodies z₁ z₂ 2) - toC (bodies z₁ z₂ 0)) / (b0 : ℂ) ^ 2 := by
    rw [← pk_real_mul b0_pos, bodies_Z₁]
  have e2 : pk (toC (bodies z₁ z₂ 0) - toC (bodies z₁ z₂ 2))
      = -pk (toC (bodies z₁ z₂ 2) - toC (bodies z₁ z₂ 0)) := by
    rw [← pk_neg]; congr 1; ring
  rw [toC_accel_two, e2, bodies_B, toC_bodies, jacobiForce₁_eq, jacobiForce₂_eq, e1, b0_sq_c]
  show 1 / (2 * (b0 : ℂ))
        * (-(b0 : ℂ) * (pk (toC (bodies z₁ z₂ 2) - toC (bodies z₁ z₂ 0)) / (1 / 2))
          - b0 * (pk (a0 * z₂ + b0 * z₁) - pk (a0 * z₂ - b0 * z₁)))
      + -(1 / (2 * (a0 : ℂ))) * (-(a0 : ℂ) * (pk (a0 * z₂ + b0 * z₁) + pk (a0 * z₂ - b0 * z₁)))
      = -pk (toC (bodies z₁ z₂ 2) - toC (bodies z₁ z₂ 0)) + pk (a0 * z₂ - b0 * z₁)
  field_simp
  ring

/-- The Jacobi forces are the Newtonian accelerations of the three bodies. -/
lemma bodies_force (z₁ z₂ : ℂ) (i : Fin 3) :
    bodies (jacobiForce₁ z₁ z₂) (jacobiForce₂ z₁ z₂) i
      = accel 1 (fun _ => 1) (bodies z₁ z₂) i := by
  fin_cases i
  · exact bodies_force_zero z₁ z₂
  · exact bodies_force_one z₁ z₂
  · exact bodies_force_two z₁ z₂

lemma hasDerivAt_bodies {f₁ f₂ : ℝ → ℂ} {f₁' f₂' : ℂ} {u : ℝ} (h₁ : HasDerivAt f₁ f₁' u)
    (h₂ : HasDerivAt f₂ f₂' u) (i : Fin 3) :
    HasDerivAt (fun s => bodies (f₁ s) (f₂ s) i) (bodies f₁' f₂' i) u :=
  ofCL.hasFDerivAt.comp_hasDerivAt u
    ((h₁.const_mul (bodyCoef₁ i)).add (h₂.const_mul (bodyCoef₂ i)))

/-! ## The physical time -/

/-- A time with prescribed positive continuous derivative on an open interval, and its inverse. -/
lemma exists_time_and_inverse {R : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hconv : Convex ℝ J)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ J) (hR : ContinuousOn R J) (hpos : ∀ τ ∈ J, 0 < R τ) :
    ∃ T g : ℝ → ℝ, StrictMonoOn T J ∧ T τ₀ = 0 ∧ (∀ τ ∈ J, HasDerivAt T (R τ) τ) ∧
      (∀ τ ∈ J, g (T τ) = τ) ∧ ∀ τ ∈ J, HasDerivAt g (R τ)⁻¹ (T τ) := by
  have hint : ∀ t ∈ J, IntervalIntegrable R MeasureTheory.volume τ₀ t :=
    fun t ht => (hR.mono (hconv.ordConnected.uIcc_subset hτ₀ ht)).intervalIntegrable
  have hstrict : ∀ t ∈ J, HasStrictDerivAt (fun t => ∫ σ in τ₀..t, R σ) (R t) t :=
    fun t ht => intervalIntegral.integral_hasStrictDerivAt_right (hint t ht)
      (hR.stronglyMeasurableAtFilter hJ t ht) (hR.continuousAt (hJ.mem_nhds ht))
  have hderiv : ∀ t ∈ J, HasDerivAt (fun t => ∫ σ in τ₀..t, R σ) (R t) t :=
    fun t ht => (hstrict t ht).hasDerivAt
  have hmono : StrictMonoOn (fun t => ∫ σ in τ₀..t, R σ) J := by
    apply strictMonoOn_of_deriv_pos hconv
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [(hderiv t (interior_subset ht)).deriv]
      exact hpos t (interior_subset ht)
  have hleft : ∀ t ∈ J,
      Function.invFunOn (fun t => ∫ σ in τ₀..t, R σ) J (∫ σ in τ₀..t, R σ) = t :=
    fun t ht => hmono.injOn.leftInvOn_invFunOn ht
  have hgd : ∀ t ∈ J, HasDerivAt (Function.invFunOn (fun t => ∫ σ in τ₀..t, R σ) J)
      (R t)⁻¹ (∫ σ in τ₀..t, R σ) := fun t ht =>
    ((hstrict t ht).to_local_left_inverse (hpos t ht).ne'
      (Filter.eventually_of_mem (hJ.mem_nhds ht) hleft)).hasDerivAt
  exact ⟨fun t => ∫ σ in τ₀..t, R σ, Function.invFunOn (fun t => ∫ σ in τ₀..t, R σ) J, hmono,
    intervalIntegral.integral_same, hderiv, hleft, hgd⟩

/-- The derivative in the physical time of a function of the rescaled time. -/
lemma hasDerivAt_comp_inverse {f : ℝ → ℂ} {g : ℝ → ℝ} {R τ u : ℝ} {f' : ℂ} (hR : R ≠ 0)
    (hgu : g u = τ) (hf : HasDerivAt f ((R : ℂ) * f') τ) (hg : HasDerivAt g R⁻¹ u) :
    HasDerivAt (fun s => f (g s)) f' u := by
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR
  have h1 : HasDerivAt f ((R : ℂ) * f') (g u) := by rw [hgu]; exact hf
  refine (h1.scomp u hg).congr_deriv ?_
  rw [Complex.real_smul, Complex.ofReal_inv, inv_mul_cancel_left₀ hRc]

/-- **From the reduced flow to Newton's equations.** Let `y` solve `y' = fieldVec y` on the open
interval `J`, with regular states. For `τ₀ ∈ J` and `c ≠ 0` there are a strictly increasing
physical time `T` on `J` with `T τ₀ = 0` and `T' = R`, and positions `q` and velocities `p` of
three unit masses such that Newton's equations hold at every time `T τ`, `τ ∈ J`, without
collision and with centre of mass at the origin, the reduced state at the time `T τ` is `y τ`,
and the first Jacobi vector at the time `0` is `c`. -/
theorem exists_newton_of_reduced {y : ℝ → Fin 6 → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hconv : Convex ℝ J) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ J)
    (hy : ∀ τ ∈ J, HasDerivAt y (fieldVec (y τ)) τ)
    (hreg : ∀ τ ∈ J, (State.ofVec (y τ)).Regular) {c : ℂ} (hc : c ≠ 0) :
    ∃ (T : ℝ → ℝ) (q p : ℝ → Fin 3 → Pt), StrictMonoOn T J ∧ T τ₀ = 0 ∧
      (∀ τ ∈ J, HasDerivAt T (bigR (jacobiZ₁ q (T τ)) (jacobiZ₂ q (T τ))) τ) ∧
      (∀ τ ∈ J, NewtonAt q p (T τ)) ∧
      (∀ τ ∈ J, (toState (jacobiZ₁ q (T τ)) (jacobiZ₂ q (T τ)) (jacobiZ₁ p (T τ))
          (jacobiZ₂ p (T τ))).toVec = y τ) ∧
      jacobiZ₁ q 0 = c := by
  obtain ⟨Z₁, Z₂, V₁, V₂, hZc, hall⟩ := exists_jacobi_of_reduced hJ hconv hτ₀ hy hreg hc
  have hRc : ContinuousOn (fun τ => bigR (Z₁ τ) (Z₂ τ)) J := fun τ hτ => by
    obtain ⟨h0, -, hZ₁, hZ₂, -, -⟩ := hall τ hτ
    exact (hasDerivAt_bigR (V₁ := fun u => ((bigR (Z₁ u) (Z₂ u) : ℝ) : ℂ) * V₁ u)
      (V₂ := fun u => ((bigR (Z₁ u) (Z₂ u) : ℝ) : ℂ) * V₂ u) hZ₁ hZ₂
      h0).continuousAt.continuousWithinAt
  have hRpos : ∀ τ ∈ J, 0 < bigR (Z₁ τ) (Z₂ τ) := fun τ hτ => bigR_pos _ (hall τ hτ).1
  obtain ⟨T, g, hmono, hT0, hTd, hg, hgd⟩ := exists_time_and_inverse hJ hconv hτ₀ hRc hRpos
  have eZ₁ : ∀ τ ∈ J, jacobiZ₁ (fun u => bodies (Z₁ (g u)) (Z₂ (g u))) (T τ) = Z₁ τ :=
    fun τ hτ => (jacobiZ₁_bodies (fun s => Z₁ (g s)) (fun s => Z₂ (g s)) (T τ)).trans
      (congrArg Z₁ (hg τ hτ))
  have eZ₂ : ∀ τ ∈ J, jacobiZ₂ (fun u => bodies (Z₁ (g u)) (Z₂ (g u))) (T τ) = Z₂ τ :=
    fun τ hτ => (jacobiZ₂_bodies (fun s => Z₁ (g s)) (fun s => Z₂ (g s)) (T τ)).trans
      (congrArg Z₂ (hg τ hτ))
  have eV₁ : ∀ τ ∈ J, jacobiZ₁ (fun u => bodies (V₁ (g u)) (V₂ (g u))) (T τ) = V₁ τ :=
    fun τ hτ => (jacobiZ₁_bodies (fun s => V₁ (g s)) (fun s => V₂ (g s)) (T τ)).trans
      (congrArg V₁ (hg τ hτ))
  have eV₂ : ∀ τ ∈ J, jacobiZ₂ (fun u => bodies (V₁ (g u)) (V₂ (g u))) (T τ) = V₂ τ :=
    fun τ hτ => (jacobiZ₂_bodies (fun s => V₁ (g s)) (fun s => V₂ (g s)) (T τ)).trans
      (congrArg V₂ (hg τ hτ))
  refine ⟨T, fun u => bodies (Z₁ (g u)) (Z₂ (g u)), fun u => bodies (V₁ (g u)) (V₂ (g u)),
    hmono, hT0, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, ?_⟩
  · rw [eZ₁ τ hτ, eZ₂ τ hτ]
    exact hTd τ hτ
  · obtain ⟨h0, htv, hZ₁d, hZ₂d, hV₁d, hV₂d⟩ := hall τ hτ
    have hg' := hg τ hτ
    have hRne := (hRpos τ hτ).ne'
    have hS : (toState (Z₁ τ) (Z₂ τ) (V₁ τ) (V₂ τ)).Regular := by
      have e : State.ofVec (y τ) = toState (Z₁ τ) (Z₂ τ) (V₁ τ) (V₂ τ) := by
        rw [← htv]; rfl
      rw [← e]
      exact hreg τ hτ
    have hA := A_ne_zero_of_regular h0 hS
    have hB := B_ne_zero_of_regular h0 hS
    have d1 : HasDerivAt (fun s => Z₁ (g s)) (V₁ τ) (T τ) :=
      hasDerivAt_comp_inverse hRne hg' hZ₁d (hgd τ hτ)
    have d2 : HasDerivAt (fun s => Z₂ (g s)) (V₂ τ) (T τ) :=
      hasDerivAt_comp_inverse hRne hg' hZ₂d (hgd τ hτ)
    have d3 : HasDerivAt (fun s => V₁ (g s)) (jacobiForce₁ (Z₁ τ) (Z₂ τ)) (T τ) :=
      hasDerivAt_comp_inverse hRne hg' hV₁d (hgd τ hτ)
    have d4 : HasDerivAt (fun s => V₂ (g s)) (jacobiForce₂ (Z₁ τ) (Z₂ τ)) (T τ) :=
      hasDerivAt_comp_inverse hRne hg' hV₂d (hgd τ hτ)
    refine ⟨?_, fun i => ?_, fun i => ?_, bodies_cm _ _⟩
    · show ∀ i j, i ≠ j →
        bodies (Z₁ (g (T τ))) (Z₂ (g (T τ))) i ≠ bodies (Z₁ (g (T τ))) (Z₂ (g (T τ))) j
      rw [hg']
      exact bodies_free h0 hA hB
    · show HasDerivAt (fun s => bodies (Z₁ (g s)) (Z₂ (g s)) i)
        (bodies (V₁ (g (T τ))) (V₂ (g (T τ))) i) (T τ)
      rw [hg']
      exact hasDerivAt_bodies d1 d2 i
    · show HasDerivAt (fun s => bodies (V₁ (g s)) (V₂ (g s)) i)
        (accel 1 (fun _ => 1) (bodies (Z₁ (g (T τ))) (Z₂ (g (T τ)))) i) (T τ)
      rw [hg', ← bodies_force]
      exact hasDerivAt_bodies d3 d4 i
  · rw [eZ₁ τ hτ, eZ₂ τ hτ, eV₁ τ hτ, eV₂ τ hτ]
    exact (hall τ hτ).2.1
  · have h := eZ₁ τ₀ hτ₀
    rw [hT0] at h
    rw [h, hZc]

end

end CollinearScattering
