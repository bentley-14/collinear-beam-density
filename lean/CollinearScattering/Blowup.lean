import CollinearScattering.CollisionFlow

/-!
# From Newton's equations to the equations near triple collision

`CollisionManifold.lean` defines the reduced vector field in the variables
`ζ = Z₂/Z₁`, `β₁ = Z₁'/Z₁`, `β₂ = Z₂'/Z₁`, where `Z₁, Z₂` are the Jacobi vectors of three unit
masses as complex numbers and `'` is the derivative with respect to `τ`, `dτ = r^(-3/2) dt`.
This file proves that this is what Newton's equations become in those variables.

Newton's equations for three unit masses with gravitational constant `1` and centre of mass at
the origin read, for `Z₁ = (q₃ - q₁)/√2` and `Z₂ = √(3/2) q₂`,

  `Z₁'' = -b0 Z₁/|Z₁|³ - b0 (A/|A|³ - B/|B|³)`,  `Z₂'' = -a0 (A/|A|³ + B/|B|³)`,

with `A = a0 Z₂ + b0 Z₁ = q₂ - q₁` and `B = a0 Z₂ - b0 Z₁ = q₂ - q₃` (`jacobiForce₁`,
`jacobiForce₂`). For a solution, put `r = √(|Z₁|² + |Z₂|²)`, `R = r^(3/2)` and

  `ζ = Z₂/Z₁`,  `β₁ = R Z₁'/Z₁`,  `β₂ = R Z₂'/Z₁`   (`toState`).

Then the time derivative of `(ζ, β₁, β₂)` is the reduced field divided by `R`
(`hasDerivAt_toState`), the size satisfies `r' = v r / R`, and the energy relation of the reduced
equations is `G = N r h` with `h` the energy (`toState_G`), so that `G = 0` is the set `r = 0`
blown up: the collision manifold.

The passage from Newton's equations in the plane (`Statement.lean`) to their Jacobi form in
complex notation is in `JacobiForm.lean`.
-/

namespace CollinearScattering.Reduced

noncomputable section

open Complex

namespace State

variable (s : State)

/-- The complex coordinates of a state. -/
def ζ : ℂ := ⟨s.x, s.y⟩
def β₁ : ℂ := ⟨s.a, s.b⟩
def β₂ : ℂ := ⟨s.c, s.d⟩
/-- The complex forces. -/
def F₁ : ℂ := ⟨s.F1r, s.F1i⟩
def F₂ : ℂ := ⟨s.F2r, s.F2i⟩

lemma field_ζ : s.field.ζ = s.β₂ - s.ζ * s.β₁ := by
  apply Complex.ext <;> simp [State.field, ζ, β₁, β₂]

lemma field_β₁ : s.field.β₁
    = ((s.N * s.rN : ℝ) : ℂ) * s.F₁ + ((3 / 2 * s.v : ℝ) : ℂ) * s.β₁ - s.β₁ * s.β₁ := by
  apply Complex.ext <;> simp [State.field, β₁, F₁] <;> ring

lemma field_β₂ : s.field.β₂
    = ((s.N * s.rN : ℝ) : ℂ) * s.F₂ + ((3 / 2 * s.v : ℝ) : ℂ) * s.β₂ - s.β₂ * s.β₁ := by
  apply Complex.ext <;> simp [State.field, β₁, β₂, F₂]

lemma N_eq : s.N = 1 + normSq s.ζ := by
  simp [N, ζ, normSq_apply]; ring

lemma P_eq : s.P = normSq ((a0 : ℂ) * s.ζ + b0) := by
  simp [P, ζ, normSq_apply]; ring

lemma M_eq : s.M = normSq ((a0 : ℂ) * s.ζ - b0) := by
  simp [M, ζ, normSq_apply]; ring

lemma v_mul_N : s.v * s.N = (s.β₁ + (starRingEnd ℂ) s.ζ * s.β₂).re := by
  rw [State.v, div_mul_cancel₀ _ s.N_pos.ne']
  simp [ζ, β₁, β₂]
  ring

lemma F₁_eq : s.F₁ = -(b0 : ℂ) - b0 * (((a0 : ℂ) * s.ζ + b0) * ((s.iP ^ 3 : ℝ) : ℂ)
    - ((a0 : ℂ) * s.ζ - b0) * ((s.iM ^ 3 : ℝ) : ℂ)) := by
  apply Complex.ext <;> simp only [F₁, F1r, F1i, ζ, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.add_im] <;> ring

lemma F₂_eq : s.F₂ = -(a0 : ℂ) * (((a0 : ℂ) * s.ζ + b0) * ((s.iP ^ 3 : ℝ) : ℂ)
    + ((a0 : ℂ) * s.ζ - b0) * ((s.iM ^ 3 : ℝ) : ℂ)) := by
  apply Complex.ext <;> simp only [F₂, F2r, F2i, ζ, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.add_im] <;> ring

end State

/-! ## The reduced state of a physical state -/

/-- The force on the first Jacobi vector (three unit masses, gravitational constant `1`). -/
def jacobiForce₁ (Z₁ Z₂ : ℂ) : ℂ :=
  -(b0 : ℂ) * (Z₁ / ((‖Z₁‖ ^ 3 : ℝ) : ℂ))
    - b0 * ((a0 * Z₂ + b0 * Z₁) / ((‖a0 * Z₂ + b0 * Z₁‖ ^ 3 : ℝ) : ℂ)
      - (a0 * Z₂ - b0 * Z₁) / ((‖a0 * Z₂ - b0 * Z₁‖ ^ 3 : ℝ) : ℂ))

/-- The force on the second Jacobi vector. -/
def jacobiForce₂ (Z₁ Z₂ : ℂ) : ℂ :=
  -(a0 : ℂ) * ((a0 * Z₂ + b0 * Z₁) / ((‖a0 * Z₂ + b0 * Z₁‖ ^ 3 : ℝ) : ℂ)
      + (a0 * Z₂ - b0 * Z₁) / ((‖a0 * Z₂ - b0 * Z₁‖ ^ 3 : ℝ) : ℂ))

/-- The moment of inertia `|Z₁|² + |Z₂|²`. -/
def inertia (Z₁ Z₂ : ℂ) : ℝ := normSq Z₁ + normSq Z₂

/-- The size `r`. -/
def size (Z₁ Z₂ : ℂ) : ℝ := √(inertia Z₁ Z₂)

/-- `R = r^(3/2)`, the factor between the two times: `dt = R dτ`. -/
def bigR (Z₁ Z₂ : ℂ) : ℝ := size Z₁ Z₂ * √(size Z₁ Z₂)

/-- The reduced state of the physical state with Jacobi vectors `Z₁, Z₂` and velocities
`V₁, V₂`. -/
def toState (Z₁ Z₂ V₁ V₂ : ℂ) : State :=
  ⟨(Z₂ / Z₁).re, (Z₂ / Z₁).im,
   ((bigR Z₁ Z₂ : ℂ) * V₁ / Z₁).re, ((bigR Z₁ Z₂ : ℂ) * V₁ / Z₁).im,
   ((bigR Z₁ Z₂ : ℂ) * V₂ / Z₁).re, ((bigR Z₁ Z₂ : ℂ) * V₂ / Z₁).im⟩

section algebra

variable (Z₁ Z₂ V₁ V₂ : ℂ)

lemma toState_ζ : (toState Z₁ Z₂ V₁ V₂).ζ = Z₂ / Z₁ := rfl
lemma toState_β₁ : (toState Z₁ Z₂ V₁ V₂).β₁ = (bigR Z₁ Z₂ : ℂ) * V₁ / Z₁ := rfl
lemma toState_β₂ : (toState Z₁ Z₂ V₁ V₂).β₂ = (bigR Z₁ Z₂ : ℂ) * V₂ / Z₁ := rfl

variable {Z₁}

lemma inertia_pos (h0 : Z₁ ≠ 0) : 0 < inertia Z₁ Z₂ :=
  add_pos_of_pos_of_nonneg (normSq_pos.mpr h0) (normSq_nonneg _)

lemma size_pos (h0 : Z₁ ≠ 0) : 0 < size Z₁ Z₂ := Real.sqrt_pos.mpr (inertia_pos Z₂ h0)

lemma size_sq (h0 : Z₁ ≠ 0) : size Z₁ Z₂ ^ 2 = inertia Z₁ Z₂ :=
  Real.sq_sqrt (inertia_pos Z₂ h0).le

lemma bigR_pos (h0 : Z₁ ≠ 0) : 0 < bigR Z₁ Z₂ :=
  mul_pos (size_pos Z₂ h0) (Real.sqrt_pos.mpr (size_pos Z₂ h0))

lemma bigR_sq (h0 : Z₁ ≠ 0) : bigR Z₁ Z₂ ^ 2 = size Z₁ Z₂ ^ 3 := by
  have h := Real.sq_sqrt (size_pos Z₂ h0).le
  unfold bigR
  calc (size Z₁ Z₂ * √(size Z₁ Z₂)) ^ 2 = size Z₁ Z₂ ^ 2 * √(size Z₁ Z₂) ^ 2 := by ring
    _ = size Z₁ Z₂ ^ 3 := by rw [h]; ring

lemma abs_pos' (h0 : Z₁ ≠ 0) : 0 < ‖Z₁‖ := norm_pos_iff.mpr h0

lemma toState_N (h0 : Z₁ ≠ 0) :
    (toState Z₁ Z₂ V₁ V₂).N = size Z₁ Z₂ ^ 2 / ‖Z₁‖ ^ 2 := by
  have hD : normSq Z₁ ≠ 0 := (normSq_pos.mpr h0).ne'
  rw [State.N_eq, toState_ζ, map_div₀, size_sq Z₂ h0, Complex.sq_norm]
  unfold inertia
  field_simp

lemma toState_rN (h0 : Z₁ ≠ 0) :
    (toState Z₁ Z₂ V₁ V₂).rN = size Z₁ Z₂ / ‖Z₁‖ := by
  rw [State.rN, toState_N Z₂ V₁ V₂ h0, ← div_pow, Real.sqrt_sq]
  exact div_nonneg (size_pos Z₂ h0).le (abs_pos' h0).le

lemma toState_iP (h0 : Z₁ ≠ 0) :
    (toState Z₁ Z₂ V₁ V₂).iP = ‖Z₁‖ / ‖a0 * Z₂ + b0 * Z₁‖ := by
  have e : (a0 : ℂ) * (Z₂ / Z₁) + b0 = (a0 * Z₂ + b0 * Z₁) / Z₁ := by field_simp
  rw [State.iP, State.P_eq, toState_ζ, e, map_div₀,
    Real.sqrt_div (normSq_nonneg _), ← Complex.norm_def, ← Complex.norm_def, inv_div]

lemma toState_iM (h0 : Z₁ ≠ 0) :
    (toState Z₁ Z₂ V₁ V₂).iM = ‖Z₁‖ / ‖a0 * Z₂ - b0 * Z₁‖ := by
  have e : (a0 : ℂ) * (Z₂ / Z₁) - b0 = (a0 * Z₂ - b0 * Z₁) / Z₁ := by field_simp
  rw [State.iM, State.M_eq, toState_ζ, e, map_div₀,
    Real.sqrt_div (normSq_nonneg _), ← Complex.norm_def, ← Complex.norm_def, inv_div]

omit Z₁ in
/-- Scale covariance of the first force (an identity of rational functions; `a, P, Q` stand for
the cubes of `|Z₁|`, `|A|`, `|B|`). -/
lemma force_identity₁ (z₁ z₂ a P Q A0 B0 : ℂ) (hz : z₁ ≠ 0) (ha : a ≠ 0) (hP : P ≠ 0)
    (hQ : Q ≠ 0) :
    -B0 - B0 * ((A0 * (z₂ / z₁) + B0) * (a / P) - (A0 * (z₂ / z₁) - B0) * (a / Q))
      = a * (-B0 * (z₁ / a)
          - B0 * ((A0 * z₂ + B0 * z₁) / P - (A0 * z₂ - B0 * z₁) / Q)) / z₁ := by
  field_simp

omit Z₁ in
/-- Scale covariance of the second force. -/
lemma force_identity₂ (z₁ z₂ a P Q A0 B0 : ℂ) (hz : z₁ ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    -A0 * ((A0 * (z₂ / z₁) + B0) * (a / P) + (A0 * (z₂ / z₁) - B0) * (a / Q))
      = a * (-A0 * ((A0 * z₂ + B0 * z₁) / P + (A0 * z₂ - B0 * z₁) / Q)) / z₁ := by
  field_simp

lemma toState_F₁ (h0 : Z₁ ≠ 0) (hA : a0 * Z₂ + b0 * Z₁ ≠ 0) (hB : a0 * Z₂ - b0 * Z₁ ≠ 0) :
    (toState Z₁ Z₂ V₁ V₂).F₁ = ((‖Z₁‖ ^ 3 : ℝ) : ℂ) * jacobiForce₁ Z₁ Z₂ / Z₁ := by
  have h1 : ((‖Z₁‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (abs_pos' h0).ne'
  have h2 : ((‖a0 * Z₂ + b0 * Z₁‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (norm_pos_iff.mpr hA).ne'
  have h3 : ((‖a0 * Z₂ - b0 * Z₁‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (norm_pos_iff.mpr hB).ne'
  rw [State.F₁_eq, toState_iP Z₂ V₁ V₂ h0, toState_iM Z₂ V₁ V₂ h0, toState_ζ]
  unfold jacobiForce₁
  push_cast
  simp only [div_pow]
  exact force_identity₁ Z₁ Z₂ _ _ _ _ _ h0 (pow_ne_zero 3 h1) (pow_ne_zero 3 h2) (pow_ne_zero 3 h3)

lemma toState_F₂ (h0 : Z₁ ≠ 0) (hA : a0 * Z₂ + b0 * Z₁ ≠ 0) (hB : a0 * Z₂ - b0 * Z₁ ≠ 0) :
    (toState Z₁ Z₂ V₁ V₂).F₂ = ((‖Z₁‖ ^ 3 : ℝ) : ℂ) * jacobiForce₂ Z₁ Z₂ / Z₁ := by
  have h1 : ((‖Z₁‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (abs_pos' h0).ne'
  have h2 : ((‖a0 * Z₂ + b0 * Z₁‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (norm_pos_iff.mpr hA).ne'
  have h3 : ((‖a0 * Z₂ - b0 * Z₁‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (norm_pos_iff.mpr hB).ne'
  rw [State.F₂_eq, toState_iP Z₂ V₁ V₂ h0, toState_iM Z₂ V₁ V₂ h0, toState_ζ]
  unfold jacobiForce₂
  push_cast
  simp only [div_pow]
  exact force_identity₂ Z₁ Z₂ _ _ _ _ _ h0 (pow_ne_zero 3 h2) (pow_ne_zero 3 h3)

lemma toState_NrN (h0 : Z₁ ≠ 0) :
    (toState Z₁ Z₂ V₁ V₂).N * (toState Z₁ Z₂ V₁ V₂).rN = size Z₁ Z₂ ^ 3 / ‖Z₁‖ ^ 3 := by
  have h1 := (abs_pos' h0).ne'
  rw [toState_N Z₂ V₁ V₂ h0, toState_rN Z₂ V₁ V₂ h0]
  field_simp

/-- The force term of the reduced field is the physical force, scaled. -/
lemma toState_NrN_F₁ (h0 : Z₁ ≠ 0) (hA : a0 * Z₂ + b0 * Z₁ ≠ 0) (hB : a0 * Z₂ - b0 * Z₁ ≠ 0) :
    (((toState Z₁ Z₂ V₁ V₂).N * (toState Z₁ Z₂ V₁ V₂).rN : ℝ) : ℂ) * (toState Z₁ Z₂ V₁ V₂).F₁
      = ((bigR Z₁ Z₂ ^ 2 : ℝ) : ℂ) * jacobiForce₁ Z₁ Z₂ / Z₁ := by
  have h1 : ((‖Z₁‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (abs_pos' h0).ne'
  rw [toState_NrN Z₂ V₁ V₂ h0, toState_F₁ Z₂ V₁ V₂ h0 hA hB, bigR_sq Z₂ h0]
  push_cast
  field_simp

lemma toState_NrN_F₂ (h0 : Z₁ ≠ 0) (hA : a0 * Z₂ + b0 * Z₁ ≠ 0) (hB : a0 * Z₂ - b0 * Z₁ ≠ 0) :
    (((toState Z₁ Z₂ V₁ V₂).N * (toState Z₁ Z₂ V₁ V₂).rN : ℝ) : ℂ) * (toState Z₁ Z₂ V₁ V₂).F₂
      = ((bigR Z₁ Z₂ ^ 2 : ℝ) : ℂ) * jacobiForce₂ Z₁ Z₂ / Z₁ := by
  have h1 : ((‖Z₁‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (abs_pos' h0).ne'
  rw [toState_NrN Z₂ V₁ V₂ h0, toState_F₂ Z₂ V₁ V₂ h0 hA hB, bigR_sq Z₂ h0]
  push_cast
  field_simp

variable (Z₁) in
/-- Half the time derivative of the moment of inertia. -/
def hdot : ℝ := Z₁.re * V₁.re + Z₁.im * V₁.im + Z₂.re * V₂.re + Z₂.im * V₂.im

/-- The radial velocity of the reduced state is `√r · r'`. -/
lemma toState_v (h0 : Z₁ ≠ 0) :
    (toState Z₁ Z₂ V₁ V₂).v = √(size Z₁ Z₂) * hdot Z₁ Z₂ V₁ V₂ / size Z₁ Z₂ := by
  have hc : (starRingEnd ℂ) Z₁ ≠ 0 := (map_ne_zero _).mpr h0
  have hN := (toState Z₁ Z₂ V₁ V₂).N_pos.ne'
  have hsz := (size_pos Z₂ h0).ne'
  have hab := (abs_pos' h0).ne'
  have e : (bigR Z₁ Z₂ : ℂ) * V₁ / Z₁ + (starRingEnd ℂ) (Z₂ / Z₁) * ((bigR Z₁ Z₂ : ℂ) * V₂ / Z₁)
      = (bigR Z₁ Z₂ : ℂ) * ((starRingEnd ℂ) Z₁ * V₁ + (starRingEnd ℂ) Z₂ * V₂)
        / ((normSq Z₁ : ℝ) : ℂ) := by
    rw [map_div₀, ← Complex.mul_conj]
    field_simp
  have hre : ((starRingEnd ℂ) Z₁ * V₁ + (starRingEnd ℂ) Z₂ * V₂).re = hdot Z₁ Z₂ V₁ V₂ := by
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, hdot]
    ring
  have key : (toState Z₁ Z₂ V₁ V₂).v * (toState Z₁ Z₂ V₁ V₂).N
      = bigR Z₁ Z₂ * hdot Z₁ Z₂ V₁ V₂ / normSq Z₁ := by
    rw [State.v_mul_N, toState_ζ, toState_β₁, toState_β₂, e, Complex.div_ofReal_re,
      Complex.re_ofReal_mul, hre]
  have hv : (toState Z₁ Z₂ V₁ V₂).v
      = (toState Z₁ Z₂ V₁ V₂).v * (toState Z₁ Z₂ V₁ V₂).N / (toState Z₁ Z₂ V₁ V₂).N := by
    field_simp
  have hw := Real.sq_sqrt (size_pos Z₂ h0).le
  rw [hv, key, toState_N Z₂ V₁ V₂ h0, ← Complex.sq_norm]
  unfold bigR
  field_simp

end algebra

/-! ## The time derivative of the reduced state -/

section calculus

lemma hasDerivAt_normSq {Z : ℝ → ℂ} {V : ℂ} {t : ℝ} (hZ : HasDerivAt Z V t) :
    HasDerivAt (fun u => normSq (Z u)) (2 * ((Z t).re * V.re + (Z t).im * V.im)) t := by
  have hre : HasDerivAt (fun u => (Z u).re) V.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hZ
  have him : HasDerivAt (fun u => (Z u).im) V.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hZ
  have h := (hre.mul hre).add (him.mul him)
  simp only [Complex.normSq_apply]
  refine h.congr_deriv ?_
  symm
  ring

variable {Z₁ Z₂ V₁ V₂ : ℝ → ℂ} {t : ℝ}

lemma hasDerivAt_inertia (hZ₁ : HasDerivAt Z₁ (V₁ t) t) (hZ₂ : HasDerivAt Z₂ (V₂ t) t) :
    HasDerivAt (fun u => inertia (Z₁ u) (Z₂ u)) (2 * hdot (Z₁ t) (Z₂ t) (V₁ t) (V₂ t)) t := by
  have h := (hasDerivAt_normSq hZ₁).add (hasDerivAt_normSq hZ₂)
  show HasDerivAt (fun u => normSq (Z₁ u) + normSq (Z₂ u)) _ t
  refine h.congr_deriv ?_
  symm
  unfold hdot
  ring

/-- `r' = (Re(conj Z₁ Z₁') + Re(conj Z₂ Z₂')) / r`. -/
lemma hasDerivAt_size (hZ₁ : HasDerivAt Z₁ (V₁ t) t) (hZ₂ : HasDerivAt Z₂ (V₂ t) t)
    (h0 : Z₁ t ≠ 0) :
    HasDerivAt (fun u => size (Z₁ u) (Z₂ u))
      (hdot (Z₁ t) (Z₂ t) (V₁ t) (V₂ t) / size (Z₁ t) (Z₂ t)) t := by
  have h := (hasDerivAt_inertia hZ₁ hZ₂).sqrt (inertia_pos (Z₂ t) h0).ne'
  have hs := (size_pos (Z₂ t) h0).ne'
  show HasDerivAt (fun u => √(inertia (Z₁ u) (Z₂ u))) _ t
  refine h.congr_deriv ?_
  symm
  unfold size at hs ⊢
  field_simp

/-- `R' = (3/2) v`: the derivative of `R = r^(3/2)` is `3/2` times the radial velocity of the
reduced state. -/
lemma hasDerivAt_bigR (hZ₁ : HasDerivAt Z₁ (V₁ t) t) (hZ₂ : HasDerivAt Z₂ (V₂ t) t)
    (h0 : Z₁ t ≠ 0) :
    HasDerivAt (fun u => bigR (Z₁ u) (Z₂ u))
      (3 / 2 * (toState (Z₁ t) (Z₂ t) (V₁ t) (V₂ t)).v) t := by
  have hs := hasDerivAt_size hZ₁ hZ₂ h0
  have h := hs.mul (hs.sqrt (size_pos (Z₂ t) h0).ne')
  show HasDerivAt (fun u => size (Z₁ u) (Z₂ u) * √(size (Z₁ u) (Z₂ u))) _ t
  refine h.congr_deriv ?_
  symm
  rw [toState_v (Z₂ t) (V₁ t) (V₂ t) h0]
  have key : ∀ ρ w h : ℝ, 0 < w → ρ = w ^ 2 →
      3 / 2 * (w * h / ρ) = h / ρ * w + ρ * (h / ρ / (2 * w)) := by
    intro ρ w h hw hρ
    subst hρ
    field_simp
    ring
  exact key _ _ _ (Real.sqrt_pos.mpr (size_pos (Z₂ t) h0))
    (Real.sq_sqrt (size_pos (Z₂ t) h0).le).symm

/-- The quotient rule for `β = R W / Z`, compared with the reduced field (an identity of rational
functions). -/
lemma beta_identity (R Z V W A v : ℂ) (hR : R ≠ 0) (hZ : Z ≠ 0) :
    (R ^ 2 * A / Z + 3 / 2 * v * (R * W / Z) - R * W / Z * (R * V / Z)) / R
      = ((3 / 2 * v * W + R * A) * Z - R * W * V) / Z ^ 2 := by
  have hZi : Z⁻¹ * Z = 1 := inv_mul_cancel₀ hZ
  rw [div_eq_div_iff hR (pow_ne_zero 2 hZ)]
  simp only [div_eq_mul_inv]
  linear_combination
    (R ^ 2 * A * Z + 3 / 2 * v * R * W * Z - R ^ 2 * W * V * (Z⁻¹ * Z + 1)) * hZi

/-- **Newton's equations in the reduced variables.** Let `Z₁, Z₂` be the Jacobi vectors of a
solution of Newton's equations for three unit masses (velocities `V₁, V₂`, accelerations given
by `jacobiForce₁`, `jacobiForce₂`), at a time `t` without collision. Then the complex
coordinates `ζ, β₁, β₂` of the reduced state have time derivative equal to the reduced field
divided by `R = r^(3/2)`. In the time `τ` with `dt = R dτ` this is the reduced equation
`s' = field s`. -/
theorem hasDerivAt_toState (hZ₁ : HasDerivAt Z₁ (V₁ t) t) (hZ₂ : HasDerivAt Z₂ (V₂ t) t)
    (hV₁ : HasDerivAt V₁ (jacobiForce₁ (Z₁ t) (Z₂ t)) t)
    (hV₂ : HasDerivAt V₂ (jacobiForce₂ (Z₁ t) (Z₂ t)) t)
    (h0 : Z₁ t ≠ 0) (hA : a0 * Z₂ t + b0 * Z₁ t ≠ 0) (hB : a0 * Z₂ t - b0 * Z₁ t ≠ 0) :
    HasDerivAt (fun u => (toState (Z₁ u) (Z₂ u) (V₁ u) (V₂ u)).ζ)
      ((toState (Z₁ t) (Z₂ t) (V₁ t) (V₂ t)).field.ζ / (bigR (Z₁ t) (Z₂ t) : ℂ)) t ∧
    HasDerivAt (fun u => (toState (Z₁ u) (Z₂ u) (V₁ u) (V₂ u)).β₁)
      ((toState (Z₁ t) (Z₂ t) (V₁ t) (V₂ t)).field.β₁ / (bigR (Z₁ t) (Z₂ t) : ℂ)) t ∧
    HasDerivAt (fun u => (toState (Z₁ u) (Z₂ u) (V₁ u) (V₂ u)).β₂)
      ((toState (Z₁ t) (Z₂ t) (V₁ t) (V₂ t)).field.β₂ / (bigR (Z₁ t) (Z₂ t) : ℂ)) t := by
  have hR0 : ((bigR (Z₁ t) (Z₂ t) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (bigR_pos (Z₂ t) h0).ne'
  have hRc : HasDerivAt (fun u => ((bigR (Z₁ u) (Z₂ u) : ℝ) : ℂ))
      (((3 / 2 * (toState (Z₁ t) (Z₂ t) (V₁ t) (V₂ t)).v : ℝ)) : ℂ) t :=
    (hasDerivAt_bigR hZ₁ hZ₂ h0).ofReal_comp
  have hζ := toState_ζ (Z₁ t) (Z₂ t) (V₁ t) (V₂ t)
  have hβ₁ := toState_β₁ (Z₁ t) (Z₂ t) (V₁ t) (V₂ t)
  have hβ₂ := toState_β₂ (Z₁ t) (Z₂ t) (V₁ t) (V₂ t)
  have hF₁ := toState_NrN_F₁ (Z₂ t) (V₁ t) (V₂ t) h0 hA hB
  have hF₂ := toState_NrN_F₂ (Z₂ t) (V₁ t) (V₂ t) h0 hA hB
  have hsq : ((bigR (Z₁ t) (Z₂ t) ^ 2 : ℝ) : ℂ) = (bigR (Z₁ t) (Z₂ t) : ℂ) ^ 2 := by push_cast; ring
  rw [hsq] at hF₁ hF₂
  refine ⟨?_, ?_, ?_⟩
  · have h := hZ₂.div hZ₁ h0
    show HasDerivAt (fun u => Z₂ u / Z₁ u) _ t
    refine h.congr_deriv ?_
    symm
    rw [State.field_ζ, hζ, hβ₁, hβ₂]
    field_simp
  · have h := (hRc.mul hV₁).div hZ₁ h0
    show HasDerivAt (fun u => ((bigR (Z₁ u) (Z₂ u) : ℝ) : ℂ) * V₁ u / Z₁ u) _ t
    refine h.congr_deriv ?_
    symm
    rw [State.field_β₁, hF₁, hβ₁]
    push_cast
    exact beta_identity _ _ _ _ _ _ hR0 h0
  · have h := (hRc.mul hV₂).div hZ₁ h0
    show HasDerivAt (fun u => ((bigR (Z₁ u) (Z₂ u) : ℝ) : ℂ) * V₂ u / Z₁ u) _ t
    refine h.congr_deriv ?_
    symm
    rw [State.field_β₂, hF₂, hβ₁, hβ₂]
    push_cast
    exact beta_identity _ _ _ _ _ _ hR0 h0

/-- `r' = v r / R`: in the time `τ` the size satisfies `r' = v r`. -/
lemma hasDerivAt_size' (hZ₁ : HasDerivAt Z₁ (V₁ t) t) (hZ₂ : HasDerivAt Z₂ (V₂ t) t)
    (h0 : Z₁ t ≠ 0) :
    HasDerivAt (fun u => size (Z₁ u) (Z₂ u))
      ((toState (Z₁ t) (Z₂ t) (V₁ t) (V₂ t)).v * size (Z₁ t) (Z₂ t) / bigR (Z₁ t) (Z₂ t)) t := by
  have h := hasDerivAt_size hZ₁ hZ₂ h0
  refine h.congr_deriv ?_
  symm
  rw [toState_v (Z₂ t) (V₁ t) (V₂ t) h0]
  have hs := (size_pos (Z₂ t) h0).ne'
  have hw := (Real.sqrt_pos.mpr (size_pos (Z₂ t) h0)).ne'
  unfold bigR
  field_simp

end calculus

/-! ## The energy relation and the angle -/

section energy

variable (Z₁ Z₂ V₁ V₂ : ℂ)

/-- The energy of the physical state: kinetic energy minus the Newtonian potential
`1/|q₃ - q₁| + 1/|q₂ - q₁| + 1/|q₂ - q₃|` in Jacobi vectors. -/
def energy : ℝ :=
  (normSq V₁ + normSq V₂) / 2
    - (b0 / ‖Z₁‖ + 1 / ‖a0 * Z₂ + b0 * Z₁‖ + 1 / ‖a0 * Z₂ - b0 * Z₁‖)

lemma State.sq_add_sq_β₁ (s : State) : s.a ^ 2 + s.b ^ 2 = normSq s.β₁ := by
  simp [State.β₁, normSq_apply]; ring

lemma State.sq_add_sq_β₂ (s : State) : s.c ^ 2 + s.d ^ 2 = normSq s.β₂ := by
  simp [State.β₂, normSq_apply]; ring

/-- An identity of rational functions behind `toState_G`. -/
lemma G_identity (σ α pA pB T₁ T₂ B0 : ℝ) (hα : α ≠ 0) (hA : pA ≠ 0) (hB : pB ≠ 0) :
    (σ ^ 3 * T₁ / α ^ 2 + σ ^ 3 * T₂ / α ^ 2) / 2 - σ ^ 3 / α ^ 3 * (B0 + α / pA + α / pB)
      = σ ^ 2 / α ^ 2 * σ * ((T₁ + T₂) / 2 - (B0 / α + 1 / pA + 1 / pB)) := by
  field_simp

variable {Z₁ Z₂}

/-- **The energy relation is the energy.** For the reduced state of a physical state,
`G = N r h` with `h` the energy. So for `h ≠ 0` the set `G = 0` of the reduced equations
corresponds to `r = 0`: it is the collision manifold. -/
theorem toState_G (h0 : Z₁ ≠ 0) (hA : a0 * Z₂ + b0 * Z₁ ≠ 0) (hB : a0 * Z₂ - b0 * Z₁ ≠ 0) :
    (toState Z₁ Z₂ V₁ V₂).G
      = (toState Z₁ Z₂ V₁ V₂).N * size Z₁ Z₂ * energy Z₁ Z₂ V₁ V₂ := by
  have hα := (abs_pos' h0).ne'
  have hpA := (norm_pos_iff.mpr hA).ne'
  have hpB := (norm_pos_iff.mpr hB).ne'
  have hβ : ∀ V : ℂ, normSq ((bigR Z₁ Z₂ : ℂ) * V / Z₁)
      = size Z₁ Z₂ ^ 3 * normSq V / ‖Z₁‖ ^ 2 := by
    intro V
    rw [map_div₀, map_mul, Complex.normSq_ofReal, ← pow_two, bigR_sq Z₂ h0, Complex.sq_norm]
  have hK : (toState Z₁ Z₂ V₁ V₂).a ^ 2 + (toState Z₁ Z₂ V₁ V₂).b ^ 2
      + (toState Z₁ Z₂ V₁ V₂).c ^ 2 + (toState Z₁ Z₂ V₁ V₂).d ^ 2
      = size Z₁ Z₂ ^ 3 * normSq V₁ / ‖Z₁‖ ^ 2 + size Z₁ Z₂ ^ 3 * normSq V₂ / ‖Z₁‖ ^ 2 := by
    rw [← hβ V₁, ← hβ V₂, ← toState_β₁ Z₁ Z₂ V₁ V₂, ← toState_β₂ Z₁ Z₂ V₁ V₂,
      ← State.sq_add_sq_β₁, ← State.sq_add_sq_β₂]
    ring
  rw [State.G, hK, toState_NrN Z₂ V₁ V₂ h0, toState_iP Z₂ V₁ V₂ h0, toState_iM Z₂ V₁ V₂ h0,
    toState_N Z₂ V₁ V₂ h0]
  exact G_identity _ _ _ _ _ _ _ hα hpA hpB

/-- `Im β₁ = R · Im(Z₁'/Z₁)`. Since `Im(Z₁'/Z₁)` is the angular velocity of the vector `Z₁`,
the angle `ψ = arg Z₁` satisfies `ψ' = Im β₁` in the time `τ`: this is the equation for `ψ` in
`IsConnecting`. -/
lemma toState_b : (toState Z₁ Z₂ V₁ V₂).b = bigR Z₁ Z₂ * (V₁ / Z₁).im := by
  show ((bigR Z₁ Z₂ : ℂ) * V₁ / Z₁).im = bigR Z₁ Z₂ * (V₁ / Z₁).im
  rw [mul_div_assoc, Complex.im_ofReal_mul]

end energy

end

end CollinearScattering.Reduced
