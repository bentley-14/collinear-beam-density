import CollinearScattering.LagrangeEjection
import CollinearScattering.RestPointsC1

/-!
# Shape clustering: algebra of the reduced state, bands, derivatives, continuity

* `Tperp` (tangential kinetic energy `rate - G/N`), `Ut` (normalized potential
  `√N (b0 + P^(-1/2) + M^(-1/2))`), `fxdot`, `fydot` (derivatives of `ζ'` along the field),
  `Hr`, `Hi` (the shape force `N^(3/2) (F₂ - ζ F₁)`).
* Identities: `Ut_eq`, `betaSq_eq`, `Tperp_eq`, `fxdot_eq`,
  `fydot_eq`.
* Band inequalities: `N_deriv_sq_le`, `P_deriv_sq_le`, `M_deriv_sq_le`,
  `one_le_Tperp_of_N`, `one_le_Tperp_of_P`, `one_le_Tperp_of_M`, `Ut_le`.
* Derivatives along a solution `y' = fieldVec y` of `N`, `P`, `M`, `field.x`, `field.y`, `v`,
  `G/N`.
* Continuity of `Tperp` (everywhere), of `fieldVec`, `fxdot`, `fydot`, `Hr`, `Hi` on regular
  states, and of the gauge `Hsq` on regular shapes.
* The compact sets `Kset` (states) and `Kzeta` (shapes).
-/

namespace CollinearScattering.Clustering

open Set Filter Topology
open CollinearScattering.Reduced

noncomputable section

/-! ## Definitions -/

/-- The tangential kinetic energy (rotation plus shape): `rate - G/N`. -/
def Tperp (s : State) : ℝ := LagrangeEjection.rate s - s.G / s.N

/-- The normalized potential `√N (b0 + P^(-1/2) + M^(-1/2))`. -/
def Ut (s : State) : ℝ := s.rN * (b0 + s.iP + s.iM)

/-- Derivative of `field.x = c - (x a - y b)` along the field. -/
def fxdot (s : State) : ℝ :=
  s.field.c - (s.field.x * s.a + s.x * s.field.a - s.field.y * s.b - s.y * s.field.b)

/-- Derivative of `field.y = d - (x b + y a)` along the field. -/
def fydot (s : State) : ℝ :=
  s.field.d - (s.field.x * s.b + s.x * s.field.b + s.field.y * s.a + s.y * s.field.a)

/-- Real part of the shape force `H = N^(3/2) (F₂ - ζ F₁)`. -/
def Hr (s : State) : ℝ := s.N * s.rN * (s.F2r - (s.x * s.F1r - s.y * s.F1i))

/-- Imaginary part of the shape force `H = N^(3/2) (F₂ - ζ F₁)`. -/
def Hi (s : State) : ℝ := s.N * s.rN * (s.F2i - (s.x * s.F1i + s.y * s.F1r))

/-! ## Identities -/

lemma Tperp_eq_Ut (s : State) : Tperp s = Ut s + s.G / s.N - s.v ^ 2 / 2 := by
  simp only [Tperp, Ut, LagrangeEjection.rate]; ring

lemma rate_eq_Tperp (s : State) : LagrangeEjection.rate s = s.G / s.N + Tperp s := by
  simp only [Tperp]; ring

lemma Ut_eq (s : State) : Ut s = Tperp s - s.G / s.N + s.v ^ 2 / 2 := by
  simp only [Ut, Tperp, LagrangeEjection.rate]; ring

lemma betaSq_eq (s : State) :
    s.a ^ 2 + s.b ^ 2 + s.c ^ 2 + s.d ^ 2 = 2 * s.G + 2 * s.N * Ut s := by
  simp only [State.G, Ut]; ring

lemma Tperp_eq (s : State) :
    Tperp s = s.ell ^ 2 / 2 + (s.field.x ^ 2 + s.field.y ^ 2) / (2 * s.N ^ 2) := by
  rw [Tperp, LagrangeEjection.rate_eq]; ring

lemma fxdot_eq (s : State) :
    fxdot s = Hr s + (3 / 2 * s.v - 2 * s.a) * s.field.x + 2 * s.b * s.field.y := by
  simp only [fxdot, Hr, State.field]; ring

lemma fydot_eq (s : State) :
    fydot s = Hi s + (3 / 2 * s.v - 2 * s.a) * s.field.y - 2 * s.b * s.field.x := by
  simp only [fydot, Hi, State.field]; ring

/-- `Hr` and `Hi` depend only on the shape `ζ = x + i y`. -/
lemma Hr_shape (s : State) : Hr s = Hr ⟨s.x, s.y, 0, 0, 0, 0⟩ := rfl

lemma Hi_shape (s : State) : Hi s = Hi ⟨s.x, s.y, 0, 0, 0, 0⟩ := rfl

/-! ## Inequalities -/

lemma Tperp_nonneg (s : State) : 0 ≤ Tperp s := by
  rw [Tperp_eq]; have := s.N_pos; positivity

lemma ell_sq_le (s : State) : s.ell ^ 2 ≤ 2 * Tperp s := by
  rw [Tperp_eq]
  have : 0 ≤ (s.field.x ^ 2 + s.field.y ^ 2) / (2 * s.N ^ 2) := by have := s.N_pos; positivity
  linarith

lemma fsq_le (s : State) : s.field.x ^ 2 + s.field.y ^ 2 ≤ 2 * s.N ^ 2 * Tperp s := by
  have hN := s.N_pos
  rw [Tperp_eq]
  have h1 : 0 ≤ s.ell ^ 2 / 2 := by positivity
  have h2 : (s.field.x ^ 2 + s.field.y ^ 2) / (2 * s.N ^ 2) * (2 * s.N ^ 2)
      = s.field.x ^ 2 + s.field.y ^ 2 := by field_simp
  nlinarith [sq_nonneg s.N]

lemma N_deriv_sq_le (s : State) :
    (2 * s.x * s.field.x + 2 * s.y * s.field.y) ^ 2 ≤ 8 * s.N ^ 3 * Tperp s := by
  have hN := s.N_pos
  have hcs : (s.x * s.field.x + s.y * s.field.y) ^ 2
      ≤ (s.x ^ 2 + s.y ^ 2) * (s.field.x ^ 2 + s.field.y ^ 2) := by
    nlinarith [sq_nonneg (s.x * s.field.y - s.y * s.field.x)]
  have hxy : s.x ^ 2 + s.y ^ 2 ≤ s.N := by simp only [State.N]; linarith
  have hf := fsq_le s
  have h0 : 0 ≤ s.field.x ^ 2 + s.field.y ^ 2 := by positivity
  calc (2 * s.x * s.field.x + 2 * s.y * s.field.y) ^ 2
      = 4 * (s.x * s.field.x + s.y * s.field.y) ^ 2 := by ring
    _ ≤ 4 * (s.N * (s.field.x ^ 2 + s.field.y ^ 2)) := by nlinarith
    _ ≤ 4 * (s.N * (2 * s.N ^ 2 * Tperp s)) := by gcongr
    _ = 8 * s.N ^ 3 * Tperp s := by ring

lemma P_deriv_sq_le (s : State) :
    (2 * (a0 * s.x + b0) * (a0 * s.field.x) + 2 * (a0 * s.y) * (a0 * s.field.y)) ^ 2
      ≤ 8 * a0 ^ 2 * s.P * s.N ^ 2 * Tperp s := by
  have hcs : ((a0 * s.x + b0) * s.field.x + (a0 * s.y) * s.field.y) ^ 2
      ≤ s.P * (s.field.x ^ 2 + s.field.y ^ 2) := by
    simp only [State.P]
    nlinarith [sq_nonneg ((a0 * s.x + b0) * s.field.y - a0 * s.y * s.field.x)]
  have hP : 0 ≤ s.P := by simp only [State.P]; positivity
  have hf := fsq_le s
  calc (2 * (a0 * s.x + b0) * (a0 * s.field.x) + 2 * (a0 * s.y) * (a0 * s.field.y)) ^ 2
      = 4 * a0 ^ 2 * ((a0 * s.x + b0) * s.field.x + (a0 * s.y) * s.field.y) ^ 2 := by ring
    _ ≤ 4 * a0 ^ 2 * (s.P * (s.field.x ^ 2 + s.field.y ^ 2)) := by gcongr
    _ ≤ 4 * a0 ^ 2 * (s.P * (2 * s.N ^ 2 * Tperp s)) := by gcongr
    _ = 8 * a0 ^ 2 * s.P * s.N ^ 2 * Tperp s := by ring

lemma M_deriv_sq_le (s : State) :
    (2 * (a0 * s.x - b0) * (a0 * s.field.x) + 2 * (a0 * s.y) * (a0 * s.field.y)) ^ 2
      ≤ 8 * a0 ^ 2 * s.M * s.N ^ 2 * Tperp s := by
  have hcs : ((a0 * s.x - b0) * s.field.x + (a0 * s.y) * s.field.y) ^ 2
      ≤ s.M * (s.field.x ^ 2 + s.field.y ^ 2) := by
    simp only [State.M]
    nlinarith [sq_nonneg ((a0 * s.x - b0) * s.field.y - a0 * s.y * s.field.x)]
  have hM : 0 ≤ s.M := by simp only [State.M]; positivity
  have hf := fsq_le s
  calc (2 * (a0 * s.x - b0) * (a0 * s.field.x) + 2 * (a0 * s.y) * (a0 * s.field.y)) ^ 2
      = 4 * a0 ^ 2 * ((a0 * s.x - b0) * s.field.x + (a0 * s.y) * s.field.y) ^ 2 := by ring
    _ ≤ 4 * a0 ^ 2 * (s.M * (s.field.x ^ 2 + s.field.y ^ 2)) := by gcongr
    _ ≤ 4 * a0 ^ 2 * (s.M * (2 * s.N ^ 2 * Tperp s)) := by gcongr
    _ = 8 * a0 ^ 2 * s.M * s.N ^ 2 * Tperp s := by ring

/-- From a square bound and `T ≥ 1`: `x² ≤ c T`, `0 ≤ c`, `1 ≤ T` give `|x| ≤ (c + 1) T`. -/
lemma abs_le_of_sq_le {x c T : ℝ} (hc : 0 ≤ c) (hT : 1 ≤ T) (h : x ^ 2 ≤ c * T) :
    |x| ≤ (c + 1) * T := by
  have hT0 : 0 ≤ T := by linarith
  have h1 : x ^ 2 ≤ ((c + 1) * T) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hT hc]
  have h2 : 0 ≤ (c + 1) * T := by positivity
  calc |x| = √(x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
    _ ≤ √(((c + 1) * T) ^ 2) := Real.sqrt_le_sqrt h1
    _ = (c + 1) * T := Real.sqrt_sq h2

lemma iP_nonneg (s : State) : 0 ≤ s.iP := inv_nonneg.mpr (Real.sqrt_nonneg _)

lemma iM_nonneg (s : State) : 0 ≤ s.iM := inv_nonneg.mpr (Real.sqrt_nonneg _)

lemma one_le_rN (s : State) : 1 ≤ s.rN := by
  rw [State.rN]; apply Real.le_sqrt_of_sq_le
  simp only [State.N]; nlinarith [sq_nonneg s.x, sq_nonneg s.y]

lemma Ut_nonneg (s : State) : 0 ≤ Ut s := by
  have := iP_nonneg s; have := iM_nonneg s; have := b0_pos; have := s.rN_pos
  simp only [Ut]; positivity

lemma Ut_ge (s : State) : b0 * s.rN ≤ Ut s := by
  have h1 := iP_nonneg s
  have h2 := iM_nonneg s
  simp only [Ut]; nlinarith [s.rN_pos]

lemma Ut_ge_iP (s : State) : s.iP ≤ Ut s := by
  have h1 := iP_nonneg s; have h2 := iM_nonneg s; have hb := b0_pos; have hr := one_le_rN s
  simp only [Ut]; nlinarith

lemma Ut_ge_iM (s : State) : s.iM ≤ Ut s := by
  have h1 := iP_nonneg s; have h2 := iM_nonneg s; have hb := b0_pos; have hr := one_le_rN s
  simp only [Ut]; nlinarith

/-- `Tperp ≥ Ut - g - V²/2` under the bounds `|v| ≤ V`, `|G/N| ≤ g`. -/
lemma Tperp_ge (s : State) {V g : ℝ} (hv : |s.v| ≤ V) (hg : |s.G / s.N| ≤ g) :
    Ut s - g - V ^ 2 / 2 ≤ Tperp s := by
  have hV : s.v ^ 2 ≤ V ^ 2 := by
    have := sq_abs s.v; nlinarith [abs_nonneg s.v]
  have hg' : -g ≤ s.G / s.N := by have := neg_abs_le (s.G / s.N); linarith
  rw [Tperp_eq_Ut]; linarith

lemma one_le_Tperp_of_N (s : State) {V g : ℝ} (hv : |s.v| ≤ V) (hg : |s.G / s.N| ≤ g)
    (hN : ((1 + g + V ^ 2 / 2) / b0) ^ 2 ≤ s.N) : 1 ≤ Tperp s := by
  have hb := b0_pos
  have hr : (1 + g + V ^ 2 / 2) / b0 ≤ s.rN := by
    rw [State.rN]; exact Real.le_sqrt_of_sq_le hN
  have hr' : 1 + g + V ^ 2 / 2 ≤ b0 * s.rN := by
    rw [div_le_iff₀ hb] at hr; linarith
  have := Ut_ge s
  have := Tperp_ge s hv hg
  linarith

/-- If `0 < P ≤ K⁻²` with `K > 0` then `K ≤ iP`. -/
lemma le_inv_sqrt_of_le {P K : ℝ} (hP : 0 < P) (hK : 0 < K) (h : P ≤ (K ^ 2)⁻¹) :
    K ≤ (√P)⁻¹ := by
  have h1 : √P ≤ K⁻¹ := by
    calc √P ≤ √((K ^ 2)⁻¹) := Real.sqrt_le_sqrt h
      _ = K⁻¹ := by rw [← inv_pow, Real.sqrt_sq (inv_nonneg.mpr hK.le)]
  have h2 : 0 < √P := Real.sqrt_pos.mpr hP
  calc K = (K⁻¹)⁻¹ := (inv_inv K).symm
    _ ≤ (√P)⁻¹ := inv_anti₀ h2 h1

lemma one_le_Tperp_of_P (s : State) (hs : s.Regular) {V g : ℝ} (hv : |s.v| ≤ V)
    (hg : |s.G / s.N| ≤ g) (hP : s.P ≤ ((1 + g + V ^ 2 / 2) ^ 2)⁻¹) : 1 ≤ Tperp s := by
  have hg0 : 0 ≤ g := le_trans (abs_nonneg _) hg
  have hK : 0 < 1 + g + V ^ 2 / 2 := by positivity
  have h1 : 1 + g + V ^ 2 / 2 ≤ s.iP := le_inv_sqrt_of_le hs.1 hK hP
  have := Ut_ge_iP s
  have := Tperp_ge s hv hg
  linarith

lemma one_le_Tperp_of_M (s : State) (hs : s.Regular) {V g : ℝ} (hv : |s.v| ≤ V)
    (hg : |s.G / s.N| ≤ g) (hM : s.M ≤ ((1 + g + V ^ 2 / 2) ^ 2)⁻¹) : 1 ≤ Tperp s := by
  have hg0 : 0 ≤ g := le_trans (abs_nonneg _) hg
  have hK : 0 < 1 + g + V ^ 2 / 2 := by positivity
  have h1 : 1 + g + V ^ 2 / 2 ≤ s.iM := le_inv_sqrt_of_le hs.2 hK hM
  have := Ut_ge_iM s
  have := Tperp_ge s hv hg
  linarith

/-- Upper bound of the normalized potential from bounds on `N`, `P`, `M`. -/
lemma Ut_le (s : State) {n δ : ℝ} (hδ : 0 < δ) (hN : s.N ≤ n) (hP : δ ≤ s.P) (hM : δ ≤ s.M) :
    Ut s ≤ √n * (b0 + 2 * (√δ)⁻¹) := by
  have hsδ : 0 < √δ := Real.sqrt_pos.mpr hδ
  have h1 : s.iP ≤ (√δ)⁻¹ := inv_anti₀ hsδ (Real.sqrt_le_sqrt hP)
  have h2 : s.iM ≤ (√δ)⁻¹ := inv_anti₀ hsδ (Real.sqrt_le_sqrt hM)
  have h3 : s.rN ≤ √n := Real.sqrt_le_sqrt hN
  have h4 : 0 ≤ b0 + s.iP + s.iM := by
    have := iP_nonneg s; have := iM_nonneg s; have := b0_pos; positivity
  simp only [Ut]
  calc s.rN * (b0 + s.iP + s.iM) ≤ √n * (b0 + s.iP + s.iM) :=
        mul_le_mul_of_nonneg_right h3 h4
    _ ≤ √n * (b0 + 2 * (√δ)⁻¹) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _); linarith

/-! ## Derivatives along a solution of `y' = fieldVec y` -/

section deriv

variable {y : ℝ → Fin 6 → ℝ} {τ : ℝ}

/-- A vector solution at `τ`, regular there, moves along the field with speed factor `1`. -/
lemma flowAt_vec (hy : HasDerivAt y (fieldVec (y τ)) τ) (hreg : (State.ofVec (y τ)).Regular) :
    LagrangeEjection.FlowAt (fun u => State.ofVec (y u)) 1 τ := by
  have h := hasDerivAt_pi.mp hy
  refine ⟨hreg, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [one_mul]
  exacts [h 0, h 1, h 2, h 3, h 4, h 5]

lemma hasDerivAt_N_vec (hy : HasDerivAt y (fieldVec (y τ)) τ) :
    HasDerivAt (fun u => (State.ofVec (y u)).N)
      (2 * (State.ofVec (y τ)).x * (State.ofVec (y τ)).field.x
        + 2 * (State.ofVec (y τ)).y * (State.ofVec (y τ)).field.y) τ :=
  hasDerivAt_N_of_components (q := fun u => State.ofVec (y u))
    ((hasDerivAt_pi.mp hy) 0) ((hasDerivAt_pi.mp hy) 1)

lemma hasDerivAt_P_vec (hy : HasDerivAt y (fieldVec (y τ)) τ) :
    HasDerivAt (fun u => (State.ofVec (y u)).P)
      (2 * (a0 * (State.ofVec (y τ)).x + b0) * (a0 * (State.ofVec (y τ)).field.x)
        + 2 * (a0 * (State.ofVec (y τ)).y) * (a0 * (State.ofVec (y τ)).field.y)) τ := by
  have hx : HasDerivAt (fun u => (State.ofVec (y u)).x) (State.ofVec (y τ)).field.x τ :=
    (hasDerivAt_pi.mp hy) 0
  have hy' : HasDerivAt (fun u => (State.ofVec (y u)).y) (State.ofVec (y τ)).field.y τ :=
    (hasDerivAt_pi.mp hy) 1
  have h := (((hx.const_mul a0).add_const b0).pow 2).add ((hy'.const_mul a0).pow 2)
  show HasDerivAt (fun u => (a0 * (State.ofVec (y u)).x + b0) ^ 2
    + (a0 * (State.ofVec (y u)).y) ^ 2) _ τ
  convert h using 1
  all_goals try rfl
  norm_num

lemma hasDerivAt_M_vec (hy : HasDerivAt y (fieldVec (y τ)) τ) :
    HasDerivAt (fun u => (State.ofVec (y u)).M)
      (2 * (a0 * (State.ofVec (y τ)).x - b0) * (a0 * (State.ofVec (y τ)).field.x)
        + 2 * (a0 * (State.ofVec (y τ)).y) * (a0 * (State.ofVec (y τ)).field.y)) τ := by
  have hx : HasDerivAt (fun u => (State.ofVec (y u)).x) (State.ofVec (y τ)).field.x τ :=
    (hasDerivAt_pi.mp hy) 0
  have hy' : HasDerivAt (fun u => (State.ofVec (y u)).y) (State.ofVec (y τ)).field.y τ :=
    (hasDerivAt_pi.mp hy) 1
  have h := (((hx.const_mul a0).sub_const b0).pow 2).add ((hy'.const_mul a0).pow 2)
  show HasDerivAt (fun u => (a0 * (State.ofVec (y u)).x - b0) ^ 2
    + (a0 * (State.ofVec (y u)).y) ^ 2) _ τ
  convert h using 1
  all_goals try rfl
  norm_num

lemma hasDerivAt_fx_vec (hy : HasDerivAt y (fieldVec (y τ)) τ) :
    HasDerivAt (fun u => (State.ofVec (y u)).field.x) (fxdot (State.ofVec (y τ))) τ := by
  have h := hasDerivAt_pi.mp hy
  have hx : HasDerivAt (fun u => (State.ofVec (y u)).x) (State.ofVec (y τ)).field.x τ := h 0
  have hy' : HasDerivAt (fun u => (State.ofVec (y u)).y) (State.ofVec (y τ)).field.y τ := h 1
  have ha : HasDerivAt (fun u => (State.ofVec (y u)).a) (State.ofVec (y τ)).field.a τ := h 2
  have hb : HasDerivAt (fun u => (State.ofVec (y u)).b) (State.ofVec (y τ)).field.b τ := h 3
  have hc : HasDerivAt (fun u => (State.ofVec (y u)).c) (State.ofVec (y τ)).field.c τ := h 4
  have h1 := hc.sub ((hx.mul ha).sub (hy'.mul hb))
  show HasDerivAt (fun u => (State.ofVec (y u)).c - ((State.ofVec (y u)).x * (State.ofVec (y u)).a
    - (State.ofVec (y u)).y * (State.ofVec (y u)).b)) _ τ
  convert h1 using 1
  all_goals try rfl
  simp only [fxdot]; ring

lemma hasDerivAt_fy_vec (hy : HasDerivAt y (fieldVec (y τ)) τ) :
    HasDerivAt (fun u => (State.ofVec (y u)).field.y) (fydot (State.ofVec (y τ))) τ := by
  have h := hasDerivAt_pi.mp hy
  have hx : HasDerivAt (fun u => (State.ofVec (y u)).x) (State.ofVec (y τ)).field.x τ := h 0
  have hy' : HasDerivAt (fun u => (State.ofVec (y u)).y) (State.ofVec (y τ)).field.y τ := h 1
  have ha : HasDerivAt (fun u => (State.ofVec (y u)).a) (State.ofVec (y τ)).field.a τ := h 2
  have hb : HasDerivAt (fun u => (State.ofVec (y u)).b) (State.ofVec (y τ)).field.b τ := h 3
  have hd : HasDerivAt (fun u => (State.ofVec (y u)).d) (State.ofVec (y τ)).field.d τ := h 5
  have h1 := hd.sub ((hx.mul hb).add (hy'.mul ha))
  show HasDerivAt (fun u => (State.ofVec (y u)).d - ((State.ofVec (y u)).x * (State.ofVec (y u)).b
    + (State.ofVec (y u)).y * (State.ofVec (y u)).a)) _ τ
  convert h1 using 1
  all_goals try rfl
  simp only [fydot]; ring

lemma hasDerivAt_v_vec (hy : HasDerivAt y (fieldVec (y τ)) τ)
    (hreg : (State.ofVec (y τ)).Regular) :
    HasDerivAt (fun u => (State.ofVec (y u)).v) (LagrangeEjection.rate (State.ofVec (y τ))) τ :=
  ((flowAt_vec hy hreg).hasDerivAt_v).congr_deriv (one_mul _)

lemma hasDerivAt_GN_vec (hy : HasDerivAt y (fieldVec (y τ)) τ)
    (hreg : (State.ofVec (y τ)).Regular) :
    HasDerivAt (fun u => (State.ofVec (y u)).G / (State.ofVec (y u)).N)
      ((State.ofVec (y τ)).v * ((State.ofVec (y τ)).G / (State.ofVec (y τ)).N)) τ :=
  ((flowAt_vec hy hreg).hasDerivAt_g).congr_deriv (one_mul _)

end deriv

/-! ## Continuity -/

/-- The regular states, as a subset of `ℝ⁶`. -/
def RegSet : Set (Fin 6 → ℝ) := {w | (State.ofVec w).Regular}

lemma continuous_N : Continuous fun w : Fin 6 → ℝ => (State.ofVec w).N := by
  show Continuous fun w : Fin 6 → ℝ => 1 + w 0 ^ 2 + w 1 ^ 2
  fun_prop

lemma continuous_P : Continuous fun w : Fin 6 → ℝ => (State.ofVec w).P := by
  show Continuous fun w : Fin 6 → ℝ => (a0 * w 0 + b0) ^ 2 + (a0 * w 1) ^ 2
  fun_prop

lemma continuous_M : Continuous fun w : Fin 6 → ℝ => (State.ofVec w).M := by
  show Continuous fun w : Fin 6 → ℝ => (a0 * w 0 - b0) ^ 2 + (a0 * w 1) ^ 2
  fun_prop

lemma continuous_v : Continuous fun w : Fin 6 → ℝ => (State.ofVec w).v := by
  show Continuous fun w : Fin 6 → ℝ => (w 2 + w 0 * w 4 + w 1 * w 5) / (State.ofVec w).N
  exact Continuous.div (by fun_prop) continuous_N (fun w => (State.N_pos _).ne')

lemma continuous_ell : Continuous fun w : Fin 6 → ℝ => (State.ofVec w).ell := by
  show Continuous fun w : Fin 6 → ℝ => (w 3 + w 0 * w 5 - w 1 * w 4) / (State.ofVec w).N
  exact Continuous.div (by fun_prop) continuous_N (fun w => (State.N_pos _).ne')

lemma continuous_field_x : Continuous fun w : Fin 6 → ℝ => (State.ofVec w).field.x := by
  show Continuous fun w : Fin 6 → ℝ => w 4 - (w 0 * w 2 - w 1 * w 3)
  fun_prop

lemma continuous_field_y : Continuous fun w : Fin 6 → ℝ => (State.ofVec w).field.y := by
  show Continuous fun w : Fin 6 → ℝ => w 5 - (w 0 * w 3 + w 1 * w 2)
  fun_prop

/-- `Tperp` is continuous on all of `ℝ⁶` (by `Tperp_eq`, no `P^(-1/2)` appears). -/
lemma continuous_Tperp : Continuous fun w : Fin 6 → ℝ => Tperp (State.ofVec w) := by
  have e : (fun w : Fin 6 → ℝ => Tperp (State.ofVec w)) = fun w => (State.ofVec w).ell ^ 2 / 2
      + ((State.ofVec w).field.x ^ 2 + (State.ofVec w).field.y ^ 2)
        / (2 * (State.ofVec w).N ^ 2) := by
    funext w; exact Tperp_eq _
  rw [e]
  refine (continuous_ell.pow 2).div_const 2 |>.add ?_
  exact Continuous.div ((continuous_field_x.pow 2).add (continuous_field_y.pow 2))
    (continuous_const.mul (continuous_N.pow 2))
    (fun w => by have := (State.ofVec w).N_pos; positivity)

lemma continuousOn_Tperp (S : Set (Fin 6 → ℝ)) :
    ContinuousOn (fun w : Fin 6 → ℝ => Tperp (State.ofVec w)) S :=
  continuous_Tperp.continuousOn

lemma continuousAt_fieldVec {w : Fin 6 → ℝ} (h : (State.ofVec w).Regular) :
    ContinuousAt fieldVec w :=
  (contDiffAt_fieldVec h).continuousAt

lemma continuousOn_fieldVec : ContinuousOn fieldVec RegSet :=
  fun _ hw => (continuousAt_fieldVec hw).continuousWithinAt

lemma continuousAt_fieldVec_apply {w : Fin 6 → ℝ} (h : (State.ofVec w).Regular) (i : Fin 6) :
    ContinuousAt (fun u => fieldVec u i) w :=
  ((continuous_apply i).continuousAt).comp (continuousAt_fieldVec h)

lemma continuousAt_fxdot {w : Fin 6 → ℝ} (h : (State.ofVec w).Regular) :
    ContinuousAt (fun u => fxdot (State.ofVec u)) w := by
  have f := continuousAt_fieldVec_apply h
  have c : ∀ i : Fin 6, ContinuousAt (fun u : Fin 6 → ℝ => u i) w :=
    fun i => (continuous_apply i).continuousAt
  show ContinuousAt (fun u => fieldVec u 4 - (fieldVec u 0 * u 2 + u 0 * fieldVec u 2
    - fieldVec u 1 * u 3 - u 1 * fieldVec u 3)) w
  exact (f 4).sub (((((f 0).mul (c 2)).add ((c 0).mul (f 2))).sub ((f 1).mul (c 3))).sub
    ((c 1).mul (f 3)))

lemma continuousAt_fydot {w : Fin 6 → ℝ} (h : (State.ofVec w).Regular) :
    ContinuousAt (fun u => fydot (State.ofVec u)) w := by
  have f := continuousAt_fieldVec_apply h
  have c : ∀ i : Fin 6, ContinuousAt (fun u : Fin 6 → ℝ => u i) w :=
    fun i => (continuous_apply i).continuousAt
  show ContinuousAt (fun u => fieldVec u 5 - (fieldVec u 0 * u 3 + u 0 * fieldVec u 3
    + fieldVec u 1 * u 2 + u 1 * fieldVec u 2)) w
  exact (f 5).sub (((((f 0).mul (c 3)).add ((c 0).mul (f 3))).add ((f 1).mul (c 2))).add
    ((c 1).mul (f 2)))

lemma continuousAt_Hr {w : Fin 6 → ℝ} (h : (State.ofVec w).Regular) :
    ContinuousAt (fun u => Hr (State.ofVec u)) w := by
  have e : (fun u => Hr (State.ofVec u)) = fun u => fxdot (State.ofVec u)
      - (3 / 2 * (State.ofVec u).v - 2 * u 2) * (State.ofVec u).field.x
      - 2 * u 3 * (State.ofVec u).field.y := by
    funext u; rw [fxdot_eq]; simp only [State.ofVec]; ring
  rw [e]
  have c : ∀ i : Fin 6, ContinuousAt (fun u : Fin 6 → ℝ => u i) w :=
    fun i => (continuous_apply i).continuousAt
  exact ((continuousAt_fxdot h).sub ((((continuousAt_const.mul continuous_v.continuousAt).sub
    (continuousAt_const.mul (c 2))).mul continuous_field_x.continuousAt))).sub
    ((continuousAt_const.mul (c 3)).mul continuous_field_y.continuousAt)

lemma continuousAt_Hi {w : Fin 6 → ℝ} (h : (State.ofVec w).Regular) :
    ContinuousAt (fun u => Hi (State.ofVec u)) w := by
  have e : (fun u => Hi (State.ofVec u)) = fun u => fydot (State.ofVec u)
      - (3 / 2 * (State.ofVec u).v - 2 * u 2) * (State.ofVec u).field.y
      + 2 * u 3 * (State.ofVec u).field.x := by
    funext u; rw [fydot_eq]; simp only [State.ofVec]; ring
  rw [e]
  have c : ∀ i : Fin 6, ContinuousAt (fun u : Fin 6 → ℝ => u i) w :=
    fun i => (continuous_apply i).continuousAt
  exact ((continuousAt_fydot h).sub ((((continuousAt_const.mul continuous_v.continuousAt).sub
    (continuousAt_const.mul (c 2))).mul continuous_field_y.continuousAt))).add
    ((continuousAt_const.mul (c 3)).mul continuous_field_x.continuousAt)

lemma continuousOn_fxdot : ContinuousOn (fun u => fxdot (State.ofVec u)) RegSet :=
  fun _ hw => (continuousAt_fxdot hw).continuousWithinAt

lemma continuousOn_fydot : ContinuousOn (fun u => fydot (State.ofVec u)) RegSet :=
  fun _ hw => (continuousAt_fydot hw).continuousWithinAt

lemma continuousOn_Hr : ContinuousOn (fun u => Hr (State.ofVec u)) RegSet :=
  fun _ hw => (continuousAt_Hr hw).continuousWithinAt

lemma continuousOn_Hi : ContinuousOn (fun u => Hi (State.ofVec u)) RegSet :=
  fun _ hw => (continuousAt_Hi hw).continuousWithinAt

/-! ## The compact set of states -/

/-- `K = {N ≤ n, δ ≤ P, δ ≤ M, |β|² ≤ B}`. -/
def Kset (n δ B : ℝ) : Set (Fin 6 → ℝ) :=
  {w | (State.ofVec w).N ≤ n ∧ δ ≤ (State.ofVec w).P ∧ δ ≤ (State.ofVec w).M ∧
    w 2 ^ 2 + w 3 ^ 2 + w 4 ^ 2 + w 5 ^ 2 ≤ B}

/-- The bound `Bβ = 2 n g + 2 n √n (b0 + 2 δ^(-1/2))` for `|β|²`. -/
def Bbeta (n δ g : ℝ) : ℝ := 2 * n * g + 2 * n * (√n * (b0 + 2 * (√δ)⁻¹))

lemma isClosed_Kset (n δ B : ℝ) : IsClosed (Kset n δ B) := by
  have hβ : Continuous fun w : Fin 6 → ℝ => w 2 ^ 2 + w 3 ^ 2 + w 4 ^ 2 + w 5 ^ 2 := by fun_prop
  exact (isClosed_le continuous_N continuous_const).inter
    ((isClosed_le continuous_const continuous_P).inter
      ((isClosed_le continuous_const continuous_M).inter (isClosed_le hβ continuous_const)))

lemma abs_le_sq_add_one (t : ℝ) : |t| ≤ t ^ 2 + 1 := by
  nlinarith [sq_abs t, sq_nonneg (|t| - 1), abs_nonneg t]

lemma isBounded_Kset (n δ B : ℝ) : Bornology.IsBounded (Kset n δ B) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨|n| + |B| + 1, fun w hw => ?_⟩
  obtain ⟨hN, -, -, hβ⟩ := hw
  simp only [State.N, State.ofVec] at hN
  rw [Metric.mem_closedBall, dist_zero_right]
  have hC : 0 ≤ |n| + |B| + 1 := by positivity
  refine (pi_norm_le_iff_of_nonneg hC).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  have hn := le_abs_self n
  have hB := le_abs_self B
  have s0 := sq_nonneg (w 0); have s1 := sq_nonneg (w 1); have s2 := sq_nonneg (w 2)
  have s3 := sq_nonneg (w 3); have s4 := sq_nonneg (w 4); have s5 := sq_nonneg (w 5)
  have hB0 := abs_nonneg B; have hn0 := abs_nonneg n
  fin_cases i
  · have := abs_le_sq_add_one (w 0); simp only [Fin.zero_eta]; linarith
  · have := abs_le_sq_add_one (w 1); simp only [Fin.mk_one]; linarith
  · have := abs_le_sq_add_one (w 2); simp only [Fin.reduceFinMk]; linarith
  · have := abs_le_sq_add_one (w 3); simp only [Fin.reduceFinMk]; linarith
  · have := abs_le_sq_add_one (w 4); simp only [Fin.reduceFinMk]; linarith
  · have := abs_le_sq_add_one (w 5); simp only [Fin.reduceFinMk]; linarith

lemma isCompact_Kset (n δ B : ℝ) : IsCompact (Kset n δ B) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_Kset n δ B) (isBounded_Kset n δ B)

lemma regular_of_mem_Kset {n δ B : ℝ} (hδ : 0 < δ) {w : Fin 6 → ℝ} (hw : w ∈ Kset n δ B) :
    (State.ofVec w).Regular :=
  ⟨lt_of_lt_of_le hδ hw.2.1, lt_of_lt_of_le hδ hw.2.2.1⟩

lemma Kset_subset_RegSet {n δ B : ℝ} (hδ : 0 < δ) : Kset n δ B ⊆ RegSet :=
  fun _ hw => regular_of_mem_Kset hδ hw

lemma mem_Kset_of_bounds {n δ g : ℝ} {w : Fin 6 → ℝ} (hδ : 0 < δ)
    (hN : (State.ofVec w).N ≤ n) (hP : δ ≤ (State.ofVec w).P) (hM : δ ≤ (State.ofVec w).M)
    (hg : |(State.ofVec w).G / (State.ofVec w).N| ≤ g) :
    w ∈ Kset n δ (Bbeta n δ g) := by
  refine ⟨hN, hP, hM, ?_⟩
  set s := State.ofVec w with hs
  have hNpos := s.N_pos
  have e := betaSq_eq s
  have hβ : w 2 ^ 2 + w 3 ^ 2 + w 4 ^ 2 + w 5 ^ 2 = s.a ^ 2 + s.b ^ 2 + s.c ^ 2 + s.d ^ 2 := rfl
  have hU := Ut_le s hδ hN hP hM
  have hU0 := Ut_nonneg s
  have hg0 : 0 ≤ g := le_trans (abs_nonneg _) hg
  have hG : s.G ≤ n * g := by
    have h1 : s.G / s.N ≤ g := le_trans (le_abs_self _) hg
    have h2 : s.G ≤ s.N * g := by rwa [div_le_iff₀ hNpos, mul_comm] at h1
    nlinarith
  have hNU : s.N * Ut s ≤ n * (√n * (b0 + 2 * (√δ)⁻¹)) := by
    have hn0 : 0 ≤ n := le_trans hNpos.le hN
    calc s.N * Ut s ≤ n * Ut s := mul_le_mul_of_nonneg_right hN hU0
      _ ≤ n * (√n * (b0 + 2 * (√δ)⁻¹)) := mul_le_mul_of_nonneg_left hU hn0
  rw [hβ, e, Bbeta]
  linarith

/-! ## Shapes: the compact set `Kζ` and the gauge `Hsq` -/

/-- The state with shape `z` and zero velocities. -/
def zstate (z : ℂ) : State := ⟨z.re, z.im, 0, 0, 0, 0⟩

/-- The squared shape force as a function of the shape alone. -/
def Hsq (z : ℂ) : ℝ := Hr (zstate z) ^ 2 + Hi (zstate z) ^ 2

/-- `Kζ = {N ≤ n, δ ≤ P, δ ≤ M}` in the shape plane. -/
def Kzeta (n δ : ℝ) : Set ℂ := {z | (zstate z).N ≤ n ∧ δ ≤ (zstate z).P ∧ δ ≤ (zstate z).M}

lemma zstate_ζ (z : ℂ) : (zstate z).ζ = z := Complex.ext rfl rfl

lemma Hsq_ζ (s : State) : Hsq s.ζ = Hr s ^ 2 + Hi s ^ 2 := rfl

lemma Hr_zstate_ζ (s : State) : Hr (zstate s.ζ) = Hr s := rfl

lemma Hi_zstate_ζ (s : State) : Hi (zstate s.ζ) = Hi s := rfl

lemma Hr_Hi_eq_zero_of_Hsq {z : ℂ} (h : Hsq z = 0) : Hr (zstate z) = 0 ∧ Hi (zstate z) = 0 := by
  simp only [Hsq] at h
  constructor <;> nlinarith [sq_nonneg (Hr (zstate z)), sq_nonneg (Hi (zstate z))]

lemma regular_of_mem_Kzeta {n δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ Kzeta n δ) :
    (zstate z).Regular :=
  ⟨lt_of_lt_of_le hδ hz.2.1, lt_of_lt_of_le hδ hz.2.2⟩

lemma zeta_mem_Kzeta_of_mem_Kset {n δ B : ℝ} {w : Fin 6 → ℝ} (hw : w ∈ Kset n δ B) :
    (State.ofVec w).ζ ∈ Kzeta n δ :=
  ⟨hw.1, hw.2.1, hw.2.2.1⟩

/-- The shape as a vector of `ℝ⁶` with zero velocities. -/
lemma continuous_zvec : Continuous fun z : ℂ => (![z.re, z.im, 0, 0, 0, 0] : Fin 6 → ℝ) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;>
    first | exact continuous_const | exact Complex.continuous_re | exact Complex.continuous_im

lemma continuousAt_Hsq {z : ℂ} (h : (zstate z).Regular) : ContinuousAt Hsq z := by
  have hv := continuous_zvec.continuousAt (x := z)
  have h' : (State.ofVec ![z.re, z.im, 0, 0, 0, 0]).Regular := h
  have hr := ContinuousAt.comp (g := fun u => Hr (State.ofVec u))
    (f := fun z : ℂ => (![z.re, z.im, 0, 0, 0, 0] : Fin 6 → ℝ)) (continuousAt_Hr h') hv
  have hi := ContinuousAt.comp (g := fun u => Hi (State.ofVec u))
    (f := fun z : ℂ => (![z.re, z.im, 0, 0, 0, 0] : Fin 6 → ℝ)) (continuousAt_Hi h') hv
  exact (hr.pow 2).add (hi.pow 2)

lemma continuousOn_Hsq_Kzeta {n δ : ℝ} (hδ : 0 < δ) : ContinuousOn Hsq (Kzeta n δ) :=
  fun _ hz => (continuousAt_Hsq (regular_of_mem_Kzeta hδ hz)).continuousWithinAt

lemma isClosed_Kzeta (n δ : ℝ) : IsClosed (Kzeta n δ) := by
  have cN : Continuous fun z : ℂ => (zstate z).N := by
    show Continuous fun z : ℂ => 1 + z.re ^ 2 + z.im ^ 2; fun_prop
  have cP : Continuous fun z : ℂ => (zstate z).P := by
    show Continuous fun z : ℂ => (a0 * z.re + b0) ^ 2 + (a0 * z.im) ^ 2; fun_prop
  have cM : Continuous fun z : ℂ => (zstate z).M := by
    show Continuous fun z : ℂ => (a0 * z.re - b0) ^ 2 + (a0 * z.im) ^ 2; fun_prop
  exact (isClosed_le cN continuous_const).inter
    ((isClosed_le continuous_const cP).inter (isClosed_le continuous_const cM))

lemma isBounded_Kzeta (n δ : ℝ) : Bornology.IsBounded (Kzeta n δ) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨√|n|, fun z hz => ?_⟩
  have hN := hz.1
  simp only [zstate, State.N] at hN
  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_def,
    Complex.normSq_apply]
  apply Real.sqrt_le_sqrt
  nlinarith [le_abs_self n]

lemma isCompact_Kzeta (n δ : ℝ) : IsCompact (Kzeta n δ) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_Kzeta n δ) (isBounded_Kzeta n δ)

end

end CollinearScattering.Clustering
