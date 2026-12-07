/-
Algebraic core of the collinear scattering argument.

This file contains the algebra:
* the positivity of the timing coefficient's numerator;
* the rational simplification of the four mixed terms;
* the three-body collection of the twelve second-order terms into one square;
* for any finite linearly ordered set of bodies with increasing speeds and positive masses,
  the timing form is nonpositive and vanishes exactly on span{1, v};
* negative definiteness on offsets pinned at two bodies (the block N' is invertible);
* the energy projection identity.

The analytic part of the argument is in other files: the family of scattering solutions in
`Family.lean`, the linearization `Nlin` and its relation to the timing form in `TimingLink.lean`,
the estimates in `OutcomeScaling.lean` to `OutcomeApproximation.lean`, and the open-image theorem in
`OpenImageOrdered.lean` and `OpenImage.lean`.
-/
import Mathlib

namespace CollinearScattering

/-! ### The numerator `(u+v)^4 - u^4 - v^4` -/

theorem numerator_factor (u v : ℝ) :
    (u + v) ^ 4 - u ^ 4 - v ^ 4 = 2 * u * v * (2 * u ^ 2 + 3 * u * v + 2 * v ^ 2) := by
  ring

theorem numerator_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 < (u + v) ^ 4 - u ^ 4 - v ^ 4 := by
  rw [numerator_factor]
  positivity

/-! ### The four mixed terms -/

/-- With `k_A = u⁻²`, `k_B = (u+v)⁻²`, `k_C = v⁻²`, the bracket equals the
closed rational function. -/
theorem bracket_identity {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (1 / u ^ 2) * (1 / v ^ 2) / u * (1 / u + 1 / v)
        - (1 / u ^ 2) * (1 / (u + v) ^ 2) / u ^ 2
        + (1 / u ^ 2) * (1 / (u + v) ^ 2) / ((u + v) * u)
        - (1 / (u + v) ^ 2) * (1 / v ^ 2) / ((u + v) * v)
      = ((u + v) ^ 4 - u ^ 4 - v ^ 4) / (u ^ 4 * v ^ 3 * (u + v) ^ 3) := by
  have hu' : u ≠ 0 := hu.ne'
  have hv' : v ≠ 0 := hv.ne'
  have hw' : u + v ≠ 0 := (add_pos hu hv).ne'
  field_simp
  ring

/-- The timing coefficient is positive (masses, `G`, and `π/(2ℓ³)` are positive
factors left out). -/
theorem timing_coefficient_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 < ((u + v) ^ 4 - u ^ 4 - v ^ 4) / (u ^ 4 * v ^ 3 * (u + v) ^ 3) := by
  have hw : 0 < u + v := add_pos hu hv
  exact div_pos (numerator_pos hu hv) (by positivity)

/-! ### The weight of a triple -/

/-- `κ(u,v) = ((u+v)^4 - u^4 - v^4) / (u^2 v^2 (u+v)^4)`. -/
noncomputable def kappa (u v : ℝ) : ℝ :=
  ((u + v) ^ 4 - u ^ 4 - v ^ 4) / (u ^ 2 * v ^ 2 * (u + v) ^ 4)

theorem kappa_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < kappa u v := by
  have hw : 0 < u + v := add_pos hu hv
  exact div_pos (numerator_pos hu hv) (by positivity)

/-- The `(1,2)` entry of the three-body matrix `M N` reproduces the timing coefficient. -/
theorem kappa_entry {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    kappa u v * (1 / u) * (1 / u + 1 / v)
      = ((u + v) ^ 4 - u ^ 4 - v ^ 4) / (u ^ 4 * v ^ 3 * (u + v) ^ 3) := by
  have hu' : u ≠ 0 := hu.ne'
  have hv' : v ≠ 0 := hv.ne'
  have hw' : u + v ≠ 0 := (add_pos hu hv).ne'
  unfold kappa
  field_simp
  ring

/-! ### Three bodies: twelve terms collapse to one square

`a b c` are the longitudinal offsets of the three bodies (slowest to fastest), `u v` the
speed gaps. `Ta, Tb, Tc` are the variations of the closest-approach times of the pairs
`12, 13, 23`. The left side is `∑ₖ mₖ δxₖ δCₖ / (G² J'(0) m₁ m₂ m₃)` obtained by
differentiation at the synchronous base point, one line
per body, two terms per ordered arrangement. -/
theorem three_body_form {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (a b c : ℝ) :
    let w := u + v
    let Ta := -(b - a) / u
    let Tb := -(c - a) / w
    let Tc := -(c - b) / v
    a * (-(Ta - Tc) / (u ^ 3 * v ^ 2) + (Ta - Tb) / (u ^ 3 * w ^ 2)
          + (Tb - Tc) / (w ^ 3 * v ^ 2) + (Tb - Ta) / (w ^ 3 * u ^ 2))
      + b * (-(Ta - Tb) / (u ^ 3 * w ^ 2) + (Ta - Tc) / (u ^ 3 * v ^ 2)
          + (Tc - Tb) / (v ^ 3 * w ^ 2) - (Tc - Ta) / (v ^ 3 * u ^ 2))
      + c * (-(Tb - Ta) / (w ^ 3 * u ^ 2) - (Tb - Tc) / (w ^ 3 * v ^ 2)
          + (Tc - Ta) / (v ^ 3 * u ^ 2) - (Tc - Tb) / (v ^ 3 * w ^ 2))
      = -kappa u v * (Ta - Tc) ^ 2 := by
  have hu' : u ≠ 0 := hu.ne'
  have hv' : v ≠ 0 := hv.ne'
  have hw' : u + v ≠ 0 := (add_pos hu hv).ne'
  simp only [kappa]
  field_simp
  ring

/-! ### Any number of bodies: the timing form and its kernel -/

section General

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Difference of the slopes of `x` against `v` over the consecutive pairs `(a,b)`, `(b,c)`.
Up to sign this is `δT_ab - δT_bc`. -/
noncomputable def slopeDiff (v x : ι → ℝ) (a b c : ι) : ℝ :=
  (x b - x a) / (v b - v a) - (x c - x b) / (v c - v b)

/-- One summand of the timing form. -/
noncomputable def timingTerm (m v x : ι → ℝ) (a b c : ι) : ℝ :=
  if a < b ∧ b < c then
    m a * m b * m c * kappa (v b - v a) (v c - v b) * (slopeDiff v x a b c) ^ 2
  else 0

/-- The quadratic form of `M N` divided by `G² J'(0)`:
`-∑_{a<b<c} m_a m_b m_c κ_abc (δT_ab - δT_bc)²`. -/
noncomputable def timingForm (m v x : ι → ℝ) : ℝ :=
  -∑ a, ∑ b, ∑ c, timingTerm m v x a b c

variable {m v x : ι → ℝ}

theorem weight_pos (hm : ∀ i, 0 < m i) (hv : StrictMono v) {a b c : ι}
    (hab : a < b) (hbc : b < c) :
    0 < m a * m b * m c * kappa (v b - v a) (v c - v b) := by
  have hk := kappa_pos (sub_pos.mpr (hv hab)) (sub_pos.mpr (hv hbc))
  have ha := hm a
  have hb := hm b
  have hc := hm c
  positivity

theorem timingTerm_nonneg (hm : ∀ i, 0 < m i) (hv : StrictMono v) (a b c : ι) :
    0 ≤ timingTerm m v x a b c := by
  unfold timingTerm
  split_ifs with h
  · exact mul_nonneg (weight_pos hm hv h.1 h.2).le (sq_nonneg _)
  · exact le_rfl

/-- The timing form is nonpositive. -/
theorem timingForm_nonpos (hm : ∀ i, 0 < m i) (hv : StrictMono v) :
    timingForm m v x ≤ 0 := by
  unfold timingForm
  rw [neg_nonpos]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => timingTerm_nonneg hm hv a b c

/-- If the timing form vanishes, every consecutive slope difference vanishes. -/
theorem slopeDiff_eq_zero_of_timingForm (hm : ∀ i, 0 < m i) (hv : StrictMono v)
    (h0 : timingForm m v x = 0) {a b c : ι} (hab : a < b) (hbc : b < c) :
    slopeDiff v x a b c = 0 := by
  have h1 : ∑ a, ∑ b, ∑ c, timingTerm m v x a b c = 0 := by
    unfold timingForm at h0
    exact neg_eq_zero.mp h0
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => timingTerm_nonneg hm hv a b c)).mp h1 a (Finset.mem_univ a)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
    Finset.sum_nonneg fun c _ => timingTerm_nonneg hm hv a b c)).mp h2 b (Finset.mem_univ b)
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ =>
    timingTerm_nonneg hm hv a b c)).mp h3 c (Finset.mem_univ c)
  unfold timingTerm at h4
  rw [if_pos ⟨hab, hbc⟩] at h4
  have hsq : (slopeDiff v x a b c) ^ 2 = 0 :=
    (mul_eq_zero.mp h4).resolve_left (weight_pos hm hv hab hbc).ne'
  simpa using hsq

/-- Equal consecutive slopes force `x` to be an affine function of `v`. -/
theorem affine_of_slopeDiff (hv : StrictMono v)
    (h : ∀ a b c : ι, a < b → b < c → slopeDiff v x a b c = 0)
    {i0 i1 : ι} (h01 : i0 < i1) :
    ∃ α θ : ℝ, ∀ i, x i = α + θ * v i := by
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = (x i1 - x i0) / (v i1 - v i0) := ⟨_, rfl⟩
  have hd : v i1 - v i0 ≠ 0 := (sub_pos.mpr (hv h01)).ne'
  have hθ : x i1 - x i0 = θ * (v i1 - v i0) := by
    rw [hθdef]; field_simp
  refine ⟨x i0 - θ * v i0, θ, fun i => ?_⟩
  rcases lt_trichotomy i i0 with hlt | heq | hgt
  · have hs := h i i0 i1 hlt h01
    have hd2 : v i0 - v i ≠ 0 := (sub_pos.mpr (hv hlt)).ne'
    unfold slopeDiff at hs
    rw [← hθdef] at hs
    have h2 : x i0 - x i = θ * (v i0 - v i) := (div_eq_iff hd2).mp (by linarith)
    linear_combination -h2
  · subst heq; ring
  · rcases lt_trichotomy i i1 with hlt1 | heq1 | hgt1
    · have hs := h i0 i i1 hgt hlt1
      have hA : v i - v i0 ≠ 0 := (sub_pos.mpr (hv hgt)).ne'
      have hB : v i1 - v i ≠ 0 := (sub_pos.mpr (hv hlt1)).ne'
      unfold slopeDiff at hs
      have e : (x i - x i0) * (v i1 - v i) = (x i1 - x i) * (v i - v i0) :=
        (div_eq_div_iff hA hB).mp (sub_eq_zero.mp hs)
      have key : (x i - x i0 - θ * (v i - v i0)) * (v i1 - v i0) = 0 := by
        linear_combination e + (v i - v i0) * hθ
      have h2 := (mul_eq_zero.mp key).resolve_right hd
      linear_combination h2
    · subst heq1; linear_combination hθ
    · have hs := h i0 i1 i h01 hgt1
      have hC : v i - v i1 ≠ 0 := (sub_pos.mpr (hv hgt1)).ne'
      unfold slopeDiff at hs
      rw [← hθdef] at hs
      have h2 : x i - x i1 = θ * (v i - v i1) := (div_eq_iff hC).mp (by linarith)
      linear_combination h2 + hθ

/-- An affine function of `v` has all slope differences zero. -/
theorem slopeDiff_of_affine (hv : StrictMono v) {α θ : ℝ} (hx : ∀ i, x i = α + θ * v i)
    {a b c : ι} (hab : a < b) (hbc : b < c) : slopeDiff v x a b c = 0 := by
  have h1 : v b - v a ≠ 0 := (sub_pos.mpr (hv hab)).ne'
  have h2 : v c - v b ≠ 0 := (sub_pos.mpr (hv hbc)).ne'
  unfold slopeDiff
  rw [hx a, hx b, hx c]
  field_simp
  ring

theorem timingForm_of_affine (hv : StrictMono v) {α θ : ℝ} (hx : ∀ i, x i = α + θ * v i) :
    timingForm m v x = 0 := by
  unfold timingForm
  rw [neg_eq_zero]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    Finset.sum_eq_zero fun c _ => ?_
  unfold timingTerm
  split_ifs with h
  · rw [slopeDiff_of_affine hv hx h.1 h.2]; ring
  · rfl

/-- **The kernel of the timing form.** For positive masses and strictly increasing speeds, the
timing form vanishes exactly on `span {1, v}`. -/
theorem timingForm_eq_zero_iff (hm : ∀ i, 0 < m i) (hv : StrictMono v)
    {i0 i1 : ι} (h01 : i0 < i1) :
    timingForm m v x = 0 ↔ ∃ α θ : ℝ, ∀ i, x i = α + θ * v i := by
  constructor
  · intro h0
    exact affine_of_slopeDiff hv
      (fun a b c hab hbc => slopeDiff_eq_zero_of_timingForm hm hv h0 hab hbc) h01
  · rintro ⟨α, θ, hx⟩
    exact timingForm_of_affine hv hx

/-- **Negative definiteness on pinned offsets.** If `x` vanishes at two bodies and is not
identically zero, the timing form is strictly negative. This is the invertibility of the block
`N'` used in the rank count. -/
theorem timingForm_neg_of_pinned (hm : ∀ i, 0 < m i) (hv : StrictMono v)
    {i0 i1 : ι} (h01 : i0 < i1) (h0 : x i0 = 0) (h1 : x i1 = 0) (hx : x ≠ 0) :
    timingForm m v x < 0 := by
  refine lt_of_le_of_ne (timingForm_nonpos hm hv) fun hzero => hx ?_
  obtain ⟨α, θ, hax⟩ := (timingForm_eq_zero_iff hm hv h01).mp hzero
  have e0 : α + θ * v i0 = 0 := by rw [← hax i0]; exact h0
  have e1 : α + θ * v i1 = 0 := by rw [← hax i1]; exact h1
  have hd : v i1 - v i0 ≠ 0 := (sub_pos.mpr (hv h01)).ne'
  have hθ : θ = 0 := by
    have : θ * (v i1 - v i0) = 0 := by linear_combination e1 - e0
    exact (mul_eq_zero.mp this).resolve_right hd
  have hα : α = 0 := by rw [hθ] at e0; linarith
  funext i
  rw [hax i, hθ, hα]
  simp

end General

/-! ### The energy projection identity -/

/-- If the outgoing velocity `a + Δ` has the same (mass) norm as the incoming `a`, then
`2⟪a, Δ⟫ = -‖Δ‖²`. -/
theorem energy_projection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a d : E) (h : ‖a + d‖ = ‖a‖) : 2 * (inner ℝ a d : ℝ) = -‖d‖ ^ 2 := by
  have key := norm_add_sq_real a d
  rw [h] at key
  linarith

/-- Hence the component of `Δ` along `a` is at least `‖Δ‖² / (2‖a‖)` in absolute value. -/
theorem energy_lower_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a d : E) (h : ‖a + d‖ = ‖a‖) : ‖d‖ ^ 2 ≤ 2 * ‖a‖ * ‖d‖ := by
  have h1 := energy_projection a d h
  have h2 := abs_real_inner_le_norm a d
  have h3 : -(inner ℝ a d : ℝ) ≤ ‖a‖ * ‖d‖ := (neg_le_abs _).trans h2
  nlinarith

/-! ### Bookkeeping: the volume exponent -/

/-- `n-1` transverse widths `L⁻¹` and `n-2` longitudinal widths `L⁻²` give `L^{-(3n-5)}`. -/
theorem volume_exponent (n : ℕ) (hn : 2 ≤ n) : (n - 1) + 2 * (n - 2) = 3 * n - 5 := by
  omega

end CollinearScattering
