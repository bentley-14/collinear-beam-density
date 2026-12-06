/-
Geometry and algebra used in the two-passage assembly:
* lower bounds for `‖α x + β y‖` when `x`, `y` are independent;
* from "far" and "eventually receding" to a linear lower bound;
* the turn map is a rotation, and is an isometry;
* nonvanishing of `A₀ + A₁ cos φ + A₂ sin φ` on a dense open set;
* individual velocities of a pair from its momentum and relative velocity.
-/
import CollinearScattering.EccFar
import CollinearScattering.Triangle

open Filter Topology Set

namespace CollinearScattering

theorem inner_perp_left (x y : Pt) : (inner ℝ (perp x) y : ℝ) = -(inner ℝ (perp y) x : ℝ) := by
  simp [perp, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- Independent vectors: `|d| (|α| + |β|) ≤ ‖α x + β y‖ (‖x‖ + ‖y‖)` with `d = ⟨perp y, x⟩`. -/
theorem two_vec_lower (x y : Pt) (α β : ℝ) :
    |(inner ℝ (perp y) x : ℝ)| * (|α| + |β|) ≤ ‖α • x + β • y‖ * (‖x‖ + ‖y‖) := by
  have h1 : |(inner ℝ (perp y) (α • x + β • y) : ℝ)| ≤ ‖y‖ * ‖α • x + β • y‖ := by
    have := abs_real_inner_le_norm (perp y) (α • x + β • y)
    rwa [norm_perp] at this
  have h2 : |(inner ℝ (perp x) (α • x + β • y) : ℝ)| ≤ ‖x‖ * ‖α • x + β • y‖ := by
    have := abs_real_inner_le_norm (perp x) (α • x + β • y)
    rwa [norm_perp] at this
  rw [inner_add_right, inner_smul_right, inner_smul_right, inner_perp_self, mul_zero, add_zero,
    abs_mul] at h1
  rw [inner_add_right, inner_smul_right, inner_smul_right, inner_perp_self, mul_zero, zero_add,
    inner_perp_left x y, abs_mul, abs_neg] at h2
  nlinarith

/-- From a constant lower bound `A` and a growing lower bound `g τ - B` to a linear one. -/
theorem linear_lower_of_far {A g B τ z : ℝ} (hA : 0 < A) (hg : 0 < g) (hB : 0 ≤ B) (hτ : 0 ≤ τ)
    (h1 : A ≤ z) (h2 : g * τ - B ≤ z) :
    g * A / (2 * (A + 2 * B)) * ((A + 2 * B) / g + τ) ≤ z := by
  have hden : 0 < A + 2 * B := by linarith
  have e : g * A / (2 * (A + 2 * B)) * ((A + 2 * B) / g + τ)
      = A / 2 + g * A / (2 * (A + 2 * B)) * τ := by
    field_simp
  rw [e]
  have hk : g * A / (2 * (A + 2 * B)) ≤ g / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hk0 : 0 ≤ g * A / (2 * (A + 2 * B)) := by positivity
  rcases le_total τ ((A + 2 * B) / g) with hc | hc
  · have : g * A / (2 * (A + 2 * B)) * τ ≤ g * A / (2 * (A + 2 * B)) * ((A + 2 * B) / g) :=
      mul_le_mul_of_nonneg_left hc hk0
    have e2 : g * A / (2 * (A + 2 * B)) * ((A + 2 * B) / g) = A / 2 := by
      field_simp
    linarith
  · have h3 : A + 2 * B ≤ g * τ := by
      rw [div_le_iff₀ hg] at hc; linarith
    have h4 : g * A / (2 * (A + 2 * B)) * τ ≤ g / 2 * τ := mul_le_mul_of_nonneg_right hk hτ
    nlinarith

theorem turnMap_eq {κ c s : ℝ} (hκ : κ ≠ 0) (hcs : c ^ 2 + s ^ 2 = 1) (hc : c ≠ 1) (z : Pt) :
    turnMap (κ * s / (1 - c)) κ z = c • z + s • perp z := by
  have hd : 1 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
  have hs2 : s ^ 2 = (1 - c) * (1 + c) := by nlinarith
  have hsum : (κ * s / (1 - c)) ^ 2 + κ ^ 2 = 2 * κ ^ 2 / (1 - c) := by
    rw [div_pow, mul_pow, hs2]; field_simp; ring
  have hpos : (κ * s / (1 - c)) ^ 2 + κ ^ 2 ≠ 0 := by
    rw [hsum]; exact div_ne_zero (by positivity) hd
  have h1 : ((κ * s / (1 - c)) ^ 2 + κ ^ 2)⁻¹ * ((κ * s / (1 - c)) ^ 2 - κ ^ 2) = c := by
    have e : (κ * s / (1 - c)) ^ 2 - κ ^ 2 = 2 * κ ^ 2 * c / (1 - c) := by
      rw [div_pow, mul_pow, hs2]; field_simp; ring
    rw [hsum, e]; field_simp
  have h2 : ((κ * s / (1 - c)) ^ 2 + κ ^ 2)⁻¹ * (2 * (κ * s / (1 - c)) * κ) = s := by
    rw [hsum]; field_simp
  unfold turnMap
  rw [smul_add, smul_smul, smul_smul, h1, h2]

theorem turnMap_rot {κ θ : ℝ} (hκ : κ ≠ 0) (hθ : Real.cos θ ≠ 1) (z : Pt) :
    turnMap (κ * Real.sin θ / (1 - Real.cos θ)) κ z = rot θ z :=
  turnMap_eq hκ (Real.cos_sq_add_sin_sq θ) hθ z

theorem turnMap_sub (L κ : ℝ) (z z' : Pt) :
    turnMap L κ (z - z') = turnMap L κ z - turnMap L κ z' := by
  unfold turnMap; rw [perp_sub]; module

theorem norm_comb_perp {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (z : Pt) : ‖c • z + s • perp z‖ = ‖z‖ := by
  obtain ⟨θ, h1, h2⟩ := exists_cos_sin hcs
  rw [← h1, ← h2]; exact norm_rot θ z

theorem norm_turnMap {L κ : ℝ} (hκ : 0 < κ) (z : Pt) : ‖turnMap L κ z‖ = ‖z‖ := by
  have hpos : 0 < L ^ 2 + κ ^ 2 := by positivity
  have e : turnMap L κ z = ((L ^ 2 + κ ^ 2)⁻¹ * (L ^ 2 - κ ^ 2)) • z
      + ((L ^ 2 + κ ^ 2)⁻¹ * (2 * L * κ)) • perp z := by
    unfold turnMap; rw [smul_add, smul_smul, smul_smul]
  rw [e]
  refine norm_comb_perp ?_ z
  field_simp
  ring

/-- A nontrivial first-order trigonometric polynomial is nonzero on a dense set. -/
theorem dense_trig_ne {A₀ A₁ A₂ : ℝ} (h : A₁ ≠ 0 ∨ A₂ ≠ 0) :
    Dense {φ : ℝ | A₀ + A₁ * Real.cos φ + A₂ * Real.sin φ ≠ 0} := by
  rw [Metric.dense_iff]
  intro φ₀ r hr
  by_contra hcon
  rw [Set.not_nonempty_iff_eq_empty] at hcon
  have hzero : ∀ φ, dist φ φ₀ < r → A₀ + A₁ * Real.cos φ + A₂ * Real.sin φ = 0 := by
    intro φ hφ
    by_contra hne
    have : φ ∈ Metric.ball φ₀ r ∩ {φ : ℝ | A₀ + A₁ * Real.cos φ + A₂ * Real.sin φ ≠ 0} :=
      ⟨hφ, hne⟩
    rw [hcon] at this
    exact this
  obtain ⟨hh, hh0, hh1, hh2⟩ : ∃ hh : ℝ, 0 < hh ∧ hh < r ∧ hh ≤ 1 :=
    ⟨min (r / 2) 1, lt_min (by positivity) one_pos,
      lt_of_le_of_lt (min_le_left _ _) (by linarith), min_le_right _ _⟩
  have f0 := hzero φ₀ (by simpa using hr)
  have f1 := hzero (φ₀ + hh) (by rw [Real.dist_eq]; simpa [abs_of_pos hh0] using hh1)
  have f2 := hzero (φ₀ - hh) (by rw [Real.dist_eq]; simpa [abs_of_pos hh0] using hh1)
  rw [Real.cos_add, Real.sin_add] at f1
  rw [Real.cos_sub, Real.sin_sub] at f2
  have hpi : hh < Real.pi := lt_of_le_of_lt hh2 (by linarith [Real.pi_gt_three])
  have hsin : 0 < Real.sin hh := Real.sin_pos_of_pos_of_lt_pi hh0 hpi
  have hcos : Real.cos hh ≠ 1 := by
    intro hc
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith)).mp hc
    linarith
  -- sum and difference
  have hP : (A₁ * Real.cos φ₀ + A₂ * Real.sin φ₀) * (Real.cos hh - 1) = 0 := by
    linear_combination (1 / 2 : ℝ) * f1 + (1 / 2 : ℝ) * f2 - f0
  have hQ : (-A₁ * Real.sin φ₀ + A₂ * Real.cos φ₀) * Real.sin hh = 0 := by
    linear_combination (1 / 2 : ℝ) * f1 - (1 / 2 : ℝ) * f2
  have hP' : A₁ * Real.cos φ₀ + A₂ * Real.sin φ₀ = 0 :=
    (mul_eq_zero.mp hP).resolve_right (sub_ne_zero.mpr hcos)
  have hQ' : -A₁ * Real.sin φ₀ + A₂ * Real.cos φ₀ = 0 :=
    (mul_eq_zero.mp hQ).resolve_right hsin.ne'
  have hsq : A₁ ^ 2 + A₂ ^ 2 = 0 := by
    have hcs := Real.cos_sq_add_sin_sq φ₀
    have : A₁ ^ 2 + A₂ ^ 2 = (A₁ * Real.cos φ₀ + A₂ * Real.sin φ₀) ^ 2
        + (-A₁ * Real.sin φ₀ + A₂ * Real.cos φ₀) ^ 2 := by
      linear_combination (-(A₁ ^ 2 + A₂ ^ 2)) * hcs
    rw [this, hP', hQ']; ring
  rcases h with h | h
  · exact h (by nlinarith [sq_nonneg A₁, sq_nonneg A₂])
  · exact h (by nlinarith [sq_nonneg A₁, sq_nonneg A₂])

theorem isOpen_trig_ne (A₀ A₁ A₂ : ℝ) :
    IsOpen {φ : ℝ | A₀ + A₁ * Real.cos φ + A₂ * Real.sin φ ≠ 0} :=
  isOpen_ne_fun (by fun_prop) continuous_const

end CollinearScattering
