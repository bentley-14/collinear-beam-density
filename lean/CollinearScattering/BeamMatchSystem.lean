import CollinearScattering.BeamMatchingBounds
import CollinearScattering.PoincareMiranda

/-! One degree test for all seven scalar matches. Control order:
longitudinal offset, bending amplitude, bending phase, angular momentum,
two connecting-disc coordinates, and the second residence time. -/
namespace CollinearScattering.BeamMatchSystem
open Set Real
abbrev Controls := Fin 7 → ℝ

noncomputable def amplitude (A x : ℝ) := A * ((9+7*x)/8)
noncomputable def phaseCos (x : ℝ) := Real.cos (Real.arcsin (x/2))

theorem phase_chart {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    Real.sin (Real.arcsin (x/2)) = x/2 ∧ 1/2 ≤ phaseCos x ∧ phaseCos x ≤ 1 := by
  obtain ⟨hl, hh⟩ := hx
  refine ⟨Real.sin_arcsin (by linarith) (by linarith), ?_, Real.cos_le_one _⟩
  unfold phaseCos
  rw [Real.cos_arcsin]
  have hs : x^2 ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ 1+x by linarith) (show 0 ≤ 1-x by linarith)]
  have hh' := Real.sq_sqrt (show 0 ≤ 1-(x/2)^2 by nlinarith)
  nlinarith [Real.sqrt_nonneg (1-(x/2)^2)]

/-- The two projections of the complex bending match and the logarithmic
energy match may depend on every coordinate. The four remaining residuals
are expressed in their own oriented local units. -/
theorem simultaneous {F : Controls → Controls} (hc : ContinuousOn F (Brouwer.cube 7))
    {A a b H W τ₀ : ℝ} (hA : 0 < A) (ha : 0 ≤ a) (hb : 0 < b)
    (τ : Controls → ℝ)
    (ht : ∀ x ∈ Brouwer.cube 7, |τ x-τ₀| ≤ W)
    (hother : ∀ x ∈ Brouwer.cube 7, ∀ i : Fin 7, i ≠ 1 → i ≠ 2 → i ≠ 6 →
      |x i| = 1 → |F x i-x i| ≤ 1)
    (hre : ∀ x ∈ Brouwer.cube 7, |x 1| = 1 →
      |F x 1 - (amplitude A (x 1) - A * phaseCos (x 2))| ≤ A/8)
    (him : ∀ x ∈ Brouwer.cube 7, |x 2| = 1 → |F x 2 - A*(x 2/2)| ≤ A/8)
    (hen : ∀ x ∈ Brouwer.cube 7, |x 6| = 1 →
      |F x 6 - (b*((a*τ₀+(H+a*W+1)*x 6)/b)-a*τ x)| ≤ H) :
    ∃ x ∈ Brouwer.cube 7, F x = 0 := by
  have faces (x : Controls) (hx : x ∈ Brouwer.cube 7) (i : Fin 7)
      (hl : |x i| = 1) : (x i = -1 → F x i ≤ 0) ∧ (x i = 1 → 0 ≤ F x i) := by
    by_cases h1 : i = 1
    · subst i
      have he := abs_le.mp (hre x hx hl)
      have hp := (phase_chart (Brouwer.mem_cube.mp hx 2)).2
      have hlo := mul_le_mul_of_nonneg_left hp.1 hA.le
      have hhi := mul_le_mul_of_nonneg_left hp.2 hA.le
      unfold amplitude at he
      constructor <;> intro h <;> rw [h] at he <;> linarith [he.1, he.2]
    by_cases h2 : i = 2
    · subst i
      have he := abs_le.mp (him x hx hl)
      constructor <;> intro h <;> rw [h] at he <;> linarith [he.1, he.2]
    by_cases h6 : i = 6
    · subst i
      have he := abs_le.mp (hen x hx hl)
      rw [show b*((a*τ₀+(H+a*W+1)*x 6)/b) = a*τ₀+(H+a*W+1)*x 6 by field_simp] at he
      have ht' := abs_le.mp (ht x hx)
      have hlow := mul_le_mul_of_nonneg_left ht'.1 ha
      have hhigh := mul_le_mul_of_nonneg_left ht'.2 ha
      constructor <;> intro h <;> rw [h] at he <;> linarith [he.1, he.2]
    have he := abs_le.mp (hother x hx i h1 h2 h6 hl)
    constructor <;> intro h <;> rw [h] at he <;> linarith [he.1, he.2]
  exact Brouwer.poincare_miranda hc
    (fun x hx i h => (faces x hx i (by rw [h]; norm_num)).1 h)
    (fun x hx i h => (faces x hx i (by rw [h]; norm_num)).2 h)

end CollinearScattering.BeamMatchSystem
