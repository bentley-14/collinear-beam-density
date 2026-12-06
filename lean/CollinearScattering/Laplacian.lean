/-
The transverse block. Its mass-weighted quadratic form is a sum of positive
multiples of squared differences, so it vanishes only on constant vectors (translations).
-/
import Mathlib

namespace CollinearScattering

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `∑_{i ≠ j} c i j (y j - y i)²`. With `c i j = m_i m_j · 2G / (ℓ² |u_ij|³)` this is twice the
quadratic form of `M · DB` at the synchronous base point, up to sign. -/
noncomputable def laplacianForm (c : ι → ι → ℝ) (y : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else c i j * (y j - y i) ^ 2

theorem laplacianTerm_nonneg {c : ι → ι → ℝ} (hc : ∀ i j, i ≠ j → 0 < c i j) (y : ι → ℝ)
    (i j : ι) : 0 ≤ (if i = j then 0 else c i j * (y j - y i) ^ 2) := by
  split_ifs with h
  · exact le_rfl
  · exact mul_nonneg (hc i j h).le (sq_nonneg _)

theorem laplacianForm_nonneg {c : ι → ι → ℝ} (hc : ∀ i j, i ≠ j → 0 < c i j) (y : ι → ℝ) :
    0 ≤ laplacianForm c y :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => laplacianTerm_nonneg hc y i j

/-- The form vanishes exactly on constant vectors. -/
theorem laplacianForm_eq_zero_iff {c : ι → ι → ℝ} (hc : ∀ i j, i ≠ j → 0 < c i j)
    (y : ι → ℝ) : laplacianForm c y = 0 ↔ ∀ i j, y i = y j := by
  constructor
  · intro h0 i j
    by_cases hij : i = j
    · rw [hij]
    · have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        Finset.sum_nonneg fun j _ => laplacianTerm_nonneg hc y i j)).mp h0 i (Finset.mem_univ i)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        laplacianTerm_nonneg hc y i j)).mp h1 j (Finset.mem_univ j)
      rw [if_neg hij] at h2
      have hsq : (y j - y i) ^ 2 = 0 := (mul_eq_zero.mp h2).resolve_left (hc i j hij).ne'
      have : y j - y i = 0 := by simpa using hsq
      linarith
  · intro h
    unfold laplacianForm
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs
    · rfl
    · rw [h j i]; ring

/-- Definite on vectors pinned at one body: the block `DB'` is invertible. -/
theorem laplacianForm_pos_of_pinned {c : ι → ι → ℝ} (hc : ∀ i j, i ≠ j → 0 < c i j)
    {y : ι → ℝ} {i0 : ι} (h0 : y i0 = 0) (hy : y ≠ 0) : 0 < laplacianForm c y := by
  refine lt_of_le_of_ne (laplacianForm_nonneg hc y) fun hzero => hy ?_
  have hconst := (laplacianForm_eq_zero_iff hc y).mp hzero.symm
  funext i
  rw [hconst i i0, h0]
  rfl

end CollinearScattering
