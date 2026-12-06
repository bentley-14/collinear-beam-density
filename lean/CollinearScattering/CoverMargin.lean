import CollinearScattering.MatchingStatements

/-!
# The six ranges cover the circle with a margin (`MatchingSpine.CoverStatement`)

With `δ = 1/1000`: every angle, or its negative, lies modulo `2π` in one of the six ranges of
`CircleCover`, at distance at least `δ` from its ends. The smallest overlap of consecutive
ranges is `3.118962 - 3.116630 = 0.002332` (the negative of range 4 against range 5), which
exceeds `2 δ`.
-/

namespace CollinearScattering.MatchingSpine

open Set Real CollinearScattering.CircleCover

/-- The first five ranges, shrunk by `1/1000`, cover `[-3.117962, 0]`. -/
lemma neg_part_margin {x : ℝ} (h1 : -3.117962 ≤ x) (h2 : x ≤ 0) :
    ∃ c, chainLo c + 1 / 1000 ≤ x ∧ x ≤ chainHi c - 1 / 1000 := by
  by_cases c0 : (-1.853824 : ℝ) ≤ x
  · exact ⟨0, show (-1.854824 : ℝ) + 1 / 1000 ≤ x by linarith,
      show x ≤ (0.020421 : ℝ) - 1 / 1000 by linarith⟩
  by_cases c1 : (-2.505884 : ℝ) ≤ x
  · exact ⟨1, show (-2.506884 : ℝ) + 1 / 1000 ≤ x by linarith,
      show x ≤ (-1.848147 : ℝ) - 1 / 1000 by linarith⟩
  by_cases c2 : (-2.744226 : ℝ) ≤ x
  · exact ⟨2, show (-2.745226 : ℝ) + 1 / 1000 ≤ x by linarith,
      show x ≤ (-2.498754 : ℝ) - 1 / 1000 by linarith⟩
  by_cases c3 : (-2.909137 : ℝ) ≤ x
  · exact ⟨3, show (-2.910137 : ℝ) + 1 / 1000 ≤ x by linarith,
      show x ≤ (-2.734750 : ℝ) - 1 / 1000 by linarith⟩
  exact ⟨4, show (-3.118962 : ℝ) + 1 / 1000 ≤ x by linarith,
    show x ≤ (-2.896741 : ℝ) - 1 / 1000 by linarith⟩

/-- Every angle in `(-π, π]`, or its negative, lies modulo `2π` in a shrunk range. -/
lemma principal_cover_margin {x : ℝ} (h1 : -π < x) (h2 : x ≤ π) :
    ∃ (c : Fin 6) (k : ℤ),
      (chainLo c + 1 / 1000 ≤ x + k * (2 * π) ∧ x + k * (2 * π) ≤ chainHi c - 1 / 1000) ∨
      (chainLo c + 1 / 1000 ≤ -x + k * (2 * π) ∧ -x + k * (2 * π) ≤ chainHi c - 1 / 1000) := by
  have hpl := pi_lt_d6
  have hpg := pi_gt_d6
  rcases le_or_gt x 0 with hx | hx
  · rcases le_or_gt (-3.117962 : ℝ) x with hx' | hx'
    · obtain ⟨c, hc⟩ := neg_part_margin hx' hx
      exact ⟨c, 0, Or.inl (by simpa using hc)⟩
    · refine ⟨5, 1, Or.inl ⟨?_, ?_⟩⟩
      · show (3.116630 : ℝ) + 1 / 1000 ≤ x + ((1 : ℤ) : ℝ) * (2 * π)
        push_cast; linarith
      · show x + ((1 : ℤ) : ℝ) * (2 * π) ≤ (3.170835 : ℝ) - 1 / 1000
        push_cast; linarith
  · rcases le_or_gt x (3.117962 : ℝ) with hx' | hx'
    · obtain ⟨c, hc⟩ := neg_part_margin (x := -x) (by linarith) (by linarith)
      exact ⟨c, 0, Or.inr (by simpa using hc)⟩
    · refine ⟨5, 0, Or.inl ⟨?_, ?_⟩⟩
      · show (3.116630 : ℝ) + 1 / 1000 ≤ x + ((0 : ℤ) : ℝ) * (2 * π)
        push_cast; linarith
      · show x + ((0 : ℤ) : ℝ) * (2 * π) ≤ (3.170835 : ℝ) - 1 / 1000
        push_cast; linarith

/-- **The cover with margin** (`MatchingSpine.CoverStatement`), with `δ = 1/1000`. -/
theorem cover : CoverStatement := by
  refine ⟨1 / 1000, by norm_num, fun θ => ?_⟩
  have hp : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨x, hx⟩ : ∃ x, x = toIocMod hp (-π) θ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = toIocDiv hp (-π) θ := ⟨_, rfl⟩
  have hmem : x ∈ Ioc (-π) (-π + 2 * π) := hx ▸ toIocMod_mem_Ioc hp (-π) θ
  have hθ : θ = x + m * (2 * π) := by
    have h := toIocMod_add_toIocDiv_zsmul hp (-π) θ
    rw [← hx, ← hm, zsmul_eq_mul] at h
    exact h.symm
  obtain ⟨c, k, hk⟩ := principal_cover_margin hmem.1 (by linarith [hmem.2])
  rcases hk with hk | hk
  · refine ⟨c, k - m, Or.inl ?_⟩
    have he : θ + ((k - m : ℤ) : ℝ) * (2 * π) = x + k * (2 * π) := by
      rw [hθ]; push_cast; ring
    rw [he]; exact hk
  · refine ⟨c, k + m, Or.inr ?_⟩
    have he : -θ + ((k + m : ℤ) : ℝ) * (2 * π) = -x + k * (2 * π) := by
      rw [hθ]; push_cast; ring
    rw [he]; exact hk

end CollinearScattering.MatchingSpine
