import CollinearScattering.ChainGluing

/-!
# The six verified ranges of rotations cover the circle

The interval computation (`numerics/validated/runs/coverage.rat.out`) reports six ranges of
rotations, in radians, each carried by one verified chain or by a pair of joined chains:

| range | chains | rotations |
|---|---|---|
| 0 | `a_plus`, intervals 1 to 129 | `[-1.854825, 0.020422]` |
| 1 | `a_minus_bridge` | `[-2.506885, -1.848146]` |
| 2 | `f0` | `[-2.745227, -2.498753]` |
| 3 | `f1` | `[-2.910138, -2.734749]` |
| 4 | `f2` | `[-3.118963, -2.896740]` |
| 5 | `f3u` | `[3.116629, 3.170836]` |

The chain `a_plus` has 132 intervals, but freedom from binary collisions is certified only for
the first 129 (the time-tube replay
`family.lc_clearance`), so its range is cut to those.
The endpoints below are moved inward by `10⁻⁶`, so each Lean range lies inside the printed
range. `six_ranges_cover` is the arithmetic part of the coverage test of `circle_cover.py`:
every angle is, up to a multiple of `2π`, a point of one of the ranges or the negative of one.
With the statement that every point of each range is, up to a fixed multiple of `2π` per
chain, a limit of admissible rotations (the content of the certificates), this gives
`RotationCoverageMod` (`rotationCoverageMod_of_six_ranges`).
-/

namespace CollinearScattering.CircleCover

open Set Real

/-- Lower endpoints of the six ranges, moved inward by `10⁻⁶`. -/
def chainLo : Fin 6 → ℝ
  | 0 => -1.854824
  | 1 => -2.506884
  | 2 => -2.745226
  | 3 => -2.910137
  | 4 => -3.118962
  | 5 => 3.116630

/-- Upper endpoints of the six ranges, moved inward by `10⁻⁶`. -/
def chainHi : Fin 6 → ℝ
  | 0 => 0.020421
  | 1 => -1.848147
  | 2 => -2.498754
  | 3 => -2.734750
  | 4 => -2.896741
  | 5 => 3.170835

/-- The first five ranges cover `[-3.118962, 0]`. -/
lemma neg_part {x : ℝ} (h1 : -3.118962 ≤ x) (h2 : x ≤ 0) :
    ∃ c, x ∈ Icc (chainLo c) (chainHi c) := by
  by_cases c0 : (-1.854824 : ℝ) ≤ x
  · exact ⟨0, show (-1.854824 : ℝ) ≤ x from c0, show x ≤ (0.020421 : ℝ) by linarith⟩
  by_cases c1 : (-2.506884 : ℝ) ≤ x
  · exact ⟨1, show (-2.506884 : ℝ) ≤ x from c1, show x ≤ (-1.848147 : ℝ) by linarith⟩
  by_cases c2 : (-2.745226 : ℝ) ≤ x
  · exact ⟨2, show (-2.745226 : ℝ) ≤ x from c2, show x ≤ (-2.498754 : ℝ) by linarith⟩
  by_cases c3 : (-2.910137 : ℝ) ≤ x
  · exact ⟨3, show (-2.910137 : ℝ) ≤ x from c3, show x ≤ (-2.734750 : ℝ) by linarith⟩
  exact ⟨4, show (-3.118962 : ℝ) ≤ x from h1, show x ≤ (-2.896741 : ℝ) by linarith⟩

/-- Every angle in `(-π, π]` is a point of a range, the negative of one, or a point of the last
range shifted by `-2π`. -/
lemma principal_cover {x : ℝ} (h1 : -π < x) (h2 : x ≤ π) :
    ∃ c, ∃ y ∈ Icc (chainLo c) (chainHi c), ∃ n : ℤ,
      x = y + n * (2 * π) ∨ x = -y + n * (2 * π) := by
  have hpl := pi_lt_d6
  have hpg := pi_gt_d6
  rcases le_or_gt x 0 with hx | hx
  · rcases le_or_gt (-3.118962 : ℝ) x with hx' | hx'
    · obtain ⟨c, hc⟩ := neg_part hx' hx
      exact ⟨c, x, hc, 0, Or.inl (by simp)⟩
    · refine ⟨5, x + 2 * π, ⟨?_, ?_⟩, -1, Or.inl (by push_cast; ring)⟩
      · show (3.116630 : ℝ) ≤ x + 2 * π
        linarith
      · show x + 2 * π ≤ (3.170835 : ℝ)
        linarith
  · rcases le_or_gt x (3.116630 : ℝ) with hx' | hx'
    · obtain ⟨c, hc⟩ := neg_part (x := -x) (by linarith) (by linarith)
      exact ⟨c, -x, hc, 0, Or.inr (by simp)⟩
    · refine ⟨5, x, ⟨?_, ?_⟩, 0, Or.inl (by simp)⟩
      · show (3.116630 : ℝ) ≤ x
        exact hx'.le
      · show x ≤ (3.170835 : ℝ)
        linarith

/-- **The six ranges cover the circle up to sign.** -/
theorem six_ranges_cover (θ : ℝ) :
    ∃ c, ∃ y ∈ Icc (chainLo c) (chainHi c), ∃ n : ℤ,
      θ = y + n * (2 * π) ∨ θ = -y + n * (2 * π) := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨x, hx⟩ : ∃ x, x = toIocMod hp (-π) θ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = toIocDiv hp (-π) θ := ⟨_, rfl⟩
  have hmem : x ∈ Ioc (-π) (-π + 2 * π) := hx ▸ toIocMod_mem_Ioc hp (-π) θ
  have hθ : θ = x + k * (2 * π) := by
    have h := toIocMod_add_toIocDiv_zsmul hp (-π) θ
    rw [← hx, ← hk, zsmul_eq_mul] at h
    exact h.symm
  obtain ⟨c, y, hy, n, hn⟩ := principal_cover hmem.1 (by linarith [hmem.2])
  refine ⟨c, y, hy, n + k, ?_⟩
  rcases hn with hn | hn
  · exact Or.inl (by rw [hθ, hn]; push_cast; ring)
  · exact Or.inr (by rw [hθ, hn]; push_cast; ring)

/-- **Rotation coverage from the six ranges.** If every point of each range is, up to a fixed
multiple of `2π` for that range, a limit of admissible rotations, then rotation coverage holds. -/
theorem rotationCoverageMod_of_six_ranges
    (hchain : ∀ c, ∃ N : ℤ, ∀ y ∈ Icc (chainLo c) (chainHi c),
      y - N * (2 * π) ∈ closure Reduced.AdmissibleRotations) :
    RotationCoverageMod :=
  rotationCoverageMod_of_intervals chainLo chainHi hchain six_ranges_cover

end CollinearScattering.CircleCover
