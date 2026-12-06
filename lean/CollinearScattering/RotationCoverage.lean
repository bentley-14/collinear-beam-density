import Mathlib

/-!
# Coverage of the circle by an interval of rotations and its reflection

For three equal masses the set of rotations of the connecting orbits is invariant under `Δ ↦ -Δ`.
This file checks the criterion used to pass from a certified interval of rotations to all angles:
an interval that contains a multiple of `2π` and an odd multiple of `π` covers, together with its
reflection, every angle modulo `2π`. The length of the interval alone is not enough: `[-π/2, π/2]`
has length `π` and is its own reflection (second theorem).
-/

namespace CollinearScattering

open Real Set

/-- If `[a, b]` contains a multiple of `2π` and an odd multiple of `π`, every angle is congruent
modulo `2π` to a point of `[a, b]` or to the negative of one. -/
theorem circle_covered_of_mem {a b : ℝ} {k m : ℤ}
    (hk : (k : ℝ) * (2 * π) ∈ Icc a b) (hm : (2 * (m : ℝ) + 1) * π ∈ Icc a b) (θ : ℝ) :
    ∃ x ∈ Icc a b, ∃ n : ℤ, θ = x + n * (2 * π) ∨ θ = -x + n * (2 * π) := by
  have hπ : 0 < π := Real.pi_pos
  have h2π : 0 < 2 * π := by positivity
  set p : ℝ := (k : ℝ) * (2 * π) with hp
  set q : ℝ := (2 * (m : ℝ) + 1) * π with hq
  -- reduce `θ - p` to `(-π, π]`
  set y : ℝ := toIocMod h2π (-π) (θ - p) with hy
  set n : ℤ := toIocDiv h2π (-π) (θ - p) with hn
  have hymem : y ∈ Ioc (-π) (-π + 2 * π) := toIocMod_mem_Ioc h2π (-π) (θ - p)
  have hyn : y + n • (2 * π) = θ - p := toIocMod_add_toIocDiv_zsmul h2π (-π) (θ - p)
  have hθ : θ = p + y + n * (2 * π) := by
    have : y + (n : ℝ) * (2 * π) = θ - p := by simpa [zsmul_eq_mul] using hyn
    linarith
  have hy1 : -π < y := hymem.1
  have hy2 : y ≤ π := by have := hymem.2; linarith
  -- the odd integer `2 (m - k) + 1` is at least 1 or at most -1
  have hd : q - p = (2 * ((m : ℝ) - k) + 1) * π := by simp only [hp, hq]; ring
  rcases le_or_gt k m with hkm | hkm
  · -- `q ≥ p + π`: use the interval `[p, p + π]`
    have hmk : (k : ℝ) ≤ m := by exact_mod_cast hkm
    have hqp : p + π ≤ q := by nlinarith
    rcases le_or_gt 0 y with hy0 | hy0
    · refine ⟨p + y, ⟨by linarith [hk.1], by linarith [hm.2]⟩, n, Or.inl hθ⟩
    · refine ⟨p - y, ⟨by linarith [hk.1], by linarith [hm.2]⟩, 2 * k + n, Or.inr ?_⟩
      push_cast
      rw [hθ, hp]; ring
  · -- `q ≤ p - π`: use the interval `[p - π, p]`
    have hmk : (m : ℝ) + 1 ≤ k := by exact_mod_cast hkm
    have hqp : q ≤ p - π := by nlinarith
    rcases le_or_gt y 0 with hy0 | hy0
    · refine ⟨p + y, ⟨by linarith [hm.1], by linarith [hk.2]⟩, n, Or.inl hθ⟩
    · refine ⟨p - y, ⟨by linarith [hm.1], by linarith [hk.2]⟩, 2 * k + n, Or.inr ?_⟩
      push_cast
      rw [hθ, hp]; ring

/-- Length `π` is not enough: the angle `π` is not congruent modulo `2π` to any point of
`[-π/2, π/2]` nor to the negative of one. -/
theorem half_turn_not_covered :
    ¬ ∃ x ∈ Icc (-(π / 2)) (π / 2), ∃ n : ℤ, π = x + n * (2 * π) ∨ π = -x + n * (2 * π) := by
  have hπ : 0 < π := Real.pi_pos
  rintro ⟨x, ⟨hx1, hx2⟩, n, h | h⟩
  · -- `(1 - 2 n) π = x` with `|x| ≤ π / 2`: impossible for an integer `n`
    have hx : x = (1 - 2 * (n : ℝ)) * π := by linarith
    rcases le_or_gt n 0 with hn | hn
    · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
      nlinarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
  · have hx : x = (2 * (n : ℝ) - 1) * π := by linarith
    rcases le_or_gt n 0 with hn | hn
    · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
      nlinarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith

end CollinearScattering
