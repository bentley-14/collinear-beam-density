import Mathlib

/-!
# Topology helpers for the shape clustering

Depends only on
Mathlib.

* `lipschitz_of_deriv_bound`: a derivative bound on a left half-line gives a Lipschitz bound.
* `uniformContinuousOn_comp`: if a Lipschitz curve stays in a compact set `K` and `Φ` is
  continuous on `K`, then `Φ ∘ y` is uniformly continuous on the half-line (Heine-Cantor).
* `tendsto_infDist_of_gauge`: a continuous gauge on a compact set whose zeros lie in `A`, tending
  to `0` along a curve that eventually stays in the compact set, forces the distance to `A` to
  tend to `0`.
-/

namespace CollinearScattering.Clustering

open Set Filter Topology

/-- A derivative bound on `Iic τ₁` gives a Lipschitz bound there. -/
theorem lipschitz_of_deriv_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y y' : ℝ → E} {τ₁ L : ℝ}
    (hy : ∀ τ ≤ τ₁, HasDerivAt y (y' τ) τ) (hL : ∀ τ ≤ τ₁, ‖y' τ‖ ≤ L) :
    ∀ s ≤ τ₁, ∀ t ≤ τ₁, ‖y s - y t‖ ≤ L * |s - t| := by
  have key : ∀ s ≤ τ₁, ∀ t ≤ s, ‖y s - y t‖ ≤ L * |s - t| := by
    intro s hs t hts
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := y) (f' := y') (a := t) (b := s)
      (C := L) (fun x hx => (hy x (hx.2.trans hs)).hasDerivWithinAt)
      (fun x hx => hL x (hx.2.le.trans hs)) s ⟨hts, le_rfl⟩
    rwa [abs_of_nonneg (sub_nonneg.mpr hts)]
  intro s hs t ht
  rcases le_total t s with hts | hst
  · exact key s hs t hts
  · rw [norm_sub_rev, abs_sub_comm]
    exact key t ht s hst

/-- Uniform continuity of `Φ ∘ y` on `Iic τ₁`, for `Φ` continuous on a compact set `K` that
contains the Lipschitz curve `y`. -/
theorem uniformContinuousOn_comp {y : ℝ → Fin 6 → ℝ} {K : Set (Fin 6 → ℝ)} {τ₁ L : ℝ}
    {Φ : (Fin 6 → ℝ) → ℝ}
    (hK : IsCompact K) (hΦ : ContinuousOn Φ K) (hyK : ∀ τ ≤ τ₁, y τ ∈ K)
    (hLip : ∀ s ≤ τ₁, ∀ t ≤ τ₁, ‖y s - y t‖ ≤ L * |s - t|) :
    UniformContinuousOn (fun τ => Φ (y τ)) (Iic τ₁) := by
  have hu := hK.uniformContinuousOn_of_continuous hΦ
  rw [Metric.uniformContinuousOn_iff] at hu ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδu⟩ := hu ε hε
  have hL1 : 0 < |L| + 1 := by positivity
  refine ⟨δ / (|L| + 1), div_pos hδ hL1, fun s hs t ht hst => ?_⟩
  apply hδu (y s) (hyK s hs) (y t) (hyK t ht)
  rw [dist_eq_norm]
  have h1 := hLip s hs t ht
  have h2 : L * |s - t| ≤ (|L| + 1) * |s - t| :=
    mul_le_mul_of_nonneg_right ((le_abs_self L).trans (by linarith)) (abs_nonneg _)
  have h3 : (|L| + 1) * |s - t| < δ := by
    rw [Real.dist_eq] at hst
    rwa [lt_div_iff₀ hL1, mul_comm] at hst
  linarith

/-- **Distance by a gauge.** A continuous gauge `h` on a compact set `K`, whose zeros in `K` lie
in `A`, tending to `0` along a curve `z` that eventually stays in `K`, gives
`infDist (z τ) A → 0`. -/
theorem tendsto_infDist_of_gauge {K A : Set ℂ} {h : ℂ → ℝ} {z : ℝ → ℂ}
    (hK : IsCompact K) (hh : ContinuousOn h K) (hzero : ∀ w ∈ K, h w = 0 → w ∈ A)
    (hzK : ∀ᶠ τ in atBot, z τ ∈ K) (hlim : Tendsto (fun τ => |h (z τ)|) atBot (𝓝 0)) :
    Tendsto (fun τ => Metric.infDist (z τ) A) atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set S : Set ℂ := K ∩ {w | ε ≤ Metric.infDist w A} with hS
  have hSc : IsCompact S :=
    hK.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt A))
  have hfar : ∀ w ∈ S, w ∉ A := by
    intro w hw hwA
    have h0 := Metric.infDist_zero_of_mem hwA
    have := hw.2
    simp only [mem_setOf_eq] at this
    linarith
  -- a positive lower bound `m` of `|h|` on `S` (any `m` works if `S` is empty)
  obtain ⟨m, hm, hmS⟩ : ∃ m : ℝ, 0 < m ∧ ∀ w ∈ S, m ≤ |h w| := by
    rcases S.eq_empty_or_nonempty with hSe | hSn
    · exact ⟨1, one_pos, fun w hw => by rw [hSe] at hw; exact absurd hw (Set.notMem_empty w)⟩
    · have hcont : ContinuousOn (fun w => |h w|) S :=
        (hh.mono inter_subset_left).abs
      obtain ⟨w₀, hw₀, hmin⟩ := hSc.exists_isMinOn hSn hcont
      refine ⟨|h w₀|, ?_, fun w hw => hmin hw⟩
      apply abs_pos.mpr
      intro h0
      exact hfar w₀ hw₀ (hzero w₀ hw₀.1 h0)
  have hsmall : ∀ᶠ τ in atBot, |h (z τ)| < m := by
    have := (Metric.tendsto_nhds.mp hlim) m hm
    filter_upwards [this] with τ hτ
    rw [Real.dist_eq, sub_zero, abs_abs] at hτ
    exact hτ
  filter_upwards [hzK, hsmall] with τ hτK hτs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  by_contra hcon
  push_neg at hcon
  have := hmS (z τ) ⟨hτK, hcon⟩
  linarith

end CollinearScattering.Clustering
