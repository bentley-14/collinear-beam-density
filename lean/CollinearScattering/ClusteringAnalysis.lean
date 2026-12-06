import Mathlib

/-! # Real analysis on a left half-line

All statements live on `(-∞, τ₁]` with two-sided `HasDerivAt`.

* `exists_tendsto_atBot_of_monotoneOn`: a monotone function bounded below converges at `-∞`.
* `eventually_lt_of_band`: the band lemma (section 10 of the paper)
  (first exit above `b`, last entrance below `a`, crossing cost `(b - a) / C`).
* `tendsto_zero_of_le_deriv`: the budget lemma (a nonnegative uniformly continuous function
  dominated by the derivative of a convergent nondecreasing function tends to `0`).
* `tendsto_deriv_zero`: Barbalat's lemma.
-/

noncomputable section
namespace CollinearScattering.Clustering

open Set Filter Topology

namespace ClusteringAnalysis

/-- Increment bound from a lower bound on the derivative in the interior of `[s, t]`. -/
theorem incr {g g' : ℝ → ℝ} {s t c : ℝ} (hst : s ≤ t)
    (hg : ∀ x ∈ Icc s t, HasDerivAt g (g' x) x) (hc : ∀ x ∈ Ioo s t, c ≤ g' x) :
    c * (t - s) ≤ g t - g s := by
  have key := (convex_Icc s t).mul_sub_le_image_sub_of_le_deriv (f := g)
    (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (C := c) (fun x hx => by
      rw [(hg x (interior_subset hx)).deriv]
      rw [interior_Icc] at hx
      exact hc x hx)
  exact key s (left_mem_Icc.2 hst) t (right_mem_Icc.2 hst) hst

/-- A nonnegative derivative on `(-∞, τ₁]` gives monotonicity there. -/
theorem monotoneOn_of_hasDerivAt {B B' : ℝ → ℝ} {τ₁ : ℝ}
    (hB : ∀ τ ≤ τ₁, HasDerivAt B (B' τ) τ) (hB0 : ∀ τ ≤ τ₁, 0 ≤ B' τ) :
    MonotoneOn B (Iic τ₁) := by
  intro s _ t ht hst
  have := incr (g := B) (c := 0) hst (fun x hx => hB x (hx.2.trans ht))
    (fun x hx => hB0 x (hx.2.le.trans ht))
  linarith

/-- Metric form of convergence at `-∞` for real functions. -/
theorem tendsto_atBot_iff {u : ℝ → ℝ} {a : ℝ} :
    Tendsto u atBot (𝓝 a) ↔ ∀ ε > 0, ∃ N, ∀ n ≤ N, dist (u n) a < ε := by
  rw [Metric.tendsto_nhds]
  simp only [eventually_atBot]

end ClusteringAnalysis

open ClusteringAnalysis

/-- A function monotone and bounded below on `(-∞, τ₁]` converges at `-∞` to a value below all
of its values there. -/
theorem exists_tendsto_atBot_of_monotoneOn {f : ℝ → ℝ} {τ₁ m : ℝ}
    (hmono : MonotoneOn f (Iic τ₁)) (hm : ∀ τ ≤ τ₁, m ≤ f τ) :
    ∃ l, Tendsto f atBot (𝓝 l) ∧ ∀ τ ≤ τ₁, l ≤ f τ := by
  have hbdd : BddBelow (f '' Iic τ₁) := ⟨m, by rintro _ ⟨τ, hτ, rfl⟩; exact hm τ hτ⟩
  have hne : (f '' Iic τ₁).Nonempty := ⟨f τ₁, τ₁, Set.mem_Iic.2 le_rfl, rfl⟩
  have hle : ∀ τ ≤ τ₁, sInf (f '' Iic τ₁) ≤ f τ := fun τ hτ => csInf_le hbdd ⟨τ, hτ, rfl⟩
  refine ⟨sInf (f '' Iic τ₁), tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩, hle⟩
  · filter_upwards [eventually_le_atBot τ₁] with τ hτ
    exact hc.trans_le (hle τ hτ)
  · obtain ⟨_, ⟨τ₀, hτ₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hc
    filter_upwards [eventually_le_atBot τ₀] with τ hτ
    exact (hmono (hτ.trans hτ₀) hτ₀ hτ).trans_lt hlt

/-- **Band lemma.** If `f ≥ a` forces `B' ≥ 1`, and on the band `a ≤ f ≤ b` the
derivative of `f` is controlled by `C B'`, with `B` nondecreasing and bounded below, then
`f < b` for all sufficiently negative times. -/
theorem eventually_lt_of_band {f f' B B' : ℝ → ℝ} {τ₁ a b C m : ℝ} (hab : a < b) (hC : 0 < C)
    (hf : ∀ τ ≤ τ₁, HasDerivAt f (f' τ) τ)
    (hB : ∀ τ ≤ τ₁, HasDerivAt B (B' τ) τ)
    (hB0 : ∀ τ ≤ τ₁, 0 ≤ B' τ) (hBm : ∀ τ ≤ τ₁, m ≤ B τ)
    (hband : ∀ τ ≤ τ₁, a ≤ f τ → f τ ≤ b → |f' τ| ≤ C * B' τ)
    (hpush : ∀ τ ≤ τ₁, a ≤ f τ → 1 ≤ B' τ) :
    ∀ᶠ τ in atBot, f τ < b := by
  have hmono := monotoneOn_of_hasDerivAt hB hB0
  obtain ⟨l, hl, hlB⟩ := exists_tendsto_atBot_of_monotoneOn hmono hBm
  -- `f < a` at arbitrarily negative times, since otherwise `B → -∞`.
  have hlow : ∀ σ, ∃ τ ≤ σ, f τ < a := by
    intro σ
    by_contra hcon
    push_neg at hcon
    have hσ' : min σ τ₁ ≤ τ₁ := min_le_right _ _
    have hBσ := hBm (min σ τ₁) hσ'
    have hτσ : min σ τ₁ - (B (min σ τ₁) - m) - 1 ≤ min σ τ₁ := by linarith
    have hinc := incr (g := B) (g' := B') (c := 1) hτσ
      (fun x hx => hB x (hx.2.trans hσ'))
      (fun x hx => hpush x (hx.2.le.trans hσ') (hcon x (hx.2.le.trans (min_le_left _ _))))
    have := hBm _ (hτσ.trans hσ')
    linarith
  -- a time `σ₀` after which `B` has less than `(b - a) / C` of budget left
  have hbac : 0 < (b - a) / C := div_pos (sub_pos.2 hab) hC
  obtain ⟨N₁, hN₁⟩ := ClusteringAnalysis.tendsto_atBot_iff.1 hl _ hbac
  have hσ₀ : min N₁ τ₁ ≤ τ₁ := min_le_right _ _
  have hBσ₀ : (B (min N₁ τ₁) - l) * C < b - a := by
    have := hN₁ (min N₁ τ₁) (min_le_left _ _)
    rw [Real.dist_eq] at this
    exact (lt_div_iff₀ hC).1 ((le_abs_self _).trans_lt this)
  filter_upwards [eventually_le_atBot (min N₁ τ₁)] with τ hτ
  by_contra hcon
  push_neg at hcon
  have hτ1 : τ ≤ τ₁ := hτ.trans hσ₀
  obtain ⟨τ', hτ'τ, hτ'a⟩ := hlow τ
  have hfc : ContinuousOn f (Iic τ₁) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  -- first time `u₂` in `[τ', τ]` with `f ≥ b`
  have hS₂cl : IsClosed (Icc τ' τ ∩ f ⁻¹' Ici b) :=
    (hfc.mono fun x hx => hx.2.trans hτ1).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici
  have hS₂c : IsCompact (Icc τ' τ ∩ f ⁻¹' Ici b) :=
    isCompact_Icc.of_isClosed_subset hS₂cl inter_subset_left
  have hu₂ : sInf (Icc τ' τ ∩ f ⁻¹' Ici b) ∈ Icc τ' τ ∩ f ⁻¹' Ici b :=
    hS₂c.sInf_mem ⟨τ, ⟨hτ'τ, le_rfl⟩, hcon⟩
  set u₂ := sInf (Icc τ' τ ∩ f ⁻¹' Ici b) with hu₂def
  have hu₂min : ∀ x ∈ Icc τ' τ ∩ f ⁻¹' Ici b, u₂ ≤ x := fun x hx => csInf_le hS₂c.bddBelow hx
  have hu₂τ1 : u₂ ≤ τ₁ := hu₂.1.2.trans hτ1
  -- last time `u₁` in `[τ', u₂]` with `f ≤ a`
  have hS₁cl : IsClosed (Icc τ' u₂ ∩ f ⁻¹' Iic a) :=
    (hfc.mono fun x hx => hx.2.trans hu₂τ1).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic
  have hS₁c : IsCompact (Icc τ' u₂ ∩ f ⁻¹' Iic a) :=
    isCompact_Icc.of_isClosed_subset hS₁cl inter_subset_left
  have hu₁ : sSup (Icc τ' u₂ ∩ f ⁻¹' Iic a) ∈ Icc τ' u₂ ∩ f ⁻¹' Iic a :=
    hS₁c.sSup_mem ⟨τ', ⟨le_rfl, hu₂.1.1⟩, hτ'a.le⟩
  set u₁ := sSup (Icc τ' u₂ ∩ f ⁻¹' Iic a) with hu₁def
  have hu₁max : ∀ x ∈ Icc τ' u₂ ∩ f ⁻¹' Iic a, x ≤ u₁ := fun x hx => le_csSup hS₁c.bddAbove hx
  -- on `(u₁, u₂)` the orbit is in the band, so `C B - f` is nondecreasing on `[u₁, u₂]`
  have key := incr (g := fun x => C * B x - f x) (g' := fun x => C * B' x - f' x) (c := 0)
    hu₁.1.2
    (fun x hx => ((hB x (hx.2.trans hu₂τ1)).const_mul C).sub (hf x (hx.2.trans hu₂τ1)))
    (fun x hx => by
      have hxτ1 : x ≤ τ₁ := hx.2.le.trans hu₂τ1
      have hxb : f x < b := by
        by_contra h
        push_neg at h
        have := hu₂min x ⟨⟨hu₁.1.1.trans hx.1.le, hx.2.le.trans hu₂.1.2⟩, h⟩
        linarith [hx.2]
      have hxa : a < f x := by
        by_contra h
        push_neg at h
        have := hu₁max x ⟨⟨hu₁.1.1.trans hx.1.le, hx.2.le⟩, h⟩
        linarith [hx.1]
      have h1 := hband x hxτ1 hxa.le hxb.le
      have h2 := le_abs_self (f' x)
      show 0 ≤ C * B' x - f' x
      linarith)
  simp only [zero_mul] at key
  have hfu₁ : f u₁ ≤ a := hu₁.2
  have hfu₂ : b ≤ f u₂ := hu₂.2
  have hBu₂ : B u₂ ≤ B (min N₁ τ₁) := hmono hu₂τ1 hσ₀ (hu₂.1.2.trans hτ)
  have hBu₁ : l ≤ B u₁ := hlB u₁ (hu₁.1.2.trans hu₂τ1)
  have hmul : C * (B u₂ - B u₁) ≤ C * (B (min N₁ τ₁) - l) :=
    mul_le_mul_of_nonneg_left (by linarith) hC.le
  nlinarith

/-- **Budget lemma.** A nonnegative uniformly continuous function dominated by the
derivative of a function bounded below tends to `0` at `-∞`. -/
theorem tendsto_zero_of_le_deriv {φ B B' : ℝ → ℝ} {τ₁ m : ℝ}
    (hB : ∀ τ ≤ τ₁, HasDerivAt B (B' τ) τ) (hBm : ∀ τ ≤ τ₁, m ≤ B τ)
    (hφ0 : ∀ τ ≤ τ₁, 0 ≤ φ τ) (hφB : ∀ τ ≤ τ₁, φ τ ≤ B' τ)
    (huc : UniformContinuousOn φ (Iic τ₁)) :
    Tendsto φ atBot (𝓝 0) := by
  have hmono := monotoneOn_of_hasDerivAt hB (fun τ hτ => (hφ0 τ hτ).trans (hφB τ hτ))
  obtain ⟨l, hl, -⟩ := exists_tendsto_atBot_of_monotoneOn hmono hBm
  rw [ClusteringAnalysis.tendsto_atBot_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδφ⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (half_pos hε)
  have hd0 : 0 < δ / 2 := half_pos hδ
  obtain ⟨N₁, hN₁⟩ := ClusteringAnalysis.tendsto_atBot_iff.1 hl (ε * (δ / 2) / 4) (by positivity)
  refine ⟨min N₁ τ₁ - δ / 2, fun τ hτ => ?_⟩
  have hτd : τ + δ / 2 ≤ min N₁ τ₁ := by linarith
  have hτ1 : τ + δ / 2 ≤ τ₁ := hτd.trans (min_le_right _ _)
  have hτN : τ + δ / 2 ≤ N₁ := hτd.trans (min_le_left _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hφ0 τ (by linarith))]
  by_contra hcon
  push_neg at hcon
  have hclose : ∀ x ∈ Icc τ (τ + δ / 2), |φ x - φ τ| < ε / 2 := by
    intro x hx
    have := hδφ x (hx.2.trans hτ1) τ (by linarith : τ ≤ τ₁)
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    rwa [Real.dist_eq] at this
  have hBa := hN₁ τ (by linarith)
  have hBb := hN₁ (τ + δ / 2) hτN
  rw [Real.dist_eq, abs_lt] at hBa hBb
  have hinc := incr (g := B) (g' := B') (c := ε / 2) (by linarith : τ ≤ τ + δ / 2)
    (fun x hx => hB x (hx.2.trans hτ1))
    (fun x hx => by
      have h1 := hclose x (Ioo_subset_Icc_self hx)
      rw [abs_lt] at h1
      have h2 := hφB x (hx.2.le.trans hτ1)
      linarith [h1.1])
  have hring : ε / 2 * (τ + δ / 2 - τ) = ε * (δ / 2) / 2 := by ring
  linarith

/-- **Barbalat's lemma** on a left half-line. If `Q → 0` at `-∞` and `Q' = ψ` is uniformly
continuous on `(-∞, τ₁]`, then `ψ → 0` at `-∞`. -/
theorem tendsto_deriv_zero {Q ψ : ℝ → ℝ} {τ₁ : ℝ}
    (hQ : ∀ τ ≤ τ₁, HasDerivAt Q (ψ τ) τ) (hQ0 : Tendsto Q atBot (𝓝 0))
    (huc : UniformContinuousOn ψ (Iic τ₁)) :
    Tendsto ψ atBot (𝓝 0) := by
  rw [ClusteringAnalysis.tendsto_atBot_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδψ⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (half_pos hε)
  have hd0 : 0 < δ / 2 := half_pos hδ
  obtain ⟨N₁, hN₁⟩ := ClusteringAnalysis.tendsto_atBot_iff.1 hQ0 (ε * (δ / 2) / 4) (by positivity)
  refine ⟨min N₁ τ₁ - δ / 2, fun τ hτ => ?_⟩
  have hτd : τ + δ / 2 ≤ min N₁ τ₁ := by linarith
  have hτ1 : τ + δ / 2 ≤ τ₁ := hτd.trans (min_le_right _ _)
  have hτN : τ + δ / 2 ≤ N₁ := hτd.trans (min_le_left _ _)
  rw [Real.dist_eq, sub_zero]
  by_contra hcon
  push_neg at hcon
  have hclose : ∀ x ∈ Icc τ (τ + δ / 2), |ψ x - ψ τ| < ε / 2 := by
    intro x hx
    have := hδψ x (hx.2.trans hτ1) τ (by linarith : τ ≤ τ₁)
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    rwa [Real.dist_eq] at this
  have hQa := hN₁ τ (by linarith)
  have hQb := hN₁ (τ + δ / 2) hτN
  rw [Real.dist_eq, sub_zero, abs_lt] at hQa hQb
  have hder : ∀ x ∈ Icc τ (τ + δ / 2), HasDerivAt Q (ψ x) x :=
    fun x hx => hQ x (hx.2.trans hτ1)
  have hring : ε / 2 * (τ + δ / 2 - τ) = ε * (δ / 2) / 2 := by ring
  rcases le_abs'.1 hcon with h | h
  · have hinc := incr (g := fun x => -Q x) (g' := fun x => -ψ x) (c := ε / 2)
      (by linarith : τ ≤ τ + δ / 2) (fun x hx => (hder x hx).neg)
      (fun x hx => by
        have h1 := hclose x (Ioo_subset_Icc_self hx)
        rw [abs_lt] at h1
        show ε / 2 ≤ -ψ x
        linarith [h1.2])
    linarith
  · have hinc := incr (g := Q) (g' := ψ) (c := ε / 2) (by linarith : τ ≤ τ + δ / 2) hder
      (fun x hx => by
        have h1 := hclose x (Ioo_subset_Icc_self hx)
        rw [abs_lt] at h1
        linarith [h1.1])
    linarith

end CollinearScattering.Clustering
