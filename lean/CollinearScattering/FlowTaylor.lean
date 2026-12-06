import CollinearScattering.Variations
import CollinearScattering.RestPointsC1
import CollinearScattering.ManifoldDerivative
import CollinearScattering.BeamFamily

/-!
# A quantitative first-order Taylor expansion of a flow in the initial condition

Mathlib has existence, uniqueness and Gronwall's inequality for ODEs, but not the
differentiability of the flow in the initial condition. This file proves the quantitative
statement that is needed: along a base solution `y₀` on a compact time interval `[l, r]`,
solutions starting near `y₀ l` differ from `y₀` by a solution of the linearized equation, up to a
quadratic error.

General field `F` on a normed space (hypotheses on the closed `ρ`-balls around `y₀ t`):

* `norm_sub_le_of_mem_balls`: Gronwall for two solutions inside the balls.
* `norm_sub_le_of_near`: a solution starting close enough to `y₀ l` stays in the balls, with
  the exponential bound (a continuity argument).
* `two_point_taylor`: for two solutions `y₁`, `y₂` near `y₀` and a variation `w` along `y₀`
  with `w l = y₂ l - y₁ l`,
  `‖y₂ t - y₁ t - w t‖ ≤ K₂ (r - l) e^{3K(r-l)} (‖y₁ l - y₀ l‖ + ‖y₂ l - y₀ l‖) ‖y₂ l - y₁ l‖`.
* `one_point_taylor`, `flow_taylor`, `flow_taylor_one`, `eq_of_near`: the consequences in the
  form `∃ δ > 0, ∃ C ≥ 0`.
* `exists_solution_near`, `flow_taylor_exists`: existence of the nearby solutions on `[l, r]`
  (complete space), by a cut-off with the radial retraction `retr`.

Linear equations with continuous coefficients (not necessarily bounded):

* `exists_linear_solution_zero`, `exists_linear_solution`, `linear_solution_unique`.

The reduced field (`Reduced.fieldVec`):

* `contDiffAt_two_fieldVec`: it is `C²` at every regular state; `isOpen_regular`.
* `exists_tube_bounds`: along a solution, on `[l, r]`, uniform bounds on the first derivative and
  a Lipschitz bound of the derivative at the centre, on balls of a fixed radius.
* `reduced_flow_taylor`, `reduced_flow_taylor_one`, `reduced_eq_of_near`,
  `reduced_flow_exists`: the Taylor expansion along a solution `q`, with the variations
  `IsVariation q`, and existence of the nearby solutions.
* `exists_variation`, `variation_unique`: variations with a prescribed value at one time.
* `transit q l r`: the linear map `w l ↦ w r`, `transit_apply`, `transit_transit`,
  `transitEquiv`, `reduced_flow_taylor_transit`.
-/

open Set Filter Topology Metric

namespace CollinearScattering.FlowTaylor

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Gronwall bound with zero initial value is at most `c x exp (K x)`. -/
theorem gronwallBound_zero_le {K c x : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) :
    gronwallBound 0 K c x ≤ c * x * Real.exp (K * x) := by
  rcases eq_or_lt_of_le hK with h | h
  · rw [← h, gronwallBound_K0]
    simp
  · rw [gronwallBound_of_K_ne_0 h.ne']
    simp only [zero_mul, zero_add]
    have he : Real.exp (-(K * x)) * Real.exp (K * x) = 1 := by
      rw [← Real.exp_add]; simp
    have h1 : Real.exp (K * x) - 1 ≤ K * x * Real.exp (K * x) := by
      have := Real.add_one_le_exp (-(K * x))
      nlinarith [Real.exp_pos (K * x)]
    rw [div_mul_eq_mul_div, div_le_iff₀ h]
    have := mul_le_mul_of_nonneg_left h1 hc
    nlinarith

/-- **Gronwall for two solutions inside the balls around `y₀`.** -/
theorem norm_sub_le_of_mem_balls {F : E → E} {y₀ y₁ y₂ : ℝ → E} {l T ρ K : ℝ}
    (hF : ∀ t ∈ Icc l T, ∀ ξ ∈ closedBall (y₀ t) ρ, DifferentiableAt ℝ F ξ)
    (hFK : ∀ t ∈ Icc l T, ∀ ξ ∈ closedBall (y₀ t) ρ, ‖fderiv ℝ F ξ‖ ≤ K)
    (hy₁ : ∀ t ∈ Icc l T, HasDerivAt y₁ (F (y₁ t)) t)
    (hy₂ : ∀ t ∈ Icc l T, HasDerivAt y₂ (F (y₂ t)) t)
    (h₁ : ∀ t ∈ Ico l T, y₁ t ∈ closedBall (y₀ t) ρ)
    (h₂ : ∀ t ∈ Ico l T, y₂ t ∈ closedBall (y₀ t) ρ) :
    ∀ t ∈ Icc l T, ‖y₂ t - y₁ t‖ ≤ ‖y₂ l - y₁ l‖ * Real.exp (K * (t - l)) := by
  have hc : ContinuousOn (fun t => y₂ t - y₁ t) (Icc l T) := fun t ht =>
    ((hy₂ t ht).sub (hy₁ t ht)).continuousAt.continuousWithinAt
  have hder : ∀ t ∈ Ico l T, HasDerivWithinAt (fun t => y₂ t - y₁ t)
      (F (y₂ t) - F (y₁ t)) (Ici t) t := fun t ht =>
    ((hy₂ t ⟨ht.1, ht.2.le⟩).sub (hy₁ t ⟨ht.1, ht.2.le⟩)).hasDerivWithinAt
  have hbd : ∀ t ∈ Ico l T, ‖F (y₂ t) - F (y₁ t)‖ ≤ K * ‖y₂ t - y₁ t‖ + 0 := by
    intro t ht
    have ht' : t ∈ Icc l T := ⟨ht.1, ht.2.le⟩
    rw [add_zero]
    exact (convex_closedBall (y₀ t) ρ).norm_image_sub_le_of_norm_fderiv_le
      (hF t ht') (hFK t ht') (h₁ t ht) (h₂ t ht)
  intro t ht
  have := norm_le_gronwallBound_of_norm_deriv_right_le hc hder le_rfl hbd t ht
  rw [gronwallBound_ε0] at this
  exact this

/-- **A solution starting close to the base solution stays in the balls**, with the
exponential bound. -/
theorem norm_sub_le_of_near {F : E → E} {y₀ y : ℝ → E} {l r ρ K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ t ∈ Icc l r, ∀ ξ ∈ closedBall (y₀ t) ρ, DifferentiableAt ℝ F ξ)
    (hFK : ∀ t ∈ Icc l r, ∀ ξ ∈ closedBall (y₀ t) ρ, ‖fderiv ℝ F ξ‖ ≤ K)
    (hy₀ : ∀ t ∈ Icc l r, HasDerivAt y₀ (F (y₀ t)) t)
    (hy : ∀ t ∈ Icc l r, HasDerivAt y (F (y t)) t)
    (hnear : ‖y l - y₀ l‖ * Real.exp (K * (r - l)) < ρ) :
    ∀ t ∈ Icc l r, ‖y t - y₀ t‖ ≤ ‖y l - y₀ l‖ * Real.exp (K * (t - l)) := by
  have hρ : 0 ≤ ρ := le_trans (by positivity) hnear.le
  have hcen : ∀ t, y₀ t ∈ closedBall (y₀ t) ρ := fun t => mem_closedBall_self hρ
  have key : ∀ T ≤ r, (∀ t ∈ Ico l T, y t ∈ closedBall (y₀ t) ρ) →
      ∀ t ∈ Icc l T, ‖y t - y₀ t‖ ≤ ‖y l - y₀ l‖ * Real.exp (K * (t - l)) := by
    intro T hT hin
    exact norm_sub_le_of_mem_balls (F := F) (y₀ := y₀) (y₁ := y₀) (y₂ := y)
      (fun t ht => hF t ⟨ht.1, ht.2.trans hT⟩) (fun t ht => hFK t ⟨ht.1, ht.2.trans hT⟩)
      (fun t ht => hy₀ t ⟨ht.1, ht.2.trans hT⟩) (fun t ht => hy t ⟨ht.1, ht.2.trans hT⟩)
      (fun t _ => hcen t) hin
  have hexp : ∀ t ∈ Icc l r, ‖y l - y₀ l‖ * Real.exp (K * (t - l)) < ρ := by
    intro t ht
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (norm_nonneg _)) hnear
    exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK
  have hall : ∀ t ∈ Icc l r, ‖y t - y₀ t‖ < ρ := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨t₁, ht₁, ht₁ρ⟩ := hcon
    have hcont : ContinuousOn (fun t => ‖y t - y₀ t‖) (Icc l r) := fun t ht =>
      ((hy t ht).sub (hy₀ t ht)).continuousAt.norm.continuousWithinAt
    have hBc : IsClosed (Icc l r ∩ (fun t => ‖y t - y₀ t‖) ⁻¹' Ici ρ) :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hBne : (Icc l r ∩ (fun t => ‖y t - y₀ t‖) ⁻¹' Ici ρ).Nonempty := ⟨t₁, ht₁, ht₁ρ⟩
    have hBb : BddBelow (Icc l r ∩ (fun t => ‖y t - y₀ t‖) ⁻¹' Ici ρ) :=
      ⟨l, fun t ht => ht.1.1⟩
    have hτ := hBc.csInf_mem hBne hBb
    obtain ⟨τ, hτdef⟩ : ∃ τ, τ = sInf (Icc l r ∩ (fun t => ‖y t - y₀ t‖) ⁻¹' Ici ρ) :=
      ⟨_, rfl⟩
    rw [← hτdef] at hτ
    have hbefore : ∀ t ∈ Ico l τ, y t ∈ closedBall (y₀ t) ρ := by
      intro t ht
      rw [mem_closedBall, dist_eq_norm]
      by_contra hc
      push_neg at hc
      have : τ ≤ t := by
        rw [hτdef]
        exact csInf_le hBb ⟨⟨ht.1, ht.2.le.trans hτ.1.2⟩, hc.le⟩
      linarith [ht.2]
    have h1 := key τ hτ.1.2 hbefore τ ⟨hτ.1.1, le_rfl⟩
    have h2 := hexp τ hτ.1
    have h3 : ρ ≤ ‖y τ - y₀ τ‖ := hτ.2
    linarith
  exact key r le_rfl (fun t ht => by
    rw [mem_closedBall, dist_eq_norm]; exact (hall t ⟨ht.1, ht.2.le⟩).le)

/-- **The first variation with a quadratic remainder, two-point form.** Let `y₀` be a solution
of `y' = F y` on `[l, r]`, and assume that on the closed `ρ`-ball around each `y₀ t` the field
is differentiable, `‖DF‖ ≤ K`, and `‖DF ξ - DF (y₀ t)‖ ≤ K₂ ‖ξ - y₀ t‖`. Let `y₁`, `y₂` be
solutions starting close to `y₀ l`, and `w` a solution of the linearized equation along `y₀`
with `w l = y₂ l - y₁ l`. Then `y₂ - y₁ - w` is quadratically small. -/
theorem two_point_taylor {F : E → E} {y₀ y₁ y₂ w : ℝ → E} {l r ρ K K₂ : ℝ}
    (hK : 0 ≤ K) (hK₂ : 0 ≤ K₂)
    (hF : ∀ t ∈ Icc l r, ∀ ξ ∈ closedBall (y₀ t) ρ, DifferentiableAt ℝ F ξ)
    (hFK : ∀ t ∈ Icc l r, ∀ ξ ∈ closedBall (y₀ t) ρ, ‖fderiv ℝ F ξ‖ ≤ K)
    (hFK₂ : ∀ t ∈ Icc l r, ∀ ξ ∈ closedBall (y₀ t) ρ,
      ‖fderiv ℝ F ξ - fderiv ℝ F (y₀ t)‖ ≤ K₂ * ‖ξ - y₀ t‖)
    (hy₀ : ∀ t ∈ Icc l r, HasDerivAt y₀ (F (y₀ t)) t)
    (hy₁ : ∀ t ∈ Icc l r, HasDerivAt y₁ (F (y₁ t)) t)
    (hy₂ : ∀ t ∈ Icc l r, HasDerivAt y₂ (F (y₂ t)) t)
    (hn₁ : ‖y₁ l - y₀ l‖ * Real.exp (K * (r - l)) < ρ)
    (hn₂ : ‖y₂ l - y₀ l‖ * Real.exp (K * (r - l)) < ρ)
    (hw : ∀ t ∈ Icc l r, HasDerivAt w (fderiv ℝ F (y₀ t) (w t)) t)
    (hw0 : w l = y₂ l - y₁ l) :
    ∀ t ∈ Icc l r, ‖y₂ t - y₁ t - w t‖ ≤ K₂ * (r - l) * Real.exp (K * (r - l)) ^ 3 *
      ((‖y₁ l - y₀ l‖ + ‖y₂ l - y₀ l‖) * ‖y₂ l - y₁ l‖) := by
  obtain ⟨E1, hE1⟩ : ∃ E1, E1 = Real.exp (K * (r - l)) := ⟨_, rfl⟩
  obtain ⟨ε₁, hε₁⟩ : ∃ ε, ε = ‖y₁ l - y₀ l‖ := ⟨_, rfl⟩
  obtain ⟨ε₂, hε₂⟩ : ∃ ε, ε = ‖y₂ l - y₀ l‖ := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = ‖y₂ l - y₁ l‖ := ⟨_, rfl⟩
  rw [← hE1, ← hε₁, ← hε₂, ← hη]
  rw [← hE1, ← hε₁] at hn₁
  rw [← hE1, ← hε₂] at hn₂
  have hE1p : 0 < E1 := hE1 ▸ Real.exp_pos _
  have hε₁0 : 0 ≤ ε₁ := hε₁ ▸ norm_nonneg _
  have hε₂0 : 0 ≤ ε₂ := hε₂ ▸ norm_nonneg _
  have hη0 : 0 ≤ η := hη ▸ norm_nonneg _
  have hexp : ∀ t ∈ Icc l r, Real.exp (K * (t - l)) ≤ E1 := fun t ht => by
    rw [hE1]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK)
  have hd₁ := norm_sub_le_of_near hK hF hFK hy₀ hy₁ (by rw [← hE1, ← hε₁]; exact hn₁)
  have hd₂ := norm_sub_le_of_near hK hF hFK hy₀ hy₂ (by rw [← hE1, ← hε₂]; exact hn₂)
  have hd₁' : ∀ t ∈ Icc l r, ‖y₁ t - y₀ t‖ ≤ ε₁ * E1 := fun t ht => by
    rw [hε₁]; exact (hd₁ t ht).trans (mul_le_mul_of_nonneg_left (hexp t ht) (norm_nonneg _))
  have hd₂' : ∀ t ∈ Icc l r, ‖y₂ t - y₀ t‖ ≤ ε₂ * E1 := fun t ht => by
    rw [hε₂]; exact (hd₂ t ht).trans (mul_le_mul_of_nonneg_left (hexp t ht) (norm_nonneg _))
  have hρ₁ : ε₁ * E1 ≤ ρ := hn₁.le
  have hρ₂ : ε₂ * E1 ≤ ρ := hn₂.le
  have hm₁ : ∀ t ∈ Icc l r, y₁ t ∈ closedBall (y₀ t) ρ := fun t ht => by
    rw [mem_closedBall, dist_eq_norm]; exact (hd₁' t ht).trans hρ₁
  have hm₂ : ∀ t ∈ Icc l r, y₂ t ∈ closedBall (y₀ t) ρ := fun t ht => by
    rw [mem_closedBall, dist_eq_norm]; exact (hd₂' t ht).trans hρ₂
  have hΔ := norm_sub_le_of_mem_balls (F := F) (y₀ := y₀) (y₁ := y₁) (y₂ := y₂) hF hFK hy₁ hy₂
    (fun t ht => hm₁ t ⟨ht.1, ht.2.le⟩) (fun t ht => hm₂ t ⟨ht.1, ht.2.le⟩)
  have hΔ' : ∀ t ∈ Icc l r, ‖y₂ t - y₁ t‖ ≤ η * E1 := fun t ht => by
    rw [hη]; exact (hΔ t ht).trans (mul_le_mul_of_nonneg_left (hexp t ht) (norm_nonneg _))
  -- the defect of linearity of `F`
  have hdef : ∀ t ∈ Icc l r, ‖F (y₂ t) - F (y₁ t) - fderiv ℝ F (y₀ t) (y₂ t - y₁ t)‖
      ≤ K₂ * ((ε₁ + ε₂) * E1) * (η * E1) := by
    intro t ht
    obtain ⟨R, hR⟩ : ∃ R, R = max ‖y₁ t - y₀ t‖ ‖y₂ t - y₀ t‖ := ⟨_, rfl⟩
    have hRρ : R ≤ ρ := hR ▸ max_le ((hd₁' t ht).trans hρ₁) ((hd₂' t ht).trans hρ₂)
    have hRs : R ≤ (ε₁ + ε₂) * E1 := by
      rw [hR, add_mul]
      exact max_le ((hd₁' t ht).trans (by nlinarith)) ((hd₂' t ht).trans (by nlinarith))
    have hsub : closedBall (y₀ t) R ⊆ closedBall (y₀ t) ρ := closedBall_subset_closedBall hRρ
    have h1 : y₁ t ∈ closedBall (y₀ t) R := by
      rw [mem_closedBall, dist_eq_norm, hR]; exact le_max_left _ _
    have h2 : y₂ t ∈ closedBall (y₀ t) R := by
      rw [mem_closedBall, dist_eq_norm, hR]; exact le_max_right _ _
    have hmv := (convex_closedBall (y₀ t) R).norm_image_sub_le_of_norm_fderiv_le'
      (f := F) (φ := fderiv ℝ F (y₀ t)) (C := K₂ * ((ε₁ + ε₂) * E1))
      (fun ξ hξ => hF t ht ξ (hsub hξ))
      (fun ξ hξ => by
        refine (hFK₂ t ht ξ (hsub hξ)).trans (mul_le_mul_of_nonneg_left ?_ hK₂)
        rw [mem_closedBall, dist_eq_norm] at hξ
        exact hξ.trans hRs) h1 h2
    refine hmv.trans (mul_le_mul_of_nonneg_left (hΔ' t ht) (by positivity))
  -- Gronwall for the remainder
  obtain ⟨c, hc⟩ : ∃ c, c = K₂ * ((ε₁ + ε₂) * E1) * (η * E1) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hcont : ContinuousOn (fun t => y₂ t - y₁ t - w t) (Icc l r) := fun t ht =>
    (((hy₂ t ht).sub (hy₁ t ht)).sub (hw t ht)).continuousAt.continuousWithinAt
  have hder : ∀ t ∈ Ico l r, HasDerivWithinAt (fun t => y₂ t - y₁ t - w t)
      (F (y₂ t) - F (y₁ t) - fderiv ℝ F (y₀ t) (w t)) (Ici t) t := fun t ht =>
    (((hy₂ t ⟨ht.1, ht.2.le⟩).sub (hy₁ t ⟨ht.1, ht.2.le⟩)).sub
      (hw t ⟨ht.1, ht.2.le⟩)).hasDerivWithinAt
  have hbound : ∀ t ∈ Ico l r, ‖F (y₂ t) - F (y₁ t) - fderiv ℝ F (y₀ t) (w t)‖
      ≤ K * ‖y₂ t - y₁ t - w t‖ + c := by
    intro t ht
    have ht' : t ∈ Icc l r := ⟨ht.1, ht.2.le⟩
    have e : F (y₂ t) - F (y₁ t) - fderiv ℝ F (y₀ t) (w t)
        = (F (y₂ t) - F (y₁ t) - fderiv ℝ F (y₀ t) (y₂ t - y₁ t))
          + fderiv ℝ F (y₀ t) (y₂ t - y₁ t - w t) := by
      rw [map_sub (fderiv ℝ F (y₀ t)) (y₂ t - y₁ t) (w t)]; abel
    have hA : ‖fderiv ℝ F (y₀ t) (y₂ t - y₁ t - w t)‖ ≤ K * ‖y₂ t - y₁ t - w t‖ :=
      le_trans ((fderiv ℝ F (y₀ t)).le_opNorm _) (mul_le_mul_of_nonneg_right
        (hFK t ht' (y₀ t) (mem_closedBall_self (le_trans (by positivity) hρ₁)))
        (norm_nonneg _))
    rw [e, hc]
    exact (norm_add_le _ _).trans (by linarith [hdef t ht'])
  have h0 : ‖y₂ l - y₁ l - w l‖ ≤ 0 := by rw [hw0, sub_self, norm_zero]
  intro t ht
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hcont hder h0 hbound t ht
  have hg2 := gronwallBound_zero_le hK hc0 (K := K) (c := c)
    (x := t - l)
  have hlt : t - l ≤ r - l := by linarith [ht.2]
  have hg3 : c * (t - l) * Real.exp (K * (t - l)) ≤ c * (r - l) * E1 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hlt hc0) (hexp t ht) (Real.exp_pos _).le
      (mul_nonneg hc0 (by linarith [ht.1, ht.2]))
  have hfin : c * (r - l) * E1 = K₂ * (r - l) * E1 ^ 3 * ((ε₁ + ε₂) * η) := by
    rw [hc]; ring
  linarith

/-- **The first variation with a quadratic remainder, one-point form.** -/
theorem one_point_taylor {F : E → E} {y₀ y w : ℝ → E} {l r ρ K K₂ : ℝ}
    (hK : 0 ≤ K) (hK₂ : 0 ≤ K₂)
    (hF : ∀ t ∈ Icc l r, ∀ ξ ∈ closedBall (y₀ t) ρ, DifferentiableAt ℝ F ξ)
    (hFK : ∀ t ∈ Icc l r, ∀ ξ ∈ closedBall (y₀ t) ρ, ‖fderiv ℝ F ξ‖ ≤ K)
    (hFK₂ : ∀ t ∈ Icc l r, ∀ ξ ∈ closedBall (y₀ t) ρ,
      ‖fderiv ℝ F ξ - fderiv ℝ F (y₀ t)‖ ≤ K₂ * ‖ξ - y₀ t‖)
    (hy₀ : ∀ t ∈ Icc l r, HasDerivAt y₀ (F (y₀ t)) t)
    (hy : ∀ t ∈ Icc l r, HasDerivAt y (F (y t)) t)
    (hn : ‖y l - y₀ l‖ * Real.exp (K * (r - l)) < ρ)
    (hw : ∀ t ∈ Icc l r, HasDerivAt w (fderiv ℝ F (y₀ t) (w t)) t)
    (hw0 : w l = y l - y₀ l) :
    ∀ t ∈ Icc l r, ‖y t - y₀ t - w t‖ ≤
      K₂ * (r - l) * Real.exp (K * (r - l)) ^ 3 * ‖y l - y₀ l‖ ^ 2 := by
  have hn₀ : ‖y₀ l - y₀ l‖ * Real.exp (K * (r - l)) < ρ := by
    rw [sub_self, norm_zero, zero_mul]; exact lt_of_le_of_lt (by positivity) hn
  intro t ht
  have := two_point_taylor (F := F) (y₀ := y₀) (y₁ := y₀) (y₂ := y) (w := w) hK hK₂ hF hFK
    hFK₂ hy₀ hy₀ hy hn₀ hn hw hw0 t ht
  rw [sub_self, norm_zero, zero_add, ← sq] at this
  exact this

/-- **Taylor expansion of the flow, packaged.** Under the hypotheses on the `ρ`-tube there are
`δ > 0` and `C ≥ 0` such that any two solutions on `[l, r]` starting within `δ` of `y₀ l` stay
`C`-Lipschitz close, and differ from the variation along `y₀` with the same initial difference
by at most `C (‖y₁ l - y₀ l‖ + ‖y₂ l - y₀ l‖) ‖y₂ l - y₁ l‖`. -/
theorem flow_taylor {F : E → E} {y₀ : ℝ → E} {l r ρ K K₂ : ℝ} (hρ : 0 < ρ)
    (hK : 0 ≤ K) (hK₂ : 0 ≤ K₂)
    (hF : ∀ t ∈ Icc l r, ∀ ξ ∈ closedBall (y₀ t) ρ, DifferentiableAt ℝ F ξ)
    (hFK : ∀ t ∈ Icc l r, ∀ ξ ∈ closedBall (y₀ t) ρ, ‖fderiv ℝ F ξ‖ ≤ K)
    (hFK₂ : ∀ t ∈ Icc l r, ∀ ξ ∈ closedBall (y₀ t) ρ,
      ‖fderiv ℝ F ξ - fderiv ℝ F (y₀ t)‖ ≤ K₂ * ‖ξ - y₀ t‖)
    (hy₀ : ∀ t ∈ Icc l r, HasDerivAt y₀ (F (y₀ t)) t) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ y₁ y₂ : ℝ → E,
      (∀ t ∈ Icc l r, HasDerivAt y₁ (F (y₁ t)) t) →
      (∀ t ∈ Icc l r, HasDerivAt y₂ (F (y₂ t)) t) →
      ‖y₁ l - y₀ l‖ ≤ δ → ‖y₂ l - y₀ l‖ ≤ δ →
      (∀ t ∈ Icc l r, ‖y₂ t - y₁ t‖ ≤ C * ‖y₂ l - y₁ l‖) ∧
      ∀ w : ℝ → E, (∀ t ∈ Icc l r, HasDerivAt w (fderiv ℝ F (y₀ t) (w t)) t) →
        w l = y₂ l - y₁ l → ∀ t ∈ Icc l r,
          ‖y₂ t - y₁ t - w t‖ ≤ C * (‖y₁ l - y₀ l‖ + ‖y₂ l - y₀ l‖) * ‖y₂ l - y₁ l‖ := by
  obtain ⟨E1, hE1⟩ : ∃ E1, E1 = Real.exp (K * (r - l)) := ⟨_, rfl⟩
  have hE1p : 0 < E1 := hE1 ▸ Real.exp_pos _
  refine ⟨ρ / (2 * E1), by positivity, max E1 (K₂ * (r - l) * E1 ^ 3) ⊔ 0, le_max_right _ _,
    fun y₁ y₂ hy₁ hy₂ h₁ h₂ => ?_⟩
  have hnear : ∀ ε : ℝ, ε ≤ ρ / (2 * E1) → ε * E1 < ρ := fun ε hε => by
    calc ε * E1 ≤ ρ / (2 * E1) * E1 := mul_le_mul_of_nonneg_right hε hE1p.le
      _ = ρ / 2 := by field_simp; try ring
      _ < ρ := by linarith
  have hn₁ := hnear _ h₁
  have hn₂ := hnear _ h₂
  rw [hE1] at hn₁ hn₂
  have hC1 : E1 ≤ max E1 (K₂ * (r - l) * E1 ^ 3) ⊔ 0 :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : K₂ * (r - l) * E1 ^ 3 ≤ max E1 (K₂ * (r - l) * E1 ^ 3) ⊔ 0 :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hlr : l ≤ r ∨ r < l := le_or_gt l r
  refine ⟨fun t ht => ?_, fun w hw hw0 t ht => ?_⟩
  · have hm₁ : ∀ t ∈ Icc l r, y₁ t ∈ closedBall (y₀ t) ρ := fun t ht => by
      rw [mem_closedBall, dist_eq_norm]
      refine ((norm_sub_le_of_near hK hF hFK hy₀ hy₁ hn₁) t ht).trans (le_trans ?_ hn₁.le)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK)) (norm_nonneg _)
    have hm₂ : ∀ t ∈ Icc l r, y₂ t ∈ closedBall (y₀ t) ρ := fun t ht => by
      rw [mem_closedBall, dist_eq_norm]
      refine ((norm_sub_le_of_near hK hF hFK hy₀ hy₂ hn₂) t ht).trans (le_trans ?_ hn₂.le)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK)) (norm_nonneg _)
    have h := norm_sub_le_of_mem_balls (F := F) (y₀ := y₀) (y₁ := y₁) (y₂ := y₂) hF hFK hy₁
      hy₂ (fun t ht => hm₁ t ⟨ht.1, ht.2.le⟩) (fun t ht => hm₂ t ⟨ht.1, ht.2.le⟩) t ht
    have he : Real.exp (K * (t - l)) ≤ E1 := by
      rw [hE1]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK)
    calc ‖y₂ t - y₁ t‖ ≤ ‖y₂ l - y₁ l‖ * Real.exp (K * (t - l)) := h
      _ ≤ ‖y₂ l - y₁ l‖ * (max E1 (K₂ * (r - l) * E1 ^ 3) ⊔ 0) :=
          mul_le_mul_of_nonneg_left (he.trans hC1) (norm_nonneg _)
      _ = _ := mul_comm _ _
  · have h := two_point_taylor (F := F) (y₀ := y₀) (y₁ := y₁) (y₂ := y₂) (w := w) hK hK₂ hF
      hFK hFK₂ hy₀ hy₁ hy₂ hn₁ hn₂ hw hw0 t ht
    rw [← hE1] at h
    have hp : 0 ≤ (‖y₁ l - y₀ l‖ + ‖y₂ l - y₀ l‖) * ‖y₂ l - y₁ l‖ := by positivity
    calc ‖y₂ t - y₁ t - w t‖
        ≤ K₂ * (r - l) * E1 ^ 3 * ((‖y₁ l - y₀ l‖ + ‖y₂ l - y₀ l‖) * ‖y₂ l - y₁ l‖) := h
      _ ≤ (max E1 (K₂ * (r - l) * E1 ^ 3) ⊔ 0) *
          ((‖y₁ l - y₀ l‖ + ‖y₂ l - y₀ l‖) * ‖y₂ l - y₁ l‖) :=
          mul_le_mul_of_nonneg_right hC2 hp
      _ = _ := by ring

/-- **Taylor expansion of the flow, one-point form**: a solution `y` starting within `δ` of
`y₀ l` stays within `C ‖y l - y₀ l‖` of `y₀`, and `‖y - y₀ - w‖ ≤ C ‖y l - y₀ l‖²` for the
variation `w` with `w l = y l - y₀ l`. -/
theorem flow_taylor_one {F : E → E} {y₀ : ℝ → E} {l r ρ K K₂ : ℝ} (hρ : 0 < ρ)
    (hK : 0 ≤ K) (hK₂ : 0 ≤ K₂)
    (hF : ∀ t ∈ Icc l r, ∀ ξ ∈ closedBall (y₀ t) ρ, DifferentiableAt ℝ F ξ)
    (hFK : ∀ t ∈ Icc l r, ∀ ξ ∈ closedBall (y₀ t) ρ, ‖fderiv ℝ F ξ‖ ≤ K)
    (hFK₂ : ∀ t ∈ Icc l r, ∀ ξ ∈ closedBall (y₀ t) ρ,
      ‖fderiv ℝ F ξ - fderiv ℝ F (y₀ t)‖ ≤ K₂ * ‖ξ - y₀ t‖)
    (hy₀ : ∀ t ∈ Icc l r, HasDerivAt y₀ (F (y₀ t)) t) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ y : ℝ → E, (∀ t ∈ Icc l r, HasDerivAt y (F (y t)) t) →
      ‖y l - y₀ l‖ ≤ δ →
      (∀ t ∈ Icc l r, ‖y t - y₀ t‖ ≤ C * ‖y l - y₀ l‖) ∧
      ∀ w : ℝ → E, (∀ t ∈ Icc l r, HasDerivAt w (fderiv ℝ F (y₀ t) (w t)) t) →
        w l = y l - y₀ l → ∀ t ∈ Icc l r, ‖y t - y₀ t - w t‖ ≤ C * ‖y l - y₀ l‖ ^ 2 := by
  obtain ⟨δ, hδ, C, hC, h⟩ := flow_taylor hρ hK hK₂ hF hFK hFK₂ hy₀
  refine ⟨δ, hδ, C, hC, fun y hy hyl => ?_⟩
  have h0 : ‖y₀ l - y₀ l‖ ≤ δ := by rw [sub_self, norm_zero]; exact hδ.le
  obtain ⟨h1, h2⟩ := h y₀ y hy₀ hy h0 hyl
  refine ⟨h1, fun w hw hw0 t ht => ?_⟩
  have := h2 w hw hw0 t ht
  rw [sub_self, norm_zero, zero_add, mul_assoc, ← sq] at this
  exact this

/-- **Uniqueness near the base solution**: two solutions on `[l, r]` that start at the same
point near `y₀ l` coincide on `[l, r]`. -/
theorem eq_of_near {F : E → E} {y₀ y₁ y₂ : ℝ → E} {l r ρ K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ t ∈ Icc l r, ∀ ξ ∈ closedBall (y₀ t) ρ, DifferentiableAt ℝ F ξ)
    (hFK : ∀ t ∈ Icc l r, ∀ ξ ∈ closedBall (y₀ t) ρ, ‖fderiv ℝ F ξ‖ ≤ K)
    (hy₀ : ∀ t ∈ Icc l r, HasDerivAt y₀ (F (y₀ t)) t)
    (hy₁ : ∀ t ∈ Icc l r, HasDerivAt y₁ (F (y₁ t)) t)
    (hy₂ : ∀ t ∈ Icc l r, HasDerivAt y₂ (F (y₂ t)) t)
    (hn : ‖y₁ l - y₀ l‖ * Real.exp (K * (r - l)) < ρ) (h12 : y₁ l = y₂ l) :
    ∀ t ∈ Icc l r, y₁ t = y₂ t := by
  have hn₂ : ‖y₂ l - y₀ l‖ * Real.exp (K * (r - l)) < ρ := h12 ▸ hn
  have hm : ∀ y : ℝ → E, (∀ t ∈ Icc l r, HasDerivAt y (F (y t)) t) →
      ‖y l - y₀ l‖ * Real.exp (K * (r - l)) < ρ → ∀ t ∈ Icc l r, y t ∈ closedBall (y₀ t) ρ :=
    fun y hy hny t ht => by
      rw [mem_closedBall, dist_eq_norm]
      refine ((norm_sub_le_of_near hK hF hFK hy₀ hy hny) t ht).trans (le_trans ?_ hny.le)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK)) (norm_nonneg _)
  intro t ht
  have h := norm_sub_le_of_mem_balls (F := F) (y₀ := y₀) (y₁ := y₁) (y₂ := y₂) hF hFK hy₁ hy₂
    (fun t ht => hm y₁ hy₁ hn t ⟨ht.1, ht.2.le⟩) (fun t ht => hm y₂ hy₂ hn₂ t ⟨ht.1, ht.2.le⟩)
    t ht
  rw [h12, sub_self, norm_zero, zero_mul] at h
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp h)).symm

end General


section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial retraction onto the closed ball of radius `ρ` around `0`. -/
noncomputable def retr (ρ : ℝ) (d : E) : E := if ‖d‖ ≤ ρ then d else (ρ / ‖d‖) • d

lemma retr_of_le {ρ : ℝ} {d : E} (h : ‖d‖ ≤ ρ) : retr ρ d = d := if_pos h

lemma retr_of_lt {ρ : ℝ} {d : E} (h : ρ < ‖d‖) : retr ρ d = (ρ / ‖d‖) • d :=
  if_neg (not_le.mpr h)

lemma norm_retr_le {ρ : ℝ} (hρ : 0 ≤ ρ) (d : E) : ‖retr ρ d‖ ≤ ρ := by
  by_cases h : ‖d‖ ≤ ρ
  · rw [retr_of_le h]; exact h
  · push_neg at h
    have hd : 0 < ‖d‖ := lt_of_le_of_lt hρ h
    rw [retr_of_lt h, norm_smul, Real.norm_of_nonneg (div_nonneg hρ (norm_nonneg _))]
    exact le_of_eq (by field_simp)

lemma retr_aux {ρ : ℝ} (hρ : 0 < ρ) {a : E} (ha : ρ < ‖a‖) (b : E) :
    ‖(ρ / ‖a‖) • a - retr ρ b‖ ≤ 2 * ‖a - b‖ := by
  have hna : 0 < ‖a‖ := hρ.trans ha
  have hab := abs_norm_sub_norm_le a b
  have hq : ρ / ‖a‖ ≤ 1 := (div_le_one hna).mpr ha.le
  have hq0 : 0 ≤ ρ / ‖a‖ := div_nonneg hρ.le hna.le
  by_cases hb : ‖b‖ ≤ ρ
  · rw [retr_of_le hb]
    have e : (ρ / ‖a‖) • a - b = ((ρ / ‖a‖) • a - a) + (a - b) := by abel
    have h1 : ‖(ρ / ‖a‖) • a - a‖ = ‖a‖ - ρ := by
      have : (ρ / ‖a‖) • a - a = (ρ / ‖a‖ - 1) • a := by rw [sub_smul, one_smul]
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      field_simp
      ring
    rw [e]
    calc _ ≤ ‖(ρ / ‖a‖) • a - a‖ + ‖a - b‖ := norm_add_le _ _
      _ ≤ 2 * ‖a - b‖ := by rw [h1]; linarith [le_abs_self (‖a‖ - ‖b‖)]
  · push_neg at hb
    have hnb : 0 < ‖b‖ := hρ.trans hb
    rw [retr_of_lt hb]
    have e : (ρ / ‖a‖) • a - (ρ / ‖b‖) • b
        = (ρ / ‖a‖) • (a - b) + (ρ / ‖a‖ - ρ / ‖b‖) • b := by
      rw [smul_sub, sub_smul]; abel
    have h1 : ‖(ρ / ‖a‖) • (a - b)‖ ≤ ‖a - b‖ := by
      rw [norm_smul, Real.norm_of_nonneg hq0]
      nlinarith [norm_nonneg (a - b)]
    have h2 : ‖(ρ / ‖a‖ - ρ / ‖b‖) • b‖ ≤ ‖a - b‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have e2 : (ρ / ‖a‖ - ρ / ‖b‖) * ‖b‖ = ρ / ‖a‖ * (‖b‖ - ‖a‖) := by
        field_simp
        try ring
      have e3 : |ρ / ‖a‖ - ρ / ‖b‖| * ‖b‖ = ρ / ‖a‖ * |‖a‖ - ‖b‖| := by
        rw [← abs_of_pos hnb, ← abs_mul, abs_of_pos hnb, e2, abs_mul, abs_of_nonneg hq0,
          abs_sub_comm]
      rw [e3]
      nlinarith [abs_nonneg (‖a‖ - ‖b‖)]
    rw [e]
    calc _ ≤ ‖(ρ / ‖a‖) • (a - b)‖ + ‖(ρ / ‖a‖ - ρ / ‖b‖) • b‖ := norm_add_le _ _
      _ ≤ 2 * ‖a - b‖ := by linarith

/-- The radial retraction is `2`-Lipschitz. -/
lemma retr_lip {ρ : ℝ} (hρ : 0 < ρ) (a b : E) : ‖retr ρ a - retr ρ b‖ ≤ 2 * ‖a - b‖ := by
  by_cases ha : ρ < ‖a‖
  · rw [retr_of_lt ha]; exact retr_aux hρ ha b
  · by_cases hb : ρ < ‖b‖
    · rw [norm_sub_rev, retr_of_lt hb, norm_sub_rev a b]; exact retr_aux hρ hb a
    · push_neg at ha hb
      rw [retr_of_le ha, retr_of_le hb]
      linarith [norm_nonneg (a - b)]

variable [CompleteSpace E]

/-- **Existence of the nearby solutions.** Under the tube hypotheses (first derivative only),
every initial value `x` close enough to `y₀ l` starts a solution on `[l, r]`. The proof solves
the equation for `y - y₀` with the field cut off by the radial retraction (a globally Lipschitz
time-dependent equation) and checks a posteriori that the cut-off is never active. -/
theorem exists_solution_near {F : E → E} {y₀ : ℝ → E} {l r ρ K : ℝ} (hlr : l ≤ r)
    (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hF : ∀ t ∈ Icc l r, ∀ ξ ∈ closedBall (y₀ t) ρ, DifferentiableAt ℝ F ξ)
    (hFK : ∀ t ∈ Icc l r, ∀ ξ ∈ closedBall (y₀ t) ρ, ‖fderiv ℝ F ξ‖ ≤ K)
    (hy₀ : ∀ t ∈ Icc l r, HasDerivAt y₀ (F (y₀ t)) t) (x : E)
    (hx : ‖x - y₀ l‖ * Real.exp ((2 * K + 1) * (r - l)) < ρ) :
    ∃ y : ℝ → E, y l = x ∧ ∀ t ∈ Icc l r, HasDerivAt y (F (y t)) t := by
  let c : ℝ → ℝ := fun t => max l (min t r)
  have hcc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hcI : ∀ t, c t ∈ Icc l r := fun t =>
    ⟨le_max_left _ _, max_le hlr (min_le_right _ _)⟩
  have hcid : ∀ t ∈ Icc l r, c t = t := fun t ht => by
    show max l (min t r) = t
    rw [min_eq_left ht.2, max_eq_right ht.1]
  let v : ℝ → E → E := fun t d => F (y₀ (c t) + retr ρ d) - F (y₀ (c t))
  have hmem : ∀ t d, y₀ (c t) + retr ρ d ∈ closedBall (y₀ (c t)) ρ := fun t d => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact norm_retr_le hρ.le d
  have hcen : ∀ t, y₀ (c t) ∈ closedBall (y₀ (c t)) ρ := fun t => mem_closedBall_self hρ.le
  have hv : ∀ t a b, ‖v t a - v t b‖ ≤ (2 * K + 1) * ‖a - b‖ := by
    intro t a b
    have h := (convex_closedBall (y₀ (c t)) ρ).norm_image_sub_le_of_norm_fderiv_le
      (hF (c t) (hcI t)) (hFK (c t) (hcI t)) (hmem t b) (hmem t a)
    rw [add_sub_add_left_eq_sub] at h
    have e : v t a - v t b = F (y₀ (c t) + retr ρ a) - F (y₀ (c t) + retr ρ b) := by
      show F (y₀ (c t) + retr ρ a) - F (y₀ (c t)) - (F (y₀ (c t) + retr ρ b) - F (y₀ (c t)))
        = _
      abel
    rw [e]
    have h2 := mul_le_mul_of_nonneg_left (retr_lip hρ a b) hK
    nlinarith [norm_nonneg (a - b)]
  have hv0 : ∀ t, v t 0 = 0 := fun t => by
    show F (y₀ (c t) + retr ρ 0) - F (y₀ (c t)) = 0
    rw [retr_of_le (by rw [norm_zero]; exact hρ.le), add_zero, sub_self]
  have hy0c : Continuous fun t => y₀ (c t) :=
    (show ContinuousOn y₀ (Icc l r) from fun t ht =>
      (hy₀ t ht).continuousAt.continuousWithinAt).comp_continuous hcc hcI
  have hretr : Continuous (retr ρ : E → E) :=
    (LipschitzWith.of_dist_le_mul (K := ⟨2, by norm_num⟩) fun a b => by
      rw [dist_eq_norm, dist_eq_norm]; exact retr_lip hρ a b).continuous
  have hvc : ∀ y : ℝ → E, Continuous y → Continuous fun t => v t (y t) := by
    intro y hy
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have h1 : ContinuousAt (fun t => F (y₀ (c t) + retr ρ (y t))) t :=
      ContinuousAt.comp (g := F) (f := fun t => y₀ (c t) + retr ρ (y t))
        (hF (c t) (hcI t) _ (hmem t (y t))).continuousAt
        (hy0c.add (hretr.comp hy)).continuousAt
    have h2 : ContinuousAt (fun t => F (y₀ (c t))) t :=
      ContinuousAt.comp (g := F) (f := fun t => y₀ (c t))
        (hF (c t) (hcI t) _ (hcen t)).continuousAt hy0c.continuousAt
    exact h1.sub h2
  -- the equation shifted to start at time `0`
  obtain ⟨d', hd'0, hd'⟩ := exists_global_solution_linear (v := fun t d => v (t + l) d)
    (K := 2 * K + 1) (by linarith) (fun t => hv (t + l)) (fun t => hv0 (t + l))
    (fun y hy => (hvc (fun s => y (s - l)) (hy.comp (continuous_sub_right l))).comp
      (continuous_add_right l) |>.congr fun t => by
        simp only [Function.comp, id, add_sub_cancel_right])
    (x - y₀ l)
  let d : ℝ → E := fun t => d' (t - l)
  have hd : ∀ t, HasDerivAt d (v t (d t)) t := fun t => by
    have := HasDerivAt.comp_sub_const t l (hd' (t - l))
    rw [sub_add_cancel] at this
    exact this
  have hdl : d l = x - y₀ l := by show d' (l - l) = _; rw [sub_self]; exact hd'0
  -- Gronwall: the cut-off is never active
  have hdc : ContinuousOn d (Icc l r) := fun t _ => (hd t).continuousAt.continuousWithinAt
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := d) (f' := fun t => v t (d t))
    (δ := ‖x - y₀ l‖) (K := 2 * K + 1) (ε := 0) hdc (fun t _ => (hd t).hasDerivWithinAt)
    (by rw [hdl]) (fun t _ => by
      have := hv t (d t) 0
      rw [hv0, sub_zero, sub_zero] at this
      linarith)
  have hdρ : ∀ t ∈ Icc l r, ‖d t‖ ≤ ρ := fun t ht => by
    have h1 := hgr t ht
    rw [gronwallBound_ε0] at h1
    have h2 : Real.exp ((2 * K + 1) * (t - l)) ≤ Real.exp ((2 * K + 1) * (r - l)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by linarith))
    have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (x - y₀ l))
    linarith
  refine ⟨fun t => y₀ t + d t, by show y₀ l + d l = x; rw [hdl]; abel, fun t ht => ?_⟩
  have heq : F (y₀ t) + v t (d t) = F (y₀ t + d t) := by
    show F (y₀ t) + (F (y₀ (c t) + retr ρ (d t)) - F (y₀ (c t))) = _
    rw [hcid t ht, retr_of_le (hdρ t ht)]
    abel
  have := (hy₀ t ht).add (hd t)
  rw [heq] at this
  exact this

/-- **Taylor expansion of the flow with existence.** Under the tube hypotheses there are
`δ > 0` and `C ≥ 0` such that every `x` with `‖x - y₀ l‖ ≤ δ` starts a solution `y` on `[l, r]`
(unique by `eq_of_near`) with `‖y t - y₀ t‖ ≤ C ‖x - y₀ l‖` and
`‖y t - y₀ t - w t‖ ≤ C ‖x - y₀ l‖²` for every variation `w` along `y₀` with
`w l = x - y₀ l`. -/
theorem flow_taylor_exists {F : E → E} {y₀ : ℝ → E} {l r ρ K K₂ : ℝ} (hlr : l ≤ r)
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hK₂ : 0 ≤ K₂)
    (hF : ∀ t ∈ Icc l r, ∀ ξ ∈ closedBall (y₀ t) ρ, DifferentiableAt ℝ F ξ)
    (hFK : ∀ t ∈ Icc l r, ∀ ξ ∈ closedBall (y₀ t) ρ, ‖fderiv ℝ F ξ‖ ≤ K)
    (hFK₂ : ∀ t ∈ Icc l r, ∀ ξ ∈ closedBall (y₀ t) ρ,
      ‖fderiv ℝ F ξ - fderiv ℝ F (y₀ t)‖ ≤ K₂ * ‖ξ - y₀ t‖)
    (hy₀ : ∀ t ∈ Icc l r, HasDerivAt y₀ (F (y₀ t)) t) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ x : E, ‖x - y₀ l‖ ≤ δ → ∃ y : ℝ → E, y l = x ∧
      (∀ t ∈ Icc l r, HasDerivAt y (F (y t)) t) ∧
      (∀ t ∈ Icc l r, ‖y t - y₀ t‖ ≤ C * ‖x - y₀ l‖) ∧
      ∀ w : ℝ → E, (∀ t ∈ Icc l r, HasDerivAt w (fderiv ℝ F (y₀ t) (w t)) t) →
        w l = x - y₀ l → ∀ t ∈ Icc l r, ‖y t - y₀ t - w t‖ ≤ C * ‖x - y₀ l‖ ^ 2 := by
  obtain ⟨δ₁, hδ₁, C, hC, h⟩ := flow_taylor_one hρ hK hK₂ hF hFK hFK₂ hy₀
  obtain ⟨E2, hE2⟩ : ∃ E2, E2 = Real.exp ((2 * K + 1) * (r - l)) := ⟨_, rfl⟩
  have hE2p : 0 < E2 := hE2 ▸ Real.exp_pos _
  refine ⟨min δ₁ (ρ / (2 * E2)), lt_min hδ₁ (by positivity), C, hC, fun x hx => ?_⟩
  have hx2 : ‖x - y₀ l‖ * Real.exp ((2 * K + 1) * (r - l)) < ρ := by
    rw [← hE2]
    calc ‖x - y₀ l‖ * E2 ≤ ρ / (2 * E2) * E2 :=
          mul_le_mul_of_nonneg_right (hx.trans (min_le_right _ _)) hE2p.le
      _ = ρ / 2 := by field_simp; try ring
      _ < ρ := by linarith
  obtain ⟨y, hyl, hy⟩ := exists_solution_near hlr hρ hK hF hFK hy₀ x hx2
  obtain ⟨h1, h2⟩ := h y hy (by rw [hyl]; exact hx.trans (min_le_left _ _))
  rw [hyl] at h1 h2
  exact ⟨y, hyl, hy, h1, h2⟩

end Existence


section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Uniqueness for a linear equation with continuous coefficients**: two solutions on `ℝ` of
`x' = M t x` that agree at one time agree everywhere. -/
theorem linear_solution_unique {M : ℝ → E →L[ℝ] E} (hM : Continuous M) {x y : ℝ → E}
    (hx : ∀ t, HasDerivAt x (M t (x t)) t) (hy : ∀ t, HasDerivAt y (M t (y t)) t) {s : ℝ}
    (hs : x s = y s) : x = y := by
  funext t
  obtain ⟨R, hR⟩ : ∃ R, R = |s| + |t| + 1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hM.continuousOn
  have hsI : s ∈ Ioo (-R) R := by
    constructor <;> linarith [neg_abs_le s, le_abs_self s, abs_nonneg t]
  have htI : t ∈ Icc (-R) R := by
    constructor <;> linarith [neg_abs_le t, le_abs_self t, abs_nonneg s]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB s (Ioo_subset_Icc_self hsI))
  have hlip : ∀ u ∈ Ioo (-R) R, LipschitzOnWith ⟨B, hB0⟩ (fun z => M u z) univ :=
    fun u hu => (LipschitzWith.of_dist_le_mul fun z z' => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact ((M u).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hB u (Ioo_subset_Icc_self hu)) (norm_nonneg _))).lipschitzOnWith
  exact ODE_solution_unique_of_mem_Icc (v := fun u z => M u z) (s := fun _ => univ)
    (f := x) (g := y) hlip hsI (fun u _ => (hx u).continuousAt.continuousWithinAt)
    (fun u _ => hx u) (fun _ _ => mem_univ _) (fun u _ => (hy u).continuousAt.continuousWithinAt)
    (fun u _ => hy u) (fun _ _ => mem_univ _) hs htI

variable [CompleteSpace E]

/-- **Global existence for a linear equation with continuous coefficients** (not necessarily
bounded), with value `x₀` at time `0`: glue the solutions of the equations with the
coefficients frozen outside `[-(n+1), n+1]`. -/
theorem exists_linear_solution_zero {M : ℝ → E →L[ℝ] E} (hM : Continuous M) (x₀ : E) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t, HasDerivAt x (M t (x t)) t := by
  let c : ℕ → ℝ → ℝ := fun n t => max (-((n : ℝ) + 1)) (min t ((n : ℝ) + 1))
  have hcc : ∀ n : ℕ, Continuous (c n) := fun n =>
    continuous_const.max (continuous_id.min continuous_const)
  have hcI : ∀ (n : ℕ) (t : ℝ), c n t ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := fun n t => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_right _ _)
  have hcid : ∀ (n : ℕ) (t : ℝ), |t| ≤ (n : ℝ) + 1 → c n t = t := fun n t ht => by
    obtain ⟨h1, h2⟩ := abs_le.mp ht
    show max (-((n : ℝ) + 1)) (min t ((n : ℝ) + 1)) = t
    rw [min_eq_left h2, max_eq_right h1]
  have hex : ∀ n : ℕ, ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t, HasDerivAt x (M (c n t) (x t)) t := by
    intro n
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -((n : ℝ) + 1)) (b := (n : ℝ) + 1)).exists_bound_of_continuousOn
      hM.continuousOn
    exact exists_global_linear_solution (M := fun t => M (c n t)) (hM.comp (hcc n))
      (K := max B 1) (by positivity) (fun t => (hB _ (hcI n t)).trans (le_max_left _ _)) x₀
  choose X hX0 hXd using hex
  have hagree : ∀ n m : ℕ, n ≤ m → ∀ t, |t| ≤ (n : ℝ) + 1 → X n t = X m t := by
    intro n m hnm t ht
    have hnm' : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -((n : ℝ) + 1)) (b := (n : ℝ) + 1)).exists_bound_of_continuousOn
      hM.continuousOn
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨by linarith, by linarith⟩)
    have hlip : ∀ u ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1),
        LipschitzOnWith ⟨B, hB0⟩ (fun z => M u z) univ :=
      fun u hu => (LipschitzWith.of_dist_le_mul fun z z' => by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        exact ((M u).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hB u (Ioo_subset_Icc_self hu))
            (norm_nonneg _))).lipschitzOnWith
    have hcn : ∀ u ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1), c n u = u := fun u hu =>
      hcid n u (abs_le.mpr ⟨hu.1.le, hu.2.le⟩)
    have hcm : ∀ u ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1), c m u = u := fun u hu =>
      hcid m u (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have h := ODE_solution_unique_of_mem_Icc (v := fun u z => M u z) (s := fun _ => univ)
      (f := X n) (g := X m) (t₀ := 0) hlip ⟨by linarith, by linarith⟩
      (fun u _ => (hXd n u).continuousAt.continuousWithinAt)
      (fun u hu => by have := hXd n u; rwa [hcn u hu] at this) (fun _ _ => mem_univ _)
      (fun u _ => (hXd m u).continuousAt.continuousWithinAt)
      (fun u hu => by have := hXd m u; rwa [hcm u hu] at this) (fun _ _ => mem_univ _)
      (by rw [hX0, hX0])
    exact h (abs_le.mp ht)
  refine ⟨fun t => X ⌈|t|⌉₊ t, hX0 _, fun t => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈|t|⌉₊ + 1 := ⟨_, rfl⟩
  have htN : |t| ≤ (⌈|t|⌉₊ : ℝ) := Nat.le_ceil _
  have hNr : (N : ℝ) = (⌈|t|⌉₊ : ℝ) + 1 := by rw [hN]; push_cast; ring
  have hev : (fun t => X ⌈|t|⌉₊ t) =ᶠ[𝓝 t] X N := by
    have hopen : {s : ℝ | |s| < |t| + 1} ∈ 𝓝 t :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds (by show |t| < |t| + 1; linarith)
    filter_upwards [hopen] with s hs
    have hs' : |s| < |t| + 1 := hs
    have hsk : |s| ≤ (⌈|s|⌉₊ : ℝ) := Nat.le_ceil _
    rcases le_total ⌈|s|⌉₊ N with hk | hk
    · exact hagree _ _ hk s (by linarith)
    · exact (hagree _ _ hk s (by rw [hNr]; linarith)).symm
  have hd := hXd N t
  rw [hcid N t (by rw [hNr]; linarith), ← hev.eq_of_nhds] at hd
  exact hd.congr_of_eventuallyEq hev

/-- Global existence for a linear equation with continuous coefficients, with prescribed value
at an arbitrary time `s`. -/
theorem exists_linear_solution {M : ℝ → E →L[ℝ] E} (hM : Continuous M) (s : ℝ) (x₀ : E) :
    ∃ x : ℝ → E, x s = x₀ ∧ ∀ t, HasDerivAt x (M t (x t)) t := by
  obtain ⟨x, hx0, hx⟩ := exists_linear_solution_zero (M := fun t => M (t + s))
    (hM.comp (continuous_id.add continuous_const)) x₀
  refine ⟨fun t => x (t - s), by show x (s - s) = x₀; rw [sub_self]; exact hx0, fun t => ?_⟩
  have := HasDerivAt.comp_sub_const t s (hx (t - s))
  rw [sub_add_cancel] at this
  exact this

end Linear

section Reduced

open CollinearScattering.Reduced

theorem contDiffAt_two_fieldVec {w : Fin 6 → ℝ} (h : (State.ofVec w).Regular) :
    ContDiffAt ℝ 2 fieldVec w := by
  obtain ⟨hP, hM⟩ := h
  have hN0 : (State.ofVec w).N ≠ 0 := (State.N_pos _).ne'
  have dx : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).x) w :=
    (contDiff_apply ℝ ℝ (0 : Fin 6)).contDiffAt
  have dy : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).y) w :=
    (contDiff_apply ℝ ℝ (1 : Fin 6)).contDiffAt
  have da : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).a) w :=
    (contDiff_apply ℝ ℝ (2 : Fin 6)).contDiffAt
  have db : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).b) w :=
    (contDiff_apply ℝ ℝ (3 : Fin 6)).contDiffAt
  have dc : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).c) w :=
    (contDiff_apply ℝ ℝ (4 : Fin 6)).contDiffAt
  have dd : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).d) w :=
    (contDiff_apply ℝ ℝ (5 : Fin 6)).contDiffAt
  have dN : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).N) w :=
    (contDiffAt_const.add (dx.pow 2)).add (dy.pow 2)
  have dP : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).P) w :=
    (((contDiffAt_const.mul dx).add contDiffAt_const).pow 2).add ((contDiffAt_const.mul dy).pow 2)
  have dM : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).M) w :=
    (((contDiffAt_const.mul dx).sub contDiffAt_const).pow 2).add ((contDiffAt_const.mul dy).pow 2)
  have drN : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).rN) w := dN.sqrt hN0
  have diP : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).iP) w :=
    (dP.sqrt hP.ne').inv (Real.sqrt_pos.mpr hP).ne'
  have diM : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).iM) w :=
    (dM.sqrt hM.ne').inv (Real.sqrt_pos.mpr hM).ne'
  have dv : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).v) w :=
    ((da.add (dx.mul dc)).add (dy.mul dd)).div dN hN0
  have dF1r : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).F1r) w :=
    contDiffAt_const.sub (contDiffAt_const.mul
      ((((contDiffAt_const.mul dx).add contDiffAt_const).mul (diP.pow 3)).sub
        (((contDiffAt_const.mul dx).sub contDiffAt_const).mul (diM.pow 3))))
  have dF1i : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).F1i) w :=
    contDiffAt_const.mul
      (((contDiffAt_const.mul dy).mul (diP.pow 3)).sub ((contDiffAt_const.mul dy).mul (diM.pow 3)))
  have dF2r : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).F2r) w :=
    contDiffAt_const.mul
      ((((contDiffAt_const.mul dx).add contDiffAt_const).mul (diP.pow 3)).add
        (((contDiffAt_const.mul dx).sub contDiffAt_const).mul (diM.pow 3)))
  have dF2i : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).F2i) w :=
    contDiffAt_const.mul
      (((contDiffAt_const.mul dy).mul (diP.pow 3)).add ((contDiffAt_const.mul dy).mul (diM.pow 3)))
  have dfx : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).field.x) w :=
    dc.sub ((dx.mul da).sub (dy.mul db))
  have dfy : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).field.y) w :=
    dd.sub ((dx.mul db).add (dy.mul da))
  have dfa : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).field.a) w :=
    (((dN.mul drN).mul dF1r).add ((contDiffAt_const.mul dv).mul da)).sub ((da.pow 2).sub (db.pow 2))
  have dfb : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).field.b) w :=
    (((dN.mul drN).mul dF1i).add ((contDiffAt_const.mul dv).mul db)).sub
      ((contDiffAt_const.mul da).mul db)
  have dfc : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).field.c) w :=
    (((dN.mul drN).mul dF2r).add ((contDiffAt_const.mul dv).mul dc)).sub
      ((dc.mul da).sub (dd.mul db))
  have dfd : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).field.d) w :=
    (((dN.mul drN).mul dF2i).add ((contDiffAt_const.mul dv).mul dd)).sub
      ((dc.mul db).add (dd.mul da))
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · exact dfx
  · exact dfy
  · exact dfa
  · exact dfb
  · exact dfc
  · exact dfd

/-- The regular states form an open set. -/
theorem isOpen_regular : IsOpen {w : Fin 6 → ℝ | (State.ofVec w).Regular} := by
  have hP : Continuous fun w : Fin 6 → ℝ => (State.ofVec w).P := by
    show Continuous fun w : Fin 6 → ℝ => (a0 * w 0 + b0) ^ 2 + (a0 * w 1) ^ 2
    fun_prop
  have hM : Continuous fun w : Fin 6 → ℝ => (State.ofVec w).M := by
    show Continuous fun w : Fin 6 → ℝ => (a0 * w 0 - b0) ^ 2 + (a0 * w 1) ^ 2
    fun_prop
  exact (isOpen_lt continuous_const hP).inter (isOpen_lt continuous_const hM)

/-- The reduced field is `C²` on the open set of regular states. -/
theorem contDiffOn_two_fieldVec :
    ContDiffOn ℝ 2 fieldVec {w : Fin 6 → ℝ | (State.ofVec w).Regular} :=
  fun _ hw => (contDiffAt_two_fieldVec hw).contDiffWithinAt

/-- The curve of a solution in `ℝ⁶` is continuous. -/
theorem sol_continuous_toVec {q : ℝ → State} (hq : IsSol q) :
    Continuous fun t => (q t).toVec :=
  continuous_iff_continuousAt.mpr fun t => (hq.hasDerivAt_toVec t).continuousAt

/-- The derivative of the reduced field is continuous along a solution. -/
theorem sol_continuous_fderiv {q : ℝ → State} (hq : IsSol q) :
    Continuous fun t => fderiv ℝ fieldVec (q t).toVec :=
  (contDiffOn_two_fieldVec.continuousOn_fderiv_of_isOpen isOpen_regular (by norm_num)).comp_continuous
    (sol_continuous_toVec hq) (fun t => hq.reg t)

/-- **Uniform bounds on a tube around a solution.** Along a solution `q`, on a compact time
interval, there is a radius `ρ > 0` such that on the closed `ρ`-balls around the states the
reduced field is differentiable with derivative bounded by `K`, and its derivative is
`K₂`-Lipschitz with respect to the centre. -/
theorem exists_tube_bounds {q : ℝ → State} (hq : IsSol q) (l r : ℝ) :
    ∃ ρ > 0, ∃ K > 0, ∃ K₂ ≥ 0, ∀ t ∈ Icc l r, ∀ ξ ∈ closedBall (q t).toVec ρ,
      DifferentiableAt ℝ fieldVec ξ ∧ ‖fderiv ℝ fieldVec ξ‖ ≤ K ∧
      ‖fderiv ℝ fieldVec ξ - fderiv ℝ fieldVec (q t).toVec‖ ≤ K₂ * ‖ξ - (q t).toVec‖ := by
  have hU := isOpen_regular
  have hcd := contDiffOn_two_fieldVec
  have hK0 : IsCompact ((fun t => (q t).toVec) '' Icc l r) :=
    isCompact_Icc.image (sol_continuous_toVec hq)
  have hK0U : (fun t => (q t).toVec) '' Icc l r ⊆ {w : Fin 6 → ℝ | (State.ofVec w).Regular} := by
    rintro _ ⟨t, _, rfl⟩
    exact hq.reg t
  obtain ⟨ρ, hρ, hsub⟩ := hK0.exists_cthickening_subset_open hU hK0U
  have hS : IsCompact (cthickening ρ ((fun t => (q t).toVec) '' Icc l r)) := hK0.cthickening
  have hD : ContinuousOn (fderiv ℝ fieldVec) {w : Fin 6 → ℝ | (State.ofVec w).Regular} :=
    hcd.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hcd1 : ContDiffOn ℝ 1 (fderiv ℝ fieldVec) {w : Fin 6 → ℝ | (State.ofVec w).Regular} :=
    hcd.fderiv_of_isOpen hU (by norm_num)
  have hD2 : ContinuousOn (fderiv ℝ (fderiv ℝ fieldVec))
      {w : Fin 6 → ℝ | (State.ofVec w).Regular} :=
    hcd1.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨K1, hK1⟩ := hS.exists_bound_of_continuousOn (hD.mono hsub)
  have hD2n : ContinuousOn (fun x => ‖fderiv ℝ (fderiv ℝ fieldVec) x‖)
      (cthickening ρ ((fun t => (q t).toVec) '' Icc l r)) :=
    ContinuousOn.norm (f := fderiv ℝ (fderiv ℝ fieldVec)) (hD2.mono hsub)
  obtain ⟨K2, hK2'⟩ := hS.exists_bound_of_continuousOn hD2n
  have hK2 : ∀ x ∈ cthickening ρ ((fun t => (q t).toVec) '' Icc l r),
      ‖fderiv ℝ (fderiv ℝ fieldVec) x‖ ≤ K2 := fun x hx => by
    have := hK2' x hx
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  refine ⟨ρ, hρ, max K1 1, by positivity, max K2 0, le_max_right _ _, fun t ht ξ hξ => ?_⟩
  have hball : closedBall (q t).toVec ρ ⊆ cthickening ρ ((fun t => (q t).toVec) '' Icc l r) :=
    closedBall_subset_cthickening (mem_image_of_mem (fun t => (q t).toVec) ht) ρ
  have hξU : ξ ∈ {w : Fin 6 → ℝ | (State.ofVec w).Regular} := hsub (hball hξ)
  refine ⟨(hcd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hξU),
    (hK1 ξ (hball hξ)).trans (le_max_left _ _), ?_⟩
  exact (convex_closedBall (q t).toVec ρ).norm_image_sub_le_of_norm_fderiv_le
    (f := fderiv ℝ fieldVec)
    (fun x hx => (hcd1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hsub (hball hx))))
    (fun x hx => (hK2 x (hball hx)).trans (le_max_left _ _))
    (mem_closedBall_self hρ.le) hξ

/-- **Taylor expansion of the reduced flow along a solution, two-point form.** For a solution
`q` of the reduced equations and times `l`, `r` (empty statement if `r < l`) there are `δ > 0` and
`C ≥ 0` such that for any two solutions `y₁`, `y₂` of `y' = fieldVec y` on `[l, r]` starting
within `δ` of `(q l).toVec`, and every variation `w` along `q` with `w l = y₂ l - y₁ l`,
`‖y₂ t - y₁ t - w t‖ ≤ C (‖y₁ l - q l‖ + ‖y₂ l - q l‖) ‖y₂ l - y₁ l‖` on `[l, r]`. -/
theorem reduced_flow_taylor {q : ℝ → State} (hq : IsSol q) (l r : ℝ) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ y₁ y₂ : ℝ → Fin 6 → ℝ,
      (∀ t ∈ Icc l r, HasDerivAt y₁ (fieldVec (y₁ t)) t) →
      (∀ t ∈ Icc l r, HasDerivAt y₂ (fieldVec (y₂ t)) t) →
      ‖y₁ l - (q l).toVec‖ ≤ δ → ‖y₂ l - (q l).toVec‖ ≤ δ →
      (∀ t ∈ Icc l r, ‖y₂ t - y₁ t‖ ≤ C * ‖y₂ l - y₁ l‖) ∧
      ∀ w, IsVariation q w → w l = y₂ l - y₁ l → ∀ t ∈ Icc l r,
        ‖y₂ t - y₁ t - w t‖ ≤
          C * (‖y₁ l - (q l).toVec‖ + ‖y₂ l - (q l).toVec‖) * ‖y₂ l - y₁ l‖ := by
  obtain ⟨ρ, hρ, K, hK, K₂, hK₂, hb⟩ := exists_tube_bounds hq l r
  obtain ⟨δ, hδ, C, hC, h⟩ := flow_taylor (F := fieldVec) (y₀ := fun t => (q t).toVec)
    (l := l) (r := r) hρ hK.le hK₂ (fun t ht ξ hξ => (hb t ht ξ hξ).1)
    (fun t ht ξ hξ => (hb t ht ξ hξ).2.1) (fun t ht ξ hξ => (hb t ht ξ hξ).2.2)
    (fun t _ => hq.hasDerivAt_toVec t)
  exact ⟨δ, hδ, C, hC, fun y₁ y₂ hy₁ hy₂ h₁ h₂ =>
    ⟨(h y₁ y₂ hy₁ hy₂ h₁ h₂).1, fun w hw hw0 =>
      (h y₁ y₂ hy₁ hy₂ h₁ h₂).2 w (fun t _ => hw t) hw0⟩⟩

/-- **Taylor expansion of the reduced flow along a solution, one-point form.** -/
theorem reduced_flow_taylor_one {q : ℝ → State} (hq : IsSol q) (l r : ℝ) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ y : ℝ → Fin 6 → ℝ,
      (∀ t ∈ Icc l r, HasDerivAt y (fieldVec (y t)) t) →
      ‖y l - (q l).toVec‖ ≤ δ →
      (∀ t ∈ Icc l r, ‖y t - (q t).toVec‖ ≤ C * ‖y l - (q l).toVec‖) ∧
      ∀ w, IsVariation q w → w l = y l - (q l).toVec → ∀ t ∈ Icc l r,
        ‖y t - (q t).toVec - w t‖ ≤ C * ‖y l - (q l).toVec‖ ^ 2 := by
  obtain ⟨ρ, hρ, K, hK, K₂, hK₂, hb⟩ := exists_tube_bounds hq l r
  obtain ⟨δ, hδ, C, hC, h⟩ := flow_taylor_one (F := fieldVec) (y₀ := fun t => (q t).toVec)
    (l := l) (r := r) hρ hK.le hK₂ (fun t ht ξ hξ => (hb t ht ξ hξ).1)
    (fun t ht ξ hξ => (hb t ht ξ hξ).2.1) (fun t ht ξ hξ => (hb t ht ξ hξ).2.2)
    (fun t _ => hq.hasDerivAt_toVec t)
  exact ⟨δ, hδ, C, hC, fun y hy h₁ =>
    ⟨(h y hy h₁).1, fun w hw hw0 => (h y hy h₁).2 w (fun t _ => hw t) hw0⟩⟩

/-- **Uniqueness near a solution of the reduced equations**: two solutions on `[l, r]` with the
same value at `l`, close to `(q l).toVec`, coincide on `[l, r]`. -/
theorem reduced_eq_of_near {q : ℝ → State} (hq : IsSol q) (l r : ℝ) :
    ∃ δ > 0, ∀ y₁ y₂ : ℝ → Fin 6 → ℝ,
      (∀ t ∈ Icc l r, HasDerivAt y₁ (fieldVec (y₁ t)) t) →
      (∀ t ∈ Icc l r, HasDerivAt y₂ (fieldVec (y₂ t)) t) →
      ‖y₁ l - (q l).toVec‖ ≤ δ → y₁ l = y₂ l → ∀ t ∈ Icc l r, y₁ t = y₂ t := by
  obtain ⟨δ, hδ, C, _, h⟩ := reduced_flow_taylor hq l r
  refine ⟨δ, hδ, fun y₁ y₂ hy₁ hy₂ h₁ h12 t ht => ?_⟩
  have h2 := (h y₁ y₂ hy₁ hy₂ h₁ (h12 ▸ h₁)).1 t ht
  rw [h12, sub_self, norm_zero, mul_zero] at h2
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp h2)).symm

/-- **Variations with a prescribed value at one time exist** along a solution. -/
theorem exists_variation {q : ℝ → State} (hq : IsSol q) (s : ℝ) (v : Fin 6 → ℝ) :
    ∃ w, IsVariation q w ∧ w s = v := by
  obtain ⟨w, hw0, hw⟩ := exists_linear_solution (sol_continuous_fderiv hq) s v
  exact ⟨w, hw, hw0⟩

/-- **Two variations that agree at one time are equal.** -/
theorem variation_unique {q : ℝ → State} (hq : IsSol q) {w₁ w₂ : ℝ → Fin 6 → ℝ}
    (h₁ : IsVariation q w₁) (h₂ : IsVariation q w₂) {s : ℝ} (hs : w₁ s = w₂ s) : w₁ = w₂ :=
  linear_solution_unique (sol_continuous_fderiv hq) h₁ h₂ hs

lemma variation_add {q : ℝ → State} {w₁ w₂ : ℝ → Fin 6 → ℝ} (h₁ : IsVariation q w₁)
    (h₂ : IsVariation q w₂) : IsVariation q (fun t => w₁ t + w₂ t) := fun t => by
  have := (h₁ t).add (h₂ t)
  rw [← map_add] at this
  exact this

lemma variation_smul {q : ℝ → State} {w : ℝ → Fin 6 → ℝ} (h : IsVariation q w) (c : ℝ) :
    IsVariation q (fun t => c • w t) := fun t => by
  have := (h t).const_smul c
  rw [← map_smul] at this
  exact this

open Classical in
/-- The variation with value `v` at time `s` (a constant curve if `q` is not a solution). -/
noncomputable def varSol (q : ℝ → State) (s : ℝ) (v : Fin 6 → ℝ) : ℝ → Fin 6 → ℝ :=
  if h : IsSol q then Classical.choose (exists_variation h s v) else fun _ => v

lemma varSol_spec {q : ℝ → State} (hq : IsSol q) (s : ℝ) (v : Fin 6 → ℝ) :
    IsVariation q (varSol q s v) ∧ varSol q s v s = v := by
  unfold varSol
  rw [dif_pos hq]
  exact Classical.choose_spec (exists_variation hq s v)

lemma varSol_eq {q : ℝ → State} (hq : IsSol q) {w : ℝ → Fin 6 → ℝ} (hw : IsVariation q w)
    (s : ℝ) : varSol q s (w s) = w :=
  variation_unique hq (varSol_spec hq s (w s)).1 hw (varSol_spec hq s (w s)).2

/-- The transit map as a linear map. -/
noncomputable def transitLin (q : ℝ → State) (l r : ℝ) : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun v := varSol q l v r
  map_add' v₁ v₂ := by
    by_cases hq : IsSol q
    · have hs := varSol_spec hq l v₁
      have hs' := varSol_spec hq l v₂
      have hsum := (varSol_spec hq l (v₁ + v₂))
      have h := variation_unique hq hsum.1 (variation_add hs.1 hs'.1) (s := l)
        (by rw [hsum.2, hs.2, hs'.2])
      exact congrFun h r
    · simp [varSol, hq]
  map_smul' c v := by
    by_cases hq : IsSol q
    · have hs := varSol_spec hq l v
      have hsc := varSol_spec hq l (c • v)
      have h := variation_unique hq hsc.1 (variation_smul hs.1 c) (s := l) (by rw [hsc.2, hs.2])
      exact congrFun h r
    · simp [varSol, hq]

/-- **The linear transit map** `w l ↦ w r` of the variational equation along `q`. -/
noncomputable def transit (q : ℝ → State) (l r : ℝ) : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) :=
  LinearMap.toContinuousLinearMap (transitLin q l r)

lemma transit_def (q : ℝ → State) (l r : ℝ) (v : Fin 6 → ℝ) :
    transit q l r v = varSol q l v r := rfl

/-- **The transit map sends the value of a variation at `l` to its value at `r`.** -/
theorem transit_apply {q : ℝ → State} (hq : IsSol q) {w : ℝ → Fin 6 → ℝ} (hw : IsVariation q w)
    (l r : ℝ) : transit q l r (w l) = w r := by
  rw [transit_def, varSol_eq hq hw l]

/-- **Transit back and forth is the identity.** -/
theorem transit_transit {q : ℝ → State} (hq : IsSol q) (l r : ℝ) (v : Fin 6 → ℝ) :
    transit q r l (transit q l r v) = v := by
  have hs := varSol_spec hq l v
  rw [transit_def q l r v, transit_apply hq hs.1 r l, hs.2]

theorem transit_comp {q : ℝ → State} (hq : IsSol q) (l r : ℝ) :
    (transit q r l).comp (transit q l r) = ContinuousLinearMap.id ℝ (Fin 6 → ℝ) := by
  ext1 v
  exact transit_transit hq l r v

/-- The transit map as a continuous linear equivalence. -/
noncomputable def transitEquiv {q : ℝ → State} (hq : IsSol q) (l r : ℝ) :
    (Fin 6 → ℝ) ≃L[ℝ] (Fin 6 → ℝ) :=
  ContinuousLinearEquiv.equivOfInverse (transit q l r) (transit q r l)
    (transit_transit hq l r) (transit_transit hq r l)

/-- **Taylor expansion through the transit map.** With the constants of
`reduced_flow_taylor_one`: `‖y r - (q r).toVec - transit q l r (y l - (q l).toVec)‖ ≤
C ‖y l - (q l).toVec‖²`, and the same at every time of `[l, r]`. -/
theorem reduced_flow_taylor_transit {q : ℝ → State} (hq : IsSol q) (l r : ℝ) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ y : ℝ → Fin 6 → ℝ,
      (∀ t ∈ Icc l r, HasDerivAt y (fieldVec (y t)) t) →
      ‖y l - (q l).toVec‖ ≤ δ → ∀ t ∈ Icc l r,
        ‖y t - (q t).toVec - transit q l t (y l - (q l).toVec)‖ ≤
          C * ‖y l - (q l).toVec‖ ^ 2 := by
  obtain ⟨δ, hδ, C, hC, h⟩ := reduced_flow_taylor_one hq l r
  refine ⟨δ, hδ, C, hC, fun y hy hyl t ht => ?_⟩
  have hs := varSol_spec hq l (y l - (q l).toVec)
  rw [transit_def]
  exact (h y hy hyl).2 _ hs.1 hs.2 t ht

/-- **Taylor expansion of the reduced flow along a solution, with existence.** For a solution
`q` and `l ≤ r` there are `δ > 0` and `C ≥ 0` such that every `x` within `δ` of `(q l).toVec`
starts a solution `y` of `y' = fieldVec y` on `[l, r]`, with `‖y t - (q t).toVec‖ ≤ C ‖x - q l‖`
and `‖y t - (q t).toVec - w t‖ ≤ C ‖x - q l‖²` for every variation `w` with
`w l = x - (q l).toVec`. -/
theorem reduced_flow_exists {q : ℝ → State} (hq : IsSol q) {l r : ℝ} (hlr : l ≤ r) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ x : Fin 6 → ℝ, ‖x - (q l).toVec‖ ≤ δ → ∃ y : ℝ → Fin 6 → ℝ, y l = x ∧
      (∀ t ∈ Icc l r, HasDerivAt y (fieldVec (y t)) t) ∧
      (∀ t ∈ Icc l r, ‖y t - (q t).toVec‖ ≤ C * ‖x - (q l).toVec‖) ∧
      ∀ w, IsVariation q w → w l = x - (q l).toVec → ∀ t ∈ Icc l r,
        ‖y t - (q t).toVec - w t‖ ≤ C * ‖x - (q l).toVec‖ ^ 2 := by
  obtain ⟨ρ, hρ, K, hK, K₂, hK₂, hb⟩ := exists_tube_bounds hq l r
  obtain ⟨δ, hδ, C, hC, h⟩ := flow_taylor_exists (F := fieldVec) (y₀ := fun t => (q t).toVec)
    hlr hρ hK.le hK₂ (fun t ht ξ hξ => (hb t ht ξ hξ).1)
    (fun t ht ξ hξ => (hb t ht ξ hξ).2.1) (fun t ht ξ hξ => (hb t ht ξ hξ).2.2)
    (fun t _ => hq.hasDerivAt_toVec t)
  refine ⟨δ, hδ, C, hC, fun x hx => ?_⟩
  obtain ⟨y, hyl, hy, h1, h2⟩ := h x hx
  exact ⟨y, hyl, hy, h1, fun w hw hw0 => h2 w (fun t _ => hw t) hw0⟩

end Reduced

end CollinearScattering.FlowTaylor
