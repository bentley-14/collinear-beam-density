import CollinearScattering.EjectionOrbitReduced
import CollinearScattering.LagrangeRestData
import CollinearScattering.LagrangeEjection

/-!
# The reference orbits in the adapted balls

The manifold and passage theorems speak about orbits in a ball of the adapted coordinates of a
rest point. This file puts the three reference orbits of the shadowing argument there.

* `exists_forwardOrbit_of_tendsto`, `exists_backwardOrbit_of_tendsto`: a solution that tends to a
  rest point is, from some time on, an orbit in any given ball of the adapted coordinates.
* `connecting_in_balls`: a connecting orbit is a backward orbit at the Lagrange collision point
  and a forward orbit at the Euler ejection point.
* `lagrange_collision_forwardOrbit`: the time reversal of a hyperbolic ejection with Lagrange
  limiting configuration (an orbit that ends in triple collision) is, in the reduced variables and
  the rescaled time, a forward orbit at the Lagrange collision point `L⁻`.

(The collinear ejection orbit at the Euler point is `EjectionOrbitReduced.ejection_backwardOrbit`.)
-/

open Set Filter Topology

namespace CollinearScattering.OrbitsInBalls

open Reduced EjectionOrbitReduced

lemma tendsto_toVec {q : ℝ → State} {l : Filter ℝ} {s : State} (h : TendstoState q l s) :
    Tendsto (fun t => (q t).toVec) l (𝓝 s.toVec) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine tendsto_pi_nhds.mpr fun i => ?_
  fin_cases i
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

section adapted

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- A solution of `y' = F y` that stays in a ball of the coordinates `W (y - p)` from the time
`τ₁` on is, in these coordinates and after the shift of the time by `τ₁`, a forward orbit of the
adapted field. -/
lemma forwardOrbit_of_ball {F : E → E} {p : E} (W : E ≃L[ℝ] X × Y) {y : ℝ → E} {τ₁ ρ : ℝ}
    (hy : ∀ τ ≥ τ₁, HasDerivAt y (F (y τ)) τ) (hball : ∀ τ ≥ τ₁, ‖W (y τ - p)‖ ≤ ρ) :
    Cone.ForwardOrbit (adaptedU F p W) (adaptedS F p W) (Metric.closedBall (0 : X × Y) ρ)
      (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2) 0 := by
  have hz : ∀ τ ≥ 0, HasDerivAt (fun τ => W (y (τ + τ₁) - p)) (W (F (y (τ + τ₁)))) τ := by
    intro τ hτ
    have h1 : HasDerivAt (fun τ => y (τ + τ₁)) (F (y (τ + τ₁))) τ := by
      have h := (hy (τ + τ₁) (by linarith)).scomp τ ((hasDerivAt_id τ).add_const τ₁)
      simpa [Function.comp_def] using h
    exact (W : E →L[ℝ] X × Y).hasFDerivAt.comp_hasDerivAt τ (h1.sub_const p)
  have hkey : ∀ τ, W (F (y (τ + τ₁)))
      = (adaptedU F p W (W (y (τ + τ₁) - p)), adaptedS F p W (W (y (τ + τ₁) - p))) := by
    intro τ
    have e : p + (y (τ + τ₁) - p) = y (τ + τ₁) := by abel
    unfold adaptedU adaptedS
    rw [W.symm_apply_apply, e]
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · have h := (ContinuousLinearMap.fst ℝ X Y).hasFDerivAt.comp_hasDerivAt τ (hz τ hτ)
    rw [hkey τ] at h
    exact h
  · have h := (ContinuousLinearMap.snd ℝ X Y).hasFDerivAt.comp_hasDerivAt τ (hz τ hτ)
    rw [hkey τ] at h
    exact h
  · rw [mem_closedBall_zero_iff]
    exact hball (τ + τ₁) (by linarith)

private lemma tendsto_norm_coord {l : Filter ℝ} {p : E} (W : E ≃L[ℝ] X × Y) {y : ℝ → E}
    (hlim : Tendsto y l (𝓝 p)) : Tendsto (fun τ => ‖W (y τ - p)‖) l (𝓝 0) := by
  have h1 : Tendsto (fun τ => W (y τ - p)) l (𝓝 (W (p - p))) :=
    (W.continuous.tendsto _).comp (hlim.sub_const _)
  rw [sub_self, map_zero] at h1
  have h2 := h1.norm
  rwa [norm_zero] at h2

/-- A solution that tends to the rest point in the future is eventually a forward orbit in any
ball of the adapted coordinates. -/
lemma exists_forwardOrbit_of_tendsto {F : E → E} {p : E} (W : E ≃L[ℝ] X × Y) {y : ℝ → E}
    {τ₀ : ℝ} (hy : ∀ τ ≥ τ₀, HasDerivAt y (F (y τ)) τ) (hlim : Tendsto y atTop (𝓝 p)) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ τ₁ ≥ τ₀, Cone.ForwardOrbit (adaptedU F p W) (adaptedS F p W)
      (Metric.closedBall (0 : X × Y) ρ)
      (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2) 0 := by
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp ((tendsto_norm_coord W hlim).eventually (eventually_le_nhds hρ))
  exact ⟨max N τ₀, le_max_right _ _,
    forwardOrbit_of_ball W (fun τ hτ => hy τ ((le_max_right _ _).trans hτ))
      (fun τ hτ => hN τ ((le_max_left _ _).trans hτ))⟩

/-- A solution that tends to the rest point in the past is, up to some time, a backward orbit in
any ball of the adapted coordinates. -/
lemma exists_backwardOrbit_of_tendsto {F : E → E} {p : E} (W : E ≃L[ℝ] X × Y) {y : ℝ → E}
    {τ₀ : ℝ} (hy : ∀ τ ≤ τ₀, HasDerivAt y (F (y τ)) τ) (hlim : Tendsto y atBot (𝓝 p)) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ τ₁ ≤ τ₀, Cone.BackwardOrbit (adaptedU F p W) (adaptedS F p W)
      (Metric.closedBall (0 : X × Y) ρ)
      (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2) 0 := by
  obtain ⟨N, hN⟩ :=
    eventually_atBot.mp ((tendsto_norm_coord W hlim).eventually (eventually_le_nhds hρ))
  exact ⟨min N τ₀, min_le_right _ _,
    backwardOrbit_of_ball W (fun τ hτ => hy τ (hτ.trans (min_le_right _ _)))
      (fun τ hτ => hN τ (hτ.trans (min_le_left _ _)))⟩

end adapted

/-- **A connecting orbit in the two adapted balls.** -/
theorem connecting_in_balls {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (hq : IsConnecting q ψ Δ)
    {ρL ρE : ℝ} (hρL : 0 < ρL) (hρE : 0 < ρE) :
    ∃ τL τE : ℝ, τL ≤ 0 ∧ 0 ≤ τE ∧
      Cone.BackwardOrbit (adaptedU fieldVec Lminus.toVec LagrangeFrame.frame)
        (adaptedS fieldVec Lminus.toVec LagrangeFrame.frame)
        (Metric.closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL)
        (fun τ => (LagrangeFrame.frame ((q (τ + τL)).toVec - Lminus.toVec)).1)
        (fun τ => (LagrangeFrame.frame ((q (τ + τL)).toVec - Lminus.toVec)).2) 0 ∧
      Cone.ForwardOrbit (adaptedU fieldVec Eplus.toVec EulerFrame.frame)
        (adaptedS fieldVec Eplus.toVec EulerFrame.frame)
        (Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE)
        (fun τ => (EulerFrame.frame ((q (τ + τE)).toVec - Eplus.toVec)).1)
        (fun τ => (EulerFrame.frame ((q (τ + τE)).toVec - Eplus.toVec)).2) 0 := by
  have hy : ∀ τ : ℝ, HasDerivAt (fun t => (q t).toVec) (fieldVec (q τ).toVec) τ :=
    fun τ => hq.sol.hasDerivAt_toVec τ
  obtain ⟨τL, hτL, hL⟩ := exists_backwardOrbit_of_tendsto LagrangeFrame.frame
    (y := fun t => (q t).toVec) (τ₀ := 0) (fun τ _ => hy τ) (tendsto_toVec hq.left) hρL
  obtain ⟨τE, hτE, hE⟩ := exists_forwardOrbit_of_tendsto EulerFrame.frame
    (y := fun t => (q t).toVec) (τ₀ := 0) (fun τ _ => hy τ) (tendsto_toVec hq.right) hρE
  exact ⟨τL, τE, hτL, hτE, hL, hE⟩

/-- The reversal of the velocities as a continuous linear equivalence acts as `revLin`. -/
lemma revEquiv_eq (w : Fin 6 → ℝ) : revEquiv w = revLin w := rfl

/-- **The Lagrange collision orbit.** Let `(q, p)` be a hyperbolic ejection of three unit masses
with limiting configuration `lagrange0`. In the rescaled time `θ` of the ejection (`θ 1 = 0`,
`θ → -∞` at the collision) let `y` be its reduced orbit. Then `yL τ = revLin (y (-τ))`, the
reduced orbit of the time-reversed motion, solves the reduced equations for `τ ≥ 0`, tends to the
Lagrange collision point `L⁻`, and is a forward orbit in any ball of the adapted coordinates
there from some time on. -/
theorem lagrange_collision_forwardOrbit {q p : ℝ → Fin 3 → Pt} {b : Fin 3 → Pt}
    (h : IsEjection 1 (fun _ => 1) q p lagrange0 b) (hb : ∑ i, b i = 0)
    (hdist : ∀ i j, i ≠ j → b i ≠ b j) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (θ : ℝ → ℝ) (y : ℝ → Fin 6 → ℝ) (r : ℝ → ℝ) (τ₁ : ℝ), 0 ≤ τ₁ ∧
      StrictMonoOn θ (Ioi 0) ∧ θ 1 = 0 ∧ Tendsto θ (𝓝[>] 0) atBot ∧
      (∀ t, 0 < t → HasDerivAt θ (bigR (jacobiZ₁ q t) (jacobiZ₂ q t))⁻¹ t) ∧
      (∀ t, 0 < t → y (θ t)
        = (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).toVec) ∧
      (∀ t, 0 < t → r (θ t) = size (jacobiZ₁ q t) (jacobiZ₂ q t)) ∧
      (∀ t, 0 < t → HasDerivAt r ((State.ofVec (y (θ t))).v * r (θ t)) (θ t)) ∧
      (∀ τ ≥ 0, HasDerivAt (fun τ => revLin (y (-τ))) (fieldVec (revLin (y (-τ)))) τ) ∧
      Tendsto (fun τ => revLin (y (-τ))) atTop (𝓝 Lminus.toVec) ∧
      Cone.ForwardOrbit (adaptedU fieldVec Lminus.toVec LagrangeFrame.frame)
        (adaptedS fieldVec Lminus.toVec LagrangeFrame.frame)
        (Metric.closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρ)
        (fun τ => (LagrangeFrame.frame (revLin (y (-(τ + τ₁))) - Lminus.toVec)).1)
        (fun τ => (LagrangeFrame.frame (revLin (y (-(τ + τ₁))) - Lminus.toVec)).2) 0 := by
  have hN : ∀ t ∈ Ioi (0 : ℝ), NewtonAt q p t := fun t ht => h.newtonAt hb ht
  obtain ⟨θ, y, r, hmono, hθ1, hθd, hy, hr, hyd, hrd⟩ :=
    exists_reduced_time_on isOpen_Ioi (convex_Ioi 0) (mem_Ioi.mpr (one_pos : (0 : ℝ) < 1)) hN
  have hG := fun t (ht : t > 0) => h.G_nonneg hb hdist ht
  have hbot : Tendsto θ (𝓝[>] 0) atBot := h.tendsto_reducedTime hb hG hθd
  have hθc : ContinuousOn θ (Ioi 0) := fun t ht => (hθd t ht).continuousAt.continuousWithinAt
  -- the limit of the reduced orbit of the ejection
  have hlim : Tendsto (fun t => y (θ t)) (𝓝[>] 0) (𝓝 Lplus.toVec) := by
    refine (tendsto_toVec (ejection_tendsto_Lplus_of_distinct h hb hdist)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hy t ht]
  have hrevL : revLin Lplus.toVec = Lminus.toVec := by
    show revLin (Lminus.rev).toVec = Lminus.toVec
    rw [toVec_rev, revLin_revLin]
  -- the reversed orbit
  have hyL : ∀ τ ≥ 0, HasDerivAt (fun τ => revLin (y (-τ))) (fieldVec (revLin (y (-τ)))) τ := by
    intro τ hτ
    obtain ⟨t, ht, htτ⟩ := exists_time_eq hθc hbot one_pos (τ := -τ) (by rw [hθ1]; linarith)
    have h1 := hyd t ht.1
    rw [htτ] at h1
    have h2 : HasDerivAt (fun τ => y (-τ)) (-fieldVec (y (-τ))) τ := by
      have h3 := h1.scomp τ ((hasDerivAt_id τ).neg)
      simpa [Function.comp_def] using h3
    have h4 := (revEquiv : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)).hasFDerivAt.comp_hasDerivAt τ h2
    have e : (revEquiv : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)) (-fieldVec (y (-τ)))
        = fieldVec (revLin (y (-τ))) := by
      rw [fieldVec_revLin, map_neg]
      rfl
    rw [e] at h4
    exact h4
  have hlimL : Tendsto (fun τ => revLin (y (-τ))) atTop (𝓝 Lminus.toVec) := by
    have hc : Tendsto (fun t => revLin (y (θ t))) (𝓝[>] 0) (𝓝 Lminus.toVec) := by
      have h5 := ((revEquiv : (Fin 6 → ℝ) ≃L[ℝ] (Fin 6 → ℝ)).continuous.tendsto _).comp hlim
      have e : revEquiv Lplus.toVec = Lminus.toVec := hrevL
      rw [e] at h5
      exact h5
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hc ε hε
    have ht₂ : 0 < min 1 (δ / 2) := lt_min one_pos (by positivity)
    refine ⟨-θ (min 1 (δ / 2)), fun τ hτ => ?_⟩
    obtain ⟨t, ht, htτ⟩ := exists_time_eq hθc hbot ht₂ (τ := -τ) (by linarith)
    have hd : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      have := ht.2.trans (min_le_right _ _)
      linarith
    have h6 := hball (mem_Ioi.mpr ht.1) hd
    rw [htτ] at h6
    exact h6
  obtain ⟨τ₁, hτ₁, ho⟩ := exists_forwardOrbit_of_tendsto LagrangeFrame.frame
    (y := fun τ => revLin (y (-τ))) (τ₀ := 0) hyL hlimL hρ
  exact ⟨θ, y, r, τ₁, hτ₁, hmono, hθ1, hbot, hθd, hy, hr, hrd, hyL, hlimL, ho⟩

end CollinearScattering.OrbitsInBalls
