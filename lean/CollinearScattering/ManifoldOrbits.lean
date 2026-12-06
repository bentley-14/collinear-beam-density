import CollinearScattering.ManifoldInterface
import CollinearScattering.OrbitGluing

/-!
# From local manifolds and certified segments to a connecting orbit

`OrbitGluing.lean` puts solution pieces together; `Perron.lean` and `StableManifold.lean` produce the
first and the last piece in coordinates adapted to the two rest points. This file connects the
two, for a field `F` on a space `E` and linear coordinates `W (x - p)` at a rest point `p`:

* `hasPast_of_backwardOrbit`: an orbit of the local unstable manifold, written back in the
  original coordinates, is an orbit of `F` that comes from `p`;
* `future_of_forwardOrbit`: an orbit of the local stable manifold is an orbit of `F` that tends
  to `p`;
* `exists_connecting_orbit_of_certificate`: **what a boundary-value certificate proves.** If the
  first node has the coordinates of a point whose backward orbit stays in the ball at the first
  rest point, the last node those of a point whose forward orbit stays in the ball at the second
  rest point, and consecutive nodes are joined by solution segments, then there is a solution of
  `x' = F x` for all time that tends to the first rest point in the past and to the second in
  the future, and passes through the first node.

The hypotheses at the rest points are `Perron.Hyp` for the field in the adapted coordinates.
The other hypotheses of `exists_connecting_orbit_of_certificate` are the segments themselves
(`hseg`) and the two membership conditions (the boundary conditions of the system, with the
constants of `Perron.Hyp`).
-/

namespace CollinearScattering

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- A curve bounded by a decaying exponential tends to zero at `-∞`. -/
lemma tendsto_zero_atBot_of_exp_bound {V : Type*} [NormedAddCommGroup V] {f : ℝ → V} {C κ : ℝ}
    (hκ : 0 < κ) (hb : ∀ t ≤ 0, ‖f t‖ ≤ C * Real.exp (κ * t)) : Tendsto f atBot (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => κ * t) atBot atBot :=
    tendsto_id.const_mul_atBot hκ
  have h2 : Tendsto (fun t : ℝ => C * Real.exp (κ * t)) atBot (𝓝 (C * 0)) :=
    (Real.tendsto_exp_atBot.comp h1).const_mul C
  rw [mul_zero] at h2
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [eventually_le_atBot 0] with t ht
  exact hb t ht

/-- A curve bounded by a decaying exponential tends to zero at `+∞`. -/
lemma tendsto_zero_atTop_of_exp_bound {V : Type*} [NormedAddCommGroup V] {f : ℝ → V} {C κ : ℝ}
    (hκ : 0 < κ) (hb : ∀ t ≥ 0, ‖f t‖ ≤ C * Real.exp (-κ * t)) : Tendsto f atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => -κ * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by linarith)
  have h2 : Tendsto (fun t : ℝ => C * Real.exp (-κ * t)) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_atBot.comp h1).const_mul C
  rw [mul_zero] at h2
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact hb t ht

section coordinates

variable {F : E → E} {p : E} (W : E ≃L[ℝ] X × Y) {gu : X × Y → X} {gs : X × Y → Y}

/-- The field in the coordinates `W (x - p)`. -/
def Conjugate (F : E → E) (p : E) (W : E ≃L[ℝ] X × Y) (gu : X × Y → X) (gs : X × Y → Y) : Prop :=
  ∀ x, W (F x) = (gu (W (x - p)), gs (W (x - p)))

variable {W}

lemma hasDerivAt_of_coordinates (hconj : Conjugate F p W gu gs) {u : ℝ → X} {s : ℝ → Y} {t : ℝ}
    (hu : HasDerivAt u (gu (u t, s t)) t) (hs : HasDerivAt s (gs (u t, s t)) t) :
    HasDerivAt (fun t => p + W.symm (u t, s t)) (F (p + W.symm (u t, s t))) t := by
  have h1 : HasDerivAt (fun t => (u t, s t)) (gu (u t, s t), gs (u t, s t)) t := hu.prodMk hs
  have h2 := (W.symm : X × Y →L[ℝ] E).hasFDerivAt.comp_hasDerivAt t h1
  have h3 : F (p + W.symm (u t, s t)) = W.symm (gu (u t, s t), gs (u t, s t)) := by
    have h4 := hconj (p + W.symm (u t, s t))
    rw [add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply] at h4
    rw [← h4, ContinuousLinearEquiv.symm_apply_apply]
  rw [h3]
  exact h2.const_add p

lemma tendsto_of_coordinates {u : ℝ → X} {s : ℝ → Y} {l : Filter ℝ}
    (hu : Tendsto u l (𝓝 0)) (hs : Tendsto s l (𝓝 0)) :
    Tendsto (fun t => p + W.symm (u t, s t)) l (𝓝 p) := by
  have h1 : Tendsto (fun t => (u t, s t)) l (𝓝 ((0 : X), (0 : Y))) := hu.prodMk_nhds hs
  have h2 : Tendsto (fun t => W.symm (u t, s t)) l (𝓝 (W.symm ((0 : X), (0 : Y)))) :=
    (W.symm.continuous.tendsto _).comp h1
  have h3 : W.symm ((0 : X), (0 : Y)) = 0 := map_zero W.symm
  rw [h3] at h2
  have h4 := h2.const_add p
  rwa [add_zero] at h4

/-- An orbit that stays near the rest point for all earlier times and tends to it in the adapted
coordinates is an orbit of `F` that comes from the rest point. -/
theorem hasPast_of_backwardOrbit (hconj : Conjugate F p W gu gs) {B : Set (X × Y)} {u : ℝ → X}
    {s : ℝ → Y} (o : Cone.BackwardOrbit gu gs B u s 0) (hu : Tendsto u atBot (𝓝 0))
    (hs : Tendsto s atBot (𝓝 0)) :
    Glue.HasPast F p (fun t => p + W.symm (u t, s t)) 0 (p + W.symm (u 0, s 0)) :=
  ⟨fun t ht => (hasDerivAt_of_coordinates hconj (o.du t ht) (o.ds t ht)).hasDerivWithinAt, rfl,
    tendsto_of_coordinates hu hs⟩

/-- The same for the future. -/
theorem future_of_forwardOrbit (hconj : Conjugate F p W gu gs) {B : Set (X × Y)} {u : ℝ → X}
    {s : ℝ → Y} (o : Cone.ForwardOrbit gu gs B u s 0) (hu : Tendsto u atTop (𝓝 0))
    (hs : Tendsto s atTop (𝓝 0)) :
    Glue.SolOn F (fun t => p + W.symm (u t, s t)) (Ici 0) ∧
      Tendsto (fun t => p + W.symm (u t, s t)) atTop (𝓝 p) :=
  ⟨fun t ht => (hasDerivAt_of_coordinates hconj (o.du t ht) (o.ds t ht)).hasDerivWithinAt,
    tendsto_of_coordinates hu hs⟩

end coordinates

/-- **What a boundary-value certificate proves.** See the header of the file. -/
theorem exists_connecting_orbit_of_certificate
    {X₁ Y₁ X₂ Y₂ : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [CompleteSpace Y₂]
    {F : E → E} {pm pp : E}
    -- the first rest point: adapted coordinates and the hypotheses of the unstable manifold
    {W₁ : E ≃L[ℝ] X₁ × Y₁} {gu₁ : X₁ × Y₁ → X₁} {gs₁ : X₁ × Y₁ → Y₁}
    (hc₁ : Conjugate F pm W₁ gu₁ gs₁)
    {A₁ : X₁ →L[ℝ] X₁} {D₁ : Y₁ →L[ℝ] Y₁} {a₁ b₁ ℓ₁ ρ₁ L₁ : ℝ}
    (h₁ : Perron.Hyp A₁ D₁ (fun z => gu₁ z - A₁ z.1) (fun z => gs₁ z - D₁ z.2) a₁ b₁ ℓ₁ ρ₁)
    (hL₁ : 0 < L₁) (hL₁a : ℓ₁ < (b₁ - ℓ₁) * L₁) (hL₁b : ℓ₁ * L₁ < a₁ - ℓ₁)
    -- the second rest point: adapted coordinates and the hypotheses of the stable manifold
    {W₂ : E ≃L[ℝ] X₂ × Y₂} {gu₂ : X₂ × Y₂ → X₂} {gs₂ : X₂ × Y₂ → Y₂}
    (hc₂ : Conjugate F pp W₂ gu₂ gs₂)
    {A₂ : X₂ →L[ℝ] X₂} {D₂ : Y₂ →L[ℝ] Y₂} {a₂ b₂ ℓ₂ ρ₂ L₂ : ℝ}
    (h₂ : Perron.Hyp A₂ D₂ (fun z => gu₂ z - A₂ z.1) (fun z => gs₂ z - D₂ z.2) a₂ b₂ ℓ₂ ρ₂)
    (hL₂ : 0 < L₂) (hL₂a : ℓ₂ < (a₂ - ℓ₂) * L₂) (hL₂b : ℓ₂ * L₂ < b₂ - ℓ₂)
    -- the nodes and the segments
    (x : ℕ → E) (d : ℕ → ℝ) (γ : ℕ → ℝ → E) (N : ℕ)
    (hseg : ∀ i < N, 0 ≤ d i ∧ Glue.SolOn F (γ i) (Icc 0 (d i)) ∧ γ i 0 = x i ∧
      γ i (d i) = x (i + 1))
    -- the first node lies on the local unstable manifold
    {u₁ : ℝ → X₁} {s₁ : ℝ → Y₁}
    (o₁ : Cone.BackwardOrbit gu₁ gs₁ (Metric.closedBall (0 : X₁ × Y₁) ρ₁) u₁ s₁ 0)
    (hbase₁ : ‖u₁ 0‖ + ℓ₁ * ρ₁ / a₁ ≤ ρ₁) (hx₀ : x 0 = pm + W₁.symm (u₁ 0, s₁ 0))
    -- the last node lies on the local stable manifold
    {u₂ : ℝ → X₂} {s₂ : ℝ → Y₂}
    (o₂ : Cone.ForwardOrbit gu₂ gs₂ (Metric.closedBall (0 : X₂ × Y₂) ρ₂) u₂ s₂ 0)
    (hbase₂ : ‖s₂ 0‖ + ℓ₂ * ρ₂ / b₂ ≤ ρ₂) (hxN : x N = pp + W₂.symm (u₂ 0, s₂ 0)) :
    ∃ Q : ℝ → E, (∀ t, HasDerivAt Q (F (Q t)) t) ∧ Tendsto Q atBot (𝓝 pm) ∧
      Tendsto Q atTop (𝓝 pp) ∧
      -- where the orbit is: before the first node, on the segments, after the last node
      (∀ t ≤ 0, Q t = pm + W₁.symm (u₁ t, s₁ t)) ∧
      (∀ i < N, ∀ t ∈ Icc 0 (d i), Q (∑ j ∈ Finset.range i, d j + t) = γ i t) ∧
      (∀ t, ∑ j ∈ Finset.range N, d j ≤ t →
        Q t = pp + W₂.symm (u₂ (t - ∑ j ∈ Finset.range N, d j),
          s₂ (t - ∑ j ∈ Finset.range N, d j))) ∧
      -- exponential approach to the two rest points in the adapted coordinates
      (∀ t ≤ 0, ‖s₁ t‖ ≤ L₁ * ‖u₁ t‖ ∧
        ‖u₁ t‖ ≤ ‖u₁ 0‖ * Real.exp ((a₁ - ℓ₁ - ℓ₁ * L₁) * t)) ∧
      (∀ t ≥ 0, ‖u₂ t‖ ≤ L₂ * ‖s₂ t‖ ∧
        ‖s₂ t‖ ≤ ‖s₂ 0‖ * Real.exp (-(b₂ - ℓ₂ - ℓ₂ * L₂) * t)) := by
  -- the past: decay on the unstable manifold
  obtain ⟨Φ, -, hΦ, -, -⟩ := Perron.exists_unstable_manifold_of_fderiv h₁ hL₁ hL₁a hL₁b
  obtain ⟨-, hcone₁, hdec₁⟩ := hΦ u₁ s₁ o₁ hbase₁
  have hκ₁ : 0 < a₁ - ℓ₁ - ℓ₁ * L₁ := by linarith
  have hu₁ : Tendsto u₁ atBot (𝓝 0) :=
    tendsto_zero_atBot_of_exp_bound hκ₁ (fun t ht => by simpa using hdec₁ t ht)
  have hs₁ : Tendsto s₁ atBot (𝓝 0) := by
    refine tendsto_zero_atBot_of_exp_bound (C := L₁ * ‖u₁ 0‖) hκ₁ (fun t ht => ?_)
    have h3 := hcone₁ t ht
    have h4 := hdec₁ t ht
    simp only [sub_zero] at h4
    calc ‖s₁ t‖ ≤ L₁ * ‖u₁ t‖ := h3
      _ ≤ L₁ * (‖u₁ 0‖ * Real.exp ((a₁ - ℓ₁ - ℓ₁ * L₁) * t)) :=
        mul_le_mul_of_nonneg_left h4 hL₁.le
      _ = L₁ * ‖u₁ 0‖ * Real.exp ((a₁ - ℓ₁ - ℓ₁ * L₁) * t) := by ring
  have hpast := hasPast_of_backwardOrbit hc₁ o₁ hu₁ hs₁
  rw [← hx₀] at hpast
  -- through the segments
  obtain ⟨q, hq, hagree, hpieces⟩ := Glue.hasPast_of_segments x d γ N hpast hseg
  have hdnn : ∀ i < N, 0 ≤ d i := fun i hi => (hseg i hi).1
  have hS0 : 0 ≤ ∑ j ∈ Finset.range N, d j :=
    Finset.sum_nonneg fun j hj => hdnn j (Finset.mem_range.mp hj)
  -- the future: decay on the stable manifold
  obtain ⟨Ψ, -, hΨ, -, -⟩ := Perron.exists_stable_manifold_of_fderiv h₂ hL₂ hL₂a hL₂b
  obtain ⟨-, hcone₂, hdec₂⟩ := hΨ u₂ s₂ o₂ hbase₂
  have hκ₂ : 0 < b₂ - ℓ₂ - ℓ₂ * L₂ := by linarith
  have hs₂ : Tendsto s₂ atTop (𝓝 0) :=
    tendsto_zero_atTop_of_exp_bound hκ₂ (fun t ht => hdec₂ t ht)
  have hu₂ : Tendsto u₂ atTop (𝓝 0) := by
    refine tendsto_zero_atTop_of_exp_bound (C := L₂ * ‖s₂ 0‖) hκ₂ (fun t ht => ?_)
    have h3 := hcone₂ t ht
    have h4 := hdec₂ t ht
    calc ‖u₂ t‖ ≤ L₂ * ‖s₂ t‖ := h3
      _ ≤ L₂ * (‖s₂ 0‖ * Real.exp (-(b₂ - ℓ₂ - ℓ₂ * L₂) * t)) :=
        mul_le_mul_of_nonneg_left h4 hL₂.le
      _ = L₂ * ‖s₂ 0‖ * Real.exp (-(b₂ - ℓ₂ - ℓ₂ * L₂) * t) := by ring
  obtain ⟨hη, hlim⟩ := future_of_forwardOrbit hc₂ o₂ hu₂ hs₂
  obtain ⟨Q, hQ, hQm, hQp, hQq, hQη⟩ := Glue.exists_connecting_orbit hq hη hxN.symm hlim
  refine ⟨Q, hQ, hQm, hQp, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [hQq t (by linarith), hagree t ht]
  · intro i hi t ht
    have h1 : ∑ j ∈ Finset.range (i + 1), d j ≤ ∑ j ∈ Finset.range N, d j :=
      Glue.sum_range_le_of_nonneg hdnn (Nat.succ_le_of_lt hi)
    rw [Finset.sum_range_succ] at h1
    rw [hQq _ (by linarith [ht.2])]
    have h2 := hpieces i hi t ht
    rw [zero_add] at h2
    exact h2
  · intro t ht
    rcases ht.eq_or_lt with heq | hlt
    · rw [← heq, sub_self, hQq _ (by linarith)]
      have h3 := hq.2.1
      rw [zero_add] at h3
      rw [h3, hxN]
    · have h4 := hQη t (by linarith)
      rw [zero_add] at h4
      exact h4
  · intro t ht
    refine ⟨hcone₁ t ht, ?_⟩
    have h5 := hdec₁ t ht
    simpa using h5
  · intro t ht
    exact ⟨hcone₂ t ht, hdec₂ t ht⟩

end CollinearScattering
