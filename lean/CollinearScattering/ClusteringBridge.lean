import CollinearScattering.ClusteringFront

/-!
# Shape clustering: bridge from the bodies to the reduced orbit

For a motion
`MVBridge.IsEjectionNoShape 1 (fun _ => 1) q p b` with zero total momentum and centre of mass and
pairwise distinct `b`, `exists_reduced_time_on` (on `Ioi 0`, at `t₀ = 1`) gives the reduced time
`θ` and the reduced orbit `y`; `θ` maps `(0, 1]` onto `(-∞, 0]` (strictly increasing, continuous,
`θ 1 = 0`, `θ → -∞` at `0⁺` by `Ej.tendsto_reducedTime`, then the intermediate value theorem), so
`y` is a regular solution on `(-∞, 0]` with `G ≥ 0` (`Ej.G_nonneg`) and `v ≥ 0` (`Ej.v_nonneg`).
The front end (`reduced_clustering_of_G_nonneg`, `ClusteringFront.lean`) gives the clustering in
reduced time, and composing with `θ` gives it in `t`.

The reduced theorem enters only through the hypothesis `hred : ReducedClusteringStatement`.

Consumers. `ShapeLimit.shape_limit_classification` and `ShapeLimit.ejection_coverage_of_MV` use
their argument `hC : ClassicalShapeClustering` only as `hC q p b hns hmom hcm` for the motion
`MVBridge.ejection_of_MV hMV b hb hdist`, with `hdist : ∀ i j, i ≠ j → b i ≠ b j` in scope.
`ClassicalShapeClusteringDistinct` is that weaker hypothesis, proved here from `hred`
(`classicalShapeClusteringDistinct`), and `shape_limit_classification_of_reduced`,
`ejection_coverage_of_MV_of_reduced` are the two consumers with `hC` replaced by `hred`.
-/

namespace CollinearScattering.Clustering

open Set Filter Topology
open CollinearScattering.Reduced CollinearScattering.ShapeLimit

noncomputable section

/-- The reduced time maps `(0, 1]` onto `(-∞, 0]`. -/
lemma exists_time_of_le_zero {θ : ℝ → ℝ} {R : ℝ → ℝ} (h1 : θ 1 = 0)
    (hθ : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt θ (R t) t) (hlim : Tendsto θ (𝓝[>] 0) atBot)
    {τ : ℝ} (hτ : τ ≤ 0) : ∃ t ∈ Ioc (0 : ℝ) 1, θ t = τ := by
  obtain ⟨s, hs, hθs⟩ : ∃ s ∈ Ioo (0 : ℝ) 1, θ s ≤ τ :=
    ((hlim.eventually (eventually_le_atBot τ)).and (Ioo_mem_nhdsGT one_pos)).exists.imp
      fun s h => ⟨h.2, h.1⟩
  have hcont : ContinuousOn θ (Icc s 1) := fun t ht =>
    (hθ t (mem_Ioi.mpr (hs.1.trans_le ht.1))).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hθt⟩ := intermediate_value_Icc hs.2.le hcont ⟨hθs, h1 ▸ hτ⟩
  exact ⟨t, ⟨hs.1.trans_le ht.1, ht.2⟩, hθt⟩

/-- **Bridge.** Shape clustering along a motion with pairwise distinct outgoing velocities,
given the reduced theorem. -/
theorem classicalShapeClustering_of_distinct (hred : ReducedClusteringStatement)
    (q p : ℝ → Fin 3 → Pt) (b : Fin 3 → Pt)
    (hns : MVBridge.IsEjectionNoShape 1 (fun _ => 1) q p b)
    (hmom : ∀ t > 0, ∑ i, p t i = 0) (hcm : ∀ t > 0, ∑ i, q t i = 0)
    (hdist : ∀ i j, i ≠ j → b i ≠ b j) :
    Tendsto (fun t => Metric.infDist (jacobiZ₂ q t / jacobiZ₁ q t) ShapeLimit.CCζ)
      (𝓝[>] 0) (𝓝 0) := by
  have h : Ej q p b := ⟨hns, hmom, hcm⟩
  have hN : ∀ t ∈ Ioi (0 : ℝ), NewtonAt q p t := fun t ht => h.newtonAt ht
  obtain ⟨θ, y, ρ, -, hθ1, hθ, hyθ, -, hyd, -⟩ :=
    exists_reduced_time_on isOpen_Ioi (convex_Ioi 0) (mem_Ioi.mpr one_pos) hN
  have hG : ∀ t > 0,
      0 ≤ (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).G :=
    fun t ht => h.G_nonneg hdist ht
  have hlim : Tendsto θ (𝓝[>] 0) atBot := h.tendsto_reducedTime hG hθ
  have hst : ∀ t ∈ Ioi (0 : ℝ), State.ofVec (y (θ t))
      = toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t) := fun t ht => by
    rw [hyθ t ht, State.ofVec_toVec]
  have hpull : ∀ τ ≤ (0 : ℝ), ∃ t > 0, θ t = τ := fun τ hτ => by
    obtain ⟨t, ht, e⟩ := exists_time_of_le_zero hθ1 hθ hlim hτ
    exact ⟨t, ht.1, e⟩
  have hred' := reduced_clustering_of_G_nonneg hred (y := y) (τ₁ := 0)
    (fun τ hτ => by
      obtain ⟨t, ht, rfl⟩ := hpull τ hτ
      rw [hst t ht]; exact LagrangeEjection.regular_of_newtonAt (hN t ht))
    (fun τ hτ => by
      obtain ⟨t, ht, rfl⟩ := hpull τ hτ
      exact hyd t ht)
    (fun τ hτ => by
      obtain ⟨t, ht, rfl⟩ := hpull τ hτ
      rw [hst t ht]; exact hG t ht)
    (fun τ hτ => by
      obtain ⟨t, ht, rfl⟩ := hpull τ hτ
      rw [hst t ht]; exact h.v_nonneg hG ht)
  refine (hred'.comp hlim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply, hst t ht, toState_ζ]

/-- The clustering hypothesis in the form the consumers of ShapeLimit use: as
`ClassicalShapeClustering`, with pairwise distinct outgoing velocities. -/
def ClassicalShapeClusteringDistinct : Prop :=
  ∀ (q p : ℝ → Fin 3 → Pt) (b : Fin 3 → Pt), MVBridge.IsEjectionNoShape 1 (fun _ => 1) q p b →
    (∀ t > 0, ∑ i, p t i = 0) → (∀ t > 0, ∑ i, q t i = 0) →
    (∀ i j, i ≠ j → b i ≠ b j) →
    Tendsto (fun t => Metric.infDist (jacobiZ₂ q t / jacobiZ₁ q t) CCζ) (𝓝[>] 0) (𝓝 0)

theorem classicalShapeClusteringDistinct (hred : ReducedClusteringStatement) :
    ClassicalShapeClusteringDistinct :=
  classicalShapeClustering_of_distinct hred

/-- `ShapeLimit.shape_limit_classification` with `hC` replaced by the reduced theorem. -/
theorem shape_limit_classification_of_reduced (hMV : MVBridge.MVTheorem11)
    (hred : ReducedClusteringStatement)
    (b : Fin 3 → Pt) (hb : ∑ i, b i = 0) (hdist : ∀ i j, i ≠ j → b i ≠ b j) :
    ∃ q p : ℝ → Fin 3 → Pt,
      (∃ ψ : ℝ, IsEjection 1 (fun _ => 1) q p (fun i => rot ψ (lagrange0 i)) b) ∨
      (∃ ψ : ℝ, IsEjection 1 (fun _ => 1) q p
        (fun i => rot ψ (CentralConfigs.lagrangeMirror i)) b) ∨
      ((∃ (ψ : ℝ) (σ : Equiv.Perm (Fin 3)),
        IsEjection 1 (fun _ => 1) q p (fun i => rot ψ (EulerEjection.euler0 (σ i))) b) ∧
        ¬ NonCollinear b) := by
  obtain ⟨q, p, hns, hmom, hcm⟩ := MVBridge.ejection_of_MV hMV b hb hdist
  have h : Ej q p b := ⟨hns, hmom, hcm⟩
  exact ⟨q, p, h.classification hdist
    (classicalShapeClustering_of_distinct hred q p b hns hmom hcm hdist)⟩

/-- `ShapeLimit.ejection_coverage_of_MV` with `hC` replaced by the reduced theorem. -/
theorem ejection_coverage_of_MV_of_reduced (hMV : MVBridge.MVTheorem11)
    (hred : ReducedClusteringStatement)
    (b : Fin 3 → Pt) (hb : ∑ i, b i = 0) (hdist : ∀ i j, i ≠ j → b i ≠ b j)
    (hnc : NonCollinear b) :
    ∃ (q p : ℝ → Fin 3 → Pt) (L : Fin 3 → Pt) (ψ : ℝ), IsEjection 1 (fun _ => 1) q p L b ∧
      (L = (fun i => rot ψ (lagrange0 i)) ∨
        L = fun i => rot ψ (CentralConfigs.lagrangeMirror i)) := by
  obtain ⟨q, p, H⟩ := shape_limit_classification_of_reduced hMV hred b hb hdist
  rcases H with ⟨ψ, hE⟩ | ⟨ψ, hE⟩ | ⟨-, hnc'⟩
  · exact ⟨q, p, _, ψ, hE, Or.inl rfl⟩
  · exact ⟨q, p, _, ψ, hE, Or.inr rfl⟩
  · exact absurd hnc hnc'

end

end CollinearScattering.Clustering
