import CollinearScattering.EjectionRotation

/-!
# Inputs II and IV in the form in which their sources deliver them

`DensityStatement.lean` states the inputs of the density argument in the form convenient for the
assembly. This file proves that they follow from statements closer to their sources.

* Input II (`EjectionCoverage`) follows if every non-collinear outcome on the energy sphere is
  the outcome of a hyperbolic ejection from total collision whose limiting configuration, or the
  mirror image of it in the line of the beam, is a rotation of the labelled Lagrange configuration
  `lagrange0` (`ejectionCoverage_of_lagrange_ejections`). The existence of such ejections is
  proved in `DensityFromMV.lean` (`ejectionCoverage_unit_of_MV`) from Theorem 1.1 of Maderna and
  Venturelli (`MVBridge.mvTheorem11`, `MVFromLeanEval.lean`).
* Input IV (`RotationCoverage`) follows from a connected family of connecting orbits whose
  rotation depends continuously on the member, whose members are admissible outside a set with
  dense complement, and whose rotations reach below `A` and above `B`, where `[A, B]` contains a
  multiple of `2π` and an odd multiple of `π` (`rotationCoverage_of_family`). This is the form of
  the result of the computer-assisted part: a verified chain is such a family, and the members
  with a binary collision are the exceptional set.
-/

namespace CollinearScattering

open Filter Topology Set

lemma configSize_map (σ : Pt →ₗᵢ[ℝ] Pt) (q : Fin 3 → Pt) :
    configSize (fun i => σ (q i)) = configSize q := by
  simp only [configSize, LinearIsometry.norm_map]

/-- The energy sphere is invariant under linear isometries of the plane. -/
theorem energySphere_map {m : Fin 3 → ℝ} {a b : Fin 3 → Pt} (σ : Pt →ₗᵢ[ℝ] Pt)
    (hb : b ∈ EnergySphere m a) : (fun i => σ (b i)) ∈ EnergySphere m a := by
  obtain ⟨h1, h2, h3⟩ := hb
  refine ⟨?_, ?_, ?_⟩
  · have h : ∑ i, m i • σ (b i) = σ (∑ i, m i • b i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
    rw [h, h1, map_zero]
  · simp only [LinearIsometry.norm_map]
    exact h2
  · intro i j hij h
    exact h3 i j hij (σ.injective h)

/-- **The image of an ejection under a linear isometry of the plane is an ejection.** -/
theorem IsEjection.map {G : ℝ} {m : Fin 3 → ℝ} {q p : ℝ → Fin 3 → Pt} {L b : Fin 3 → Pt}
    (h : IsEjection G m q p L b) (σ : Pt →ₗᵢ[ℝ] Pt) :
    IsEjection G m (fun t i => σ (q t i)) (fun t i => σ (p t i))
      (fun i => σ (L i)) (fun i => σ (b i)) where
  collisionFree t ht i j hij hEq := h.collisionFree t ht i j hij (σ.injective hEq)
  velocity t ht i := σ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (h.velocity t ht i)
  newton t ht i := by
    have h1 := σ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (h.newton t ht i)
    have h2 : accel G m (fun j => σ (q t j)) i = σ (accel G m (q t) i) :=
      accel_map σ.toContinuousLinearMap σ.norm_map (q t) i
    show HasDerivAt (fun s => σ (p s i)) (accel G m (fun j => σ (q t j)) i) t
    rw [h2]
    exact h1
  collision i := by
    have h1 := (σ.continuous.tendsto 0).comp (h.collision i)
    rw [map_zero] at h1
    exact h1
  shape i := by
    have h1 := (σ.continuous.tendsto (L i)).comp (h.shape i)
    refine Tendsto.congr (fun t => ?_) h1
    show σ ((configSize (q t))⁻¹ • q t i) = (configSize fun i => σ (q t i))⁻¹ • σ (q t i)
    rw [configSize_map, map_smul]
  outgoing i := (σ.continuous.tendsto (b i)).comp (h.outgoing i)

/-- **Input II from ejections through Lagrange configurations.** Suppose every non-collinear
outcome `b` on the energy sphere is the outcome of a hyperbolic ejection from total collision
whose limiting configuration `L`, or its mirror image in the line of the beam, is a rotation of
`lagrange0`. Then ejection coverage holds. -/
theorem ejectionCoverage_of_lagrange_ejections {G : ℝ} {m : Fin 3 → ℝ} {a : Fin 3 → Pt} {e : Pt}
    (h : ∀ b ∈ EnergySphere m a, NonCollinear b →
      ∃ (q p : ℝ → Fin 3 → Pt) (L : Fin 3 → Pt) (ψ : ℝ), IsEjection G m q p L b ∧
        (L = (fun i => rot ψ (lagrange0 i)) ∨
          (fun i => Submodule.reflection (ℝ ∙ e) (L i)) = fun i => rot ψ (lagrange0 i))) :
    EjectionCoverage G m a e := by
  intro b hb hnc
  obtain ⟨q, p, L, ψ, hej, hL | hL⟩ := h b hb hnc
  · left
    have h1 := hej.rotate (-ψ)
    have h2 : (fun i => rot (-ψ) (L i)) = lagrange0 := by
      rw [hL]
      funext i
      rw [rot_rot, neg_add_cancel, rot_zero]
    rw [h2] at h1
    exact ⟨-ψ, energySphere_rot (-ψ) hb, _, _, h1⟩
  · right
    have h0 := hej.map (Submodule.reflection (ℝ ∙ e)).toLinearIsometry
    have h1 := h0.rotate (-ψ)
    have h2 : (fun i => rot (-ψ) ((Submodule.reflection (ℝ ∙ e)).toLinearIsometry (L i))) = lagrange0 := by
      funext i
      have h3 : (Submodule.reflection (ℝ ∙ e)).toLinearIsometry (L i) = rot ψ (lagrange0 i) :=
        congrFun hL i
      rw [h3, rot_rot, neg_add_cancel, rot_zero]
    rw [h2] at h1
    exact ⟨-ψ, energySphere_rot (-ψ)
      (energySphere_map (Submodule.reflection (ℝ ∙ e)).toLinearIsometry hb), _, _, h1⟩

/-- **Input IV from a connected family.** Let `Δ` be a continuous function on a connected space
of parameters (the rotation along a continuous family of connecting orbits). Suppose `Δ s` is the
rotation of an admissible connecting orbit for every `s` outside a set `D` with dense complement,
`Δ` takes a value at most `A` and a value at least `B`, and `[A, B]` contains a multiple of `2π`
and an odd multiple of `π`. Then rotation coverage holds. -/
theorem rotationCoverage_of_family {𝓕 : Type*} [TopologicalSpace 𝓕] [PreconnectedSpace 𝓕]
    {Δ : 𝓕 → ℝ} (hcont : Continuous Δ) {D : Set 𝓕} (hD : Dense Dᶜ)
    (hadm : ∀ s ∈ Dᶜ, Δ s ∈ Reduced.AdmissibleRotations)
    {A B : ℝ} (hA : ∃ s, Δ s ≤ A) (hB : ∃ s, B ≤ Δ s) {k j : ℤ}
    (hk : (k : ℝ) * (2 * Real.pi) ∈ Icc A B) (hj : (2 * (j : ℝ) + 1) * Real.pi ∈ Icc A B) :
    RotationCoverage := by
  obtain ⟨sa, hsa⟩ := hA
  obtain ⟨sb, hsb⟩ := hB
  refine ⟨A, B, k, j, hk, hj, ?_⟩
  intro y hy
  have hpre : IsPreconnected (range Δ) := isPreconnected_range hcont
  have hy' : y ∈ range Δ :=
    hpre.Icc_subset (mem_range_self sa) (mem_range_self sb) ⟨le_trans hsa hy.1, le_trans hy.2 hsb⟩
  obtain ⟨s, rfl⟩ := hy'
  exact map_mem_closure hcont (hD s) hadm

end CollinearScattering
