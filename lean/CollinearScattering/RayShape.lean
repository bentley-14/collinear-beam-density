import CollinearScattering.RaySpine
import CollinearScattering.DensityFromMV

/-!
# E4: the limiting shape of a minimizing ray that is never collinear

`FullImage.rayShape : FullImage.RayShapeStatement`.

The ray is a motion `ShapeLimit.Ej` with pairwise distinct outgoing velocities, so the shape
clustering (`Clustering.classicalShapeClusteringDistinct`, from the reduced theorem
`DensityFromMV.reducedClusteringStatement`) and `ShapeLimit.Ej.classification` give a limiting
configuration: a rotation of `lagrange0`, of `lagrangeMirror` (the mirror image `conj ∘ lagrange0`),
or of a relabelling of `euler0`. In the Euler case the relabelled motion is an ejection with
limiting configuration a rotation of `euler0`, so all its positions lie on one line
(`EulerExclusion.ejection_reduced_ybd_zero`), contradicting non-collinearity at `t = 1`.
Non-collinearity of the outcome `b` is not used.
-/

open Filter Topology Set

namespace CollinearScattering.RayShape

open CollinearScattering.RayBridge CollinearScattering.FullImage

theorem shape_of_nonCollinear {b : Fin 3 → Pt} {G : ℝ → PiLp 2 (fun _ : Fin 3 => Pt)}
    (hray : IsMinRay b G) (hnc : ∀ t > 0, NonCollinear (posOf G t)) :
    ∃ (L : Fin 3 → Pt) (ψ : ℝ),
      (∀ i, Tendsto (fun t => (configSize (posOf G t))⁻¹ • posOf G t i) (𝓝[>] 0)
        (𝓝 (L i))) ∧
      ((L = fun i => rot ψ (lagrange0 i)) ∨ (L = fun i => rot ψ (conj (lagrange0 i)))) := by
  have h : ShapeLimit.Ej (posOf G) (velOf G) b :=
    ⟨hray.ejection, hray.momentum, hray.centred⟩
  have hcl := Clustering.classicalShapeClusteringDistinct
    DensityFromMV.reducedClusteringStatement (posOf G) (velOf G) b hray.ejection hray.momentum
    hray.centred hray.distinct
  rcases h.classification hray.distinct hcl with ⟨ψ, hE⟩ | ⟨ψ, hE⟩ | ⟨⟨ψ, σ, hE⟩, -⟩
  · exact ⟨_, ψ, hE.shape, Or.inl rfl⟩
  · exact ⟨_, ψ, hE.shape, Or.inr rfl⟩
  · exfalso
    have h' := h.perm σ.symm
    have hdist' : ∀ i j, i ≠ j → b (σ.symm i) ≠ b (σ.symm j) := fun i j hij =>
      hray.distinct _ _ (σ.symm.injective.ne hij)
    have hE' : IsEjection 1 (fun _ => 1) (fun t j => posOf G t (σ.symm j))
        (fun t j => velOf G t (σ.symm j)) (fun j => rot ψ (EulerEjection.euler0 j))
        (fun j => b (σ.symm j)) := h'.ns.isEjection fun j => by
      have hs := hE.shape (σ.symm j)
      simp only [Equiv.apply_symm_apply] at hs
      refine hs.congr fun t => ?_
      show (configSize (posOf G t))⁻¹ • posOf G t (σ.symm j) =
        (configSize (fun k => posOf G t (σ.symm k)))⁻¹ • posOf G t (σ.symm j)
      rw [ShapeLimit.configSize_perm]
    obtain ⟨⟨e, -, hall, -⟩, -⟩ := EulerExclusion.ejection_reduced_ybd_zero hE'
      (EulerEjection.rot_euler0_one ψ) (EulerEjection.rot_euler0_ne ψ) h'.sum_b hdist'
    refine EulerExclusion.not_nonCollinear_of_mem_span (e := e) (fun i => ?_) (hnc 1 one_pos)
    have := (hall 1 one_pos (σ i)).1
    simpa only [Equiv.symm_apply_apply] using this

end CollinearScattering.RayShape

namespace CollinearScattering.FullImage

/-- **E4.** A minimizing ray that is never collinear has a limiting configuration at the
collision, and it is a rotation of `lagrange0` or of its mirror image. -/
theorem rayShape : RayShapeStatement := fun _ _ hray hnc =>
  RayShape.shape_of_nonCollinear hray hnc

end CollinearScattering.FullImage
