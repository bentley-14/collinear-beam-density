import CollinearScattering.DensityFromCitations
import CollinearScattering.ClusteringReduced
import CollinearScattering.ClusteringBridge
import CollinearScattering.EndToEnd

/-!
# The collinear density theorem from Maderna and Venturelli alone

The classical clustering of the shape at total collision, a cited hypothesis of
`DensityFromCitations.collinearDensityEqualMasses_of_citations`, is proved (for the motions
the theorem uses, whose outgoing velocities are pairwise distinct): `ClusteringReduced`
(`reduced_clustering`, the reduced theorem), `ClusteringFront` and `ClusteringBridge`
(`classicalShapeClusteringDistinct`).

* `reducedClusteringStatement`: the reduced theorem in the form `ClusteringFront` takes.
* `ejectionCoverage_of_MV`: input II (`EjectionCoverage`) from Theorem 1.1 of Maderna and
  Venturelli alone.
* `collinearDensityEqualMasses_of_MV`: density from that theorem and rotation coverage.
* `collinearDensityEqualMasses_of_MV_and_certificates`: density from that theorem and the six
  explicitly certified chains of `EndToEnd`.
-/

namespace CollinearScattering.DensityFromMV

open CollinearScattering

noncomputable section

/-- The reduced clustering theorem, in the form taken as a hypothesis by `ClusteringFront` and
`ClusteringBridge`. -/
theorem reducedClusteringStatement : Clustering.ReducedClusteringStatement :=
  fun hreg hy hB hB' hBm hv hg => Clustering.reduced_clustering hreg hy hB hB' hBm hv hg

/-- Ejection coverage for `G = 1` and unit masses from Theorem 1.1 of Maderna and Venturelli. -/
theorem ejectionCoverage_unit_of_MV (hMV : MVBridge.MVTheorem11) (a₀ : Fin 3 → Pt) {e : Pt}
    (he : e ≠ 0) : EjectionCoverage 1 (fun _ => 1) a₀ e := by
  obtain ⟨α, hα⟩ := DensityFromCitations.reflection_rot_mirror e he
  apply ejectionCoverage_of_lagrange_ejections
  intro b hb hnc
  have hsum : ∑ i, b i = 0 := by simpa only [one_smul] using hb.1
  obtain ⟨q, p, L, ψ, hE, hL | hL⟩ :=
    Clustering.ejection_coverage_of_MV_of_reduced hMV reducedClusteringStatement b hsum hb.2.2 hnc
  · exact ⟨q, p, L, ψ, hE, Or.inl hL⟩
  · refine ⟨q, p, L, 2 * α - ψ, hE, Or.inr ?_⟩
    rw [hL]
    funext i
    exact hα ψ (lagrange0 i)

/-- **Input II from Theorem 1.1 of Maderna and Venturelli**: ejection coverage for every `G > 0`,
every common mass `μ > 0` and every collinear beam. -/
theorem ejectionCoverage_of_MV (hMV : MVBridge.MVTheorem11) :
    ∀ (G μ : ℝ), 0 < G → 0 < μ → ∀ (e : Pt) (v : Fin 3 → ℝ), e ≠ 0 →
      Function.Injective v → ∑ i, v i = 0 → MiddleIsSecond v →
      EjectionCoverage G (fun _ => μ) (fun i => v i • e) e := by
  intro G μ hG hμ e v he hv _ _
  set a₀ : Fin 3 → Pt := fun i => if i = 0 then EuclideanSpace.single 0 1 else 0 with ha₀
  have h₀ : ∑ i, ‖a₀ i‖ ^ 2 = 1 := by
    simp [ha₀, Fin.sum_univ_three, EuclideanSpace.norm_single]
  have ha : 0 < ∑ i, ‖(fun i => v i • e) i‖ ^ 2 := by
    by_contra hneg
    have hle : ∑ i, ‖(fun i => v i • e) i‖ ^ 2 ≤ 0 := not_lt.mp hneg
    have hz : ∀ i, ‖v i • e‖ ^ 2 = 0 := by
      intro i
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖v j • e‖)).mp
        (le_antisymm hle (Finset.sum_nonneg fun j _ => sq_nonneg _)) i (Finset.mem_univ i)
      exact h1
    have hv0 : ∀ i, v i = 0 := by
      intro i
      have h2 : v i • e = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (hz i))
      rcases smul_eq_zero.mp h2 with h3 | h3
      · exact h3
      · exact absurd h3 he
    have h01 : (0 : Fin 3) = 1 := hv (by rw [hv0 0, hv0 1])
    exact absurd h01 (by decide)
  exact ejectionCoverage_from_one_energy hG hμ h₀ ha (ejectionCoverage_unit_of_MV hMV a₀ he)

/-- **The collinear density theorem for equal masses from Theorem 1.1 of Maderna and Venturelli
and rotation coverage modulo full turns.** -/
theorem collinearDensityEqualMasses_of_MV (hMV : MVBridge.MVTheorem11)
    (hIV : RotationCoverageMod) : CollinearDensityEqualMasses :=
  AccumulationFinal.collinearDensityEqualMasses_of_two_inputs (ejectionCoverage_of_MV hMV) hIV

/-- **The collinear density theorem for equal masses from Theorem 1.1 of Maderna and Venturelli
and the six explicitly certified chains.** -/
theorem collinearDensityEqualMasses_of_MV_and_certificates (hMV : MVBridge.MVTheorem11)
    (hcert : ∀ c : Fin 6,
      EndToEnd.ExplicitCertifiedChain (CircleCover.chainLo c) (CircleCover.chainHi c)) :
    CollinearDensityEqualMasses :=
  collinearDensityEqualMasses_of_MV hMV
    (CircleCover.rotationCoverageMod_of_six_ranges fun c => EndToEnd.hchain_of_explicit (hcert c))

end

end CollinearScattering.DensityFromMV
