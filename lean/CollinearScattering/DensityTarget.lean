import CollinearScattering.ChainGluing

/-!
# The density target in Newtonian terms only

`CollinearDensityEqualMasses` is the statement the density argument aims at. It is written with
the notions of `Statement.lean` alone: points of the plane, derivatives, Newton's inverse-square
law (`accel`), collision-free solutions defined for all time (`IsSolution`), their limiting
velocities (`Scatters`) and the momentum and energy sphere (`EnergySphere`). Nothing about the
blow-up of triple collision, invariant manifolds or computations appears in it.

`collinearDensityEqualMasses_of_inputs` below derives it from the three inputs of the argument.
The final theorem `FinalCertificate.collinearDensityEqualMasses_of_shoot` (`HndChain.lean`) proves
it from the three computed hypotheses: `EndRowsManifold.DGcubeL`, `EndRowsManifold.DGcubeE` and
the six computed chains (`FinalCertificate.ShootChain`), whose fields are claims checked by the
interval verifier.
-/

namespace CollinearScattering

open Set

/-- **Target** (proved under the computed hypotheses in
`FinalCertificate.collinearDensityEqualMasses_of_shoot`). For three equal masses and every centred beam of parallel, pairwise
distinct incoming velocities, the set of outgoing velocities reachable by collision-free
solutions of Newton's equations is dense in the momentum and energy sphere. -/
def CollinearDensityEqualMasses : Prop :=
  ∀ (G μ : ℝ), 0 < G → 0 < μ → ∀ (a : Fin 3 → Pt),
    ∑ i, (fun _ : Fin 3 => μ) i • a i = 0 → Collinear a →
    EnergySphere (fun _ => μ) a ⊆ closure {b | Scatters G (fun _ => μ) a b}

/-- The target follows from the three inputs of the density argument (input IV modulo full
turns), which are hypotheses here. The final theorem
`FinalCertificate.collinearDensityEqualMasses_of_shoot` proves the target by the
route of `DensityFromMV`, from the computed chains. -/
theorem collinearDensityEqualMasses_of_inputs
    (hII : ∀ (G μ : ℝ), 0 < G → 0 < μ → ∀ (e : Pt) (v : Fin 3 → ℝ), e ≠ 0 →
      Function.Injective v → ∑ i, v i = 0 → MiddleIsSecond v →
      EjectionCoverage G (fun _ => μ) (fun i => v i • e) e)
    (hIII : ∀ (G μ : ℝ), 0 < G → 0 < μ → ∀ (e : Pt) (v : Fin 3 → ℝ), e ≠ 0 →
      Function.Injective v → ∑ i, v i = 0 → MiddleIsSecond v →
      ShadowingOneSided G (fun _ => μ) (fun i => v i • e))
    (hIV : RotationCoverageMod) : CollinearDensityEqualMasses := by
  intro G μ hG hμ a hmom hcol
  obtain ⟨e, v, he, hv, hav⟩ := hcol
  have ha : a = fun i => v i • e := funext hav
  subst ha
  have hsum : ∑ i, v i = 0 := by
    have h1 : (μ * ∑ i, v i) • e = 0 := by
      rw [Finset.mul_sum, Finset.sum_smul]
      simpa [smul_smul] using hmom
    rcases smul_eq_zero.mp h1 with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 hμ.ne'
      · exact h3
    · exact absurd h2 he
  exact density_equal_masses_of_inputs_mod hG hμ
    (fun hG' e v he hv hc hm => hII G μ hG' hμ e v he hv hc hm)
    (fun hG' e v he hv hc hm => hIII G μ hG' hμ e v he hv hc hm) hIV he hv hsum

end CollinearScattering
