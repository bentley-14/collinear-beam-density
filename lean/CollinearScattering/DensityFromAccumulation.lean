import CollinearScattering.DensityTarget
import CollinearScattering.OutgoingContinuity

/-!
# The density target from ejection coverage, accumulation of the beam and rotation coverage

`collinearDensityEqualMasses_of_inputs` derives the target from three inputs. The second input,
`ShadowingOneSided`, follows from accumulation of the beam in phase space (`BeamAccumulation`)
and continuity of the outgoing velocities at ejection orbits (`ShadowingSplit.lean`); the latter
is proved in `OutgoingContinuity.lean`. So the target follows from

* `EjectionCoverage` (proved in `DensityFromMV.lean`),
* `BeamAccumulation` (entry of the beam, passage near the two rest points, matching; proved in
  `AccumulationFinal.lean`),
* `RotationCoverageMod` (from the computed chains, `CircleCover.lean`).
-/

namespace CollinearScattering

/-- The target from ejection coverage, accumulation of the beam in phase space and rotation
coverage, taken as hypotheses. -/
theorem collinearDensityEqualMasses_of_accumulation
    (hII : ∀ (G μ : ℝ), 0 < G → 0 < μ → ∀ (e : Pt) (v : Fin 3 → ℝ), e ≠ 0 →
      Function.Injective v → ∑ i, v i = 0 → MiddleIsSecond v →
      EjectionCoverage G (fun _ => μ) (fun i => v i • e) e)
    (hacc : ∀ (G μ : ℝ), 0 < G → 0 < μ → ∀ (e : Pt) (v : Fin 3 → ℝ), e ≠ 0 →
      Function.Injective v → ∑ i, v i = 0 → MiddleIsSecond v →
      BeamAccumulation G (fun _ => μ) (fun i => v i • e))
    (hIV : RotationCoverageMod) : CollinearDensityEqualMasses :=
  collinearDensityEqualMasses_of_inputs hII
    (fun G μ hG hμ e v he hv hs hm =>
      shadowingOneSided_of_beamAccumulation hG.le (fun _ => hμ.le)
        (hacc G μ hG hμ e v he hv hs hm)) hIV

end CollinearScattering
