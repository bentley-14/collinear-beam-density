import CollinearScattering.FinalCertificate
import Solution

/-!
# Theorem 1.1 of Maderna and Venturelli, from the LeanEval proof

`Solution.lean` (vendor/leaneval_mv) states `theorem_1_1`, the LeanEval formalization of Theorem 1.1
of Maderna and Venturelli (Annals of Mathematics 192, 2020), and proves it by
`Submission.theorem_1_1` (SkidanovAlex/leaneval-deepseek, Apache-2.0; provenance in
vendor/leaneval_mv/README.md). `MVBridge.MVTheorem11` is our transcription of that statement; here it
is proved.
-/

namespace CollinearScattering

/-- **Theorem 1.1 of Maderna and Venturelli**, in the form of our transcription. The two sets of
definitions (`ViscositySolutions.*` and `MVBridge.*`) agree definitionally. -/
theorem MVBridge.mvTheorem11 : MVBridge.MVTheorem11 := by
  intro E _ _ _ N hE m hm x₀ a hnc hn h hh
  obtain ⟨x, o, ho, h0, hsol, hcf, heq⟩ := _root_.theorem_1_1 (E := E) hE m hm x₀ a hnc hn h hh
  exact ⟨x, o, ho, h0, ⟨hsol.contDiff, hsol.continuousAt_zero, hsol.eq⟩, hcf, heq⟩

/-- **Density for three equal masses**, with Theorem 1.1 of Maderna and Venturelli proved: the
hypotheses are the computed ones (the cube signs and the six chains). -/
theorem FinalCertificate.collinearDensityEqualMasses_of_final
    (hdGL : EndRowsManifold.DGcubeL) (hdGE : EndRowsManifold.DGcubeE)
    (hcomp : ∀ c : Fin 6, FinalCertificate.FinalChain (CircleCover.chainLo c)
      (CircleCover.chainHi c)) :
    CollinearDensityEqualMasses :=
  FinalCertificate.collinearDensityEqualMasses_of_MV_and_final MVBridge.mvTheorem11 hdGL hdGE hcomp

end CollinearScattering
