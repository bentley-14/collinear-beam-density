import CollinearScattering.HndFinal
import CollinearScattering.HndLCSegment
import CollinearScattering.MVFromLeanEval

/-!
# The final theorem with the finite shooting hypothesis in place of `hnd`

`ShootInterval I` is the computed data of one interval (`FinalCore I`, the fields of
`FinalCertificate.FinalInterval I` other than `Λ₁ Λ₂ hnd`) with the finite claim
`HndDefs.ShootHyp`: the homogeneous shooting system of the verifier has only the zero solution.
`ShootInterval.toFinal` is the `FinalInterval` with `Λ₁ Λ₂` defined (`HndDefs.Lam1`, `Lam2`) and
`hnd` proved (`HndFinal.hnd_of_shoot`, with `HndLCSegment.lcTransport`, the clock correction on
the regularized segments). `ShootChain A B` is `FinalChain A B` over such intervals, and
`collinearDensityEqualMasses_of_shoot` is the density theorem from the computed hypotheses in
this form.
-/

namespace CollinearScattering.FinalCertificate

open Set

/-- **One certified interval with the finite shooting claim.** `hNpos`: the chain has at least
one segment (layout). `drop`: the run's dropped coordinates (layout). `hshoot` (V): the
nonsingularity half of the Krawczyk test, `HndDefs.ShootHyp`. -/
structure ShootInterval (I : Set ℝ) where
  core : FinalCore I
  hNpos : 0 < core.N
  drop : Fin (core.N + 1) → Fin 6
  hshoot : HndDefs.ShootHyp core drop

/-- The `FinalInterval` of a `ShootInterval`: the transversality field is proved. -/
noncomputable def ShootInterval.toFinal {I : Set ℝ} (S : ShootInterval I) : FinalInterval I :=
  HndFinal.toFinalInterval S.core S.hNpos S.drop S.hshoot (HndLCSegment.lcStepLinear S.core)
    (HndLCSegment.lcTransport S.core)

/-- **The computed data of one chain**, as `FinalChain`, over intervals with the finite shooting
claim. -/
structure ShootChain (A B : ℝ) where
  K : ℕ
  w : ℕ → ℝ
  hw : ∀ k ≤ K, 0 ≤ w k
  F : ∀ k, k ≤ K → ShootInterval (Icc (-w k) (w k))
  hred : ∀ k (hk : k < K), ∃ σ ∈ Icc (-w k) (w k),
    (F k hk.le).toFinal.joinParam (F (k + 1) hk).toFinal σ ∈ Icc (-w (k + 1)) (w (k + 1)) ∧
      FinalInterval.ReducedJoin (F k hk.le).toFinal (F (k + 1) hk).toFinal σ
  plo : ℕ → ℝ
  phi : ℕ → ℝ
  henc : ∀ k (hk : k ≤ K), ∀ σ ∈ Icc (-w k) (w k),
    plo k ≤ (F k hk).toFinal.codeSum σ - (F k hk).toFinal.tail σ ∧
      (F k hk).toFinal.codeSum σ + (F k hk).toFinal.tail σ ≤ phi k
  hwin : ∀ k < K, max (phi k) (phi (k + 1)) - min (plo k) (plo (k + 1)) < 2 * Real.pi
  hrange : (phi 0 ≤ A ∧ B ≤ plo K) ∨ (phi K ≤ A ∧ B ≤ plo 0)

/-- The `FinalChain` of a `ShootChain`. -/
noncomputable def ShootChain.toFinalChain {A B : ℝ} (C : ShootChain A B) : FinalChain A B where
  K := C.K
  w := C.w
  hw := C.hw
  F := fun k hk => (C.F k hk).toFinal
  hred := C.hred
  plo := C.plo
  phi := C.phi
  henc := C.henc
  hwin := C.hwin
  hrange := C.hrange

/-- **Density for three equal masses**, from the computed hypotheses with the transversality of
each interval in the finite form checked by the verifier (`HndDefs.ShootHyp`). -/
theorem collinearDensityEqualMasses_of_shoot
    (hdGL : EndRowsManifold.DGcubeL) (hdGE : EndRowsManifold.DGcubeE)
    (hcomp : ∀ c : Fin 6, ShootChain (CircleCover.chainLo c) (CircleCover.chainHi c)) :
    CollinearDensityEqualMasses :=
  collinearDensityEqualMasses_of_final hdGL hdGE fun c => (hcomp c).toFinalChain

end CollinearScattering.FinalCertificate
