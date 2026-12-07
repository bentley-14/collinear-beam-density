# The Lean project

Lean v4.33.0 (`lean-toolchain`), Mathlib `6f1ef4e5` (`lake-manifest.json`).

    lake exe cache get
    lake build
    lake env lean Axioms.lean
    lake env lean AuditAll.lean

Where to start reading:

* `CollinearScattering/Statement.lean`, `CollinearScattering/DensityTarget.lean`: the definitions
  and the density statement.
* `CollinearScattering/HndChain.lean`: the final theorem
  `FinalCertificate.collinearDensityEqualMasses_of_shoot`.
* `CollinearScattering/FullImageSpine.lean`, `CollinearScattering/FullImageEqualMasses.lean`: the
  statement `CollinearFullImageEqualMasses` and the theorem
  `FullImage.collinearFullImageEqualMasses` (Theorem D).
* The computed hypotheses: `FinalCore` (`CollinearScattering/HndCore.lean`), `ShootHyp`
  (`HndDefs.lean`), `ShootInterval` and `ShootChain` (`HndChain.lean`), `DGcubeL` and `DGcubeE`
  (`EndRowsManifold.lean`). The header of `FinalCertificate.lean` lists the source of each field.
* `CollinearScattering/MVBridge.lean`, `CollinearScattering/MVFromLeanEval.lean`: the statement
  of Theorem 1.1 of Maderna and Venturelli and its proof from the vendored proof in
  `vendor/leaneval_mv`.

Appendix A of the paper (`../paper/`) maps each numbered statement to its Lean declaration and
prints the Lean text of the definitions and main theorems.

## Paper sections and Lean files

The main files by section of the paper. Files not listed are supporting lemmas.

| Paper section | Lean files (in `CollinearScattering/`) |
| --- | --- |
| 2. Scattering and the reduction to shadowing | `Statement.lean`, `DensityTarget.lean`, `DensityStatement.lean`, `ChainGluing.lean`, `ShadowingSplit.lean`, `OutgoingContinuity.lean`, `BeamRescale.lean`, `AccumulationFinal.lean` |
| 3. An open set in the image of a collinear beam | `OpenImage.lean`, `OpenImageOrdered.lean`, `Rescale.lean`, `Existence.lean`, `Conservation.lean`, `Family.lean`, `Dependence.lean`, `FirstOrder.lean`, `LongRemainder.lean`, `FreeImpulse.lean`, `ModelTotal.lean`, `ImpulseAndSphere.lean`, `TimingLink.lean`, `OutcomeApproximation.lean`, `OutcomeLinearMap.lean` |
| 4. The flow near triple collision | `CollisionManifold.lean`, `DensityStatement.lean`, `Blowup.lean`, `ReducedToPhysical.lean`, `EnergyCoordinate.lean`, `EllSharp.lean`, `EulerRestData.lean`, `LagrangeRestData.lean`, `RadiusEplus.lean`, `RadiusLminus.lean`, `ShadowingSymmetry.lean` |
| 5. Local theory at the rest points | `ConnectingData.lean`, `ManifoldDerivative.lean`, `PassageBVP.lean`, `PassageMaps.lean`, `PassageData.lean`, `PassageRotation.lean` |
| 6. The beam near the Euler point | `GapCollisionOrbit.lean`, `EjectionOrbitReduced.lean`, `BeamFamily.lean`, `BeamSide.lean`, `FarOffset.lean`, `GapComparison.lean`, `CollinearSign.lean`, `LongitudinalSign.lean`, `BendingDerivative.lean`, `BeamChart.lean` |
| 7. The transit and the two passages | `TransitRank.lean`, `ConnectingData.lean`, `FlowTaylor.lean`, `TransitDefect.lean`, `EulerBendingNative.lean`, `PassageData.lean`, `EllSharp.lean`, `EnergyCoordinate.lean`, `SlowBending.lean` |
| 8. Solution of the matching equations | `PoincareMiranda.lean`, `MatchingScheme.lean`, `ReducedShadow.lean` |
| 9. Reconstruction of the physical orbit | `RotationLimit.lean`, `LagrangeSide.lean`, `GlobalGluing.lean`, `AccumulationFinal.lean` |
| 10. Shape clustering at total collision | `ClusteringBridge.lean`, `DensityFromMV.lean`, `ClusteringAlgebra.lean`, `RestShapes.lean`, `CentralConfigs.lean`, `ClusteringAnalysis.lean`, `ClusteringReduced.lean` |
| 11. Ejection coverage, rotation coverage, and the proof of Theorem B | `MVBridge.lean`, `DensityFromMV.lean`, `EulerExclusion.lean`, `CircleCover.lean`, `CertificateExplicit.lean`, `EndToEnd.lean`, `ComputedCertificate.lean`, `FinalCertificate.lean`, `HndCore.lean`, `HndDefs.lean`, `HndFinal.lean`, `HndChain.lean`, `EndRowsManifold.lean`, `MVFromLeanEval.lean`, `ConeCurves.lean`, `HndLCSegment.lean` |
| 12. The full energy sphere for three equal masses | `FullImageSpine.lean`, `TangentSpine.lean`, `MinimizingHyperbolicRay.lean`, `RayBridge.lean`, `RayAngularMomentum.lean`, `RayReflection.lean`, `RayNotOnLine.lean`, `RayShape.lean`, `GoodEjection.lean`, `RiccatiIndex.lean`, `CutoffKernel.lean`, `MatrixKernel.lean`, `PhysicalKernel.lean`, `EjectionFamily.lean`, `SmallMember.lean`, `TangentKernel.lean`, `RegularAssembly.lean`, `RegularPreimageBox.lean`, `SliceProof.lean`, `MirrorWindow.lean`, `ChainWindow.lean`, `ParamSchemeU.lean`, `ShadowSpine.lean`, `ShadowPhys.lean`, `MatchingSpine.lean`, `FullImageFinal.lean`, `FullImageEqualMasses.lean`, `FullImageOfPhys.lean` |
