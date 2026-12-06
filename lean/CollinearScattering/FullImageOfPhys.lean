/-
The full image theorem for three equal masses from the statement
`MatchingSpine.PhysStatement` (completion and outcome near a member, uniformly on a compact
family) and the computed inputs of the density theorem.
-/
import CollinearScattering.FullImageConditional
import CollinearScattering.TangentKernel
import CollinearScattering.MatchingSpine
import CollinearScattering.CoverMargin
import CollinearScattering.MirrorWindow
import CollinearScattering.SliceProof
import CollinearScattering.ParamSchemeU
import CollinearScattering.ShadowOrbit
import CollinearScattering.ShadowRot
import CollinearScattering.ShadowOutNorm
import CollinearScattering.ShadowCont

namespace CollinearScattering.FullImage

open CollinearScattering.MatchingSpine

/-- Statement S (`MatchingStatement`, `TangentSpine.lean`) from the physical completion
statement. -/
theorem matching_of_phys (hPh : PhysStatement) : MatchingStatement :=
  matching_of cover MirrorWindow.mirrorWindow slice
    (shadow_of orbit ShadowRot.rot hPh out cont norm) paramSchemeU

theorem fullImage_of_phys (hPh : PhysStatement)
    (hDL : EndRowsManifold.DGcubeL) (hDE : EndRowsManifold.DGcubeE)
    (hch : ∀ c : Fin 6,
      FinalCertificate.ShootChain (CircleCover.chainLo c) (CircleCover.chainHi c)) :
    CollinearFullImageEqualMasses :=
  fullImage_of_tangent_matching TangentKernel.tangent (matching_of_phys hPh) hDL hDE hch

end CollinearScattering.FullImage
