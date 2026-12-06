/-
The full image theorem for three equal masses, from the two statements T (tangent vectors are kernel
fields) and S (a regular member is attained by the beam) and the computed inputs of the density
theorem.
-/
import CollinearScattering.FullImageFinal
import CollinearScattering.GoodEjection
import CollinearScattering.SmallMember
import CollinearScattering.RegularAssembly
import CollinearScattering.PhysicalKernel
import CollinearScattering.MatrixKernel

namespace CollinearScattering.FullImage

theorem fullImage_of_tangent_matching (hT : TangentStatement) (hS : MatchingStatement)
    (hDL : EndRowsManifold.DGcubeL) (hDE : EndRowsManifold.DGcubeE)
    (hch : ∀ c : Fin 6,
      FinalCertificate.ShootChain (CircleCover.chainLo c) (CircleCover.chainHi c)) :
    CollinearFullImageEqualMasses :=
  fullImage_of goodEjection SmallMember.smallMember
    (regular_of (physicalKernel MatrixKernelProof.matrixKernel) hT) hS hDL hDE hch

end CollinearScattering.FullImage
