/-
**The full image theorem for three equal masses.** For every collinear incoming beam of three
equal masses in the plane, the scattering relation attains every point of the energy sphere,
under the three computed inputs of the density theorem.
-/
import CollinearScattering.FullImageOfPhys
import CollinearScattering.ShadowPhys

namespace CollinearScattering.FullImage

theorem collinearFullImageEqualMasses
    (hDL : EndRowsManifold.DGcubeL) (hDE : EndRowsManifold.DGcubeE)
    (hch : ∀ c : Fin 6,
      FinalCertificate.ShootChain (CircleCover.chainLo c) (CircleCover.chainHi c)) :
    CollinearFullImageEqualMasses :=
  fullImage_of_phys ShadowPhys.phys hDL hDE hch

end CollinearScattering.FullImage
