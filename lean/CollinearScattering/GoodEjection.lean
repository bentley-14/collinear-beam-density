/-
Statement E of `FullImageSpine.lean`: every centred triple of pairwise distinct velocities is the
outcome of a good ejection with Lagrange limiting configuration.
-/
import CollinearScattering.RayAssembly
import CollinearScattering.RayAngularMomentum
import CollinearScattering.RayReflection
import CollinearScattering.RayNotOnLine
import CollinearScattering.RayShape

namespace CollinearScattering.FullImage

/-- **Statement E.** -/
theorem goodEjection : GoodEjectionStatement :=
  goodEjection_of rayAngMom rayNoSyzygy rayNotOnLine rayShape

end CollinearScattering.FullImage
