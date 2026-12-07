/-
The target theorem, stated in Lean with no reference to any paper's coordinates.

Nothing in this file is proved. It contains definitions and one `Prop`. The point is to fix,
in a form the Lean kernel can read, exactly what "the image of the scattering relation
contains an open set" means. The proof is `collinearOpenImage` in `OpenImage.lean`.
-/
import Mathlib

open Filter Topology

namespace CollinearScattering

/-- A point of the plane. -/
abbrev Pt := EuclideanSpace ℝ (Fin 2)

variable {n : ℕ}

/-- Newtonian acceleration of body `i` in configuration `q`. -/
noncomputable def accel (G : ℝ) (m : Fin n → ℝ) (q : Fin n → Pt) (i : Fin n) : Pt :=
  G • ∑ j, if j = i then 0 else (m j / ‖q j - q i‖ ^ 3) • (q j - q i)

/-- `q` with velocity `p` is a collision-free solution of Newton's equations for all time. -/
structure IsSolution (G : ℝ) (m : Fin n → ℝ) (q p : ℝ → Fin n → Pt) : Prop where
  collisionFree : ∀ t i j, i ≠ j → q t i ≠ q t j
  velocity : ∀ t i, HasDerivAt (fun s => q s i) (p t i) t
  newton : ∀ t i, HasDerivAt (fun s => p s i) (accel G m (q t) i) t

/-- `a` scatters to `b`: some collision-free solution has velocities tending to `a` in the past
and to `b` in the future. -/
def Scatters (G : ℝ) (m : Fin n → ℝ) (a b : Fin n → Pt) : Prop :=
  ∃ q p : ℝ → Fin n → Pt, IsSolution G m q p ∧
    (∀ i, Tendsto (fun t => p t i) atBot (𝓝 (a i))) ∧
    (∀ i, Tendsto (fun t => p t i) atTop (𝓝 (b i)))

/-- Velocities with zero total momentum, the same kinetic energy as `a`, and pairwise distinct. -/
def EnergySphere (m : Fin n → ℝ) (a : Fin n → Pt) : Set (Fin n → Pt) :=
  {b | ∑ i, m i • b i = 0 ∧ ∑ i, m i * ‖b i‖ ^ 2 = ∑ i, m i * ‖a i‖ ^ 2 ∧
       ∀ i j, i ≠ j → b i ≠ b j}

/-- The incoming velocities are parallel and pairwise distinct. -/
def Collinear (a : Fin n → Pt) : Prop :=
  ∃ (e : Pt) (v : Fin n → ℝ), e ≠ 0 ∧ Function.Injective v ∧ ∀ i, a i = v i • e

/-- **Target (proved in `OpenImage.lean` as `collinearOpenImage`).** For `n ≥ 3` bodies in the plane with positive masses and collinear,
centred, pairwise distinct incoming velocities `a`, the set of outgoing velocities reachable
from `a` contains a nonempty relatively open subset of the energy sphere. -/
def CollinearOpenImage (n : ℕ) : Prop :=
  3 ≤ n → ∀ (G : ℝ) (m : Fin n → ℝ) (a : Fin n → Pt),
    0 < G → (∀ i, 0 < m i) → ∑ i, m i • a i = 0 → Collinear a →
    ∃ U : Set (Fin n → Pt), IsOpen U ∧ (U ∩ EnergySphere m a).Nonempty ∧
      U ∩ EnergySphere m a ⊆ {b | Scatters G m a b}

end CollinearScattering
