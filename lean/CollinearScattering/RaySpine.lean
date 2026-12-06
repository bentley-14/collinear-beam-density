/-
Statements for the existence of a good ejection (Statement E of `FullImageSpine.lean`), split
into the four facts about the minimizing ray of `RayBridge.exists_minimizing_ray`.

Definitions and statements only: each statement is a `def ... : Prop`. The last section states
the assembly.
-/
import CollinearScattering.RayBridge

open Filter Topology Set

namespace CollinearScattering.FullImage

open CollinearScattering.RayBridge

/-- The output of `RayBridge.exists_minimizing_ray` for the outcome `b`. -/
structure IsMinRay (b : Fin 3 → Pt) (G : ℝ → PiLp 2 (fun _ : Fin 3 => Pt)) : Prop where
  energy : 0 < rayEnergy b
  distinct : ∀ i j, i ≠ j → b i ≠ b j
  start : G 0 = 0
  minimizing : MinimizingFrom0 (rayEnergy b) G
  ejection : MVBridge.IsEjectionNoShape 1 (fun _ => 1) (posOf G) (velOf G) b
  momentum : ∀ t > 0, ∑ i, velOf G t i = 0
  centred : ∀ t > 0, ∑ i, posOf G t i = 0
  smooth : ContDiffOn ℝ 2 G (Ioi 0)

/-- The whole motion lies on one line through the origin. -/
def OnLine (q : ℝ → Fin 3 → Pt) : Prop :=
  ∃ e : Pt, e ≠ 0 ∧ ∀ t > 0, ∀ i, q t i ∈ (ℝ ∙ e)

/-- **E1.** A minimizing ray from total collision has zero angular momentum. -/
def RayAngMomStatement : Prop :=
  ∀ (b : Fin 3 → Pt) (G : ℝ → PiLp 2 (fun _ : Fin 3 => Pt)), IsMinRay b G →
    ∀ t > 0, angMom (fun _ => 1) (posOf G t) (velOf G t) = 0

/-- **E2.** If a minimizing ray is collinear at one positive time, it lies on one line. -/
def RayNoSyzygyStatement : Prop :=
  ∀ (b : Fin 3 → Pt) (G : ℝ → PiLp 2 (fun _ : Fin 3 => Pt)), IsMinRay b G →
    (∃ t > 0, ¬ NonCollinear (posOf G t)) → OnLine (posOf G)

/-- **E3.** A minimizing ray does not lie on one line. -/
def RayNotOnLineStatement : Prop :=
  ∀ (b : Fin 3 → Pt) (G : ℝ → PiLp 2 (fun _ : Fin 3 => Pt)), IsMinRay b G → ¬ OnLine (posOf G)

/-- **E4.** A minimizing ray that is never collinear has a limiting configuration at the
collision, and it is a rotation of `lagrange0` or of its mirror image. -/
def RayShapeStatement : Prop :=
  ∀ (b : Fin 3 → Pt) (G : ℝ → PiLp 2 (fun _ : Fin 3 => Pt)), IsMinRay b G →
    (∀ t > 0, NonCollinear (posOf G t)) →
    ∃ (L : Fin 3 → Pt) (ψ : ℝ),
      (∀ i, Tendsto (fun t => (configSize (posOf G t))⁻¹ • posOf G t i) (𝓝[>] 0) (𝓝 (L i))) ∧
      ((L = fun i => rot ψ (lagrange0 i)) ∨ (L = fun i => rot ψ (conj (lagrange0 i))))

/-- **Assembly of Statement E** from E1 to E4. -/
def GoodEjectionAssembly : Prop :=
  RayAngMomStatement → RayNoSyzygyStatement → RayNotOnLineStatement → RayShapeStatement →
    GoodEjectionStatement

end CollinearScattering.FullImage
