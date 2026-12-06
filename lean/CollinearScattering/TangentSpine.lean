/-
Statements that join the three parts of the full image theorem, on top of the family of
Lagrange ejections of `EjectionFamily.lean`. Definitions and statements only: each statement is
a `def ... : Prop`.

The family is `(s, χ) ↦ Ej ΨL s χ`, with `s` a stable coordinate at the Lagrange collision point
and `χ` the direction of the first Jacobi vector at the entrance. The size is normalized at the
entrance, so the family has four parameters and the energy is not fixed: moving `s` along its
reduced orbit rescales the ejection. Its outcome `Out ΨL s χ` ranges in the four dimensional
space of centred velocity triples.
-/
import CollinearScattering.EjectionFamily
import CollinearScattering.FullImageSpine
import CollinearScattering.HndChain

open Filter Topology Set

namespace CollinearScattering.FullImage

open CollinearScattering.EjectionFamily Reduced

/-- A box at the Lagrange collision point, as in `LagrangeSide.entrance_data`. -/
abbrev LBox (ℓL LL ρL : ℝ) (ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3) : Prop :=
  ConnectingData.Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A
    LagrangeFrame.D (√6 / 2) LagrangeFrame.bL ℓL LL ρL ΦL ΨL

/-- **Statement T (tangent vectors are kernel fields).** At a member of the family strictly
inside the box, the outcome map has a derivative, and every vector in its kernel is represented
by a kernel field along the ejection that vanishes only if the vector does. The third reduced
coordinate of the box point (the rate of change of the size of the first Jacobi vector at the
entrance, equal to `-√6` at the Lagrange point) is assumed nonzero: where it vanishes, moving
`s` along its reduced orbit does not change the scale to first order and the family is
degenerate. -/
def TangentStatement : Prop :=
  ∀ {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}, LBox ℓL LL ρL ΦL ΨL →
    ∀ (s₀ : LagrangeFrame.E3) (χ₀ : ℝ) (q p : ℝ → Fin 3 → Pt), IsMember ΨL s₀ χ₀ q p →
    ‖s₀‖ + ℓL * ρL / LagrangeFrame.bL < ρL → boxPt ΨL s₀ 2 ≠ 0 →
    ∃ D : LagrangeFrame.E3 × ℝ →L[ℝ] (Fin 3 → Pt),
      HasFDerivAt (fun z : LagrangeFrame.E3 × ℝ => Out ΨL z.1 z.2) D (s₀, χ₀) ∧
      ∀ v, D v = 0 → ∃ J Jd : ℝ → Fin 3 → Pt,
        IsKernelField 1 (fun _ => 1) (Ej ΨL s₀ χ₀).1 J Jd ∧
        ((∀ t > 0, ∀ i, J t i = 0) → v = 0)

/-- The outcome map of the family has an injective derivative at `(s₀, χ₀)`. Source and target
(centred velocity triples) both have dimension four. -/
def RegularAt (ΨL : LagrangeFrame.E3 → LagrangeFrame.E3) (s₀ : LagrangeFrame.E3) (χ₀ : ℝ) : Prop :=
  ∃ D : LagrangeFrame.E3 × ℝ →L[ℝ] (Fin 3 → Pt),
    HasFDerivAt (fun z : LagrangeFrame.E3 × ℝ => Out ΨL z.1 z.2) D (s₀, χ₀) ∧
    Function.Injective D

/-- **Statement R (good ejections are regular points).** -/
def RegularStatement : Prop :=
  ∀ {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}, LBox ℓL LL ρL ΦL ΨL →
    ∀ (s₀ : LagrangeFrame.E3) (χ₀ : ℝ) (q p : ℝ → Fin 3 → Pt) (L b : Fin 3 → Pt),
    IsMember ΨL s₀ χ₀ q p → ‖s₀‖ + ℓL * ρL / LagrangeFrame.bL < ρL → boxPt ΨL s₀ 2 ≠ 0 →
    IsGoodEjection 1 (fun _ => 1) (Ej ΨL s₀ χ₀).1 (Ej ΨL s₀ χ₀).2 L b →
    RegularAt ΨL s₀ χ₀

/-- Assembly of R from `PhysicalKernelStatement` and T. -/
def RegularAssembly : Prop := PhysicalKernelStatement → TangentStatement → RegularStatement

/-- **Small members.** A hyperbolic Lagrange ejection, after a similarity, is a member of the
family with stable coordinate as small as we like (enter the box earlier). -/
def SmallMemberStatement : Prop :=
  ∀ {q p : ℝ → Fin 3 → Pt} {b : Fin 3 → Pt} {ψ : ℝ},
    IsEjection 1 (fun _ => 1) q p (fun i => rot ψ (lagrange0 i)) b → ∑ i, b i = 0 →
    (∀ i j, i ≠ j → b i ≠ b j) →
    ∀ {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}, LBox ℓL LL ρL ΦL ΨL →
    ∀ ε > 0, ∃ (s : LagrangeFrame.E3) (χ μ : ℝ), 0 < μ ∧ ‖s‖ < ε ∧
      IsMember ΨL s χ (fun t i => μ ^ 2 • q ((μ⁻¹) ^ 3 * t) i)
        (fun t i => μ⁻¹ • p ((μ⁻¹) ^ 3 * t) i) ∧
      Out ΨL s χ = (fun i => μ⁻¹ • b i)

/-- **Statement S (a regular member is attained by the beam).** Under the computed inputs of the
density theorem there is one box, the same for all beams, such that for every centred collinear
beam `a` of three unit masses, `G = 1`, every regular member of the family whose outcome lies on
the energy sphere of `a` is an outcome of `a`. The beam is `a i = v i • e` with the middle
velocity on body 1 (the labelling of the certified chains); other labellings are reduced to
this one in the final assembly. -/
def MatchingStatement : Prop :=
  EndRowsManifold.DGcubeL → EndRowsManifold.DGcubeE →
  (∀ c : Fin 6, FinalCertificate.ShootChain (CircleCover.chainLo c) (CircleCover.chainHi c)) →
  ∃ (ℓL LL ρL : ℝ) (ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3), LBox ℓL LL ρL ΦL ΨL ∧
    ∀ (e : Pt) (v : Fin 3 → ℝ), e ≠ 0 → Function.Injective v → ∑ i, v i = 0 →
      MiddleIsSecond v →
    ∀ (s₀ : LagrangeFrame.E3) (χ₀ : ℝ) (q p : ℝ → Fin 3 → Pt), IsMember ΨL s₀ χ₀ q p →
      ‖s₀‖ + ℓL * ρL / LagrangeFrame.bL < ρL → RegularAt ΨL s₀ χ₀ →
      Out ΨL s₀ χ₀ ∈ EnergySphere (fun _ => 1) (fun i => v i • e) →
      Scatters 1 (fun _ => 1) (fun i => v i • e) (Out ΨL s₀ χ₀)

/-- **Final assembly.** The target follows from E (existence of good ejections), R (they are
regular) and S (regular members are attained), under the computed inputs. -/
def FullImageAssembly : Prop :=
  GoodEjectionStatement → SmallMemberStatement → RegularStatement → MatchingStatement →
  EndRowsManifold.DGcubeL → EndRowsManifold.DGcubeE →
  (∀ c : Fin 6, FinalCertificate.ShootChain (CircleCover.chainLo c) (CircleCover.chainHi c)) →
  CollinearFullImageEqualMasses

end CollinearScattering.FullImage
