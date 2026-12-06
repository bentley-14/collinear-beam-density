import CollinearScattering.TangentSpine
import CollinearScattering.ChainWindow
import CollinearScattering.ParamSchemeSpec
import CollinearScattering.OutcomeChart
import CollinearScattering.AccumulationFinal
import CollinearScattering.CircleCover
import CollinearScattering.Orderings

/-!
# The statements of the spine of Statement S (`FullImage.MatchingStatement`)

Definitions only: each statement is a `def ... : Prop`. The assembly `matching_of` in
`MatchingSpine.lean` derives `MatchingStatement` from them and from `ChainWindow.chainWindow`.

* `CoverStatement`: the six certified ranges and their negatives cover the circle with a
  uniform margin.
* `MirrorWindowStatement`: the window of `chainWindow` for the mirrored orbits (rotation `-Δ`).
* `SliceStatement`: at a regular member strictly inside the box, a two-parameter slice of stable
  coordinates along which the shape ratio of the outcome is the identity to first order.
* `ShadowStatement`: the uniform physical shadow of a zero of the matching scheme.
* `ParamSchemeU`: the parametric scheme with winding times diverging uniformly on the window.
-/

open Set Filter Topology Metric

namespace CollinearScattering.MatchingSpine

open CollinearScattering CollinearScattering.Reduced CollinearScattering.ChainFamily
open CollinearScattering.ReducedShadow CollinearScattering.ParamSchemeSpec
open CollinearScattering.EjectionFamily CollinearScattering.FullImage
open CollinearScattering.OutcomeChart CollinearScattering.RegularPreimageBox
open CollinearScattering.CircleCover

/-! ## The statements -/

/-- **S1 (cover with margin).** Every angle, or its negative, lies modulo `2π` inside one of the
six certified ranges, at distance at least `δ` from its ends. -/
def CoverStatement : Prop :=
  ∃ δ > 0, ∀ x : ℝ, ∃ (c : Fin 6) (k : ℤ),
    (chainLo c + δ ≤ x + k * (2 * Real.pi) ∧ x + k * (2 * Real.pi) ≤ chainHi c - δ) ∨
    (chainLo c + δ ≤ -x + k * (2 * Real.pi) ∧ -x + k * (2 * Real.pi) ≤ chainHi c - δ)

/-- **S2 (mirrored window).** `ChainWindowStatement` with the bracket `[-B, -A]`: the images of
the window orbits under `State.sym` (which fixes `L⁻` and `E⁺` and reverses the rotation). -/
def MirrorWindowStatement : Prop :=
  ∀ {ℓL LL ρL : ℝ} (ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3)
    {ℓE LE ρE : ℝ} (ΦE : EulerFrame.E2 → EulerFrame.E4) (ΨE : EulerFrame.E4 → EulerFrame.E2)
    (A B : ℝ),
  ReducedShadow.Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE →
    EndRowsManifold.DGcubeL → EndRowsManifold.DGcubeE → FinalCertificate.FinalChain A B →
    ∃ N : ℤ, ∃ θ₀ θ₁, θ₀ < θ₁ ∧ ∃ W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL
      (ℓE := ℓE) (LE := LE) (ρE := ρE) ΨE,
      (W.Δ θ₀ ≤ -B - N * (2 * Real.pi) ∧ -A - N * (2 * Real.pi) ≤ W.Δ θ₁) ∨
      (W.Δ θ₁ ≤ -B - N * (2 * Real.pi) ∧ -A - N * (2 * Real.pi) ≤ W.Δ θ₀)

/-- **S3 (the shape slice at a regular member).** At a regular member strictly inside the box
there is a continuous slice `Ls` of stable coordinates (affine: `s₀` plus a right inverse of the
derivative of the shape ratio) such that near `0` every slice point is an admissible member with
the same rotation `χ₀`, its outcome is close to the outcome at `s₀`, and the shape ratio of its
outcome is `ratio (Out s₀ χ₀) + (z 0 + i z 1)` to first order. -/
def SliceStatement : Prop :=
  ∀ {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}, LBox ℓL LL ρL ΦL ΨL →
    ∀ (s₀ : LagrangeFrame.E3) (χ₀ : ℝ) (q p : ℝ → Fin 3 → Pt), IsMember ΨL s₀ χ₀ q p →
    ‖s₀‖ + ℓL * ρL / LagrangeFrame.bL < ρL → RegularAt ΨL s₀ χ₀ →
    ∃ Ls : (Fin 2 → ℝ) → LagrangeFrame.E3, Continuous Ls ∧
      ∀ η > 0, ∃ r₀ > 0, ∀ z : Fin 2 → ℝ, ‖z‖ ≤ r₀ →
        (‖Ls z‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL ∧ 0 < Gvec (boxPt ΨL (Ls z))) ∧
        (∃ q' p' : ℝ → Fin 3 → Pt, IsMember ΨL (Ls z) χ₀ q' p') ∧
        ‖Out ΨL (Ls z) χ₀ - Out ΨL s₀ χ₀‖ ≤ η ∧
        ‖ratio (Out ΨL (Ls z) χ₀) - ratio (Out ΨL s₀ χ₀) - ⟨z 0, z 1⟩‖ ≤ η * ‖z‖

/-- **S4 (the uniform physical shadow).** For every tolerance `δ` there is a radius `ρ₂` such
that for boxes with `ρL ≤ ρ₂` and every centred collinear beam with body 1 in the middle there
are a beam chart `K`, a rotation offset `ι`, a sign `σ` and the beam outcome map `Bout` (the
outgoing velocities of the beam orbit at the beam chart point `(ξ, x, y)`), such that for every
window, every compact continuous family of admissible members, and all scheme constants: for
every `ε` there are `ξ₁, μ₁, M` such that every scheme zero with winding time at least `M` gives
a scattering orbit of the beam whose outcome is continuous in the chart point and, after a
positive rescaling, within `ε` of the outcome of the member `(sL s, χ)` for some `χ` within `δ`
of `ι + σ Δ θ`. -/
def ShadowStatement : Prop :=
  ∀ δ > 0, ∃ ρ₂ > 0, ∀ {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2},
    ReducedShadow.Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE → ρL ≤ ρ₂ →
    ∀ (e : Pt) (v : Fin 3 → ℝ), e ≠ 0 → Function.Injective v → ∑ i, v i = 0 →
      MiddleIsSecond v →
    ∃ (K : ChartData ℓE ρE ΦE) (ι σ : ℝ) (Bout : ℝ → ℝ → ℝ → Fin 3 → Pt), (σ = 1 ∨ σ = -1) ∧
    ∀ {θ₀ θ₁ : ℝ} (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE)
        (LE := LE) (ρE := ρE) ΨE) {P : Type} [TopologicalSpace P] (Sb : Set P)
      (sL : P → LagrangeFrame.E3),
      IsCompact Sb → ContinuousOn sL Sb →
      (∀ s ∈ Sb, (‖sL s‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL ∧ 0 < Gvec (boxPt ΨL (sL s))) ∧
        ∃ (χ : ℝ) (q p : ℝ → Fin 3 → Pt), IsMember ΨL (sL s) χ q p) →
      ∀ (μmax T₀ S₀ Wc Cq : ℝ) (r : ℝ → ℝ), 0 ≤ T₀ → 0 ≤ S₀ → 0 ≤ Cq →
        (∀ θ ∈ Icc θ₀ θ₁, 0 < r θ) → ContinuousOn r (Icc θ₀ θ₁) →
      ∀ ε > 0, ∃ ξ₁ μ₁ M : ℝ, 0 < ξ₁ ∧ 0 < μ₁ ∧
        ∀ s ∈ Sb, ∀ θ ∈ Icc θ₀ θ₁, ∀ (tnn : ℝ) (w : MatchingScheme.V), M ≤ tnn →
          SchemeZero (ℓL := ℓL) (ρL := ρL) K (W.q θ) W.τL W.τE (W.e θ) (sL s)
            μmax T₀ S₀ (r θ) Wc Cq tnn ξ₁ μ₁ w →
          Bout (w 0) (w 1) (w 2) ∈ EnergySphere (fun _ => 1) (fun i => v i • e) ∧
          Scatters 1 (fun _ => 1) (fun i => v i • e) (Bout (w 0) (w 1) (w 2)) ∧
          ContinuousAt (fun y : ℝ × ℝ × ℝ => Bout y.1 y.2.1 y.2.2) (w 0, w 1, w 2) ∧
          ∃ lam : ℝ, 0 < lam ∧ ∃ χ : ℝ, |χ - (ι + σ * W.Δ θ)| ≤ δ ∧
            ‖lam • Bout (w 0) (w 1) (w 2) - Out ΨL (sL s) χ‖ ≤ ε

/-- **The scheme premise.** `ParamSchemeStatement'` for every box, chart and window, with the
winding times diverging uniformly on the window (one index serves every `θ`). -/
def ParamSchemeU : Prop :=
  ∀ {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2},
    ReducedShadow.Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE →
    ∀ (K : ChartData ℓE ρE ΦE) {θ₀ θ₁ : ℝ} (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL)
      (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE) (ρE := ρE) ΨE)
    {P : Type} [TopologicalSpace P] (Sb : Set P) (sL : P → LagrangeFrame.E3),
    IsCompact Sb → ContinuousOn sL Sb →
    (∀ s ∈ Sb, ‖sL s‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL ∧
      0 < Gvec (Lminus.toVec + LagrangeFrame.frame.symm (ΨL (sL s), sL s))) →
    ∃ (μmax T₀ S₀ Wc Cq : ℝ) (r : ℝ → ℝ) (tn : ℝ → ℕ → ℝ),
      0 ≤ T₀ ∧ 0 ≤ S₀ ∧ 0 ≤ Cq ∧ (∀ θ ∈ Icc θ₀ θ₁, 0 < r θ) ∧ ContinuousOn r (Icc θ₀ θ₁) ∧
      (∀ n, ContinuousOn (fun θ => tn θ n) (Icc θ₀ θ₁)) ∧
      (∀ M : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ θ ∈ Icc θ₀ θ₁, M ≤ tn θ n) ∧
      ∀ ξ₁ μ₁ : ℝ, 0 < ξ₁ → 0 < μ₁ → ∃ N : ℕ, ∀ n ≥ N,
        ∃ (ctrl F : (Fin 6 → ℝ) → P → ℝ → (Fin 6 → ℝ)),
          ContinuousOn (fun z : (Fin 6 → ℝ) × P × ℝ => ctrl z.1 z.2.1 z.2.2)
            (Icc (-1) 1 ×ˢ Sb ×ˢ Icc θ₀ θ₁) ∧
          ContinuousOn (fun z : (Fin 6 → ℝ) × P × ℝ => F z.1 z.2.1 z.2.2)
            (Icc (-1) 1 ×ˢ Sb ×ˢ Icc θ₀ θ₁) ∧
          (∀ X ∈ Icc (-1 : Fin 6 → ℝ) 1, ∀ s ∈ Sb, ∀ θ ∈ Icc θ₀ θ₁, ∀ i,
            (X i = -1 → F X s θ i ≤ 0) ∧ (X i = 1 → 0 ≤ F X s θ i)) ∧
          (∀ X ∈ Icc (-1 : Fin 6 → ℝ) 1, ∀ s ∈ Sb, ∀ θ ∈ Icc θ₀ θ₁, F X s θ = 0 →
            SchemeZero (ℓL := ℓL) (ρL := ρL) K (W.q θ) W.τL W.τE (W.e θ) (sL s)
              μmax T₀ S₀ (r θ) Wc Cq (tn θ n) ξ₁ μ₁ (ctrl X s θ))

end CollinearScattering.MatchingSpine
