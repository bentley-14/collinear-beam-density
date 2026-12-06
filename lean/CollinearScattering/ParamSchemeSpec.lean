import CollinearScattering.ChainFamily
import CollinearScattering.RegularPreimageBox

/-!
# The parametric matching scheme and the parametric shadow (statements)

`ParamSchemeStatement'` is a variant of `ChainFamily.ParamSchemeStatement`: at a zero of the
residuals its conclusion is exactly the per-`n` data that `AccumulationFinal.exists_reduced_shadow_unif`
takes from `AccumulationFinal.exists_scheme_solution_unif`, namely (with the names of the
destructuring at `AccumulationFinal.lean`, `obtain ⟨v, hv, b0, bx1, bx2, by2, bτ, bμ, bσ, dκ,
dadm, du1, dz, hUE, hpt, dst, dtr⟩ := hN n hn`):

* `hv`: `v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀`;
* the `v` bounds `b0` (`|v 0| ≤ ξ₁`), `bx1`, `bx2` (`v 1` between `r/4 e^{-(v_E/4) v 3}` and
  `2 r e^{-(v_E/4) v 3}`), `by2` (`|v 2|`), `bτ` (`|v 3 - tn n|`), `bμ` (`|v 4| ≤ μ₁`),
  `bσ` (`|v 5 - v_E tn n / √6|`);
* the three admissibility bounds `dκ` (box at `L⁻`), `dadm` (stable side at `E⁺`),
  `du1` (unstable side at `E⁺`);
* `dz` (the transit lands near `baseE`);
* the two matching identities `hUE`, `hpt`;
* the transit facts `dst`, `dtr`.

In the one-orbit proof `dκ`, `dadm`, `dz`, `dst`, `dtr` come from `scheme_data` for every
`v ∈ dom` (`Hd v hv`), `du1` from `K.adm`; they are listed so that the zero data are literally
the consumed hypotheses (`SchemeZero` is the conjunction, in the order of that `obtain`).

`ParamShadowStatement` is the parametric counterpart of the output of
`exists_reduced_shadow_unif` after the passage to the physical beam: on the matched set of the
box an outcome `G`, continuous there, within `ε₂` of a nominal outcome, and a physical orbit from
the fixed beam with that outcome. These are the hypotheses `hG`, `err`, `physical` of
`RegularPreimageBox.scatters_of_regular_box`; `scatters_of_paramShadow` checks the fit.
-/

open Set Filter Topology Metric

namespace CollinearScattering.ParamSchemeSpec

open CollinearScattering CollinearScattering.Reduced CollinearScattering.ConnectingData
open CollinearScattering.PassageBVP CollinearScattering.Reduced.EulerBendingNative
open CollinearScattering.PassageData CollinearScattering.TransitDefect
open CollinearScattering.EnergyCoordinate CollinearScattering.ReducedShadow
open CollinearScattering.ChainFamily CollinearScattering.RegularPreimageBox

/-- **The data of one zero**, exactly the conclusion of `exists_scheme_solution_unif` for one
`v`, in the order `hv, b0, bx1, bx2, by2, bτ, bμ, bσ, dκ, dadm, du1, dz, hUE, hpt, dst, dtr`. -/
def SchemeZero {ℓL ρL ℓE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} (K : ChartData ℓE ρE ΦE)
    (q : ℝ → State) (τL τE : ℝ) (e sL : LagrangeFrame.E3) (μmax T₀ S₀ r W Cq tnn ξ₁ μ₁ : ℝ)
    (v : MatchingScheme.V) : Prop :=
  v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀ ∧
  |v 0| ≤ ξ₁ ∧ r / 4 * Real.exp (-(vE / 4) * v 3) ≤ v 1 ∧
  v 1 ≤ 2 * r * Real.exp (-(vE / 4) * v 3) ∧
  |v 2| ≤ Real.exp (-((vE / 4 + vE / 2) / 2) * tnn) ∧
  |v 3 - tnn| ≤ Real.pi / (2 * RestMargins.omega) ∧ |v 4| ≤ μ₁ ∧
  |v 5 - vE * tnn / √6| ≤ W / √6 ∧
  ‖(baseL q τL).1 + v 4 • e‖ + ℓL * ρL / (√6 / 2) ≤ ρL ∧
  ‖(zTv q τL τE ρL e sL v).2‖ + ℓE * ρE / (vE / 4) ≤ ρE ∧ ‖u1v K.chart v‖ + ℓE * ρE / vE ≤ ρE ∧
  ‖zTv q τL τE ρL e sL v - baseE q τE‖ ≤
    Cq * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) ∧
  UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) = (zTv q τL τE ρL e sL v).1 ∧
  ptE (u1v K.chart v, SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v)) =
    K.chart (v 0) (v 1) (v 2) ∧
  transitSol τL τE (zLv q τL ρL e sL v) τL = dataVec (zLv q τL ρL e sL v) ∧
  (∀ t ∈ Icc τL τE, HasDerivAt (transitSol τL τE (zLv q τL ρL e sL v))
      (fieldVec (transitSol τL τE (zLv q τL ρL e sL v) t)) t ∧
    (State.ofVec (transitSol τL τE (zLv q τL ρL e sL v) t)).Regular ∧
    ‖transitSol τL τE (zLv q τL ρL e sL v) t - (q t).toVec‖ ≤
      Cq * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)))

/-- **The parametric matching scheme.** Over a window family `W`, a compact set
`Sb` of stable coordinates at `L⁻`: constants uniform in `(s, θ)` (`μmax T₀ S₀ Wc Cq`), the
continuous `r θ` and winding times `tn θ n`, and for every large `n` jointly continuous controls
and residuals with face signs, such that every zero carries the full `SchemeZero` data. -/
def ParamSchemeStatement' {ℓL LL ρL : ℝ} (ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3)
    {ℓE LE ρE : ℝ} (ΦE : EulerFrame.E2 → EulerFrame.E4) (ΨE : EulerFrame.E4 → EulerFrame.E2)
    (K : ChartData ℓE ρE ΦE) {θ₀ θ₁ : ℝ}
    (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE)
      (ρE := ρE) ΨE)
    {P : Type*} [TopologicalSpace P] (Sb : Set P) (sL : P → LagrangeFrame.E3) : Prop :=
  IsCompact Sb → ContinuousOn sL Sb →
    (∀ s ∈ Sb, ‖sL s‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL ∧
      0 < Gvec (Lminus.toVec + LagrangeFrame.frame.symm (ΨL (sL s), sL s))) →
    ∃ (μmax T₀ S₀ Wc Cq : ℝ) (r : ℝ → ℝ) (tn : ℝ → ℕ → ℝ),
      0 ≤ T₀ ∧ 0 ≤ S₀ ∧ 0 ≤ Cq ∧ (∀ θ ∈ Icc θ₀ θ₁, 0 < r θ) ∧ ContinuousOn r (Icc θ₀ θ₁) ∧
      (∀ n, ContinuousOn (fun θ => tn θ n) (Icc θ₀ θ₁)) ∧
      (∀ θ ∈ Icc θ₀ θ₁, Tendsto (tn θ) atTop atTop) ∧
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

/-- **The parametric shadow (physical form).** For the residuals `F` of the box `[a, b]`
(coordinates `¬out` matched, `out` the outcome chart): an outcome `G`, continuous on the
matched set, within `ε₂` of the nominal outcome `nom`, and for every matched point a physical
orbit from the fixed beam whose outcome has chart coordinates `G x`. -/
def ParamShadowStatement {n k : ℕ} (a b : Fin n → ℝ) (out : Fin n → Prop)
    (F : (Fin n → ℝ) → Fin n → ℝ) (nom : (Fin n → ℝ) → Fin n → ℝ) (ε₂ grav : ℝ)
    (m : Fin k → ℝ) (incoming : Fin k → Pt) (W : Set (Fin k → Pt))
    (coord : (Fin k → Pt) → Fin n → ℝ) : Prop :=
  ∃ G : (Fin n → ℝ) → Fin n → ℝ, ContinuousOn G (mset a b out F) ∧
    (∀ x ∈ mset a b out F, ∀ i, out i → |G x i - nom x i| ≤ ε₂) ∧
    ∀ x ∈ mset a b out F, ∃ v ∈ W, Scatters grav m incoming v ∧ ∀ i, out i → coord v i = G x i

/-- The parametric shadow, with the face signs of the residuals and a nominal outcome, gives
scattering onto every target inside the box: `ParamShadowStatement` supplies exactly `hG`,
`err` and `physical` of `scatters_of_regular_box`. -/
theorem scatters_of_paramShadow {n k : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (out : Fin n → Prop) [DecidablePred out] (ia : Fin n)
    {F : (Fin n → ℝ) → Fin n → ℝ} (hF : ContinuousOn F (Icc a b))
    (low : ∀ x ∈ Icc a b, ∀ i, ¬out i → x i = a i → F x i ≤ 0)
    (high : ∀ x ∈ Icc a b, ∀ i, ¬out i → x i = b i → 0 ≤ F x i)
    {nom : (Fin n → ℝ) → Fin n → ℝ} {f : ℝ → ℝ} {ε₁ ε₂ : ℝ}
    (nomShape : ∀ x ∈ Icc a b, ∀ i, out i → i ≠ ia → |nom x i - x i| ≤ ε₁)
    (nomAngle : ∀ x ∈ Icc a b, |nom x ia - f (x ia)| ≤ ε₁)
    {grav : ℝ} {m : Fin k → ℝ} {incoming : Fin k → Pt} {W : Set (Fin k → Pt)}
    (coord : (Fin k → Pt) → Fin n → ℝ)
    (separates : ∀ u ∈ W, ∀ v ∈ W, (∀ i, out i → coord u i = coord v i) → u = v)
    (hS : ParamShadowStatement a b out F nom ε₂ grav m incoming W coord)
    {target : Fin k → Pt} (ht : target ∈ W)
    (shapeIn : ∀ i, out i → i ≠ ia →
      a i + (ε₁ + ε₂) ≤ coord target i ∧ coord target i ≤ b i - (ε₁ + ε₂))
    (angleIn : f (a ia) + (ε₁ + ε₂) ≤ coord target ia ∧
      coord target ia ≤ f (b ia) - (ε₁ + ε₂)) :
    Scatters grav m incoming target := by
  obtain ⟨G, hG, err, physical⟩ := hS
  exact scatters_of_regular_box hab out ia hF low high hG nomShape nomAngle err coord separates
    physical ht shapeIn angleIn

end CollinearScattering.ParamSchemeSpec
