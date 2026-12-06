import CollinearScattering.ReducedShadow
import CollinearScattering.FinalCertificate

/-!
# Families of connecting orbits along a trimmed chain window (statements)

This file contains the statements that the parametric scheme and the physical premise use: the
structure `WindowFamily`, the chain statement `ChainWindowStatement` (proved in `ChainWindow.lean`
as `chainWindow`) and `ParamSchemeStatement`. The lemmas proved here are the restriction of a
window family to a subwindow and the admissibility of its rotations.

## What the proof for one connecting orbit `q` uses

`AccumulationFinal.exists_scheme_solution_unif` calls, for one orbit:

1. `ReducedShadow.connection_setup`: times `τL ≤ τE`, linear maps `A₀`, `B₀` with `PastEnd`,
   `FutureEnd`, a `RankStatement` (variations `Wv`, the rank one map `Λ`, a unit `e` and a
   functional `φ` with `φ (Λ e) ≠ 0`), and `bendP (q τE) ≠ 0`, `|ell| ≤ |bendP| / 2`;
2. `ReducedShadow.scheme_data`: control region constants `μmax, T₀, S₀, C1, Cβ, H, Cq`;
3. `MatchingScheme.Scheme.exists_solution`: the Poincaré-Miranda zero, with the winding times
   `tn n = τ' + 2πn/ω`, `τ'` from the phase of `z* = bendP (q τE)`;
4. `RotationLimit.rotation_limit`: thresholds `μ₁, T` for the rotation error.

Each of these returns its data existentially, with no statement of dependence on the orbit. A
Poincaré-Miranda argument in nine coordinates needs the residuals to be jointly continuous in the
chain parameter `θ`, and one winding index for the whole window. So each item is chosen
continuously in `θ` with uniform bounds, over the whole trimmed window (which may be long).
`WindowFamily` below is exactly that data. Its fields are the hypotheses of `scheme_data` and
`rotation_limit`, made functions of `θ`, plus continuity and uniform constants.

## The parametric form of the data

* `SlowApproach q` is qualitative (`¬ ∃ C, ∀ t ≥ 0, ‖q t - E⁺‖ ≤ C e^{-t}`), and
  `connection_setup` gets `τE` from an `Eventually` statement (`slow_connecting_bending_shift`).
  For a family no common `τE` follows: the eventual times need not be locally bounded. A common
  `τE` with a uniform lower bound `cz ≤ ‖bendP (q θ τE)‖` requires a quantitative, continuous,
  nonvanishing slow bending coefficient along the window (the parametric version of
  `SlowBending`, `SlowBendingUniform.window_common_time`). These are the fields `bend_lower`
  and `ell_le`.
* `Transversal q` gives `φ (Λ e) ≠ 0` for some `(e, φ)` per orbit. A fixed pair can fail
  somewhere on a long window; a continuous selection `θ ↦ (e θ, φ θ)` with a uniform lower bound
  `cφ ≤ |φ θ (Λ θ (e θ))|` is needed (it exists because `Λ θ` has rank one:
  `ChainSelection2.exists_continuous_selection`). Fields `e_cont`, `φ_cont`, `rank_lower`.
* The phase of `z*` enters the winding times; one winding index for the window needs a continuous
  lift `ph` of `arg (bendP (q θ τE))` (field `phase`).
* `Scheme.exists_solution` exports no face signs. A nine coordinate box needs the twelve face
  budgets as a lemma with explicit thresholds, stated in parametric form.
* At chain joins the two certified families must agree as time functions (same orbit and same
  time origin), not only as orbits (`FinalInterval.ReducedJoin`); field `cont` forces this.

Each of these follows from continuity of the certified family in `θ` and compactness of the
window. The statements of `connection_setup`, `scheme_data`, `Scheme.exists_solution` and
`rotation_limit` are therefore used in parametric form.
-/

open Set Filter Topology Metric

namespace CollinearScattering.ChainFamily

open CollinearScattering CollinearScattering.Reduced CollinearScattering.ConnectingData
open CollinearScattering.PassageBVP CollinearScattering.Reduced.EulerBendingNative
open CollinearScattering.PassageData CollinearScattering.TransitDefect
open CollinearScattering.EnergyCoordinate CollinearScattering.ReducedShadow

/-- **A continuous family of admissible connecting orbits over a parameter window `[θ₀, θ₁]`**,
with every per-orbit choice of the one-target proof made continuously in `θ`, common times
`τL ≤ τE`, and uniform constants. The boxes `ΦL ΨL ΦE ΨE` are fixed (as in
`AccumulationFinal.exists_boxes_small`). -/
structure WindowFamily (θ₀ θ₁ : ℝ) {ℓL LL ρL : ℝ} (ΦL : LagrangeFrame.E3 → LagrangeFrame.E3)
    {ℓE LE ρE : ℝ} (ΨE : EulerFrame.E4 → EulerFrame.E2) where
  /-- The orbits, with a common time normalization. -/
  q : ℝ → ℝ → State
  ψ : ℝ → ℝ → ℝ
  /-- The rotation along the window. -/
  Δ : ℝ → ℝ
  conn : ∀ θ ∈ Icc θ₀ θ₁, IsConnecting (q θ) (ψ θ) (Δ θ)
  tr : ∀ θ ∈ Icc θ₀ θ₁, Transversal (q θ)
  slow : ∀ θ ∈ Icc θ₀ θ₁, SlowApproach (q θ)
  /-- Joint continuity in `(θ, t)`: across chain joins the time origins agree. -/
  cont : ContinuousOn (fun p : ℝ × ℝ => (q p.1 p.2).toVec) (Icc θ₀ θ₁ ×ˢ univ)
  Δ_cont : ContinuousOn Δ (Icc θ₀ θ₁)
  /-- Common box times. -/
  τL : ℝ
  τE : ℝ
  hτ : τL ≤ τE
  A₀ : ℝ → LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3
  B₀ : ℝ → EulerFrame.E4 →L[ℝ] EulerFrame.E2
  past : ∀ θ ∈ Icc θ₀ θ₁, PastEnd fieldVec (fun t => (q θ t).toVec) Lminus.toVec
    LagrangeFrame.frame (√6 / 2) ℓL ρL LL ΦL τL (A₀ θ)
  future : ∀ θ ∈ Icc θ₀ θ₁, FutureEnd fieldVec (fun t => (q θ t).toVec) Eplus.toVec
    EulerFrame.frame (vE / 4) ℓE ρE LE ΨE τE (B₀ θ)
  A₀_cont : ∀ κ, ContinuousOn (fun θ => A₀ θ κ) (Icc θ₀ θ₁)
  B₀_cont : ∀ κ, ContinuousOn (fun θ => B₀ θ κ) (Icc θ₀ θ₁)
  /-- The rank data of `RankStatement`, as functions of `θ`. -/
  Wv : ℝ → LagrangeFrame.E3 →ₗ[ℝ] (ℝ → Fin 6 → ℝ)
  Λ : ℝ → LagrangeFrame.E3 →ₗ[ℝ] EulerFrame.E2
  hWv : ∀ θ ∈ Icc θ₀ θ₁, ∀ κ, IsVariation (q θ) (Wv θ κ)
  hWL : ∀ θ ∈ Icc θ₀ θ₁, ∀ κ, LagrangeFrame.frame (Wv θ κ τL) = (κ, A₀ θ κ)
  hpast : ∀ θ ∈ Icc θ₀ θ₁, ∀ κ, Tendsto (Wv θ κ) atBot (𝓝 0)
  hΛ : ∀ θ ∈ Icc θ₀ θ₁, ∀ κ,
    Λ θ κ = (EulerFrame.frame (Wv θ κ τE)).1 - B₀ θ (EulerFrame.frame (Wv θ κ τE)).2
  Wv_cont : ∀ κ t, ContinuousOn (fun θ => Wv θ κ t) (Icc θ₀ θ₁)
  /-- A continuous transversal direction and functional, with a uniform lower bound. -/
  e : ℝ → LagrangeFrame.E3
  φ : ℝ → EulerFrame.E2 →L[ℝ] ℝ
  he : ∀ θ ∈ Icc θ₀ θ₁, ‖e θ‖ = 1
  hφ : ∀ θ ∈ Icc θ₀ θ₁, ‖φ θ‖ ≤ 1
  e_cont : ContinuousOn e (Icc θ₀ θ₁)
  φ_cont : ∀ w, ContinuousOn (fun θ => φ θ w) (Icc θ₀ θ₁)
  cφ : ℝ
  cφ_pos : 0 < cφ
  rank_lower : ∀ θ ∈ Icc θ₀ θ₁, cφ ≤ |φ θ (Λ θ (e θ))|
  /-- The slow bending at the common time `τE`: uniformly nonzero and dominating `ell`. -/
  cz : ℝ
  cz_pos : 0 < cz
  bend_lower : ∀ θ ∈ Icc θ₀ θ₁, cz ≤ ‖bendP (q θ τE)‖
  ell_le : ∀ θ ∈ Icc θ₀ θ₁, |(q θ τE).ell| ≤ (1 / 2) * ‖bendP (q θ τE)‖
  /-- A continuous lift of the phase of `z* = bendP (q θ τE)` (for one winding index). -/
  ph : ℝ → ℝ
  ph_cont : ContinuousOn ph (Icc θ₀ θ₁)
  phase : ∀ θ ∈ Icc θ₀ θ₁,
    bendP (q θ τE) = (‖bendP (q θ τE)‖ : ℂ) * Complex.exp (ph θ * Complex.I)

variable {θ₀ θ₁ : ℝ} {ℓL LL ρL : ℝ} {ΦL : LagrangeFrame.E3 → LagrangeFrame.E3}
  {ℓE LE ρE : ℝ} {ΨE : EulerFrame.E4 → EulerFrame.E2}

/-- **Restriction to a subwindow**, as produced by the rotation window
(`RegularPreimageBox.rotation_window`). All constants are kept, so they stay uniform. -/
def WindowFamily.restrict
    (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE) (ρE := ρE) ΨE)
    {s t : ℝ} (hs : θ₀ ≤ s) (ht : t ≤ θ₁) :
    WindowFamily s t (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE) (ρE := ρE) ΨE :=
  have hsub : Icc s t ⊆ Icc θ₀ θ₁ := Icc_subset_Icc hs ht
  { q := W.q, ψ := W.ψ, Δ := W.Δ
    conn := fun θ h => W.conn θ (hsub h)
    tr := fun θ h => W.tr θ (hsub h)
    slow := fun θ h => W.slow θ (hsub h)
    cont := W.cont.mono (prod_mono hsub subset_rfl)
    Δ_cont := W.Δ_cont.mono hsub
    τL := W.τL, τE := W.τE, hτ := W.hτ, A₀ := W.A₀, B₀ := W.B₀
    past := fun θ h => W.past θ (hsub h)
    future := fun θ h => W.future θ (hsub h)
    A₀_cont := fun κ => (W.A₀_cont κ).mono hsub
    B₀_cont := fun κ => (W.B₀_cont κ).mono hsub
    Wv := W.Wv, Λ := W.Λ
    hWv := fun θ h => W.hWv θ (hsub h)
    hWL := fun θ h => W.hWL θ (hsub h)
    hpast := fun θ h => W.hpast θ (hsub h)
    hΛ := fun θ h => W.hΛ θ (hsub h)
    Wv_cont := fun κ τ => (W.Wv_cont κ τ).mono hsub
    e := W.e, φ := W.φ
    he := fun θ h => W.he θ (hsub h)
    hφ := fun θ h => W.hφ θ (hsub h)
    e_cont := W.e_cont.mono hsub
    φ_cont := fun w => (W.φ_cont w).mono hsub
    cφ := W.cφ, cφ_pos := W.cφ_pos
    rank_lower := fun θ h => W.rank_lower θ (hsub h)
    cz := W.cz, cz_pos := W.cz_pos
    bend_lower := fun θ h => W.bend_lower θ (hsub h)
    ell_le := fun θ h => W.ell_le θ (hsub h)
    ph := W.ph, ph_cont := W.ph_cont.mono hsub
    phase := fun θ h => W.phase θ (hsub h) }

/-- Every rotation of the window is admissible. -/
theorem WindowFamily.mem_admissible
    (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE) (ρE := ρE) ΨE)
    {θ : ℝ} (hθ : θ ∈ Icc θ₀ θ₁) : W.Δ θ ∈ AdmissibleRotations :=
  ⟨W.q θ, W.ψ θ, W.conn θ hθ, W.tr θ hθ, W.slow θ hθ⟩

/-- **The chain statement.** A final chain whose rotation range brackets
`[A, B]` carries, for the fixed boxes, a window family whose rotation brackets `[A, B]` on the
concatenated chain parameter. It is proved in `ChainWindow.lean` (`chainWindow`): the certified
families of the intervals are concatenated at their joins with a common time origin, and the
continuity and uniform fields are established in `ChainWindowFamily.lean`. -/
def ChainWindowStatement {ℓL LL ρL : ℝ} (ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3)
    {ℓE LE ρE : ℝ} (ΦE : EulerFrame.E2 → EulerFrame.E4) (ΨE : EulerFrame.E4 → EulerFrame.E2)
    (A B : ℝ) : Prop :=
  ReducedShadow.Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE →
    EndRowsManifold.DGcubeL → EndRowsManifold.DGcubeE → FinalCertificate.FinalChain A B →
    ∃ N : ℤ, ∃ θ₀ θ₁, θ₀ < θ₁ ∧ ∃ W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL
      (ℓE := ℓE) (LE := LE) (ρE := ρE) ΨE,
      (W.Δ θ₀ ≤ A - N * (2 * Real.pi) ∧ B - N * (2 * Real.pi) ≤ W.Δ θ₁) ∨
      (W.Δ θ₁ ≤ A - N * (2 * Real.pi) ∧ B - N * (2 * Real.pi) ≤ W.Δ θ₀)

/-- **The parametric scheme statement, in the form `RegularPreimageBox` consumes.**
For a window family and a continuous family of entrance stable coordinates `sL` over a compact
parameter set `Sb` (the regular-point box of section parameters), there is one winding index
for which the six matching residuals, as functions of the normalized unknowns
`X ∈ [-1, 1]^6`, the section parameter and `θ`, are jointly continuous and satisfy the twelve
Poincaré-Miranda face signs at every `(s, θ)`, and every zero gives, through the continuous
control map `ctrl` (normalized unknowns to `(ξ, x, y, τ, μ, σ)`), the two matching identities of
`AccumulationFinal.exists_scheme_solution_unif` for the orbit `W.q θ` and the entrance
coordinates `sL s`. -/
def ParamSchemeStatement {ℓL LL ρL : ℝ} (ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3)
    {ℓE LE ρE : ℝ} (ΦE : EulerFrame.E2 → EulerFrame.E4) (ΨE : EulerFrame.E4 → EulerFrame.E2)
    (K : ChartData ℓE ρE ΦE) {θ₀ θ₁ : ℝ}
    (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE)
      (ρE := ρE) ΨE)
    {P : Type*} [TopologicalSpace P] (Sb : Set P) (sL : P → LagrangeFrame.E3) : Prop :=
  IsCompact Sb → ContinuousOn sL Sb →
    (∀ s ∈ Sb, ‖sL s‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL ∧
      0 < Gvec (Lminus.toVec + LagrangeFrame.frame.symm (ΨL (sL s), sL s))) →
    ∀ ξ₁ μ₁ : ℝ, 0 < ξ₁ → 0 < μ₁ → ∃ N : ℕ, ∀ n ≥ N,
      ∃ (ctrl F : (Fin 6 → ℝ) → P → ℝ → (Fin 6 → ℝ)),
        ContinuousOn (fun z : (Fin 6 → ℝ) × P × ℝ => ctrl z.1 z.2.1 z.2.2)
          (Icc (-1) 1 ×ˢ Sb ×ˢ Icc θ₀ θ₁) ∧
        ContinuousOn (fun z : (Fin 6 → ℝ) × P × ℝ => F z.1 z.2.1 z.2.2)
          (Icc (-1) 1 ×ˢ Sb ×ˢ Icc θ₀ θ₁) ∧
        (∀ X ∈ Icc (-1 : Fin 6 → ℝ) 1, ∀ s ∈ Sb, ∀ θ ∈ Icc θ₀ θ₁, ∀ i,
          (X i = -1 → F X s θ i ≤ 0) ∧ (X i = 1 → 0 ≤ F X s θ i)) ∧
        (∀ X ∈ Icc (-1 : Fin 6 → ℝ) 1, ∀ s ∈ Sb, ∀ θ ∈ Icc θ₀ θ₁, F X s θ = 0 →
          UEp ρE (ctrl X s θ 3)
              (zTv (W.q θ) W.τL W.τE ρL (W.e θ) (sL s) (ctrl X s θ)).2
              (u1v K.chart (ctrl X s θ))
            = (zTv (W.q θ) W.τL W.τE ρL (W.e θ) (sL s) (ctrl X s θ)).1 ∧
          ptE (u1v K.chart (ctrl X s θ), SEp ρE (ctrl X s θ 3)
              (zTv (W.q θ) W.τL W.τE ρL (W.e θ) (sL s) (ctrl X s θ)).2
              (u1v K.chart (ctrl X s θ)))
            = K.chart (ctrl X s θ 0) (ctrl X s θ 1) (ctrl X s θ 2))

end CollinearScattering.ChainFamily
