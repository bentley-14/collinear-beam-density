import CollinearScattering.ChainFamily
import CollinearScattering.ChainSelection2

/-!
# The defect map of a window family has rank one, and the global selection

The selection `ChainSelection2.exists_continuous_selection` needs, for each `θ`, that the values
of `Λ θ` lie on one line and that `Λ θ ≠ 0`. Neither needs the linear independence of the two
decaying variations of `Transversal`:

* **One line, structurally.** `EnergyCoordinate.dgam_defect`: the defect is annihilated by
  `u ↦ D gam (z_E) (u, 0)` (decaying variations are tangent to the collision manifold,
  `tangent_of_decay_past`, and so is the stable graph). The box field `dE`
  (`vE / 2 ≤ D gam z (single 0 1, 0)` on the ball) makes this functional nonzero, so its kernel
  in `ℝ²` is a line containing the range of `Λ θ`.
* **Nonzero.** `TransitRank.transit_rank` at the window's own `PastEnd`/`FutureEnd` gives a
  pair with `φ (Λ' e) ≠ 0`; its variations agree with `W.Wv θ` (same value at `τL`, uniqueness
  `TransitRank.IsVar.eq_of_eq`), so `Λ' = W.Λ θ` on `e`.

* `line_of_dgam`: the range lies on a line.
* `rank_one_of_ends`: the rank one hypothesis of `exists_continuous_selection` at one orbit.
-/

open Set Filter Topology Metric Module

namespace CollinearScattering.ChainRankOne

open CollinearScattering CollinearScattering.Reduced CollinearScattering.ConnectingData
open CollinearScattering.EnergyCoordinate CollinearScattering.ChainFamily
open CollinearScattering.ChainSelection CollinearScattering.ChainSelection2

noncomputable section

/-- A nonzero functional on `ℝ²` (`L e₀ ≠ 0`): its kernel is the line through
`(L e₁, -L e₀)`. -/
theorem kernel_line (L : EulerFrame.E2 →L[ℝ] ℝ) (h0 : L (EuclideanSpace.single 0 1) ≠ 0) :
    ∃ u : EulerFrame.E2, ∀ v, L v = 0 → ∃ r : ℝ, v = r • u := by
  set a := L (EuclideanSpace.single 0 1) with ha
  set b := L (EuclideanSpace.single 1 1) with hb
  refine ⟨b • EuclideanSpace.single 0 1 - a • EuclideanSpace.single 1 1, fun v hv => ?_⟩
  have hsum := apply_eq_sum (L : EulerFrame.E2 →ₗ[ℝ] ℝ) v
  rw [Fin.sum_univ_two] at hsum
  simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at hsum
  rw [hv, ← ha, ← hb] at hsum
  refine ⟨-(v 1) / a, ?_⟩
  ext i
  fin_cases i
  · simp
    field_simp
    linarith
  · simp
    field_simp

/-- **The range of the defect lies on a line.** -/
theorem line_of_dgam {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (hq : IsConnecting q ψ Δ)
    {ℓ L ρ : ℝ} {Φ : EulerFrame.E2 → EulerFrame.E4} {Ψ : EulerFrame.E4 → EulerFrame.E2}
    (hB : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      vE (vE / 4) ℓ L ρ Φ Ψ)
    (hreg : ∀ z ∈ closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ,
      (State.ofVec (Eplus.toVec + EulerFrame.frame.symm z)).Regular)
    (hc : ∀ z ∈ closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ,
      vE / 2 ≤ cvec (Eplus.toVec + EulerFrame.frame.symm z))
    (hdr : ∀ z ∈ closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ,
      vE / 2 ≤ fderiv ℝ gam z (EuclideanSpace.single 0 1, 0))
    {τE : ℝ} {B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2}
    (hF : FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
      (vE / 4) ℓ ρ L Ψ τE B₀)
    {Wv : LagrangeFrame.E3 →ₗ[ℝ] (ℝ → Fin 6 → ℝ)} {Λ : LagrangeFrame.E3 →ₗ[ℝ] EulerFrame.E2}
    (hWv : ∀ κ, IsVariation q (Wv κ)) (hpast : ∀ κ, Tendsto (Wv κ) atBot (𝓝 0))
    (hΛ : ∀ κ, Λ κ = (EulerFrame.frame (Wv κ τE)).1 - B₀ (EulerFrame.frame (Wv κ τE)).2) :
    ∃ u : EulerFrame.E2, ∀ κ, ∃ r : ℝ, Λ κ = r • u := by
  set zE := EulerFrame.frame ((q τE).toVec - Eplus.toVec) with hzE
  let Lf : EulerFrame.E2 →L[ℝ] ℝ :=
    (fderiv ℝ gam zE).comp (ContinuousLinearMap.inl ℝ EulerFrame.E2 EulerFrame.E4)
  have hLf : ∀ v, Lf v = fderiv ℝ gam zE (v, 0) := fun v => rfl
  have hmem : zE ∈ closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ := by
    have h := hF.orbit.mem 0 le_rfl
    simp only [zero_add, Prod.mk.eta] at h
    exact h
  have h0 : Lf (EuclideanSpace.single 0 1) ≠ 0 := by
    rw [hLf]
    have := hdr zE hmem
    have := vE_pos
    linarith
  obtain ⟨u, hu⟩ := kernel_line Lf h0
  refine ⟨u, fun κ => hu _ ?_⟩
  rw [hLf, hΛ]
  exact dgam_defect hq hB hreg hc hF (hWv κ) (hpast κ)

/-- **Rank one at one orbit**, from its two ends, its variations and a box at `E⁺`. -/
theorem rank_one_of_ends {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (hq : IsConnecting q ψ Δ)
    (htr : Transversal q) {ℓL LL ρL : ℝ} {ΦL : LagrangeFrame.E3 → LagrangeFrame.E3}
    {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}
    (hB : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      vE (vE / 4) ℓE LE ρE ΦE ΨE)
    (hreg : ∀ z ∈ closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE,
      (State.ofVec (Eplus.toVec + EulerFrame.frame.symm z)).Regular)
    (hc : ∀ z ∈ closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE,
      vE / 2 ≤ cvec (Eplus.toVec + EulerFrame.frame.symm z))
    (hdr : ∀ z ∈ closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE,
      vE / 2 ≤ fderiv ℝ gam z (EuclideanSpace.single 0 1, 0))
    {τL τE : ℝ} {A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3}
    {B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2}
    (hP : PastEnd fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame
      (√6 / 2) ℓL ρL LL ΦL τL A₀)
    (hF : FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
      (vE / 4) ℓE ρE LE ΨE τE B₀)
    {Wv : LagrangeFrame.E3 →ₗ[ℝ] (ℝ → Fin 6 → ℝ)} {Λ : LagrangeFrame.E3 →ₗ[ℝ] EulerFrame.E2}
    (hWv : ∀ κ, IsVariation q (Wv κ))
    (hWL : ∀ κ, LagrangeFrame.frame (Wv κ τL) = (κ, A₀ κ))
    (hpast : ∀ κ, Tendsto (Wv κ) atBot (𝓝 0))
    (hΛ : ∀ κ, Λ κ = (EulerFrame.frame (Wv κ τE)).1 - B₀ (EulerFrame.frame (Wv κ τE)).2) :
    ∃ u : EulerFrame.E2, (∀ κ, ∃ r : ℝ, Λ κ = r • u) ∧ ∃ κ, Λ κ ≠ 0 := by
  obtain ⟨u, hu⟩ := line_of_dgam hq hB hreg hc hdr hF hWv hpast hΛ
  refine ⟨u, hu, ?_⟩
  obtain ⟨Wv', Λ', hWv', hWL', -, hΛ', -, -, -, -, e, φ, -, -, hφe, -⟩ :=
    TransitRank.transit_rank hq htr hP.data hF.data
  obtain ⟨K, -, hK⟩ := TransitRank.exists_bound_fderiv_along hq
  have heq : Wv' e = Wv e :=
    TransitRank.IsVar.eq_of_eq (F := fieldVec) (y := fun t => (q t).toVec) hK (hWv' e)
      (hWv e) (t₀ := τL) (LagrangeFrame.frame.injective (by rw [hWL', hWL]))
  refine ⟨e, fun h0 => hφe ?_⟩
  rw [hΛ', heq, ← hΛ, h0, map_zero]

end

end CollinearScattering.ChainRankOne
