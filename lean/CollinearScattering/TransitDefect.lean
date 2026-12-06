import CollinearScattering.ConnectingData
import CollinearScattering.FlowTaylor
import CollinearScattering.PassageEnergy
import CollinearScattering.PassageRotation

/-!
# The nonlinear transit from the box at `L⁻` to the box at `E⁺`

For a connecting orbit `q` (from `Lminus` to `Eplus`) and the shifts `τL ≤ τE` of
`ConnectingData.transit_rank_connecting`, the solutions of `y' = fieldVec y` that start at the
point with Lagrange-frame coordinates `z = (κ, s)` near the coordinates `baseL q τL` of
`(q τL).toVec` are followed up to time `τE` and read in the Euler frame.

* `dataVec z = Lminus.toVec + LagrangeFrame.frame.symm z`, `baseL q τL`, `baseE q τE`.
* `transitSol τL τE z`: a solution on `[τL, τE]` starting at `dataVec z` (chosen; total);
  `transitMap τL τE z = EulerFrame.frame (transitSol τL τE z τE - Eplus.toVec)`.
* (T1) `transit_lipschitz`: existence, uniqueness, Lipschitz dependence, continuity;
  `transit_admissible`: the stable coordinate of `transitMap` keeps the admissibility margin of
  the stable graph, and with `LE ≤ 1` the point lies in the open ball of radius `ρE`.
* (T2) `transit_first_order`: the defect `zE.1 - ΨE zE.2` is `Λ (κ - κ₀)` up to
  `ε ‖κ - κ₀‖ + C ‖s - ΦL κ‖`; `transit_first_order_line` along `κ₀ + μ • e` after a functional
  `φ`; `transit_defect_of_rank` chains with `RankStatement`.
* (T3) `transit_energy`: `G` along the transit is multiplied by `exp (∫ λ)`, `λ = 3 v - 2 a`,
  with the integral Lipschitz in the data around that of the connecting orbit.
-/

namespace CollinearScattering.TransitDefect

open Set Filter Topology Metric
open CollinearScattering.Reduced CollinearScattering.FlowTaylor
open CollinearScattering.ConnectingData

/-! ### Data, solutions, the transit map -/

/-- The point of `ℝ⁶` with Lagrange-frame coordinates `z`. -/
noncomputable def dataVec (z : LagrangeFrame.E3 × LagrangeFrame.E3) : Fin 6 → ℝ :=
  Lminus.toVec + LagrangeFrame.frame.symm z

/-- The Lagrange-frame coordinates `(κ₀, s₀)` of the connecting orbit at time `τL`. -/
noncomputable def baseL (q : ℝ → State) (τL : ℝ) : LagrangeFrame.E3 × LagrangeFrame.E3 :=
  LagrangeFrame.frame ((q τL).toVec - Lminus.toVec)

/-- The Euler-frame coordinates of the connecting orbit at time `τE`. -/
noncomputable def baseE (q : ℝ → State) (τE : ℝ) : EulerFrame.E2 × EulerFrame.E4 :=
  EulerFrame.frame ((q τE).toVec - Eplus.toVec)

lemma dataVec_sub (q : ℝ → State) (τL : ℝ) (z : LagrangeFrame.E3 × LagrangeFrame.E3) :
    dataVec z - (q τL).toVec = LagrangeFrame.frame.symm (z - baseL q τL) := by
  rw [map_sub, baseL, ContinuousLinearEquiv.symm_apply_apply, dataVec]
  abel

lemma dataVec_sub_dataVec (z z' : LagrangeFrame.E3 × LagrangeFrame.E3) :
    dataVec z' - dataVec z = LagrangeFrame.frame.symm (z' - z) := by
  rw [map_sub, dataVec, dataVec]
  abel

/-- A solution of the reduced equations on `[τL, τE]` starting at `dataVec z`. -/
def IsTransitSol (τL τE : ℝ) (z : LagrangeFrame.E3 × LagrangeFrame.E3)
    (y : ℝ → Fin 6 → ℝ) : Prop :=
  y τL = dataVec z ∧ ∀ t ∈ Icc τL τE, HasDerivAt y (fieldVec (y t)) t

open Classical in
/-- A solution on `[τL, τE]` starting at `dataVec z` (the constant curve if there is none). -/
noncomputable def transitSol (τL τE : ℝ) (z : LagrangeFrame.E3 × LagrangeFrame.E3) :
    ℝ → Fin 6 → ℝ :=
  if h : ∃ y, IsTransitSol τL τE z y then Classical.choose h else fun _ => dataVec z

lemma transitSol_spec {τL τE : ℝ} {z : LagrangeFrame.E3 × LagrangeFrame.E3}
    (h : ∃ y, IsTransitSol τL τE z y) : IsTransitSol τL τE z (transitSol τL τE z) := by
  unfold transitSol
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- **The transit map**: the Euler-frame coordinates at time `τE` of the solution starting at
the point with Lagrange-frame coordinates `z` at time `τL`. -/
noncomputable def transitMap (τL τE : ℝ) (z : LagrangeFrame.E3 × LagrangeFrame.E3) :
    EulerFrame.E2 × EulerFrame.E4 :=
  EulerFrame.frame (transitSol τL τE z τE - Eplus.toVec)

lemma transitMap_sub (q : ℝ → State) (τL τE : ℝ) (z : LagrangeFrame.E3 × LagrangeFrame.E3) :
    transitMap τL τE z - baseE q τE =
      EulerFrame.frame (transitSol τL τE z τE - (q τE).toVec) := by
  rw [transitMap, baseE, ← map_sub]
  congr 1
  abel

lemma transitMap_sub_transitMap (τL τE : ℝ) (z z' : LagrangeFrame.E3 × LagrangeFrame.E3) :
    transitMap τL τE z' - transitMap τL τE z =
      EulerFrame.frame (transitSol τL τE z' τE - transitSol τL τE z τE) := by
  rw [transitMap, transitMap, ← map_sub]
  congr 1
  abel

/-! ### (T1) Existence, uniqueness, Lipschitz dependence -/

/-- **(T1) The transit map: existence, uniqueness, Lipschitz dependence, continuity.** For a
solution `q` and `τL ≤ τE` there are `δ₁ > 0` and `C ≥ 0` such that for data `z` with
`‖z - baseL q τL‖ ≤ δ₁` the curve `transitSol τL τE z` solves `y' = fieldVec y` on `[τL, τE]`
from `dataVec z`, every such solution coincides with it on `[τL, τE]`, it stays within
`C ‖z - baseL q τL‖` of `q`, two of them differ by at most `C ‖z' - z‖`, the same holds for
`transitMap`, and `transitMap` is continuous on the closed `δ₁`-ball. -/
theorem transit_lipschitz {q : ℝ → State} (hq : IsSol q) {τL τE : ℝ} (hτ : τL ≤ τE) :
    ∃ δ₁ > 0, ∃ C ≥ 0,
      (∀ z, ‖z - baseL q τL‖ ≤ δ₁ →
        IsTransitSol τL τE z (transitSol τL τE z) ∧
        (∀ y, IsTransitSol τL τE z y → ∀ t ∈ Icc τL τE, y t = transitSol τL τE z t) ∧
        (∀ t ∈ Icc τL τE, ‖transitSol τL τE z t - (q t).toVec‖ ≤ C * ‖z - baseL q τL‖) ∧
        ‖transitMap τL τE z - baseE q τE‖ ≤ C * ‖z - baseL q τL‖) ∧
      (∀ z z', ‖z - baseL q τL‖ ≤ δ₁ → ‖z' - baseL q τL‖ ≤ δ₁ →
        (∀ t ∈ Icc τL τE, ‖transitSol τL τE z' t - transitSol τL τE z t‖ ≤ C * ‖z' - z‖) ∧
        ‖transitMap τL τE z' - transitMap τL τE z‖ ≤ C * ‖z' - z‖) ∧
      ContinuousOn (transitMap τL τE) (closedBall (baseL q τL) δ₁) := by
  obtain ⟨δa, hδa, Ca, hCa, hex⟩ := reduced_flow_exists hq hτ
  obtain ⟨δb, hδb, Cb, hCb, htay⟩ := reduced_flow_taylor hq τL τE
  obtain ⟨δc, hδc, huniq⟩ := reduced_eq_of_near hq τL τE
  obtain ⟨P, hP⟩ : ∃ P, P = ‖(LagrangeFrame.frame.symm :
      LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ))‖ := ⟨_, rfl⟩
  obtain ⟨NQ, hNQ⟩ : ∃ N, N = ‖(EulerFrame.frame :
      (Fin 6 → ℝ) →L[ℝ] EulerFrame.E2 × EulerFrame.E4)‖ := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hP ▸ norm_nonneg _
  have hNQ0 : 0 ≤ NQ := hNQ ▸ norm_nonneg _
  have hPv : ∀ v, ‖LagrangeFrame.frame.symm v‖ ≤ P * ‖v‖ := fun v => by
    rw [hP]; exact ContinuousLinearMap.le_opNorm
      (LagrangeFrame.frame.symm : LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ)) v
  have hQv : ∀ v, ‖EulerFrame.frame v‖ ≤ NQ * ‖v‖ := fun v => by
    rw [hNQ]; exact ContinuousLinearMap.le_opNorm
      (EulerFrame.frame : (Fin 6 → ℝ) →L[ℝ] EulerFrame.E2 × EulerFrame.E4) v
  obtain ⟨m, hm⟩ : ∃ m, m = min δa (min δb δc) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact lt_min hδa (lt_min hδb hδc)
  have hma : m ≤ δa := by rw [hm]; exact min_le_left _ _
  have hmb : m ≤ δb := by rw [hm]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hmc : m ≤ δc := by rw [hm]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ, δ = m / (P + 1) := ⟨_, rfl⟩
  have hδ₁0 : 0 < δ₁ := by rw [hδ₁]; positivity
  have hPδ : P * δ₁ ≤ m := by
    rw [hδ₁, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  -- the initial displacement is small
  have hsmall : ∀ z, ‖z - baseL q τL‖ ≤ δ₁ → ‖dataVec z - (q τL).toVec‖ ≤ m := fun z hz => by
    rw [dataVec_sub]
    exact (hPv _).trans ((mul_le_mul_of_nonneg_left hz hP0).trans hPδ)
  have hq0 : ∀ t ∈ Icc τL τE, HasDerivAt (fun t => (q t).toVec) (fieldVec (q t).toVec) t :=
    fun t _ => hq.hasDerivAt_toVec t
  -- existence
  have hspec : ∀ z, ‖z - baseL q τL‖ ≤ δ₁ → IsTransitSol τL τE z (transitSol τL τE z) :=
    fun z hz => by
      obtain ⟨y, hyl, hy, -, -⟩ := hex (dataVec z) ((hsmall z hz).trans hma)
      exact transitSol_spec ⟨y, hyl, hy⟩
  have aux : ∀ X a : ℝ, 0 ≤ X → a ≤ Cb * (P * X) → a ≤ Cb * P * (NQ + 1) * X := by
    intro X a hX ha
    have h0 : 0 ≤ Cb * (P * X) * NQ := by positivity
    nlinarith
  have aux2 : ∀ X a : ℝ, 0 ≤ X → a ≤ NQ * (Cb * (P * X)) → a ≤ Cb * P * (NQ + 1) * X := by
    intro X a hX ha
    have h0 : 0 ≤ Cb * (P * X) := by positivity
    nlinarith
  have hbd : ∀ z, ‖z - baseL q τL‖ ≤ δ₁ → ∀ t ∈ Icc τL τE,
      ‖transitSol τL τE z t - (q t).toVec‖ ≤ Cb * (P * ‖z - baseL q τL‖) := by
    intro z hz t ht
    obtain ⟨hl, hs⟩ := hspec z hz
    have h := (htay (fun t => (q t).toVec) (transitSol τL τE z) hq0 hs
      (by rw [sub_self, norm_zero]; exact hδb.le)
      (by rw [hl]; exact (hsmall z hz).trans hmb)).1 t ht
    rw [hl, dataVec_sub] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hPv _) hCb)
  have hbd2 : ∀ z z', ‖z - baseL q τL‖ ≤ δ₁ → ‖z' - baseL q τL‖ ≤ δ₁ → ∀ t ∈ Icc τL τE,
      ‖transitSol τL τE z' t - transitSol τL τE z t‖ ≤ Cb * (P * ‖z' - z‖) := by
    intro z z' hz hz' t ht
    obtain ⟨hl, hs⟩ := hspec z hz
    obtain ⟨hl', hs'⟩ := hspec z' hz'
    have h := (htay (transitSol τL τE z) (transitSol τL τE z') hs hs'
      (by rw [hl]; exact (hsmall z hz).trans hmb)
      (by rw [hl']; exact (hsmall z' hz').trans hmb)).1 t ht
    rw [hl, hl', dataVec_sub_dataVec] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hPv _) hCb)
  have hτE : τE ∈ Icc τL τE := ⟨hτ, le_rfl⟩
  have hmap2 : ∀ z z', ‖z - baseL q τL‖ ≤ δ₁ → ‖z' - baseL q τL‖ ≤ δ₁ →
      ‖transitMap τL τE z' - transitMap τL τE z‖ ≤ Cb * P * (NQ + 1) * ‖z' - z‖ := by
    intro z z' hz hz'
    rw [transitMap_sub_transitMap]
    exact aux2 _ _ (norm_nonneg _) ((hQv _).trans
      (mul_le_mul_of_nonneg_left (hbd2 z z' hz hz' τE hτE) hNQ0))
  refine ⟨δ₁, hδ₁0, Cb * P * (NQ + 1), by positivity, fun z hz => ?_,
    fun z z' hz hz' => ⟨fun t ht => aux _ _ (norm_nonneg _) (hbd2 z z' hz hz' t ht),
      hmap2 z z' hz hz'⟩, ?_⟩
  · obtain ⟨hl, hs⟩ := hspec z hz
    refine ⟨⟨hl, hs⟩, fun y ⟨hyl, hy⟩ t ht => ?_,
      fun t ht => aux _ _ (norm_nonneg _) (hbd z hz t ht), ?_⟩
    · exact huniq y _ hy hs (by rw [hyl]; exact (hsmall z hz).trans hmc) (by rw [hyl, hl]) t ht
    · rw [transitMap_sub]
      exact aux2 _ _ (norm_nonneg _) ((hQv _).trans
        (mul_le_mul_of_nonneg_left (hbd z hz τE hτE) hNQ0))
  · have hlip : LipschitzOnWith (Real.toNNReal (Cb * P * (NQ + 1))) (transitMap τL τE)
        (closedBall (baseL q τL) δ₁) := by
      refine LipschitzOnWith.of_dist_le_mul fun z' hz' z hz => ?_
      rw [mem_closedBall, dist_eq_norm] at hz hz'
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      exact hmap2 z z' hz hz'
    exact hlip.continuousOn

/-- A radius `δ ≤ δ₁` with `C δ < η`. -/
lemma exists_small {δ₁ C η : ℝ} (hδ₁ : 0 < δ₁) (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ δ > 0, δ ≤ δ₁ ∧ C * δ < η := by
  refine ⟨min δ₁ (η / (C + 1)), lt_min hδ₁ (by positivity), min_le_left _ _, ?_⟩
  have h1 : C * min δ₁ (η / (C + 1)) ≤ C * (η / (C + 1)) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hC
  have h2 : C * (η / (C + 1)) < η := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **(T1) Admissibility at the entrance of the box at `E⁺`.** If the transit map is
`C`-Lipschitz around the base point on the `δ₁`-ball (as `transit_lipschitz` gives), then on a
smaller ball the stable coordinate of `transitMap` keeps the admissibility margin of the stable
graph `ΨE`: `‖zE.2‖ + ℓE ρE / (vE / 4) ≤ ρE` (in fact `<`). -/
theorem transit_admissible {q : ℝ → State} {τL τE : ℝ} {ℓE ρE LE : ℝ}
    {ΨE : EulerFrame.E4 → EulerFrame.E2} {B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2}
    (hF : FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
      (vE / 4) ℓE ρE LE ΨE τE B₀)
    {δ₁ C : ℝ} (hδ₁ : 0 < δ₁) (hC : 0 ≤ C)
    (hlip : ∀ z, ‖z - baseL q τL‖ ≤ δ₁ →
      ‖transitMap τL τE z - baseE q τE‖ ≤ C * ‖z - baseL q τL‖) :
    ∃ δ > 0, δ ≤ δ₁ ∧ ∀ z, ‖z - baseL q τL‖ ≤ δ →
      ‖(transitMap τL τE z).2‖ + ℓE * ρE / (vE / 4) < ρE := by
  have hs : ‖(baseE q τE).2‖ + ℓE * ρE / (vE / 4) < ρE := hF.strict
  obtain ⟨δ, hδ, hδδ, hCδ⟩ := exists_small hδ₁ hC (sub_pos.mpr hs)
  refine ⟨δ, hδ, hδδ, fun z hz => ?_⟩
  have h1 := hlip z (hz.trans hδδ)
  have h2 : ‖(transitMap τL τE z).2 - (baseE q τE).2‖ ≤ ‖transitMap τL τE z - baseE q τE‖ :=
    norm_snd_le (transitMap τL τE z - baseE q τE)
  have h3 : C * ‖z - baseL q τL‖ ≤ C * δ := mul_le_mul_of_nonneg_left hz hC
  have h4 := norm_le_insert' (transitMap τL τE z).2 (baseE q τE).2
  linarith

/-- **(T1) The entrance point lies in the open box at `E⁺`** when `LE ≤ 1` (as for the boxes of
`setup_Eplus`, or `transit_rank_connecting` with `L₀ ≤ 1`). -/
theorem transit_in_box {q : ℝ → State} {τL τE : ℝ} {ℓE LE ρE : ℝ}
    {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}
    {B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2}
    (hBE : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      vE (vE / 4) ℓE LE ρE ΦE ΨE)
    (hF : FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
      (vE / 4) ℓE ρE LE ΨE τE B₀) (hLE1 : LE ≤ 1)
    {δ₁ C : ℝ} (hδ₁ : 0 < δ₁) (hC : 0 ≤ C)
    (hlip : ∀ z, ‖z - baseL q τL‖ ≤ δ₁ →
      ‖transitMap τL τE z - baseE q τE‖ ≤ C * ‖z - baseL q τL‖) :
    ∃ δ > 0, δ ≤ δ₁ ∧ ∀ z, ‖z - baseL q τL‖ ≤ δ → ‖transitMap τL τE z‖ < ρE := by
  have hs : ‖(baseE q τE).2‖ + ℓE * ρE / (vE / 4) < ρE := hF.strict
  have hg : (baseE q τE).1 = ΨE (baseE q τE).2 := hF.graph
  have hv := vE_pos
  have hm0 : 0 ≤ ℓE * ρE / (vE / 4) :=
    div_nonneg (mul_nonneg hBE.hℓ.le hBE.hρ.le) (by linarith)
  have h1 : ‖(baseE q τE).1‖ ≤ ‖(baseE q τE).2‖ := by
    have := hBE.Ψlip (baseE q τE).2 0 hs.le (by rw [norm_zero, zero_add]; linarith [norm_nonneg (baseE q τE).2])
    rw [hBE.Ψzero, sub_zero, sub_zero, ← hg] at this
    have h0 : LE * ‖(baseE q τE).2‖ ≤ ‖(baseE q τE).2‖ := by
      have := mul_le_mul_of_nonneg_right hLE1 (norm_nonneg (baseE q τE).2)
      linarith
    linarith
  have hb : ‖baseE q τE‖ < ρE := by
    rw [Prod.norm_def, max_lt_iff]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨δ, hδ, hδδ, hCδ⟩ := exists_small hδ₁ hC (sub_pos.mpr hb)
  refine ⟨δ, hδ, hδδ, fun z hz => ?_⟩
  have h2 := hlip z (hz.trans hδδ)
  have h3 : C * ‖z - baseL q τL‖ ≤ C * δ := mul_le_mul_of_nonneg_left hz hC
  have h4 := norm_le_insert' (transitMap τL τE z) (baseE q τE)
  linarith

/-! ### (T2) The first-order defect -/

/-- The linear defect `v ↦ (W_E v).1 - B₀ (W_E v).2` of a vector of `ℝ⁶`. -/
noncomputable def defectLin (B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2) (v : Fin 6 → ℝ) :
    EulerFrame.E2 :=
  (EulerFrame.frame v).1 - B₀ (EulerFrame.frame v).2

lemma defectLin_add (B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2) (v w : Fin 6 → ℝ) :
    defectLin B₀ (v + w) = defectLin B₀ v + defectLin B₀ w := by
  simp only [defectLin, map_add, Prod.fst_add, Prod.snd_add]
  abel

lemma norm_defectLin_le (B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2) (v : Fin 6 → ℝ) :
    ‖defectLin B₀ v‖ ≤ (1 + ‖B₀‖) *
      ‖(EulerFrame.frame : (Fin 6 → ℝ) →L[ℝ] EulerFrame.E2 × EulerFrame.E4)‖ * ‖v‖ := by
  have h1 : ‖(EulerFrame.frame v).1‖ ≤ ‖EulerFrame.frame v‖ := norm_fst_le _
  have h2 : ‖(EulerFrame.frame v).2‖ ≤ ‖EulerFrame.frame v‖ := norm_snd_le _
  have h3 : ‖EulerFrame.frame v‖ ≤
      ‖(EulerFrame.frame : (Fin 6 → ℝ) →L[ℝ] EulerFrame.E2 × EulerFrame.E4)‖ * ‖v‖ :=
    ContinuousLinearMap.le_opNorm
      (EulerFrame.frame : (Fin 6 → ℝ) →L[ℝ] EulerFrame.E2 × EulerFrame.E4) v
  have h4 : ‖B₀ (EulerFrame.frame v).2‖ ≤ ‖B₀‖ * ‖(EulerFrame.frame v).2‖ := B₀.le_opNorm _
  have h5 : ‖B₀‖ * ‖(EulerFrame.frame v).2‖ ≤ ‖B₀‖ * ‖EulerFrame.frame v‖ :=
    mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  have h6 : (1 + ‖B₀‖) * ‖EulerFrame.frame v‖ ≤ (1 + ‖B₀‖) *
      (‖(EulerFrame.frame : (Fin 6 → ℝ) →L[ℝ] EulerFrame.E2 × EulerFrame.E4)‖ * ‖v‖) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  calc ‖defectLin B₀ v‖ ≤ ‖(EulerFrame.frame v).1‖ + ‖B₀ (EulerFrame.frame v).2‖ :=
        norm_sub_le _ _
    _ ≤ _ := by rw [← mul_assoc] at h6; linarith

/-- The `ε`-`η` form of a derivative at a point. -/
lemma fderiv_small {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f' x) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ x', ‖x' - x‖ ≤ η → ‖f x' - f x - f' (x' - x)‖ ≤ ε * ‖x' - x‖ := by
  have h := hf.isLittleO.def hε
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨η / 2, by positivity, fun x' hx' => hball ?_⟩
  rw [dist_eq_norm]
  linarith

lemma mul_le_of_le_div' {M e x : ℝ} (hM : 0 ≤ M) (hx : 0 ≤ x) (he : e ≤ x / (M + 1)) :
    M * e ≤ x := by
  have h := (le_div_iff₀ (by linarith : (0 : ℝ) < M + 1)).mp he
  by_cases he0 : 0 ≤ e
  · nlinarith
  · push_neg at he0
    nlinarith

/-- The final combination of the three error terms (real arithmetic). -/
lemma combine {a b D x1 x2 x3 M1 M2 C1 K e1 e2 δ ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hD0 : 0 ≤ D) (hM2 : 0 ≤ M2) (hC1 : 0 ≤ C1) (hK : 0 ≤ K) (hδ0 : 0 ≤ δ)
    (he2 : 0 ≤ e2)
    (hx1 : x1 ≤ M1 * (e1 * a + b)) (hx2 : x2 ≤ M2 * D ^ 2) (hx3 : x3 ≤ e2 * (C1 * D))
    (hD : D ≤ K * a + b) (hDδ : D ≤ (K + 1) * δ)
    (h1 : M1 * e1 ≤ ε / 3) (h2 : M2 * (K + 1) * K * δ ≤ ε / 3) (h3 : C1 * K * e2 ≤ ε / 3)
    (hδ1 : δ ≤ 1) (he21 : e2 ≤ 1) :
    x1 + x2 + x3 ≤ ε * a + (M1 + M2 * (K + 1) + C1) * b := by
  have hDD : D * D ≤ ((K + 1) * δ) * (K * a + b) := mul_le_mul hDδ hD hD0 (by positivity)
  have q1 : M2 * D ^ 2 ≤ M2 * (((K + 1) * δ) * (K * a + b)) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hDD hM2
  have q2 : M2 * (K + 1) * K * δ * a ≤ ε / 3 * a := mul_le_mul_of_nonneg_right h2 ha
  have q3 : M2 * (K + 1) * δ * b ≤ M2 * (K + 1) * 1 * b := by
    have : 0 ≤ M2 * (K + 1) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ1 this) hb
  have q4 : M1 * e1 * a ≤ ε / 3 * a := mul_le_mul_of_nonneg_right h1 ha
  have q5 : e2 * (C1 * D) ≤ e2 * (C1 * (K * a + b)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hC1) he2
  have q6 : C1 * K * e2 * a ≤ ε / 3 * a := mul_le_mul_of_nonneg_right h3 ha
  have q7 : e2 * C1 * b ≤ 1 * C1 * b :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he21 hC1) hb
  nlinarith

/-- **(T2) The first-order defect of the transit.** Let `q` be a solution with a past end in the
box at `L⁻` (shift `τL`, graph `ΦL`, derivative `A₀`) and a future end in the box at `E⁺`
(shift `τE`, graph `ΨE`, derivative `B₀`), and let `Wv`, `Λ` be as in `RankStatement`. Write
`κ₀ = (baseL q τL).1`. There is `C ≥ 0` such that for every `ε > 0` there is `δ₂ > 0` with: for
`‖κ - κ₀‖ ≤ δ₂` and `‖s - ΦL κ‖ ≤ δ₂` the entrance point `zE = transitMap τL τE (κ, s)` satisfies
`‖(zE.1 - ΨE zE.2) - Λ (κ - κ₀)‖ ≤ ε ‖κ - κ₀‖ + C ‖s - ΦL κ‖`. -/
theorem transit_first_order {q : ℝ → State} (hq : IsSol q) {τL τE : ℝ} (hτ : τL ≤ τE)
    {ℓL ρL LL ℓE ρE LE : ℝ} {ΦL : LagrangeFrame.E3 → LagrangeFrame.E3}
    {ΨE : EulerFrame.E4 → EulerFrame.E2}
    {A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3} {B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2}
    (hP : PastEnd fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame
      (√6 / 2) ℓL ρL LL ΦL τL A₀)
    (hF : FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
      (vE / 4) ℓE ρE LE ΨE τE B₀)
    {Wv : LagrangeFrame.E3 →ₗ[ℝ] (ℝ → Fin 6 → ℝ)} {Λ : LagrangeFrame.E3 →ₗ[ℝ] EulerFrame.E2}
    (hWv : ∀ κ, IsVariation q (Wv κ)) (hWL : ∀ κ, LagrangeFrame.frame (Wv κ τL) = (κ, A₀ κ))
    (hΛ : ∀ κ, Λ κ = (EulerFrame.frame (Wv κ τE)).1 - B₀ (EulerFrame.frame (Wv κ τE)).2) :
    ∃ C ≥ 0, ∀ ε > 0, ∃ δ₂ > 0, ∀ κ s : LagrangeFrame.E3,
      ‖κ - (baseL q τL).1‖ ≤ δ₂ → ‖s - ΦL κ‖ ≤ δ₂ →
      ‖((transitMap τL τE (κ, s)).1 - ΨE (transitMap τL τE (κ, s)).2) -
          Λ (κ - (baseL q τL).1)‖ ≤ ε * ‖κ - (baseL q τL).1‖ + C * ‖s - ΦL κ‖ := by
  obtain ⟨δ₁, hδ₁, C₁, hC₁, hT1, -, -⟩ := transit_lipschitz hq hτ
  obtain ⟨δt, hδt, Ct, hCt, htay⟩ := reduced_flow_taylor_transit hq τL τE
  obtain ⟨P, hPn⟩ : ∃ P, P = ‖(LagrangeFrame.frame.symm :
      LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ))‖ := ⟨_, rfl⟩
  obtain ⟨NQ, hNQ⟩ : ∃ N, N = ‖(EulerFrame.frame :
      (Fin 6 → ℝ) →L[ℝ] EulerFrame.E2 × EulerFrame.E4)‖ := ⟨_, rfl⟩
  obtain ⟨NT, hNT⟩ : ∃ N, N = ‖transit q τL τE‖ := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hPn ▸ norm_nonneg _
  have hNQ0 : 0 ≤ NQ := hNQ ▸ norm_nonneg _
  have hNT0 : 0 ≤ NT := hNT ▸ norm_nonneg _
  have hPv : ∀ v, ‖LagrangeFrame.frame.symm v‖ ≤ P * ‖v‖ := fun v => by
    rw [hPn]; exact ContinuousLinearMap.le_opNorm
      (LagrangeFrame.frame.symm : LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ)) v
  have hTv : ∀ v, ‖transit q τL τE v‖ ≤ NT * ‖v‖ := fun v => by
    rw [hNT]; exact (transit q τL τE).le_opNorm v
  have hlin : ∀ v, ‖defectLin B₀ v‖ ≤ (1 + ‖B₀‖) * NQ * ‖v‖ := fun v => by
    rw [hNQ]; exact norm_defectLin_le B₀ v
  have hgL : (baseL q τL).2 = ΦL (baseL q τL).1 := hP.graph
  have hdL : HasFDerivAt ΦL A₀ (baseL q τL).1 := hP.deriv
  have hgE : (baseE q τE).1 = ΨE (baseE q τE).2 := hF.graph
  have hdE : HasFDerivAt ΨE B₀ (baseE q τE).2 := hF.deriv
  obtain ⟨K, hK⟩ : ∃ K, K = 2 + ‖A₀‖ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨M1, hM1⟩ : ∃ M, M = (1 + ‖B₀‖) * NQ * NT * P := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = (1 + ‖B₀‖) * NQ * Ct * P ^ 2 := ⟨_, rfl⟩
  have hM10 : 0 ≤ M1 := by rw [hM1]; positivity
  have hM20 : 0 ≤ M2 := by rw [hM2]; positivity
  refine ⟨M1 + M2 * (K + 1) + C₁, by positivity, fun ε hε => ?_⟩
  have hε3 : 0 ≤ ε / 3 := by positivity
  obtain ⟨ε₁, hε₁⟩ : ∃ e, e = min 1 (ε / 3 / (M1 + 1)) := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; exact lt_min one_pos (by positivity)
  have hε₁1 : ε₁ ≤ 1 := by rw [hε₁]; exact min_le_left _ _
  have hε₁M : M1 * ε₁ ≤ ε / 3 :=
    mul_le_of_le_div' hM10 hε3 (by rw [hε₁]; exact min_le_right _ _)
  obtain ⟨ε₂, hε₂⟩ : ∃ e, e = min 1 (ε / 3 / (C₁ * K + 1)) := ⟨_, rfl⟩
  have hε₂0 : 0 < ε₂ := by rw [hε₂]; exact lt_min one_pos (by positivity)
  have hε₂1 : ε₂ ≤ 1 := by rw [hε₂]; exact min_le_left _ _
  have hε₂M : C₁ * K * ε₂ ≤ ε / 3 :=
    mul_le_of_le_div' (by positivity) hε3 (by rw [hε₂]; exact min_le_right _ _)
  obtain ⟨η₁, hη₁, hΦ⟩ := fderiv_small hdL hε₁0
  obtain ⟨η₂, hη₂, hΨ⟩ := fderiv_small hdE hε₂0
  obtain ⟨δ₂, hδ₂⟩ : ∃ δ, δ = min (min 1 η₁) (min (δ₁ / ((K + 1) + 1))
      (min (δt / (P * (K + 1) + 1)) (min (η₂ / (C₁ * (K + 1) + 1))
        (ε / 3 / (M2 * (K + 1) * K + 1))))) := ⟨_, rfl⟩
  have hδ₂0 : 0 < δ₂ := by
    rw [hδ₂]
    refine lt_min (lt_min one_pos hη₁) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  have hδ₂1 : δ₂ ≤ 1 := by rw [hδ₂]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂η : δ₂ ≤ η₁ := by rw [hδ₂]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδ₂a : δ₂ ≤ δ₁ / ((K + 1) + 1) := by
    rw [hδ₂]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂b : δ₂ ≤ δt / (P * (K + 1) + 1) := by
    rw [hδ₂]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₂c : δ₂ ≤ η₂ / (C₁ * (K + 1) + 1) := by
    rw [hδ₂]; exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ₂d : δ₂ ≤ ε / 3 / (M2 * (K + 1) * K + 1) := by
    rw [hδ₂]; exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hδ₂A : (K + 1) * δ₂ ≤ δ₁ := mul_le_of_le_div' (by positivity) hδ₁.le hδ₂a
  have hδ₂B : P * (K + 1) * δ₂ ≤ δt := mul_le_of_le_div' (by positivity) hδt.le hδ₂b
  have hδ₂C : C₁ * (K + 1) * δ₂ ≤ η₂ := mul_le_of_le_div' (by positivity) hη₂.le hδ₂c
  have hδ₂D : M2 * (K + 1) * K * δ₂ ≤ ε / 3 := mul_le_of_le_div' (by positivity) hε3 hδ₂d
  refine ⟨δ₂, hδ₂0, fun κ s ha hb => ?_⟩
  obtain ⟨a, ha'⟩ : ∃ x, x = ‖κ - (baseL q τL).1‖ := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ x, x = ‖s - ΦL κ‖ := ⟨_, rfl⟩
  rw [← ha', ← hb']
  rw [← ha'] at ha
  rw [← hb'] at hb
  have ha0 : 0 ≤ a := ha' ▸ norm_nonneg _
  have hb0 : 0 ≤ b := hb' ▸ norm_nonneg _
  have hK1 : 1 ≤ K := by rw [hK]; linarith [norm_nonneg A₀]
  -- the remainder of the unstable graph
  have hrem : ‖ΦL κ - ΦL (baseL q τL).1 - A₀ (κ - (baseL q τL).1)‖ ≤ ε₁ * a := by
    rw [ha']; exact hΦ κ (by rw [← ha']; exact ha.trans hδ₂η)
  obtain ⟨r, hr⟩ : ∃ r, r = s - (baseL q τL).2 - A₀ (κ - (baseL q τL).1) := ⟨_, rfl⟩
  have hr_eq : r = (s - ΦL κ) + (ΦL κ - ΦL (baseL q τL).1 - A₀ (κ - (baseL q τL).1)) := by
    rw [hr, hgL]; abel
  have hrn : ‖r‖ ≤ ε₁ * a + b := by
    have := norm_add_le (s - ΦL κ) (ΦL κ - ΦL (baseL q τL).1 - A₀ (κ - (baseL q τL).1))
    rw [← hr_eq, ← hb'] at this
    linarith
  -- the initial displacement
  have hdsplit : (κ, s) - baseL q τL =
      (κ - (baseL q τL).1, A₀ (κ - (baseL q τL).1)) + ((0 : LagrangeFrame.E3), r) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sub, Prod.fst_add, add_zero]
    · simp only [Prod.snd_sub, Prod.snd_add]
      rw [hr]; abel
  have hdn : ‖(κ, s) - baseL q τL‖ ≤ K * a + b := by
    rw [Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub]
    have h1 : s - (baseL q τL).2 = r + A₀ (κ - (baseL q τL).1) := by rw [hr]; abel
    have h2 : ‖A₀ (κ - (baseL q τL).1)‖ ≤ ‖A₀‖ * a := by rw [ha']; exact A₀.le_opNorm _
    have h3 : ‖s - (baseL q τL).2‖ ≤ ‖r‖ + ‖A₀ (κ - (baseL q τL).1)‖ := by
      rw [h1]; exact norm_add_le _ _
    have h4 : ε₁ * a ≤ 1 * a := mul_le_mul_of_nonneg_right hε₁1 ha0
    have h5 : a ≤ K * a := le_mul_of_one_le_left ha0 hK1
    refine max_le ?_ ?_
    · rw [← ha']; linarith
    · rw [hK]; linarith
  have hdδ : ‖(κ, s) - baseL q τL‖ ≤ (K + 1) * δ₂ := by
    have : K * a ≤ K * δ₂ := mul_le_mul_of_nonneg_left ha hK0
    linarith
  have hz1 : ‖(κ, s) - baseL q τL‖ ≤ δ₁ := hdδ.trans hδ₂A
  obtain ⟨⟨hl, hs⟩, -, -, hmap⟩ := hT1 (κ, s) hz1
  have hyl : transitSol τL τE (κ, s) τL - (q τL).toVec =
      LagrangeFrame.frame.symm ((κ, s) - baseL q τL) := by rw [hl, dataVec_sub]
  have hyln : ‖transitSol τL τE (κ, s) τL - (q τL).toVec‖ ≤ P * ‖(κ, s) - baseL q τL‖ := by
    rw [hyl]; exact hPv _
  have hsmall : ‖transitSol τL τE (κ, s) τL - (q τL).toVec‖ ≤ δt := by
    have := mul_le_mul_of_nonneg_left hdδ hP0
    have e : P * ((K + 1) * δ₂) = P * (K + 1) * δ₂ := by ring
    linarith
  have hR := htay _ hs hsmall τE ⟨hτ, le_rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R, R = transitSol τL τE (κ, s) τE - (q τE).toVec -
      transit q τL τE (transitSol τL τE (κ, s) τL - (q τL).toVec) := ⟨_, rfl⟩
  rw [← hRdef] at hR
  obtain ⟨u, hu⟩ : ∃ u, u = LagrangeFrame.frame.symm ((0 : LagrangeFrame.E3), r) := ⟨_, rfl⟩
  have hW : Wv (κ - (baseL q τL).1) τL =
      LagrangeFrame.frame.symm (κ - (baseL q τL).1, A₀ (κ - (baseL q τL).1)) := by
    rw [← hWL]; exact (LagrangeFrame.frame.symm_apply_apply _).symm
  have htr : transit q τL τE (transitSol τL τE (κ, s) τL - (q τL).toVec) =
      Wv (κ - (baseL q τL).1) τE + transit q τL τE u := by
    rw [hyl, hdsplit, map_add, ← hW, ← hu, map_add, transit_apply hq (hWv _) τL τE]
  have hyE : transitSol τL τE (κ, s) τE - (q τE).toVec =
      Wv (κ - (baseL q τL).1) τE + transit q τL τE u + R := by
    rw [hRdef, htr]; abel
  -- the entrance point
  obtain ⟨wE, hwE⟩ : ∃ w, w = transitMap τL τE (κ, s) - baseE q τE := ⟨_, rfl⟩
  have hz1' : (transitMap τL τE (κ, s)).1 = (baseE q τE).1 + wE.1 := by
    rw [hwE, Prod.fst_sub]; abel
  have hz2' : (transitMap τL τE (κ, s)).2 = (baseE q τE).2 + wE.2 := by
    rw [hwE, Prod.snd_sub]; abel
  have hwQ : wE = EulerFrame.frame (transitSol τL τE (κ, s) τE - (q τE).toVec) := by
    rw [hwE, transitMap_sub]
  have hlinw : defectLin B₀ (transitSol τL τE (κ, s) τE - (q τE).toVec) = wE.1 - B₀ wE.2 := by
    rw [hwQ]; rfl
  have hΛ' : Λ (κ - (baseL q τL).1) = defectLin B₀ (Wv (κ - (baseL q τL).1) τE) :=
    hΛ _
  have key : ((transitMap τL τE (κ, s)).1 - ΨE (transitMap τL τE (κ, s)).2) -
      Λ (κ - (baseL q τL).1) = defectLin B₀ (transit q τL τE u) + defectLin B₀ R -
        (ΨE ((baseE q τE).2 + wE.2) - ΨE (baseE q τE).2 - B₀ wE.2) := by
    have h1 : wE.1 = B₀ wE.2 + (defectLin B₀ (Wv (κ - (baseL q τL).1) τE) +
        defectLin B₀ (transit q τL τE u) + defectLin B₀ R) := by
      rw [← defectLin_add, ← defectLin_add, ← hyE, hlinw]; abel
    rw [hz1', hz2', hΛ', hgE, h1]; abel
  -- the three error terms
  have hu0 : ‖((0 : LagrangeFrame.E3), r)‖ = ‖r‖ := by
    rw [Prod.norm_def, norm_zero]; exact max_eq_right (norm_nonneg _)
  have hun : ‖u‖ ≤ P * ‖r‖ := by rw [hu, ← hu0]; exact hPv _
  have hx1 : ‖defectLin B₀ (transit q τL τE u)‖ ≤ M1 * (ε₁ * a + b) := by
    have h1 := hlin (transit q τL τE u)
    have h2 : ‖transit q τL τE u‖ ≤ NT * (P * (ε₁ * a + b)) :=
      (hTv u).trans (mul_le_mul_of_nonneg_left (hun.trans
        (mul_le_mul_of_nonneg_left hrn hP0)) hNT0)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (1 + ‖B₀‖) * NQ)
    have e : (1 + ‖B₀‖) * NQ * (NT * (P * (ε₁ * a + b))) = M1 * (ε₁ * a + b) := by
      rw [hM1]; ring
    linarith
  have hx2 : ‖defectLin B₀ R‖ ≤ M2 * ‖(κ, s) - baseL q τL‖ ^ 2 := by
    have h1 := hlin R
    have h2 : ‖transitSol τL τE (κ, s) τL - (q τL).toVec‖ ^ 2 ≤
        (P * ‖(κ, s) - baseL q τL‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyln 2
    have h3 : ‖R‖ ≤ Ct * (P * ‖(κ, s) - baseL q τL‖) ^ 2 :=
      hR.trans (mul_le_mul_of_nonneg_left h2 hCt)
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (1 + ‖B₀‖) * NQ)
    have e : (1 + ‖B₀‖) * NQ * (Ct * (P * ‖(κ, s) - baseL q τL‖) ^ 2) =
        M2 * ‖(κ, s) - baseL q τL‖ ^ 2 := by rw [hM2]; ring
    linarith
  have hw2 : ‖wE.2‖ ≤ C₁ * ‖(κ, s) - baseL q τL‖ := by
    have := norm_snd_le wE
    rw [hwE] at this ⊢
    exact this.trans hmap
  have hw2η : ‖wE.2‖ ≤ η₂ := by
    have := mul_le_mul_of_nonneg_left hdδ hC₁
    have e : C₁ * ((K + 1) * δ₂) = C₁ * (K + 1) * δ₂ := by ring
    linarith
  have hx3 : ‖ΨE ((baseE q τE).2 + wE.2) - ΨE (baseE q τE).2 - B₀ wE.2‖ ≤
      ε₂ * (C₁ * ‖(κ, s) - baseL q τL‖) := by
    have h := hΨ ((baseE q τE).2 + wE.2) (by rw [add_sub_cancel_left]; exact hw2η)
    rw [add_sub_cancel_left] at h
    exact h.trans (mul_le_mul_of_nonneg_left hw2 hε₂0.le)
  rw [key]
  have hn : ‖defectLin B₀ (transit q τL τE u) + defectLin B₀ R -
      (ΨE ((baseE q τE).2 + wE.2) - ΨE (baseE q τE).2 - B₀ wE.2)‖ ≤
      ‖defectLin B₀ (transit q τL τE u)‖ + ‖defectLin B₀ R‖ +
        ‖ΨE ((baseE q τE).2 + wE.2) - ΨE (baseE q τE).2 - B₀ wE.2‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  exact hn.trans (combine ha0 hb0 (norm_nonneg _) hM20 hC₁ hK0 hδ₂0.le hε₂0.le hx1 hx2 hx3
    hdn hdδ hε₁M hδ₂D hε₂M hδ₂1 hε₂1)

/-- **(T2) Along the line `κ₀ + μ • e`, after a functional `φ` of norm at most one.** With the
hypotheses of `transit_first_order` and a unit vector `e`:
`|φ (zE.1 - ΨE zE.2) - μ φ (Λ e)| ≤ ε |μ| + C ‖s - ΦL (κ₀ + μ • e)‖` for `|μ| ≤ δ₂` and
`‖s - ΦL (κ₀ + μ • e)‖ ≤ δ₂`, where `zE = transitMap τL τE (κ₀ + μ • e, s)`. -/
theorem transit_first_order_line {q : ℝ → State} (hq : IsSol q) {τL τE : ℝ} (hτ : τL ≤ τE)
    {ℓL ρL LL ℓE ρE LE : ℝ} {ΦL : LagrangeFrame.E3 → LagrangeFrame.E3}
    {ΨE : EulerFrame.E4 → EulerFrame.E2}
    {A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3} {B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2}
    (hP : PastEnd fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame
      (√6 / 2) ℓL ρL LL ΦL τL A₀)
    (hF : FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
      (vE / 4) ℓE ρE LE ΨE τE B₀)
    {Wv : LagrangeFrame.E3 →ₗ[ℝ] (ℝ → Fin 6 → ℝ)} {Λ : LagrangeFrame.E3 →ₗ[ℝ] EulerFrame.E2}
    (hWv : ∀ κ, IsVariation q (Wv κ)) (hWL : ∀ κ, LagrangeFrame.frame (Wv κ τL) = (κ, A₀ κ))
    (hΛ : ∀ κ, Λ κ = (EulerFrame.frame (Wv κ τE)).1 - B₀ (EulerFrame.frame (Wv κ τE)).2)
    {e : LagrangeFrame.E3} (he : ‖e‖ = 1) {φ : EulerFrame.E2 →L[ℝ] ℝ} (hφ : ‖φ‖ ≤ 1) :
    ∃ C ≥ 0, ∀ ε > 0, ∃ δ₂ > 0, ∀ (μ : ℝ) (s : LagrangeFrame.E3),
      |μ| ≤ δ₂ → ‖s - ΦL ((baseL q τL).1 + μ • e)‖ ≤ δ₂ →
      |φ ((transitMap τL τE ((baseL q τL).1 + μ • e, s)).1 -
          ΨE (transitMap τL τE ((baseL q τL).1 + μ • e, s)).2) - μ * φ (Λ e)| ≤
        ε * |μ| + C * ‖s - ΦL ((baseL q τL).1 + μ • e)‖ := by
  obtain ⟨C, hC, H⟩ := transit_first_order hq hτ hP hF hWv hWL hΛ
  refine ⟨C, hC, fun ε hε => ?_⟩
  obtain ⟨δ₂, hδ₂, H2⟩ := H ε hε
  refine ⟨δ₂, hδ₂, fun μ s hμ hs => ?_⟩
  have hk : (baseL q τL).1 + μ • e - (baseL q τL).1 = μ • e := by abel
  have hkn : ‖μ • e‖ = |μ| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  have h := H2 ((baseL q τL).1 + μ • e) s (by rw [hk, hkn]; exact hμ) hs
  rw [hk, hkn] at h
  have hl : φ (Λ (μ • e)) = μ * φ (Λ e) := by rw [map_smul, map_smul, smul_eq_mul]
  rw [← hl, ← map_sub, ← Real.norm_eq_abs]
  refine (φ.le_opNorm _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) hφ).trans h

/-- **(T2) Chained with the rank statement.** For a solution `q` with the two ends `hP`, `hF`
and `RankStatement q τL τE A₀ B₀` (as returned by `ConnectingData.transit_rank_connecting`), the
family `Wv`, the defect `Λ`, the unit vector `e` and the functional `φ` of the rank statement
satisfy the first-order estimate of the nonlinear transit in both forms. -/
theorem transit_defect_of_rank {q : ℝ → State} (hq : IsSol q) {τL τE : ℝ} (hτ : τL ≤ τE)
    {ℓL ρL LL ℓE ρE LE : ℝ} {ΦL : LagrangeFrame.E3 → LagrangeFrame.E3}
    {ΨE : EulerFrame.E4 → EulerFrame.E2}
    {A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3} {B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2}
    (hP : PastEnd fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame
      (√6 / 2) ℓL ρL LL ΦL τL A₀)
    (hF : FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
      (vE / 4) ℓE ρE LE ΨE τE B₀)
    (hR : RankStatement q τL τE A₀ B₀) :
    ∃ (Wv : LagrangeFrame.E3 →ₗ[ℝ] (ℝ → Fin 6 → ℝ))
      (Λ : LagrangeFrame.E3 →ₗ[ℝ] EulerFrame.E2) (e : LagrangeFrame.E3)
      (φ : EulerFrame.E2 →L[ℝ] ℝ),
      (∀ κ, IsVariation q (Wv κ)) ∧ (∀ κ, LagrangeFrame.frame (Wv κ τL) = (κ, A₀ κ)) ∧
      (∀ κ, Λ κ = (EulerFrame.frame (Wv κ τE)).1 - B₀ (EulerFrame.frame (Wv κ τE)).2) ∧
      ‖e‖ = 1 ∧ ‖φ‖ ≤ 1 ∧ φ (Λ e) ≠ 0 ∧
      (∃ C ≥ 0, ∀ ε > 0, ∃ δ₂ > 0, ∀ κ s : LagrangeFrame.E3,
        ‖κ - (baseL q τL).1‖ ≤ δ₂ → ‖s - ΦL κ‖ ≤ δ₂ →
        ‖((transitMap τL τE (κ, s)).1 - ΨE (transitMap τL τE (κ, s)).2) -
            Λ (κ - (baseL q τL).1)‖ ≤ ε * ‖κ - (baseL q τL).1‖ + C * ‖s - ΦL κ‖) ∧
      (∃ C ≥ 0, ∀ ε > 0, ∃ δ₂ > 0, ∀ (μ : ℝ) (s : LagrangeFrame.E3),
        |μ| ≤ δ₂ → ‖s - ΦL ((baseL q τL).1 + μ • e)‖ ≤ δ₂ →
        |φ ((transitMap τL τE ((baseL q τL).1 + μ • e, s)).1 -
            ΨE (transitMap τL τE ((baseL q τL).1 + μ • e, s)).2) - μ * φ (Λ e)| ≤
          ε * |μ| + C * ‖s - ΦL ((baseL q τL).1 + μ • e)‖) := by
  obtain ⟨Wv, Λ, hWv, hWL, -, hΛ, -, -, -, -, e, φ, he, hφ, hne, -, -⟩ := hR
  exact ⟨Wv, Λ, e, φ, hWv, hWL, hΛ, he, hφ, hne,
    transit_first_order hq hτ hP hF hWv hWL hΛ,
    transit_first_order_line hq hτ hP hF hWv hWL hΛ he hφ⟩

/-! ### (T3) The energy coordinate through the transit -/

/-- The energy relation `G` of the reduced state with coordinates `w`. -/
noncomputable def Gv (w : Fin 6 → ℝ) : ℝ := (State.ofVec w).G

/-- The rate of the energy law `G' = λ G`: `λ = 3 v - 2 Re β₁` (`IsSol.hasDerivAt_G`). -/
noncomputable def lam (w : Fin 6 → ℝ) : ℝ := 3 * (State.ofVec w).v - 2 * (State.ofVec w).a

lemma lam_eq (w : Fin 6 → ℝ) :
    lam w = 3 * ((w 2 + w 0 * w 4 + w 1 * w 5) / (1 + w 0 ^ 2 + w 1 ^ 2)) - 2 * w 2 := rfl

lemma contDiff_lam : ContDiff ℝ 1 lam := by
  have hc : ∀ i : Fin 6, ContDiff ℝ 1 (fun w : Fin 6 → ℝ => w i) := fun i =>
    contDiff_apply ℝ ℝ i
  have h : ContDiff ℝ 1 (fun w : Fin 6 → ℝ =>
      3 * ((w 2 + w 0 * w 4 + w 1 * w 5) / (1 + w 0 ^ 2 + w 1 ^ 2)) - 2 * w 2) :=
    (contDiff_const.mul (ContDiff.div (((hc 2).add ((hc 0).mul (hc 4))).add ((hc 1).mul (hc 5)))
      ((contDiff_const.add ((hc 0).pow 2)).add ((hc 1).pow 2)) (fun w => by positivity))).sub
      (contDiff_const.mul (hc 2))
  exact h

/-- **The energy law along a curve in `ℝ⁶`.** -/
theorem hasDerivAt_Gv {y : ℝ → Fin 6 → ℝ} {t : ℝ} (hy : HasDerivAt y (fieldVec (y t)) t)
    (hreg : (State.ofVec (y t)).Regular) :
    HasDerivAt (fun t => Gv (y t)) (lam (y t) * Gv (y t)) t := by
  have hc : ∀ i, HasDerivAt (fun t => y t i) (fieldVec (y t) i) t := hasDerivAt_pi.mp hy
  have h := hasDerivAt_G_of_components (q := fun t => State.ofVec (y t))
    (dx := (State.ofVec (y t)).field.x) (dy := (State.ofVec (y t)).field.y)
    (da := (State.ofVec (y t)).field.a) (db := (State.ofVec (y t)).field.b)
    (dc := (State.ofVec (y t)).field.c) (dd := (State.ofVec (y t)).field.d)
    (hc 0) (hc 1) (hc 2) (hc 3) (hc 4) (hc 5) hreg.1 hreg.2
  rw [State.Gdot_field _ hreg.1 hreg.2] at h
  exact h

/-- **The energy along a solution on `[l, r]`**: `G (y r) = G (y l) exp (∫_l^r λ (y t) dt)`. -/
theorem Gv_eq_mul_exp {y : ℝ → Fin 6 → ℝ} {l r : ℝ} (hlr : l ≤ r)
    (hy : ∀ t ∈ Icc l r, HasDerivAt y (fieldVec (y t)) t)
    (hreg : ∀ t ∈ Icc l r, (State.ofVec (y t)).Regular) :
    Gv (y r) = Gv (y l) * Real.exp (∫ t in l..r, lam (y t)) := by
  have hT : 0 ≤ r - l := by linarith
  have hmem : ∀ u ∈ Icc (0 : ℝ) (r - l), u + l ∈ Icc l r := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hyc : ContinuousOn y (Icc l r) := fun t ht =>
    (hy t ht).continuousAt.continuousWithinAt
  have hμ : ContinuousOn (fun u => lam (y (u + l))) (Icc 0 (r - l)) :=
    contDiff_lam.continuous.comp_continuousOn
      (hyc.comp (continuous_add_right l).continuousOn hmem)
  have hg : ∀ u ∈ Icc (0 : ℝ) (r - l), HasDerivAt (fun u => Gv (y (u + l)))
      (lam (y (u + l)) * Gv (y (u + l))) u := fun u hu =>
    HasDerivAt.comp_add_const (f := fun t => Gv (y t)) u l
      (hasDerivAt_Gv (hy _ (hmem u hu)) (hreg _ (hmem u hu)))
  have h := scalar_linear_ode hT hμ hg
  rw [intervalIntegral.integral_comp_add_right (fun t => lam (y t)) l, zero_add,
    sub_add_cancel] at h
  exact h

/-- **(T3) The energy coordinate through the transit.** For a solution `q` and `τL ≤ τE`: the
connecting orbit satisfies `G (q τE) = G (q τL) exp (I₀)` with `I₀ = ∫_{τL}^{τE} λ (q t)`, and
there are `δ₃ > 0`, `C ≥ 0` such that for data `z` with `‖z - baseL q τL‖ ≤ δ₃` the transit
solution stays regular, `G (y τE) = G (y τL) exp (I)` with `I = ∫_{τL}^{τE} λ (y t)`,
`|I - I₀| ≤ C ‖z - baseL q τL‖` (so the multiplier is within the factor
`exp (± C ‖z - baseL q τL‖)` of the base multiplier `exp I₀`), and for `G (y τL) ≥ 0`:
`exp (I₀ - C δ₃) G (y τL) ≤ G (y τE) ≤ exp (I₀ + C δ₃) G (y τL)`. For a connecting orbit `G`
vanishes along `q` (`IsConnecting.G_eq_zero`), so the first statement is `0 = 0` and the
content is the multiplier form. -/
theorem transit_energy {q : ℝ → State} (hq : IsSol q) {τL τE : ℝ} (hτ : τL ≤ τE) :
    (q τE).G = (q τL).G * Real.exp (∫ t in τL..τE, lam (q t).toVec) ∧
    ∃ δ₃ > 0, ∃ C ≥ 0, ∀ z, ‖z - baseL q τL‖ ≤ δ₃ →
      (∀ t ∈ Icc τL τE, (State.ofVec (transitSol τL τE z t)).Regular) ∧
      Gv (transitSol τL τE z τE) =
        Gv (dataVec z) * Real.exp (∫ t in τL..τE, lam (transitSol τL τE z t)) ∧
      |(∫ t in τL..τE, lam (transitSol τL τE z t)) - ∫ t in τL..τE, lam (q t).toVec| ≤
        C * ‖z - baseL q τL‖ ∧
      Real.exp ((∫ t in τL..τE, lam (q t).toVec) - C * ‖z - baseL q τL‖) ≤
        Real.exp (∫ t in τL..τE, lam (transitSol τL τE z t)) ∧
      Real.exp (∫ t in τL..τE, lam (transitSol τL τE z t)) ≤
        Real.exp ((∫ t in τL..τE, lam (q t).toVec) + C * ‖z - baseL q τL‖) ∧
      (0 ≤ Gv (dataVec z) →
        Real.exp ((∫ t in τL..τE, lam (q t).toVec) - C * δ₃) * Gv (dataVec z) ≤
          Gv (transitSol τL τE z τE) ∧
        Gv (transitSol τL τE z τE) ≤
          Real.exp ((∫ t in τL..τE, lam (q t).toVec) + C * δ₃) * Gv (dataVec z)) := by
  have hq0 : ∀ t ∈ Icc τL τE, HasDerivAt (fun t => (q t).toVec) (fieldVec (q t).toVec) t :=
    fun t _ => hq.hasDerivAt_toVec t
  refine ⟨Gv_eq_mul_exp (y := fun t => (q t).toVec) hτ hq0 (fun t _ => hq.reg t), ?_⟩
  obtain ⟨δ₁, hδ₁, C₁, hC₁, hT1, -, -⟩ := transit_lipschitz hq hτ
  -- a tube of regular states around the orbit, inside a closed ball
  have hK0 : IsCompact ((fun t => (q t).toVec) '' Icc τL τE) :=
    isCompact_Icc.image (sol_continuous_toVec hq)
  have hK0U : (fun t => (q t).toVec) '' Icc τL τE ⊆
      {w : Fin 6 → ℝ | (State.ofVec w).Regular} := by
    rintro _ ⟨t, _, rfl⟩
    exact hq.reg t
  obtain ⟨ρr, hρr, hsub⟩ := hK0.exists_cthickening_subset_open isOpen_regular hK0U
  obtain ⟨B, hB⟩ := hK0.isBounded.subset_closedBall 0
  have hqB : ∀ t ∈ Icc τL τE, ‖(q t).toVec‖ ≤ B := fun t ht => by
    have := hB (mem_image_of_mem (fun t => (q t).toVec) ht)
    rwa [mem_closedBall, dist_zero_right] at this
  -- the rate is Lipschitz on the closed ball of radius `B + ρr`
  obtain ⟨S, hS⟩ : ∃ S : Set (Fin 6 → ℝ), S = closedBall 0 (B + ρr) := ⟨_, rfl⟩
  have hSc : IsCompact S := by rw [hS]; exact isCompact_closedBall _ _
  obtain ⟨K1, hK1⟩ := hSc.exists_bound_of_continuousOn
    (contDiff_lam.continuous_fderiv one_ne_zero).continuousOn
  have hlamL : ∀ z ∈ S, ∀ w ∈ S, |lam z - lam w| ≤ max K1 0 * ‖z - w‖ := by
    intro z hz w hw
    rw [← Real.norm_eq_abs]
    refine (convex_closedBall (0 : Fin 6 → ℝ) (B + ρr)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => contDiff_lam.differentiable one_ne_zero x)
      (fun x hx => (hK1 x (hS ▸ hx)).trans (le_max_left _ _)) (hS ▸ hw) (hS ▸ hz)
  -- the radius
  obtain ⟨δ₃, hδ₃, hδ₃δ, hC₃⟩ := exists_small hδ₁ hC₁ hρr
  obtain ⟨C, hC⟩ : ∃ C, C = max K1 0 * C₁ * (τE - τL) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]; exact mul_nonneg (mul_nonneg (le_max_right _ _) hC₁) (by linarith)
  refine ⟨δ₃, hδ₃, C, hC0, fun z hz => ?_⟩
  obtain ⟨⟨hl, hs⟩, -, hbd, -⟩ := hT1 z (hz.trans hδ₃δ)
  have hnear : ∀ t ∈ Icc τL τE, ‖transitSol τL τE z t - (q t).toVec‖ ≤ ρr := fun t ht =>
    (hbd t ht).trans (le_trans (mul_le_mul_of_nonneg_left hz hC₁) hC₃.le)
  have hreg : ∀ t ∈ Icc τL τE, (State.ofVec (transitSol τL τE z t)).Regular := by
    intro t ht
    refine hsub (closedBall_subset_cthickening
      (mem_image_of_mem (fun t => (q t).toVec) ht) ρr ?_)
    rw [mem_closedBall, dist_eq_norm]
    exact hnear t ht
  have hG := Gv_eq_mul_exp hτ hs hreg
  rw [hl] at hG
  -- the integrals
  have hyS : ∀ t ∈ Icc τL τE, transitSol τL τE z t ∈ S := fun t ht => by
    rw [hS, mem_closedBall, dist_zero_right]
    have := norm_le_insert' (transitSol τL τE z t) (q t).toVec
    linarith [hnear t ht, hqB t ht]
  have hqS : ∀ t ∈ Icc τL τE, (q t).toVec ∈ S := fun t ht => by
    rw [hS, mem_closedBall, dist_zero_right]
    linarith [hqB t ht]
  have hI := PassageRotation.abs_integral_sub_le_of_close hτ
    (fun t ht => (hs t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hq0 t ht).continuousAt.continuousWithinAt) hyS hqS (le_max_right K1 0)
    hlamL hbd
  have hI' : |(∫ t in τL..τE, lam (transitSol τL τE z t)) - ∫ t in τL..τE, lam (q t).toVec| ≤
      C * ‖z - baseL q τL‖ := by
    rw [hC]; linarith
  obtain ⟨I, hIdef⟩ : ∃ I, I = ∫ t in τL..τE, lam (transitSol τL τE z t) := ⟨_, rfl⟩
  obtain ⟨I₀, hI₀⟩ : ∃ I, I = ∫ t in τL..τE, lam (q t).toVec := ⟨_, rfl⟩
  rw [← hIdef, ← hI₀] at hI' ⊢
  rw [← hIdef] at hG
  have hab := abs_le.mp hI'
  have hCz : C * ‖z - baseL q τL‖ ≤ C * δ₃ := mul_le_mul_of_nonneg_left hz hC0
  refine ⟨hreg, hG, hI', Real.exp_le_exp.mpr (by linarith),
    Real.exp_le_exp.mpr (by linarith), fun hG0 => ⟨?_, ?_⟩⟩
  · rw [hG, mul_comm (Gv (dataVec z))]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hG0
  · rw [hG, mul_comm (Gv (dataVec z))]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hG0

/-- Along a connecting orbit `G` vanishes, at both ends of the transit. -/
theorem connecting_G_zero {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (hq : IsConnecting q ψ Δ)
    (τL τE : ℝ) : Gv (q τL).toVec = 0 ∧ Gv (q τE).toVec = 0 :=
  ⟨hq.G_eq_zero τL, hq.G_eq_zero τE⟩

end CollinearScattering.TransitDefect
