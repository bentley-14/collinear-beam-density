import CollinearScattering.ShadowSpine

/-!
# The reduced orbit of a scheme zero

`orbit_of_nonneg`: `OrbitStatement` (SH1 of `ShadowSpine.lean`) with the two sign hypotheses
`0 ≤ T₀` and `0 ≤ S₀` (which `ParamSchemeU` provides). The construction is that of
`AccumulationFinal.exists_reduced_shadow_unif`: the passage at `L⁻`, the transit along the
connecting orbit and the passage at `E⁺`, glued.
-/

open Set Filter Topology Metric

namespace CollinearScattering.MatchingSpine

open CollinearScattering CollinearScattering.Reduced CollinearScattering.ConnectingData
open CollinearScattering.PassageBVP CollinearScattering.Reduced.EulerBendingNative
open CollinearScattering.PassageData CollinearScattering.TransitDefect
open CollinearScattering.EnergyCoordinate CollinearScattering.ReducedShadow
open CollinearScattering.ChainFamily CollinearScattering.ParamSchemeSpec

/-- **SH1 with nonnegative lower bounds `T₀`, `S₀`.** -/
theorem orbit_of_nonneg {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}
    (hB : ReducedShadow.Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE) (K : ChartData ℓE ρE ΦE)
    {θ₀ θ₁ : ℝ} (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL)
      (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE) (ρE := ρE) ΨE)
    (θ : ℝ) (sL : LagrangeFrame.E3) (hsL : ‖sL‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL)
    (μmax T₀ S₀ r Wc Cq tnn ξ₁ μ₁ : ℝ) (hT₀ : 0 ≤ T₀) (hS₀ : 0 ≤ S₀) (v : MatchingScheme.V)
    (hZ : SchemeZero (ℓL := ℓL) (ρL := ρL) K (W.q θ) W.τL W.τE (W.e θ) sL
        μmax T₀ S₀ r Wc Cq tnn ξ₁ μ₁ v) :
    ∃ Y : ℝ → Fin 6 → ℝ, IsZeroOrbit (ℓL := ℓL) (ρL := ρL) ΨL K (W.q θ) W.τL W.τE (W.e θ) sL
      Cq v Y := by
  obtain ⟨hv, -, -, -, -, -, -, -, dκ, dadm, du1, dz, hUE, hpt, dst, dtr⟩ := hZ
  set q := W.q θ with hq
  set τL := W.τL with hτLd
  set τE := W.τE with hτEd
  set e := W.e θ with hed
  have hτ : τL ≤ τE := W.hτ
  obtain ⟨HL, -, HLp⟩ := lagrange_passage hB.hBL hB.regL
  obtain ⟨HE, -, HEp⟩ := euler_passage hB.hBE hB.regE
  have hτ0 : 0 ≤ v 3 := hT₀.trans hv.2.2.2.1
  have hσ0 : 0 ≤ v 5 := hS₀.trans hv.2.2.2.2.2
  obtain ⟨yL, hyL, hyLm, hyL0, hyLσ, -⟩ :=
    HLp (s₀ := sL) (κ := (baseL q τL).1 + v 4 • e) hσ0 hsL dκ
  obtain ⟨yE, hyE, hyEm, hyE0, hyEτ, -⟩ := HEp hτ0 dadm du1
  obtain ⟨tB, htB⟩ : ∃ t, t = v 5 + (τE - τL) := ⟨_, rfl⟩
  have hσB : v 5 ≤ tB := by rw [htB]; linarith only [hτ]
  obtain ⟨f2, hf2d⟩ : ∃ f : ℝ → Fin 6 → ℝ,
      f = fun t => transitSol τL τE (zLv q τL ρL e sL v) (t + (τL - v 5)) := ⟨_, rfl⟩
  have hf2 : ∀ t ∈ Icc (v 5) tB, HasDerivAt f2 (fieldVec (f2 t)) t := by
    intro t ht
    rw [hf2d]
    exact shift_sol (c := τL - v 5) (fun t ht => (dtr t ht).1) t
      ⟨by linarith only [ht.1], by linarith only [ht.2, htB]⟩
  obtain ⟨f3, hf3d⟩ : ∃ f : ℝ → Fin 6 → ℝ, f = fun t => yE (t + -tB) := ⟨_, rfl⟩
  have hf3 : ∀ t ∈ Icc tB (tB + v 3), HasDerivAt f3 (fieldVec (f3 t)) t := by
    intro t ht
    rw [hf3d]
    exact shift_sol (c := -tB) hyE t ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  have hTE : tB + (τL - v 5) = τE := by rw [htB]; ring
  have J23 : f2 tB = f3 tB := by
    rw [hf2d, hf3d]
    show transitSol τL τE (zLv q τL ρL e sL v) (tB + (τL - v 5)) = yE (tB + -tB)
    rw [hTE, show tB + -tB = 0 by ring, hyE0, hUE, Prod.mk.eta]
    exact (ptE_cE (transitSol τL τE (zLv q τL ρL e sL v) τE)).symm
  obtain ⟨g, hgd⟩ : ∃ g : ℝ → Fin 6 → ℝ, g = fun t => if t ≤ tB then f2 t else f3 t :=
    ⟨_, rfl⟩
  have hg : ∀ t ∈ Icc (v 5) (tB + v 3), HasDerivAt g (fieldVec (g t)) t := by
    rw [hgd]; exact glue_sol hf2 hf3 J23
  have J1 : yL (v 5) = g (v 5) := by
    rw [hgd]
    show yL (v 5) = if v 5 ≤ tB then f2 (v 5) else f3 (v 5)
    rw [if_pos hσB, hf2d]
    show yL (v 5) = transitSol τL τE (zLv q τL ρL e sL v) (v 5 + (τL - v 5))
    rw [show v 5 + (τL - v 5) = τL by ring, dst, hyLσ]
  obtain ⟨Y, hYd⟩ : ∃ Y : ℝ → Fin 6 → ℝ, Y = fun t => if t ≤ v 5 then yL t else g t :=
    ⟨_, rfl⟩
  have hY : ∀ t ∈ Icc 0 (tB + v 3), HasDerivAt Y (fieldVec (Y t)) t := by
    rw [hYd]; exact glue_sol hyL hg J1
  have hYL : ∀ t, t ≤ v 5 → Y t = yL t := fun t ht => by rw [hYd]; exact if_pos ht
  have hYM : ∀ t, v 5 ≤ t → t ≤ tB →
      Y t = transitSol τL τE (zLv q τL ρL e sL v) (t + (τL - v 5)) := fun t h1 h2 => by
    rw [hYd]
    show (if t ≤ v 5 then yL t else g t) = _
    rw [ite_ge J1 h1, hgd]
    show (if t ≤ tB then f2 t else f3 t) = _
    rw [if_pos h2, hf2d]
  have hYR : ∀ t, tB ≤ t → Y t = yE (t + -tB) := fun t h1 => by
    rw [hYd]
    show (if t ≤ v 5 then yL t else g t) = _
    rw [ite_ge J1 (hσB.trans h1), hgd]
    show (if t ≤ tB then f2 t else f3 t) = _
    rw [ite_ge J23 h1, hf3d]
  have hreg : ∀ t ∈ Icc 0 (tB + v 3), (State.ofVec (Y t)).Regular := by
    intro t ht
    by_cases h1 : t ≤ v 5
    · rw [hYL t h1]; exact (hyLm t ⟨ht.1, h1⟩).2
    by_cases h2 : t ≤ tB
    · rw [hYM t (le_of_not_ge h1) h2]
      exact (dtr _ ⟨by linarith only [h1, le_of_not_ge h1],
        by linarith only [h2, htB]⟩).2.1
    · rw [hYR t (le_of_not_ge h2)]
      exact (hyEm _ ⟨by linarith only [le_of_not_ge h2],
        by linarith only [ht.2]⟩).2
  subst htB
  have hend : Y (v 5 + (τE - τL) + v 3) = K.chart (v 0) (v 1) (v 2) := by
    rw [hYR _ (by linarith only [hτ0]),
      show v 5 + (τE - τL) + v 3 + -(v 5 + (τE - τL)) = v 3 by ring, hyEτ]
    exact hpt
  have hσfr : LagrangeFrame.frame (Y (v 5) - Lminus.toVec) = zLv q τL ρL e sL v := by
    rw [hYL _ le_rfl, hyLσ]
    show LagrangeFrame.frame (Lminus.toVec + LagrangeFrame.frame.symm (zLv q τL ρL e sL v) -
      Lminus.toVec) = _
    rw [add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply]
  have hBfr : EulerFrame.frame (Y (v 5 + (τE - τL)) - Eplus.toVec) =
      zT q τL τE ρL e sL (v 5) (v 4) := by
    rw [hYM _ hσB le_rfl, hTE]
    rfl
  have h0fr : LagrangeFrame.frame (Y 0 - Lminus.toVec) =
      (ULp ρL (v 5) sL ((baseL q τL).1 + v 4 • e), sL) := by
    rw [hYL 0 hσ0, hyL0, add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨Y, hτ0, hσ0, fun t ht => ⟨hY t ht, hreg t ht⟩, hend, by rw [h0fr], ?_, ?_,
    by rw [hσfr], ?_, by rw [hBfr]; exact dz, ?_,
    by rw [hend]; exact K.adm _ _ _ hv.1 hv.2.1 hv.2.2.1⟩
  · rw [h0fr]; exact lagrange_entrance hB.hBL hσ0 hsL dκ
  · intro t ht
    rw [hYL t ht.2]
    exact (hyLm t ht).1
  · intro t ht
    rw [hYM t ht.1 ht.2]
    exact (dtr _ ⟨by linarith only [ht.1], by linarith only [ht.2]⟩).2.2
  · intro t ht
    rw [hYR t ht.1]
    exact (hyEm _ ⟨by linarith only [ht.1], by linarith only [ht.2]⟩).1

/-- **SH1.** -/
theorem orbit : OrbitStatement := by
  intro ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE hB K θ₀ θ₁ W θ _ sL hsL μmax T₀ S₀ r Wc Cq tnn ξ₁ μ₁ v hT₀ hS₀ hZ
  exact orbit_of_nonneg hB K W θ sL hsL μmax T₀ S₀ r Wc Cq tnn ξ₁ μ₁ hT₀ hS₀ v hZ

end CollinearScattering.MatchingSpine
