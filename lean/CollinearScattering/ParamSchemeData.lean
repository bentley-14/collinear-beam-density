import CollinearScattering.ParamPoint

/-!
# `scheme_data` with constants uniform over the window and over `Sb`

`uniform_scheme_data` is `ReducedShadow.scheme_data` for all the orbits `W.q θ` of a window
family and all the entrance data `sL s`, `s ∈ Sb`, at once: one control region (`μmax`, `T₀`,
`S₀`), one `Cβ`, `H`, `Cq`, the transversality field and the field `z0_near` with constants
independent of `(s, θ)`, and at every control the estimates of `scheme_point`, together with
`‖zL - baseL‖ ≤ δT` for a prescribed `δT > 0` (the radius of `continuousOn_resid`).
-/

open Set Filter Topology Metric

namespace CollinearScattering.ParamScheme

open CollinearScattering CollinearScattering.Reduced CollinearScattering.ConnectingData
open CollinearScattering.PassageBVP CollinearScattering.Reduced.EulerBendingNative
open CollinearScattering.PassageData CollinearScattering.TransitDefect
open CollinearScattering.EnergyCoordinate CollinearScattering.ReducedShadow
open CollinearScattering.ChainFamily CollinearScattering.UniformCompact

noncomputable section

variable {θ₀ θ₁ ℓL LL ρL ℓE LE ρE : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
  {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}

set_option maxHeartbeats 4000000 in
/-- **`scheme_data`, uniformly over the window and over `Sb`.** -/
theorem uniform_scheme_data (hB : Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE)
    (K : ChartData ℓE ρE ΦE)
    (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE)
      (ρE := ρE) ΨE)
    {P : Type*} [TopologicalSpace P] {Sb : Set P} (hSb : IsCompact Sb)
    {sL : P → LagrangeFrame.E3} (hsLc : ContinuousOn sL Sb)
    (hsL : ∀ s ∈ Sb, ‖sL s‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL ∧
      0 < Gvec (Lminus.toVec + LagrangeFrame.frame.symm (ΨL (sL s), sL s)))
    {δT : ℝ} (hδT : 0 < δT) :
    ∃ μmax > 0, ∃ T₀ ≥ 0, ∃ S₀ ≥ 0, ∃ Cβ ≥ 0, ∃ H ≥ 0, ∃ Cq ≥ 0,
      (∀ ε' > 0, ∃ μ₁ > 0, ∀ θ ∈ Icc θ₀ θ₁, ∀ s ∈ Sb,
        ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀, |v 4| ≤ μ₁ →
        |W.φ θ ((zTp W sL v s θ).1 - ΨE (zTp W sL v s θ).2) -
            W.φ θ (W.Λ θ (W.e θ)) * v 4| ≤
          ε' * |v 4| + Cβ * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) ∧
      (∀ η > 0, ∃ μ₁ > 0, ∃ σ₁ : ℝ, ∀ θ ∈ Icc θ₀ θ₁, ∀ s ∈ Sb,
        ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀, |v 4| ≤ μ₁ → σ₁ ≤ v 5 →
        ‖bendE (zTp W sL v s θ).2 - bendP (W.q θ W.τE)‖ ≤ η) ∧
      ∀ θ ∈ Icc θ₀ θ₁, ∀ s ∈ Sb, ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀,
        ‖(baseL (W.q θ) W.τL).1 + v 4 • W.e θ‖ + ℓL * ρL / (√6 / 2) ≤ ρL ∧
        ‖(zTp W sL v s θ).2‖ + ℓE * ρE / (vE / 4) ≤ ρE ∧
        ‖zTp W sL v s θ - baseE (W.q θ) W.τE‖ ≤
          Cq * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) ∧
        ‖zLp W sL v s θ - baseL (W.q θ) W.τL‖ ≤ δT ∧
        ‖bendE (zTp W sL v s θ).2‖ ≤ 2 * ‖bendP (W.q θ W.τE)‖ ∧
        |ellE (UEq W K sL v s θ, (zTp W sL v s θ).2)| ≤ ‖bendP (W.q θ W.τE)‖ ∧
        0 < gam (UEq W K sL v s θ, (zTp W sL v s θ).2) ∧
        0 < gam (zTp W sL v s θ) ∧
        |Real.log (gam (UEq W K sL v s θ, (zTp W sL v s θ).2)) -
          Real.log (gam (zTp W sL v s θ)) - (√6 * v 5 - vE * v 3)| ≤ H ∧
        (W.φ θ (UEq W K sL v s θ) = W.φ θ (zTp W sL v s θ).1 →
          gam (UEq W K sL v s θ, (zTp W sL v s θ).2) = gam (zTp W sL v s θ) →
          UEq W K sL v s θ = (zTp W sL v s θ).1) ∧
        transitSol W.τL W.τE (zLp W sL v s θ) W.τL = dataVec (zLp W sL v s θ) ∧
        (∀ t ∈ Icc W.τL W.τE, HasDerivAt (transitSol W.τL W.τE (zLp W sL v s θ))
            (fieldVec (transitSol W.τL W.τE (zLp W sL v s θ) t)) t ∧
          (State.ofVec (transitSol W.τL W.τE (zLp W sL v s θ) t)).Regular ∧
          ‖transitSol W.τL W.τE (zLp W sL v s θ) t - (W.q θ t).toVec‖ ≤
            Cq * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5))) := by
  have hBL := hB.hBL
  have hBE := hB.hBE
  have hρL := hBL.hρ
  have hρE := hBE.hρ
  have hLL0 := hBL.hL
  have hv := vE_pos
  obtain ⟨δ, hδ, Ct, hCt, HT⟩ := transit_unif W
  obtain ⟨δ₃, hδ₃, Ibd, HE3⟩ := transit_energy_uniform W
  obtain ⟨mL, hmL, HmL⟩ := margin_L W
  obtain ⟨δc, hδcd⟩ : ∃ d, d = min (min δ δ₃) δT := ⟨_, rfl⟩
  have hδc : 0 < δc := by rw [hδcd]; exact lt_min (lt_min hδ hδ₃) hδT
  have hδc1 : δc ≤ δ := by rw [hδcd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδc3 : δc ≤ δ₃ := by rw [hδcd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδcT : δc ≤ δT := by rw [hδcd]; exact min_le_right _ _
  obtain ⟨μa, hμa, σa, hσa, Hc⟩ := composite_core_u hBL hmL hδc
  obtain ⟨Cβ, hCβ, σa2, hσa2, Htr⟩ := transversal_uniform hB W
  obtain ⟨r, hr, Hinj⟩ := inj_uniform hB W
  obtain ⟨δG, hδG, CG, HGv⟩ := gvec_uniform hB hSb hsLc (fun s hs => (hsL s hs).1)
    (fun s hs => (hsL s hs).2)
  obtain ⟨HE, hHE, HEp⟩ := euler_passage hBE hB.regE
  obtain ⟨HL, hHL, HLp⟩ := lagrange_passage hBL hB.regL
  obtain ⟨KG, hKG, MG, HG⟩ := gam_lip hB.regE
  obtain ⟨Cℓ, hCℓ, Hℓ⟩ := hB.ellLip
  obtain ⟨C1, hC1d⟩ : ∃ C, C = Ct * (1 + LL + 2 * ρL) := ⟨_, rfl⟩
  have hC1 : 0 ≤ C1 := by rw [hC1d]; positivity
  have hβ : 0 < LagrangeFrame.bL - 2 * ℓL := by linarith [hBL.gapb]
  have hβ' : 0 < √6 / 2 - 2 * ℓL := by linarith [hBL.gapa]
  have hα : 0 < vE - 2 * ℓE := by linarith [hBE.gapa]
  have hbK : 0 < vE / 4 - 2 * ℓE := by linarith [hBE.gapb]
  have hcz := W.cz_pos
  obtain ⟨η₀, hη₀⟩ : ∃ η, η = min W.cz (min (W.cz / (8 * (Cℓ + 1))) (r / 4)) := ⟨_, rfl⟩
  have hη₀pos : 0 < η₀ := by
    rw [hη₀]; exact lt_min hcz (lt_min (by positivity) (by positivity))
  have hη1 : η₀ ≤ W.cz := by rw [hη₀]; exact min_le_left _ _
  have hη2 : η₀ * (8 * (Cℓ + 1)) ≤ W.cz := by
    have h : η₀ ≤ W.cz / (8 * (Cℓ + 1)) := by
      rw [hη₀]; exact (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity)] at h
  have hη3 : η₀ ≤ r / 4 := by rw [hη₀]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨NL, hNL⟩ : ∃ N, N = ‖(LagrangeFrame.frame.symm :
      LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ))‖ := ⟨_, rfl⟩
  obtain ⟨σE, hσE, HσE⟩ := exists_exp_small (K := C1) hβ (half_pos hη₀pos)
  obtain ⟨σG, hσG, HσG⟩ := exists_exp_small (K := NL * (2 * ρL)) hβ' hδG
  obtain ⟨T1, hT1, HT1'⟩ := exists_exp_small (K := 2 * ρE) hα hη₀pos
  obtain ⟨T2, hT2, HT2⟩ := exists_exp_small (K := KG * (2 * ρE)) hbK (half_pos K.gmin_pos)
  obtain ⟨μmax, hμmax⟩ : ∃ m, m = min μa (η₀ / (2 * (C1 + 1))) := ⟨_, rfl⟩
  have hμpos : 0 < μmax := by rw [hμmax]; exact lt_min hμa (by positivity)
  have hμ1 : μmax ≤ μa := by rw [hμmax]; exact min_le_left _ _
  have hμη : μmax ≤ η₀ / (2 * (C1 + 1)) := by rw [hμmax]; exact min_le_right _ _
  obtain ⟨S₀, hS₀⟩ : ∃ S, S = max (max σa σa2) (max σE σG) := ⟨_, rfl⟩
  have hS1 : σa ≤ S₀ := by rw [hS₀]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hS2 : σa2 ≤ S₀ := by rw [hS₀]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hSE : σE ≤ S₀ := by rw [hS₀]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hSG : σG ≤ S₀ := by rw [hS₀]; exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨T₀, hT₀⟩ : ∃ T, T = max T1 T2 := ⟨_, rfl⟩
  have hT01 : T1 ≤ T₀ := by rw [hT₀]; exact le_max_left _ _
  have hT02 : T2 ≤ T₀ := by rw [hT₀]; exact le_max_right _ _
  obtain ⟨H, hH⟩ : ∃ H, H = HE + HL + (|Real.log (K.gmin / 2)| + |Real.log MG|) +
      (|Real.log CG⁻¹| + |Real.log CG|) + |Ibd| := ⟨_, rfl⟩
  -- the estimates of the composite data at one point
  have core : ∀ θ ∈ Icc θ₀ θ₁, ∀ s ∈ Sb,
      ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀,
      ‖(baseL (W.q θ) W.τL).1 + v 4 • W.e θ‖ + ℓL * ρL / (√6 / 2) ≤ ρL ∧
      ‖zLp W sL v s θ - baseL (W.q θ) W.τL‖ ≤
        (1 + LL) * |v 4| + 2 * ρL * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5) ∧
      ‖zLp W sL v s θ - baseL (W.q θ) W.τL‖ ≤ δc ∧
      ‖zTp W sL v s θ - baseE (W.q θ) W.τE‖ ≤
        C1 * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) ∧
      ‖bendE (zTp W sL v s θ).2 - bendP (W.q θ W.τE)‖ ≤
        C1 * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) := by
    intro θ hθ s hs v hv
    obtain ⟨-, -, -, -, hv4, hv5⟩ := hv
    have hg : (baseL (W.q θ) W.τL).2 = ΦL (baseL (W.q θ) W.τL).1 := (W.past θ hθ).graph
    obtain ⟨hκ, -, h3, h4, -⟩ := Hc (baseL (W.q θ) W.τL) (W.e θ) (sL s) (HmL θ hθ) hg
      (W.he θ hθ) (hsL s hs).1 (v 5) (v 4) (hS1.trans hv5) (hv4.trans hμ1)
    have hzL : ‖zLp W sL v s θ - baseL (W.q θ) W.τL‖ ≤
        (1 + LL) * |v 4| + 2 * ρL * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5) := h3
    have hzLc := hzL.trans h4
    obtain ⟨-, -, hTb, -, -, -⟩ := HT θ hθ _ _ (hzLc.trans hδc1) (hzLc.trans hδc1)
    have hzT : zTp W sL v s θ = transitMap W.τL W.τE (zLp W sL v s θ) := rfl
    have hz : ‖zTp W sL v s θ - baseE (W.q θ) W.τE‖ ≤
        C1 * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) := by
      rw [hzT]
      refine (hTb.trans (mul_le_mul_of_nonneg_left hzL hCt)).trans ?_
      have hμ0 := abs_nonneg (v 4)
      have hexp := Real.exp_pos (-(LagrangeFrame.bL - 2 * ℓL) * v 5)
      have e1 : C1 * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) =
          Ct * ((1 + LL) * |v 4| + 2 * ρL * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) +
          Ct * (2 * ρL * |v 4| + (1 + LL) * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) := by
        rw [hC1d]; ring
      have e2 : 0 ≤ Ct * (2 * ρL * |v 4| + (1 + LL) *
          Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) := by positivity
      linarith
    refine ⟨hκ, hzL, hzLc, hz, ?_⟩
    rw [bendP_eq_bendE]
    exact (bendE_lip _ _).trans ((norm_snd_le (zTp W sL v s θ - baseE (W.q θ) W.τE)).trans hz)
  refine ⟨μmax, hμpos, T₀, hT1.trans hT01, S₀, hσa.trans hS1, Cβ, hCβ, H, ?_, C1, hC1, ?_, ?_,
    ?_⟩
  · rw [hH]
    have := abs_nonneg (Real.log (K.gmin / 2))
    have := abs_nonneg (Real.log MG)
    have := abs_nonneg (Real.log CG⁻¹)
    have := abs_nonneg (Real.log CG)
    have := abs_nonneg Ibd
    linarith
  · -- transversality
    intro ε' hε'
    obtain ⟨μ₁, hμ₁, Hμ⟩ := Htr ε' hε'
    refine ⟨μ₁, hμ₁, fun θ hθ s hs v hv hv4 => ?_⟩
    rw [mul_comm (W.φ θ (W.Λ θ (W.e θ)))]
    exact Hμ θ hθ (sL s) (hsL s hs).1 (v 5) (v 4) (hS2.trans hv.2.2.2.2.2) hv4
  · -- the entrance bending
    intro η hη
    obtain ⟨σ₀, -, Hσ⟩ := exists_exp_small (K := C1) hβ (half_pos hη)
    refine ⟨η / (2 * (C1 + 1)), by positivity, σ₀, fun θ hθ s hs v hv hμ hσ => ?_⟩
    refine ((core θ hθ s hs v hv).2.2.2.2).trans ?_
    have h2 : C1 * |v 4| ≤ η / 2 := by
      have h3 := mul_le_mul_of_nonneg_left hμ hC1
      have h4 : C1 * (η / (2 * (C1 + 1))) ≤ η / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have hE := Hσ (v 5) hσ
    rw [mul_add]
    linarith
  · intro θ hθ s hs v hv
    obtain ⟨hκ, hzL, hzLc, hzC, hbend⟩ := core θ hθ s hs v hv
    obtain ⟨hv0, hv1, hv2, hv3, hv4, hv5⟩ := hv
    have hτ0 : 0 ≤ v 3 := (hT1.trans hT01).trans hv3
    have hσ0 : 0 ≤ v 5 := ((hσa.trans hS1)).trans hv5
    have hd : C1 * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) ≤ η₀ := by
      have h1 : C1 * |v 4| ≤ η₀ / 2 := by
        calc C1 * |v 4| ≤ C1 * (η₀ / (2 * (C1 + 1))) :=
              mul_le_mul_of_nonneg_left (hv4.trans hμη) hC1
          _ ≤ η₀ / 2 := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith only [hη₀pos, hC1]
      have h2 := HσE (v 5) (hSE.trans hv5)
      have e1 := mul_add C1 |v 4| (Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5))
      linarith only [h1, h2, e1]
    obtain ⟨hTS, hbd, -, hadm, -, -⟩ := HT θ hθ _ _ (hzLc.trans hδc1) (hzLc.trans hδc1)
    obtain ⟨hreg3, hG3, hIb⟩ := HE3 θ hθ _ (hzLc.trans hδc3)
    obtain ⟨hCG, HGs⟩ := HGv s (by exact hs)
    have hσG' : ‖(LagrangeFrame.frame.symm :
        LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ))‖ * (2 * ρL) *
          Real.exp (-(√6 / 2 - 2 * ℓL) * v 5) ≤ δG := by
      rw [← hNL]; exact HσG (v 5) (hSG.trans hv5)
    have hb := W.bend_lower θ hθ
    have hP := scheme_point hB K (hsL s hs).1 (W.future θ hθ) (W.hφ θ hθ) (W.ell_le θ hθ)
      HEp HLp hKG HG hCℓ Hℓ hη₀pos (hη1.trans hb) (hη2.trans hb) hη3 hr
      (fun s' hs' u u' hu hu' => Hinj θ hθ s' u u' hs' hu hu') hCG HGs
      hCt hv0 hv1 hv2 hτ0 hσ0 hκ hadm hzC hbend hd (HT1' (v 3) (hT01.trans hv3))
      (HT2 (v 3) (hT02.trans hv3)) hσG' hzL hTS hbd hreg3 hG3 hIb
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hP
    refine ⟨hκ, hadm, hzC, hzLc.trans hδcT, p1, p2, p3, p4, by rw [hH]; exact p5.trans (by linarith [le_abs_self Ibd]), p6, p7,
      fun t ht => ⟨(p8 t ht).1, (p8 t ht).2.1, ?_⟩⟩
    rw [hC1d]; exact (p8 t ht).2.2

end

end CollinearScattering.ParamScheme
