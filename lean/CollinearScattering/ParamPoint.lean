import CollinearScattering.ParamTransversal

/-!
# The estimates of `scheme_data` at one point, with the constants as inputs

`scheme_point` is the part of `ReducedShadow.scheme_data` that concerns one control `v`
(everything after `intro v hv` there), with every constant that `scheme_data` chooses by
compactness or continuity at one orbit (`η₀`, the injectivity radius, the bounds of the energy
near the entrance point at `Lminus`, the bound of the transit integral, the transit constant)
turned into an explicit input. The parametric data (`ParamSchemeData`) then supplies these
inputs uniformly over the window and over `Sb`.
-/

open Set Filter Topology Metric

namespace CollinearScattering.ParamScheme

open CollinearScattering CollinearScattering.Reduced CollinearScattering.ConnectingData
open CollinearScattering.PassageBVP CollinearScattering.Reduced.EulerBendingNative
open CollinearScattering.PassageData CollinearScattering.TransitDefect
open CollinearScattering.EnergyCoordinate CollinearScattering.ReducedShadow

noncomputable section

set_option maxHeartbeats 2000000 in
/-- **The estimates of `scheme_data` at one control `v`**, with explicit constants. -/
theorem scheme_point {q : ℝ → State}
    {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}
    (hB : Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE) (K : ChartData ℓE ρE ΦE)
    {sL : LagrangeFrame.E3} (hsL : ‖sL‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL)
    {τL τE : ℝ} {B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2}
    (hF : FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
      (vE / 4) ℓE ρE LE ΨE τE B₀)
    {e : LagrangeFrame.E3} {φ : EulerFrame.E2 →L[ℝ] ℝ} (hφ : ‖φ‖ ≤ 1)
    (hl : |(q τE).ell| ≤ (1 / 2) * ‖bendP (q τE)‖)
    -- the box constants
    {HE HL KG MG Cℓ : ℝ}
    (HEp : ∀ {τ : ℝ} {s₀ : EulerFrame.E4} {u₁ : EulerFrame.E2}, 0 ≤ τ →
      ‖s₀‖ + ℓE * ρE / (vE / 4) ≤ ρE → ‖u₁‖ + ℓE * ρE / vE ≤ ρE →
      ∃ y : ℝ → Fin 6 → ℝ, (∀ t ∈ Icc 0 τ, HasDerivAt y (fieldVec (y t)) t) ∧
        (∀ t ∈ Icc 0 τ, EulerFrame.frame (y t - Eplus.toVec) ∈
          closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE ∧ (State.ofVec (y t)).Regular) ∧
        y 0 = ptE (UEp ρE τ s₀ u₁, s₀) ∧ y τ = ptE (u₁, SEp ρE τ s₀ u₁) ∧
        (0 < gam (u₁, SEp ρE τ s₀ u₁) → 0 < gam (UEp ρE τ s₀ u₁, s₀) ∧
          |Real.log (gam (u₁, SEp ρE τ s₀ u₁)) - Real.log (gam (UEp ρE τ s₀ u₁, s₀))
            - vE * τ| ≤ HE))
    (HLp : ∀ {σ : ℝ} {s₀ κ : LagrangeFrame.E3}, 0 ≤ σ →
      ‖s₀‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL → ‖κ‖ + ℓL * ρL / (√6 / 2) ≤ ρL →
      ∃ y : ℝ → Fin 6 → ℝ, (∀ t ∈ Icc 0 σ, HasDerivAt y (fieldVec (y t)) t) ∧
        (∀ t ∈ Icc 0 σ, LagrangeFrame.frame (y t - Lminus.toVec) ∈
          closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL ∧
            (State.ofVec (y t)).Regular) ∧
        y 0 = Lminus.toVec + LagrangeFrame.frame.symm (ULp ρL σ s₀ κ, s₀) ∧
        y σ = dataVec (κ, SL ρL σ s₀ κ) ∧
        (0 < Gvec (Lminus.toVec + LagrangeFrame.frame.symm (ULp ρL σ s₀ κ, s₀)) →
          0 < Gv (dataVec (κ, SL ρL σ s₀ κ)) ∧
          |Real.log (Gv (dataVec (κ, SL ρL σ s₀ κ)))
            - Real.log (Gvec (Lminus.toVec + LagrangeFrame.frame.symm (ULp ρL σ s₀ κ, s₀)))
            + √6 * σ| ≤ HL))
    (hKG : 0 ≤ KG)
    (HG : ∀ z ∈ closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE,
      |gam z| ≤ MG ∧ ∀ z' ∈ closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE,
      |gam z - gam z'| ≤ KG * ‖z - z'‖)
    (hCℓ : 0 ≤ Cℓ)
    (Hℓ : ∀ z z' : EulerFrame.E2 × EulerFrame.E4, ‖z‖ ≤ ρE → ‖z'‖ ≤ ρE →
      |ellE z - ellE z'| ≤ Cℓ * ‖z - z'‖)
    -- the constants chosen at the orbit
    {η₀ r δG CG Ct Ibd C1 : ℝ} (hη₀pos : 0 < η₀) (hη1 : η₀ ≤ ‖bendP (q τE)‖)
    (hη2 : η₀ * (8 * (Cℓ + 1)) ≤ ‖bendP (q τE)‖) (hη3 : η₀ ≤ r / 4) (hr : 0 < r)
    (Hinj : ∀ s : EulerFrame.E4,
      ‖s - (EulerFrame.frame ((q τE).toVec - Eplus.toVec)).2‖ < r →
      ∀ u u' : EulerFrame.E2, ‖u - (EulerFrame.frame ((q τE).toVec - Eplus.toVec)).1‖ < r →
        ‖u' - (EulerFrame.frame ((q τE).toVec - Eplus.toVec)).1‖ < r →
        φ u = φ u' → gam (u, s) = gam (u', s) → u = u')
    (hCG : 0 < CG)
    (HGv : ∀ x, ‖x - (Lminus.toVec + LagrangeFrame.frame.symm (ΨL sL, sL))‖ ≤ δG →
      CG⁻¹ ≤ Gvec x ∧ Gvec x ≤ CG)
    (hCt : 0 ≤ Ct)
    -- the control
    {v : MatchingScheme.V} (hv0 : |v 0| ≤ K.ξmax) (hv1 : |v 1| ≤ K.xmax) (hv2 : |v 2| ≤ K.ymax)
    (hτ0 : 0 ≤ v 3) (hσ0 : 0 ≤ v 5)
    (hκ : ‖(baseL q τL).1 + v 4 • e‖ + ℓL * ρL / (√6 / 2) ≤ ρL)
    (hadm : ‖(zTv q τL τE ρL e sL v).2‖ + ℓE * ρE / (vE / 4) ≤ ρE)
    (hzC : ‖zTv q τL τE ρL e sL v - baseE q τE‖ ≤
      C1 * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)))
    (hbend : ‖bendE (zTv q τL τE ρL e sL v).2 - bendP (q τE)‖ ≤
      C1 * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)))
    (hd : C1 * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) ≤ η₀)
    (hEα : 2 * ρE * Real.exp (-(vE - 2 * ℓE) * v 3) ≤ η₀)
    (hgK : KG * (2 * ρE) * Real.exp (-(vE / 4 - 2 * ℓE) * v 3) ≤ K.gmin / 2)
    (hσG' : ‖(LagrangeFrame.frame.symm :
      LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ))‖ * (2 * ρL) *
        Real.exp (-(√6 / 2 - 2 * ℓL) * v 5) ≤ δG)
    (hzL : ‖zLv q τL ρL e sL v - baseL q τL‖ ≤
      (1 + LL) * |v 4| + 2 * ρL * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5))
    (hTS : IsTransitSol τL τE (zLv q τL ρL e sL v) (transitSol τL τE (zLv q τL ρL e sL v)))
    (hbd : ∀ t ∈ Icc τL τE, ‖transitSol τL τE (zLv q τL ρL e sL v) t - (q t).toVec‖ ≤
      Ct * ‖zLv q τL ρL e sL v - baseL q τL‖)
    (hreg3 : ∀ t ∈ Icc τL τE, (State.ofVec (transitSol τL τE (zLv q τL ρL e sL v) t)).Regular)
    (hG3 : Gv (transitSol τL τE (zLv q τL ρL e sL v) τE) =
      Gv (dataVec (zLv q τL ρL e sL v)) *
        Real.exp (∫ t in τL..τE, lam (transitSol τL τE (zLv q τL ρL e sL v) t)))
    (hIb : |∫ t in τL..τE, lam (transitSol τL τE (zLv q τL ρL e sL v) t)| ≤ Ibd) :
        ‖bendE (zTv q τL τE ρL e sL v).2‖ ≤ 2 * ‖bendP (q τE)‖ ∧
        |ellE (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v),
          (zTv q τL τE ρL e sL v).2)| ≤ ‖bendP (q τE)‖ ∧
        0 < gam (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v),
          (zTv q τL τE ρL e sL v).2) ∧
        0 < gam (zTv q τL τE ρL e sL v) ∧
        |Real.log (gam (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v),
          (zTv q τL τE ρL e sL v).2)) - Real.log (gam (zTv q τL τE ρL e sL v))
          - (√6 * v 5 - vE * v 3)| ≤
          HE + HL + (|Real.log (K.gmin / 2)| + |Real.log MG|) +
            (|Real.log CG⁻¹| + |Real.log CG|) + Ibd ∧
        (φ (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v)) =
            φ (zTv q τL τE ρL e sL v).1 →
          gam (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v),
            (zTv q τL τE ρL e sL v).2) = gam (zTv q τL τE ρL e sL v) →
          UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) =
            (zTv q τL τE ρL e sL v).1) ∧
        transitSol τL τE (zLv q τL ρL e sL v) τL = dataVec (zLv q τL ρL e sL v) ∧
        (∀ t ∈ Icc τL τE, HasDerivAt (transitSol τL τE (zLv q τL ρL e sL v))
            (fieldVec (transitSol τL τE (zLv q τL ρL e sL v) t)) t ∧
          (State.ofVec (transitSol τL τE (zLv q τL ρL e sL v) t)).Regular ∧
          ‖transitSol τL τE (zLv q τL ρL e sL v) t - (q t).toVec‖ ≤
            Ct * (1 + LL + 2 * ρL) *
              (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5))) := by
  have hBL := hB.hBL
  have hBE := hB.hBE
  have hρL := hBL.hρ
  have hρE := hBE.hρ
  have hLL1 := hB.LL1
  have hLE1 := hB.LE1
  have hLL0 := hBL.hL
  have hLE0 := hBE.hL
  have hv := vE_pos
  have hzn : 0 < ‖bendP (q τE)‖ := hη₀pos.trans_le hη1
  obtain ⟨NL, hNL⟩ : ∃ N, N = ‖(LagrangeFrame.frame.symm :
      LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ))‖ := ⟨_, rfl⟩
  have hNL0 : 0 ≤ NL := hNL ▸ norm_nonneg _
  have hNLv : ∀ w, ‖LagrangeFrame.frame.symm w‖ ≤ NL * ‖w‖ := fun w => by
    rw [hNL]; exact ContinuousLinearMap.le_opNorm
      (LagrangeFrame.frame.symm : LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ)) w
  rw [← hNL] at hσG'
  have hZb := hzC.trans hd
  have hu1 : ‖u1v K.chart v‖ + ℓE * ρE / vE ≤ ρE := K.adm (v 0) (v 1) (v 2) hv0 hv1 hv2
  -- the passage at `Eplus`
  obtain ⟨yE, -, hyEm, hyE0, hyET, hyEG⟩ := HEp hτ0 hadm hu1
  have hmem0 : (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v),
      (zTv q τL τE ρL e sL v).2) ∈ closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE := by
    have h := (hyEm 0 ⟨le_rfl, hτ0⟩).1
    rwa [hyE0, frame_ptE] at h
  have hmemT : (u1v K.chart v, SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v)) ∈
      closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE := by
    have h := (hyEm (v 3) ⟨hτ0, le_rfl⟩).1
    rwa [hyET, frame_ptE] at h
  have hbmem : baseE q τE ∈ closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE := by
    have h := hF.orbit.mem 0 (le_refl 0)
    simp only [zero_add, Prod.mk.eta] at h
    exact h
  have hbg : (baseE q τE).1 = ΨE (baseE q τE).2 := hF.graph
  have hbs : ‖(baseE q τE).2‖ + ℓE * ρE / (vE / 4) < ρE := hF.strict
  have hUΨ := (entr_unstable_E hBE hτ0 hadm hu1 hφ).1
  have hΨl := hBE.Ψlip _ _ hadm hbs.le
  have hs0b : ‖(zTv q τL τE ρL e sL v).2 - (baseE q τE).2‖ ≤ η₀ :=
    (norm_snd_le (zTv q τL τE ρL e sL v - baseE q τE)).trans hZb
  have hs1b : ‖(zTv q τL τE ρL e sL v).1 - (baseE q τE).1‖ ≤ η₀ :=
    (norm_fst_le (zTv q τL τE ρL e sL v - baseE q τE)).trans hZb
  have hUb : ‖UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) - (baseE q τE).1‖ ≤
      2 * η₀ := by
    rw [hbg]
    have h := norm_sub_le_norm_sub_add_norm_sub
      (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v))
      (ΨE (zTv q τL τE ρL e sL v).2) (ΨE (baseE q τE).2)
    have h2 : LE * ‖(zTv q τL τE ρL e sL v).2 - (baseE q τE).2‖ ≤ η₀ := by
      have := mul_le_mul_of_nonneg_right hLE1
        (norm_nonneg ((zTv q τL τE ρL e sL v).2 - (baseE q τE).2))
      linarith only [this, hs0b]
    have h3 : ‖UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) -
        ΨE (zTv q τL τE ρL e sL v).2‖ ≤ η₀ := hUΨ.trans hEα
    linarith only [h, h2, h3, hΨl]
  -- bending and angular momentum at the entrance of `Eplus`
  have hz0 : ‖bendE (zTv q τL τE ρL e sL v).2‖ ≤ 2 * ‖bendP (q τE)‖ := by
    have h := norm_le_insert' (bendE (zTv q τL τE ρL e sL v).2) (bendP (q τE))
    linarith only [h, hbend.trans hd, hη1]
  have hell : |ellE (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v),
      (zTv q τL τE ρL e sL v).2)| ≤ ‖bendP (q τE)‖ := by
    have hbe : ellE (baseE q τE) = (q τE).ell := by
      show (State.ofVec (ptE (cE (q τE).toVec))).ell = _
      rw [ptE_cE]; rfl
    have hdist : ‖(UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v),
        (zTv q τL τE ρL e sL v).2) - baseE q τE‖ ≤ 2 * η₀ := by
      rw [Prod.norm_def, max_le_iff]
      exact ⟨hUb, by
        show ‖(zTv q τL τE ρL e sL v).2 - (baseE q τE).2‖ ≤ _; linarith only [hs0b, hη₀pos]⟩
    have h := Hℓ _ _ (mem_closedBall_zero_iff.mp hmem0) (mem_closedBall_zero_iff.mp hbmem)
    rw [hbe] at h
    have h2 := mul_le_mul_of_nonneg_left hdist hCℓ
    have h3 := abs_sub_abs_le_abs_sub (ellE (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2
      (u1v K.chart v), (zTv q τL τE ρL e sL v).2)) (q τE).ell
    have h4 : Cℓ * (2 * η₀) ≤ ‖bendP (q τE)‖ / 4 := by nlinarith only [hη2, hη₀pos]
    linarith only [h, h2, h3, hl, h4, hzn]
  -- injectivity
  have hinj : φ (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v)) =
        φ (zTv q τL τE ρL e sL v).1 →
      gam (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v),
        (zTv q τL τE ρL e sL v).2) = gam (zTv q τL τE ρL e sL v) →
      UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) =
        (zTv q τL τE ρL e sL v).1 := fun h1 h2 =>
    Hinj _ (by show ‖_ - (baseE q τE).2‖ < r; linarith only [hs0b, hη3, hr]) _ _
      (by show ‖_ - (baseE q τE).1‖ < r; linarith only [hUb, hη3, hr])
      (by show ‖_ - (baseE q τE).1‖ < r; linarith only [hs1b, hη3, hr]) h1
      (h2.trans (congrArg gam (Prod.mk.eta).symm))
  -- the energy at the exit of `Eplus`
  have h0u : ‖(0 : EulerFrame.E2)‖ + ℓE * ρE / vE ≤ ρE := by
    rw [norm_zero]; linarith only [norm_nonneg (u1v K.chart v), hu1]
  have hΦu : ‖ΦE (u1v K.chart v)‖ ≤ ‖u1v K.chart v‖ := by
    have h := hBE.Φlip _ 0 hu1 h0u
    rw [hBE.Φzero, sub_zero, sub_zero] at h
    have := mul_le_mul_of_nonneg_right hLE1 (norm_nonneg (u1v K.chart v))
    linarith only [h, this]
  have hℓEρ : 0 ≤ ℓE * ρE / vE := div_nonneg (mul_nonneg hBE.hℓ.le hρE.le) hv.le
  have hgmem : (u1v K.chart v, ΦE (u1v K.chart v)) ∈
      closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE := by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    exact ⟨by linarith only [hu1, hℓEρ], by linarith only [hΦu, hu1, hℓEρ]⟩
  have hlong := (long_exit_E hBE hτ0 hadm hu1).1
  obtain ⟨hgabs, hglip⟩ := HG _ hmemT
  have hgl := hglip _ hgmem
  have hdiffn : ‖(u1v K.chart v, SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v)) -
      (u1v K.chart v, ΦE (u1v K.chart v))‖ =
      ‖SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) - ΦE (u1v K.chart v)‖ := by
    rw [Prod.mk_sub_mk, sub_self, norm_pair_zero_left]
  rw [hdiffn] at hgl
  have hgmin := K.energy (v 0) (v 1) (v 2) hv0 hv1 hv2
  have hgl2 := mul_le_mul_of_nonneg_left hlong hKG
  have hgex_lo : K.gmin / 2 ≤
      gam (u1v K.chart v, SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v)) := by
    have := (abs_le.mp hgl).1
    have hgmin' : K.gmin ≤ gam (u1v K.chart v, ΦE (u1v K.chart v)) := hgmin
    linarith only [this, hgl2, hgK, hgmin']
  have hgex_hi : gam (u1v K.chart v, SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v))
      ≤ MG := (le_abs_self _).trans hgabs
  have hgmin2 : 0 < K.gmin / 2 := half_pos K.gmin_pos
  obtain ⟨hEpos, hElog⟩ := hyEG (hgmin2.trans_le hgex_lo)
  have hlogEx := abs_log_le_of_mem hgmin2 hgex_lo hgex_hi
  -- the passage at `Lminus`
  obtain ⟨yL, -, -, -, -, hyLG⟩ := HLp (s₀ := sL) (κ := (baseL q τL).1 + v 4 • e) hσ0 hsL hκ
  have hLen := lagrange_entrance hBL hσ0 hsL hκ
  have hdistL : ‖(Lminus.toVec + LagrangeFrame.frame.symm
      (ULp ρL (v 5) sL ((baseL q τL).1 + v 4 • e), sL)) -
      (Lminus.toVec + LagrangeFrame.frame.symm (ΨL sL, sL))‖ ≤ δG := by
    rw [add_sub_add_left_eq_sub, ← map_sub, Prod.mk_sub_mk, sub_self]
    refine (hNLv _).trans ?_
    rw [norm_pair_zero_right]
    have h := mul_le_mul_of_nonneg_left hLen hNL0
    have e1 : NL * (2 * ρL * Real.exp (-(√6 / 2 - 2 * ℓL) * v 5)) =
        NL * (2 * ρL) * Real.exp (-(√6 / 2 - 2 * ℓL) * v 5) := by ring
    linarith only [h, e1, hσG']
  obtain ⟨hGlo, hGhi⟩ := HGv _ hdistL
  have hCGi : 0 < CG⁻¹ := inv_pos.mpr hCG
  obtain ⟨hLpos, hLlog⟩ := hyLG (hCGi.trans_le hGlo)
  have hlogLen := abs_log_le_of_mem hCGi hGlo hGhi
  -- the transit
  obtain ⟨hst, hsd⟩ := hTS
  have hgZ : gam (zTv q τL τE ρL e sL v) =
      Gv (transitSol τL τE (zLv q τL ρL e sL v) τE) := gam_cE _
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ t in τL..τE, lam (transitSol τL τE (zLv q τL ρL e sL v) t) :=
    ⟨_, rfl⟩
  rw [← hI] at hG3 hIb
  have hLpos' : 0 < Gv (dataVec (zLv q τL ρL e sL v)) := hLpos
  have hZpos : 0 < gam (zTv q τL τE ρL e sL v) := by
    rw [hgZ, hG3]; exact mul_pos hLpos' (Real.exp_pos _)
  have hlogZ : Real.log (gam (zTv q τL τE ρL e sL v)) =
      Real.log (Gv (dataVec (zLv q τL ρL e sL v))) + I := by
    rw [hgZ, hG3, Real.log_mul hLpos'.ne' (Real.exp_pos _).ne', Real.log_exp]
  refine ⟨hz0, hell, hEpos, hZpos, ?_, hinj, hst, fun t ht => ⟨hsd t ht,
    hreg3 t ht, ?_⟩⟩
  · rw [hlogZ]
    have hEl := abs_le.mp hElog
    have hLl := abs_le.mp hLlog
    have hx1 := abs_le.mp hlogEx
    have hx2 := abs_le.mp hlogLen
    have hx3 := abs_le.mp hIb
    have hLl' : |Real.log (Gv (dataVec (zLv q τL ρL e sL v))) - Real.log (Gvec
        (Lminus.toVec + LagrangeFrame.frame.symm (ULp ρL (v 5) sL ((baseL q τL).1 + v 4 • e),
          sL))) + √6 * v 5| ≤ HL := hLlog
    have hLl2 := abs_le.mp hLl'
    rw [abs_le]
    constructor
    · linarith only [hEl.1, hEl.2, hLl2.1, hLl2.2, hx1.1, hx1.2, hx2.1, hx2.2, hx3.1, hx3.2]
    · linarith only [hEl.1, hEl.2, hLl2.1, hLl2.2, hx1.1, hx1.2, hx2.1, hx2.2, hx3.1, hx3.2]
  · have h1 := (hbd t ht).trans (mul_le_mul_of_nonneg_left hzL hCt)
    have hμ0 := abs_nonneg (v 4)
    have hex := Real.exp_pos (-(LagrangeFrame.bL - 2 * ℓL) * v 5)
    have e1 : Ct * (1 + LL + 2 * ρL) * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) =
        Ct * ((1 + LL) * |v 4| + 2 * ρL * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) +
        Ct * (2 * ρL * |v 4| + (1 + LL) * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) := by
      ring
    have e2 : 0 ≤ Ct * (2 * ρL * |v 4| + (1 + LL) *
        Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) := by positivity
    linarith only [h1, e1, e2]

end

end CollinearScattering.ParamScheme
