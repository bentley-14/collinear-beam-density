import CollinearScattering.ShadowSpine
import CollinearScattering.RotationLimit

/-!
# SH2 of `ShadowSpine.lean`: the uniform rotation limit (`MatchingSpine.RotStatement`)

* `rot_est`: `RotationLimit.rotation_estimate` with constants `K`, `c` chosen before the
  connecting orbit (they depend on the boxes, the closeness constant `C` and the transit length
  `M = τE - τL` only; the proof is that of `rotation_estimate`).
* `rot_limit_unif`: `RotationLimit.rotation_limit` uniformly on a window: the admissibility
  margins at both ends are bounded below on the compact window by continuity.
* `tail_bound`: the integral along the forward orbit in the box at `L⁻` with entrance stable
  coordinate `s₀` is at most `NL ‖s₀‖ / (bL - 2 ℓL)`.
* `rot`: the statement.
-/

open Set Filter Topology Metric MeasureTheory

namespace CollinearScattering.ShadowRot

open CollinearScattering CollinearScattering.Reduced CollinearScattering.ConnectingData
open CollinearScattering.PassageBVP CollinearScattering.PassageData
open CollinearScattering.TransitDefect CollinearScattering.PassageRotation
open CollinearScattering.RotationLimit CollinearScattering.ChainFamily

noncomputable section

set_option maxHeartbeats 1000000 in
/-- **`rotation_estimate` with uniform constants.** -/
theorem rot_est {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hBL : ConnectingData.Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A
      LagrangeFrame.D (√6 / 2) LagrangeFrame.bL ℓL LL ρL ΦL ΨL)
    {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}
    (hBE : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      vE (vE / 4) ℓE LE ρE ΦE ΨE)
    {C M : ℝ} (hC : 0 ≤ C) (pM : 0 ≤ M) :
    ∃ K ≥ 0, ∃ c > 0, ∀ (q : ℝ → State) (ψ : ℝ → ℝ) (Δ τL τE : ℝ)
      (A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3) (B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2)
      (e : LagrangeFrame.E3), IsConnecting q ψ Δ → τL ≤ τE → M = τE - τL →
      PastEnd fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame
        (√6 / 2) ℓL ρL LL ΦL τL A₀ →
      FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
        (vE / 4) ℓE ρE LE ΨE τE B₀ → ‖e‖ = 1 →
      ∀ (σ τ μ : ℝ) (Y : ℝ → Fin 6 → ℝ) (uS sS : ℝ → LagrangeFrame.E3),
      0 ≤ σ → 0 ≤ τ →
      (∀ t ∈ Icc 0 (σ + (τE - τL) + τ), HasDerivAt Y (fieldVec (Y t)) t) →
      (∀ t ∈ Icc 0 σ, LagrangeFrame.frame (Y t - Lminus.toVec) ∈
        closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL) →
      (LagrangeFrame.frame (Y σ - Lminus.toVec)).1 = (baseL q τL).1 + μ • e →
      ‖(baseL q τL).1 + μ • e‖ + ℓL * ρL / (√6 / 2) ≤ ρL →
      (∀ t ∈ Icc σ (σ + (τE - τL)), ‖Y t - (q (t + (τL - σ))).toVec‖ ≤
        C * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ))) →
      ‖EulerFrame.frame (Y (σ + (τE - τL)) - Eplus.toVec) - baseE q τE‖ ≤
        C * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ)) →
      ‖(EulerFrame.frame (Y (σ + (τE - τL)) - Eplus.toVec)).2‖ + ℓE * ρE / (vE / 4) ≤ ρE →
      (∀ t ∈ Icc (σ + (τE - τL)) (σ + (τE - τL) + τ), EulerFrame.frame (Y t - Eplus.toVec) ∈
        closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE) →
      ‖(EulerFrame.frame (Y (σ + (τE - τL) + τ) - Eplus.toVec)).1‖ + ℓE * ρE / vE ≤ ρE →
      Cone.ForwardOrbit
        (fun z => LagrangeFrame.A z.1 + (adaptedU fieldVec Lminus.toVec LagrangeFrame.frame z
          - LagrangeFrame.A z.1))
        (fun z => LagrangeFrame.D z.2 + (adaptedS fieldVec Lminus.toVec LagrangeFrame.frame z
          - LagrangeFrame.D z.2))
        (closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL) uS sS 0 →
      sS 0 = (LagrangeFrame.frame (Y 0 - Lminus.toVec)).2 →
      |(∫ t in (0 : ℝ)..(σ + (τE - τL) + τ), Y t 3) - ((∫ t in Ioi 0, fbL (uS t, sS t)) + Δ)|
        ≤ K * (|μ| + (1 + σ) * Real.exp (-c * σ) + (1 + τ) * Real.exp (-c * τ)) := by
  obtain ⟨αL, hαL⟩ : ∃ x, x = √6 / 2 - 2 * ℓL := ⟨_, rfl⟩
  obtain ⟨βL, hβL⟩ : ∃ x, x = LagrangeFrame.bL - 2 * ℓL := ⟨_, rfl⟩
  obtain ⟨αE, hαE⟩ : ∃ x, x = vE - 2 * ℓE := ⟨_, rfl⟩
  obtain ⟨βE, hβE⟩ : ∃ x, x = vE / 4 - 2 * ℓE := ⟨_, rfl⟩
  have pαL : 0 < αL := by rw [hαL]; linarith [hBL.gapa]
  have pβL : 0 < βL := by rw [hβL]; linarith [hBL.gapb]
  have pαE : 0 < αE := by rw [hαE]; linarith [hBE.gapa]
  have pβE : 0 < βE := by rw [hβE]; linarith [hBE.gapb]
  obtain ⟨cL, hcL⟩ : ∃ x, x = min αL βL / 2 := ⟨_, rfl⟩
  obtain ⟨cE, hcE⟩ : ∃ x, x = min αE βE / 2 := ⟨_, rfl⟩
  have pcL : 0 < cL := by rw [hcL]; exact half_pos (lt_min pαL pβL)
  have pcE : 0 < cE := by rw [hcE]; exact half_pos (lt_min pαE pβE)
  have cLβ : cL ≤ βL := by
    rw [hcL]; have := min_le_right αL βL; linarith
  obtain ⟨c, hc⟩ : ∃ x, x = min cL cE := ⟨_, rfl⟩
  have pc : 0 < c := by rw [hc]; exact lt_min pcL pcE
  have hccL : c ≤ cL := by rw [hc]; exact min_le_left _ _
  have hccE : c ≤ cE := by rw [hc]; exact min_le_right _ _
  obtain ⟨kL, hkL⟩ : ∃ x, x = 1 / αL + 1 / βL := ⟨_, rfl⟩
  obtain ⟨kE, hkE⟩ : ∃ x, x = 1 / αE + 1 / βE := ⟨_, rfl⟩
  have pkL : 0 ≤ kL := by rw [hkL]; positivity
  have pkE : 0 ≤ kE := by rw [hkE]; positivity
  have pρL := hBL.hρ
  have pρE := hBE.hρ
  have pNL := NL_nonneg
  have pNE := NE_nonneg
  obtain ⟨K1, hK1⟩ : ∃ x, x = NL * ρL * (2 + kL) + C * M + NE * C / βE := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ x, x = NL / αL + C * M + NE * C / βE := ⟨_, rfl⟩
  obtain ⟨K3, hK3⟩ : ∃ x, x = NE * ρE * (2 + kE) := ⟨_, rfl⟩
  have pK1 : 0 ≤ K1 := by rw [hK1]; positivity
  have pK2 : 0 ≤ K2 := by rw [hK2]; positivity
  have pK3 : 0 ≤ K3 := by rw [hK3]; positivity
  refine ⟨K1 + K2 + K3, by linarith, c, pc, ?_⟩
  intro q ψ Δ τL τE A₀ B₀ e hq hτ hM hP hF he
  intro σ τ μ Y uS sS hσ hτ' hY hmL hYσ hκ hcl hzT hzadm hmE huB oS hS0
  have HL := lagrange_piece hBL hP hσ (fun t ht => hY t ⟨ht.1, by linarith [ht.2]⟩) hmL
    (by rw [hYσ]; exact hκ) oS hS0
  rw [hYσ, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs] at HL
  rw [← hαL, ← hβL, ← hcL] at HL
  have HM := transit_piece hq hτ (fun t ht => hY t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    hcl
  have HE := euler_piece hBE hF (T := σ + (τE - τL)) hτ'
    (fun t ht => hY t ⟨by linarith [ht.1], ht.2⟩) hmE hzadm huB
  rw [← hαE, ← hβE, ← hcE] at HE
  have hsnd : ‖(EulerFrame.frame (Y (σ + (τE - τL)) - Eplus.toVec)).2 - (baseE q τE).2‖ ≤
      C * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ)) :=
    (norm_snd_le (EulerFrame.frame (Y (σ + (τE - τL)) - Eplus.toVec) - baseE q τE)).trans hzT
  have hsnd' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsnd pNE) pβE.le
  rw [← hβL] at hsnd' HM
  obtain ⟨-, -, -, -, -, -, -, -, hsum⟩ := connecting_tails hq hBL hBE hP hF
  have gc : ContinuousOn (fun t => Y t 3) (Icc 0 (σ + (τE - τL) + τ)) := fun t ht =>
    ((continuous_apply 3).continuousAt.comp (hY t ht).continuousAt).continuousWithinAt
  have i1 : IntervalIntegrable (fun t => Y t 3) volume 0 σ :=
    (gc.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc hσ
  have i2 : IntervalIntegrable (fun t => Y t 3) volume σ (σ + (τE - τL)) :=
    (gc.mono (Icc_subset_Icc hσ (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have i3 : IntervalIntegrable (fun t => Y t 3) volume (σ + (τE - τL)) (σ + (τE - τL) + τ) :=
    (gc.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith)
  have split : (∫ t in (0 : ℝ)..(σ + (τE - τL) + τ), Y t 3) =
      (∫ t in (0 : ℝ)..σ, Y t 3) + (∫ t in σ..(σ + (τE - τL)), Y t 3) +
        ∫ t in (σ + (τE - τL))..(σ + (τE - τL) + τ), Y t 3 := by
    rw [intervalIntegral.integral_add_adjacent_intervals i1 i2,
      intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3]
  obtain ⟨X, hX⟩ : ∃ x, x = (1 + σ) * Real.exp (-c * σ) := ⟨_, rfl⟩
  obtain ⟨Yv, hYv⟩ : ∃ x, x = (1 + τ) * Real.exp (-c * τ) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ x, x = Real.exp (-βL * σ) := ⟨_, rfl⟩
  rw [← hE] at hsnd' HM
  have HM' : |(∫ t in σ..(σ + (τE - τL)), Y t 3) - ∫ t in τL..τE, (q t).b| ≤
      C * (|μ| + E) * M := by rw [hM]; exact HM
  have pE : 0 ≤ E := by rw [hE]; exact (Real.exp_pos _).le
  have pX : 0 ≤ X := by rw [hX]; positivity
  have pYv : 0 ≤ Yv := by rw [hYv]; positivity
  have f1 := lin_exp_le hσ pkL hccL
  have f2 : E ≤ X := by rw [hE, hX]; exact exp_le_lin_exp hσ (hccL.trans cLβ)
  have f3 := lin_exp_le hτ' pkE hccE
  rw [← hX] at f1
  rw [← hYv] at f3
  have g1 : NL * ρL * (2 * σ + kL) * Real.exp (-cL * σ) ≤ NL * ρL * ((2 + kL) * X) := by
    have := mul_le_mul_of_nonneg_left f1 (mul_nonneg pNL pρL.le)
    calc NL * ρL * (2 * σ + kL) * Real.exp (-cL * σ)
        = NL * ρL * ((2 * σ + kL) * Real.exp (-cL * σ)) := by ring
      _ ≤ _ := this
  have g4 : NE * ρE * (2 * τ + kE) * Real.exp (-cE * τ) ≤ NE * ρE * ((2 + kE) * Yv) := by
    have := mul_le_mul_of_nonneg_left f3 (mul_nonneg pNE pρE.le)
    calc NE * ρE * (2 * τ + kE) * Real.exp (-cE * τ)
        = NE * ρE * ((2 * τ + kE) * Real.exp (-cE * τ)) := by ring
      _ ≤ _ := this
  have g2 : C * M * E ≤ C * M * X := mul_le_mul_of_nonneg_left f2 (mul_nonneg hC pM)
  have g3 : NE * C / βE * E ≤ NE * C / βE * X :=
    mul_le_mul_of_nonneg_left f2 (by positivity)
  have e2 : 2 * σ + 1 / αL + 1 / βL = 2 * σ + kL := by rw [hkL]; ring
  have e3 : 2 * τ + 1 / αE + 1 / βE = 2 * τ + kE := by rw [hkE]; ring
  rw [e2] at HL
  rw [e3] at HE
  have hfin : NL * ρL * (2 * σ + kL) * Real.exp (-cL * σ) + NL * |μ| / αL + C * (|μ| + E) * M
      + (NE * ρE * (2 * τ + kE) * Real.exp (-cE * τ) + NE * (C * (|μ| + E)) / βE)
      ≤ K1 * X + K2 * |μ| + K3 * Yv := by
    have q1 : NL * |μ| / αL + C * (|μ| + E) * M + NE * (C * (|μ| + E)) / βE =
        (NL / αL + C * M + NE * C / βE) * |μ| + C * M * E + NE * C / βE * E := by ring
    have q2 : K1 * X + K2 * |μ| + K3 * Yv =
        NL * ρL * ((2 + kL) * X) + C * M * X + NE * C / βE * X
          + (NL / αL + C * M + NE * C / βE) * |μ| + NE * ρE * ((2 + kE) * Yv) := by
      rw [hK1, hK2, hK3]; ring
    rw [q2]
    linarith only [q1, g1, g2, g3, g4]
  have hK : K1 * X + K2 * |μ| + K3 * Yv ≤ (K1 + K2 + K3) * (|μ| + X + Yv) := by
    have a1 := mul_nonneg (add_nonneg pK2 pK3) pX
    have a2 := mul_nonneg (add_nonneg pK1 pK3) (abs_nonneg μ)
    have a3 := mul_nonneg (add_nonneg pK1 pK2) pYv
    have a4 : (K1 + K2 + K3) * (|μ| + X + Yv) = K1 * X + K2 * |μ| + K3 * Yv
        + ((K2 + K3) * X + (K1 + K3) * |μ| + (K1 + K2) * Yv) := by ring
    linarith only [a1, a2, a3, a4]
  rw [← hX, ← hYv]
  rw [split]
  obtain ⟨l1, r1⟩ := abs_le.mp HL
  obtain ⟨l2, r2⟩ := abs_le.mp HM'
  obtain ⟨l3, r3⟩ := abs_le.mp HE
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [l1, l2, l3, hsnd', hsum, hfin, hK]
  · linarith only [r1, r2, r3, hsnd', hsum, hfin, hK]

variable {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
  {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}

set_option maxHeartbeats 1600000 in
/-- **`rotation_limit` uniformly on a window.** -/
theorem rot_limit_unif (hB : ReducedShadow.Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE)
    {θ₀ θ₁ : ℝ} (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE)
      (LE := LE) (ρE := ρE) ΨE) {C Wc : ℝ} (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ₁ > 0, ∃ T, ∀ θ ∈ Icc θ₀ θ₁, ∀ t ≥ T, ∀ (σ τ μ : ℝ) (Y : ℝ → Fin 6 → ℝ)
      (uS sS : ℝ → LagrangeFrame.E3),
      |μ| ≤ μ₁ → |σ - vE * t / √6| ≤ Wc / √6 → |τ - t| ≤ Real.pi / (2 * RestMargins.omega) →
      (∀ t ∈ Icc 0 (σ + (W.τE - W.τL) + τ), HasDerivAt Y (fieldVec (Y t)) t) →
      (∀ t ∈ Icc 0 σ, LagrangeFrame.frame (Y t - Lminus.toVec) ∈
        closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL) →
      (LagrangeFrame.frame (Y σ - Lminus.toVec)).1 = (baseL (W.q θ) W.τL).1 + μ • W.e θ →
      (∀ t ∈ Icc σ (σ + (W.τE - W.τL)), ‖Y t - (W.q θ (t + (W.τL - σ))).toVec‖ ≤
        C * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ))) →
      ‖EulerFrame.frame (Y (σ + (W.τE - W.τL)) - Eplus.toVec) - baseE (W.q θ) W.τE‖ ≤
        C * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ)) →
      (∀ t ∈ Icc (σ + (W.τE - W.τL)) (σ + (W.τE - W.τL) + τ),
        EulerFrame.frame (Y t - Eplus.toVec) ∈
          closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE) →
      ‖(EulerFrame.frame (Y (σ + (W.τE - W.τL) + τ) - Eplus.toVec)).1‖ + ℓE * ρE / vE ≤ ρE →
      Cone.ForwardOrbit
        (fun z => LagrangeFrame.A z.1 + (adaptedU fieldVec Lminus.toVec LagrangeFrame.frame z
          - LagrangeFrame.A z.1))
        (fun z => LagrangeFrame.D z.2 + (adaptedS fieldVec Lminus.toVec LagrangeFrame.frame z
          - LagrangeFrame.D z.2))
        (closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL) uS sS 0 →
      sS 0 = (LagrangeFrame.frame (Y 0 - Lminus.toVec)).2 →
      |(∫ t in (0 : ℝ)..(σ + (W.τE - W.τL) + τ), Y t 3)
        - ((∫ t in Ioi 0, fbL (uS t, sS t)) + W.Δ θ)| < ε := by
  by_cases hne : (Icc θ₀ θ₁).Nonempty
  swap
  · exact ⟨1, one_pos, 0, fun θ hθ => absurd ⟨θ, hθ⟩ hne⟩
  have hBL := hB.hBL
  have hBE := hB.hBE
  have pM : 0 ≤ W.τE - W.τL := sub_nonneg.2 W.hτ
  obtain ⟨K, hK, c, hc, H⟩ := rot_est hBL hBE hC pM
  -- the uniform margins
  have hcq : ∀ t, ContinuousOn (fun θ => (W.q θ t).toVec) (Icc θ₀ θ₁) := fun t =>
    W.cont.comp (continuousOn_id.prodMk continuousOn_const) fun θ hθ => ⟨hθ, mem_univ _⟩
  have hgL : ContinuousOn (fun θ => ‖(LagrangeFrame.frame ((W.q θ W.τL).toVec
      - Lminus.toVec)).1‖) (Icc θ₀ θ₁) :=
    continuous_norm.comp_continuousOn ((continuous_fst.comp LagrangeFrame.frame.continuous)
      |>.comp_continuousOn ((hcq W.τL).sub continuousOn_const))
  have hgE : ContinuousOn (fun θ => ‖(EulerFrame.frame ((W.q θ W.τE).toVec
      - Eplus.toVec)).2‖) (Icc θ₀ θ₁) :=
    continuous_norm.comp_continuousOn ((continuous_snd.comp EulerFrame.frame.continuous)
      |>.comp_continuousOn ((hcq W.τE).sub continuousOn_const))
  obtain ⟨θL, hθL, hmaxL⟩ := isCompact_Icc.exists_isMaxOn hne hgL
  obtain ⟨θE, hθE, hmaxE⟩ := isCompact_Icc.exists_isMaxOn hne hgE
  have sL : ‖(baseL (W.q θL) W.τL).1‖ + ℓL * ρL / (√6 / 2) < ρL := (W.past θL hθL).strict
  have sE : ‖(baseE (W.q θE) W.τE).2‖ + ℓE * ρE / (vE / 4) < ρE := (W.future θE hθE).strict
  have bL' : ∀ θ ∈ Icc θ₀ θ₁, ‖(baseL (W.q θ) W.τL).1‖ ≤ ‖(baseL (W.q θL) W.τL).1‖ :=
    fun θ hθ => hmaxL hθ
  have bE' : ∀ θ ∈ Icc θ₀ θ₁, ‖(baseE (W.q θ) W.τE).2‖ ≤ ‖(baseE (W.q θE) W.τE).2‖ :=
    fun θ hθ => hmaxE hθ
  obtain ⟨mL, hmL⟩ : ∃ x, x = ρL - (‖(baseL (W.q θL) W.τL).1‖ + ℓL * ρL / (√6 / 2)) := ⟨_, rfl⟩
  obtain ⟨mE, hmE⟩ : ∃ x, x = ρE - (‖(baseE (W.q θE) W.τE).2‖ + ℓE * ρE / (vE / 4)) := ⟨_, rfl⟩
  have pmL : 0 < mL := by rw [hmL]; linarith
  have pmE : 0 < mE := by rw [hmE]; linarith
  have hβ : 0 < LagrangeFrame.bL - 2 * ℓL := by linarith [hBL.gapb]
  obtain ⟨S2, hS2, HS2⟩ := exists_exp_small (K := C) hβ (half_pos pmE)
  obtain ⟨μ₀, hμ₀, S1, HS1⟩ := small_of_ge hK hc hε
  obtain ⟨S, hS⟩ : ∃ x, x = max (max S1 S2) 0 := ⟨_, rfl⟩
  have hS1 : S1 ≤ S := by rw [hS]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hS2' : S2 ≤ S := by rw [hS]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hS0 : 0 ≤ S := by rw [hS]; exact le_max_right _ _
  have ha : 0 < vE / √6 := div_pos vE_pos LagrangeFrame.sqrt_six_pos
  obtain ⟨T1, H1⟩ := ge_of_window (w := Wc / √6) (S := S) ha
  obtain ⟨T2, H2⟩ := ge_of_window (w := Real.pi / (2 * RestMargins.omega)) (S := S) one_pos
  obtain ⟨μ₁, hμ₁⟩ : ∃ x, x = min μ₀ (min mL (mE / (2 * (C + 1)))) := ⟨_, rfl⟩
  have pμ₁ : 0 < μ₁ := by rw [hμ₁]; exact lt_min hμ₀ (lt_min pmL (by positivity))
  have hμ0 : μ₁ ≤ μ₀ := by rw [hμ₁]; exact min_le_left _ _
  have hμL : μ₁ ≤ mL := by rw [hμ₁]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hμE : μ₁ ≤ mE / (2 * (C + 1)) := by
    rw [hμ₁]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨μ₁, pμ₁, max T1 T2, fun θ hθ t ht σ τ μ Y uS sS hμ hσw hτw hY hmL' hYσ hcl hzT
    hmE' huB oS hS0' => ?_⟩
  have hσS : S ≤ σ := H1 t (le_of_max_le_left ht) σ
    (by rwa [show vE / √6 * t = vE * t / √6 by ring])
  have hτS : S ≤ τ := H2 t (le_of_max_le_right ht) τ (by rwa [one_mul])
  have hσ : 0 ≤ σ := hS0.trans hσS
  have hτ0 : 0 ≤ τ := hS0.trans hτS
  have he := W.he θ hθ
  have hκ : ‖(baseL (W.q θ) W.τL).1 + μ • W.e θ‖ + ℓL * ρL / (√6 / 2) ≤ ρL := by
    have h1 : ‖(baseL (W.q θ) W.τL).1 + μ • W.e θ‖ ≤ ‖(baseL (W.q θ) W.τL).1‖ + |μ| := by
      calc ‖(baseL (W.q θ) W.τL).1 + μ • W.e θ‖
          ≤ ‖(baseL (W.q θ) W.τL).1‖ + ‖μ • W.e θ‖ := norm_add_le _ _
        _ = ‖(baseL (W.q θ) W.τL).1‖ + |μ| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    have h2 := bL' θ hθ
    linarith
  have hzadm : ‖(EulerFrame.frame (Y (σ + (W.τE - W.τL)) - Eplus.toVec)).2‖
      + ℓE * ρE / (vE / 4) ≤ ρE := by
    have h1 : ‖(EulerFrame.frame (Y (σ + (W.τE - W.τL)) - Eplus.toVec)).2
        - (baseE (W.q θ) W.τE).2‖ ≤
        C * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ)) :=
      (norm_snd_le (EulerFrame.frame (Y (σ + (W.τE - W.τL)) - Eplus.toVec)
        - baseE (W.q θ) W.τE)).trans hzT
    have h2 := norm_le_insert' (EulerFrame.frame (Y (σ + (W.τE - W.τL)) - Eplus.toVec)).2
      (baseE (W.q θ) W.τE).2
    have h3 := HS2 σ (hS2'.trans hσS)
    have h4 : C * |μ| ≤ mE / 2 := by
      have h5 : |μ| ≤ mE / (2 * (C + 1)) := hμ.trans hμE
      have h6 : |μ| * (2 * (C + 1)) ≤ mE := by rwa [le_div_iff₀ (by positivity)] at h5
      have h8 : |μ| * (2 * (C + 1)) = 2 * (C * |μ|) + 2 * |μ| := by ring
      linarith only [h6, h8, abs_nonneg μ]
    have h7 : C * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ)) ≤ mE := by
      have : C * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ)) =
          C * |μ| + C * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ) := by ring
      linarith only [this, h3, h4]
    have h9 := bE' θ hθ
    linarith
  have hest := H (W.q θ) (W.ψ θ) (W.Δ θ) W.τL W.τE (W.A₀ θ) (W.B₀ θ) (W.e θ) (W.conn θ hθ)
    W.hτ rfl (W.past θ hθ) (W.future θ hθ) he σ τ μ Y uS sS hσ hτ0 hY hmL' hYσ hκ hcl hzT
    hzadm hmE' huB oS hS0'
  exact lt_of_le_of_lt hest (HS1 σ τ μ (hμ.trans hμ0) (hS1.trans hσS) (hS1.trans hτS))

/-- **The tail along the stable orbit.** -/
theorem tail_bound
    (hBL : ConnectingData.Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A
      LagrangeFrame.D (√6 / 2) LagrangeFrame.bL ℓL LL ρL ΦL ΨL)
    {uS sS : ℝ → LagrangeFrame.E3}
    (oS : Cone.ForwardOrbit
      (fun z => LagrangeFrame.A z.1 + (adaptedU fieldVec Lminus.toVec LagrangeFrame.frame z
        - LagrangeFrame.A z.1))
      (fun z => LagrangeFrame.D z.2 + (adaptedS fieldVec Lminus.toVec LagrangeFrame.frame z
        - LagrangeFrame.D z.2))
      (closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL) uS sS 0) :
    |∫ t in Ioi 0, fbL (uS t, sS t)| ≤ NL * ‖sS 0‖ / (LagrangeFrame.bL - 2 * ℓL) := by
  have hβ : 0 < LagrangeFrame.bL - 2 * ℓL := by linarith [hBL.gapb]
  obtain ⟨-, hbd⟩ := forward_integrable hBL.hyp hBL.gap4 hBL.gapa hBL.gapb oS NL_nonneg
    (fun z _ w _ => fbL_lip z w) fbL_zero
  have hg : IntegrableOn (fun t => NL * ‖sS 0‖ *
      Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hβ) 0).const_mul _
  have h1 := norm_integral_le_of_norm_le hg
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) => by
      rw [Real.norm_eq_abs]; exact hbd t ht.le))
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hβ), mul_zero, Real.exp_zero,
    Real.norm_eq_abs] at h1
  rw [neg_div_neg_eq, mul_one_div] at h1
  exact h1

/-- **SH2: the uniform rotation limit.** -/
theorem rot : MatchingSpine.RotStatement := by
  intro δ hδ ℓL ℓE
  by_cases hβ : 0 < LagrangeFrame.bL - 2 * ℓL
  swap
  · refine ⟨1, one_pos, ?_⟩
    intro LL ρL ΦL ΨL LE ρE ΦE ΨE hB
    exact absurd (by linarith [hB.hBL.gapb]) hβ
  obtain ⟨β, hβd⟩ : ∃ β, β = LagrangeFrame.bL - 2 * ℓL := ⟨_, rfl⟩
  rw [← hβd] at hβ
  have pNL := NL_nonneg
  refine ⟨δ * β / (4 * (NL + 1)), by positivity, ?_⟩
  intro LL ρL ΦL ΨL LE ρE ΦE ΨE hB hρ θ₀ θ₁ W K Cq Wc hCq
  obtain ⟨μ₁, hμ₁, T, H⟩ := rot_limit_unif hB W (Wc := Wc) hCq (half_pos hδ)
  refine ⟨μ₁, hμ₁, T, ?_⟩
  intro θ hθ sL hsL tnn v Y hT hμ hσw hτw hY
  obtain ⟨-, -, hsol, -, hs0, -, hball, hexit, htrans, hEnt, hballE, hadmE⟩ := hY
  obtain ⟨uS, sS, oS, hS0, -⟩ := hB.hBL.entrance_ex sL hsL
  have h1 := H θ hθ tnn hT (v 5) (v 3) (v 4) Y uS sS hμ hσw hτw (fun t ht => (hsol t ht).1)
    hball hexit htrans hEnt hballE hadmE oS (hS0.trans hs0.symm)
  have h2 := tail_bound hB.hBL oS
  rw [hS0, ← hβd] at h2
  have hsL' : ‖sL‖ ≤ ρL := by
    have : 0 ≤ ℓL * ρL / LagrangeFrame.bL := by
      have := hB.hBL.hℓ
      have := hB.hBL.hρ
      have : 0 < LagrangeFrame.bL := by linarith [hB.hBL.gapb]
      positivity
    linarith
  have h3 : NL * ‖sL‖ ≤ δ * β / 4 := by
    have a1 : NL * ‖sL‖ ≤ NL * ρL := mul_le_mul_of_nonneg_left hsL' pNL
    have a2 : NL * ρL ≤ NL * (δ * β / (4 * (NL + 1))) := mul_le_mul_of_nonneg_left hρ pNL
    have a3 : NL * (δ * β / (4 * (NL + 1))) = δ * β / 4 * (NL / (NL + 1)) := by
      field_simp <;> ring
    have a4 : NL / (NL + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have a5 : δ * β / 4 * (NL / (NL + 1)) ≤ δ * β / 4 :=
      mul_le_of_le_one_right (by positivity) a4
    linarith
  have h4 : NL * ‖sL‖ / β ≤ δ / 4 := by
    rw [div_le_iff₀ hβ]; linarith
  have h5 := abs_lt.1 h1
  have h6 := abs_le.1 (h2.trans h4)
  rw [abs_le]
  constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]


end

end CollinearScattering.ShadowRot
