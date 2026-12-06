import CollinearScattering.BeamSide
import CollinearScattering.LagrangeSide
import CollinearScattering.RotationLimit
import CollinearScattering.BeamRescale
import CollinearScattering.ShadowingSymmetry
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Accumulation of the beam: the final assembly

* `beamAccumulationRev_rot`: the reversed accumulation statement is invariant under rotations
  of the beam (the angle `θ₀` shifts by the rotation angle).
* `beamAccumulation_unit_of_decreasing`: reduction of the general collinear beam to
  `a = fun i => α i • e` with `toC e = 1` and `α` decreasing.
* `exists_boxes_small`, `exists_scheme_solution_unif`, `exists_reduced_shadow_unif`: variants of
  the corresponding results of `ReducedShadow.lean` with the data chosen before `ξ₁, μ₁`.
* `accumulationRev_decreasing`: `BeamAccumulationRev` for such a beam, with `θ₀ = 0`; the
  ejection at angle `Δ` is shadowed using the connecting orbit of rotation `-Δ`.
* `beamAccumulation_unit`, `collinearDensityEqualMasses_of_two_inputs`: the final theorems.
-/

open Filter Topology Set Metric

namespace CollinearScattering.AccumulationFinal

open CollinearScattering

noncomputable section

/-! ## Rotations and the reduction to a decreasing beam along `toC e = 1` -/

lemma pi_norm_rot (φ : ℝ) (x : Fin 3 → Pt) : ‖(fun i => rot φ (x i))‖ = ‖x‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_
    rw [norm_rot]; exact norm_le_pi_norm x i
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    rw [← norm_rot φ (x i)]
    exact norm_le_pi_norm (fun i => rot φ (x i)) i

lemma rot_rot_neg (φ : ℝ) (z : Pt) : rot φ (rot (-φ) z) = z := by
  rw [rot_rot, add_neg_cancel, rot_zero]

/-- A rotated solution is a solution. -/
theorem isSolution_rot {G : ℝ} {m : Fin 3 → ℝ} {Q P : ℝ → Fin 3 → Pt}
    (h : IsSolution G m Q P) (φ : ℝ) :
    IsSolution G m (fun t i => rot φ (Q t i)) (fun t i => rot φ (P t i)) where
  collisionFree t i j hij hEq := h.collisionFree t i j hij (rot_injective φ hEq)
  velocity t i := (rotCLM φ).hasFDerivAt.comp_hasDerivAt t (h.velocity t i)
  newton t i := by
    have h1 := (rotCLM φ).hasFDerivAt.comp_hasDerivAt t (h.newton t i)
    have h2 : accel G m (fun j => rot φ (Q t j)) i = rot φ (accel G m (Q t) i) :=
      accel_map (rotCLM φ) (norm_rot φ) (Q t) i
    show HasDerivAt (fun s => rot φ (P s i)) (accel G m (fun j => rot φ (Q t j)) i) t
    rw [h2]
    exact h1

lemma energySphere_rot_eq {m : Fin 3 → ℝ} (φ : ℝ) (a : Fin 3 → Pt) :
    EnergySphere m (fun i => rot φ (a i)) = EnergySphere m a := by
  unfold EnergySphere
  simp only [norm_rot]

/-- **Rotation invariance of the reversed accumulation statement.** -/
theorem beamAccumulationRev_rot {a : Fin 3 → Pt} (φ : ℝ)
    (h : BeamAccumulationRev 1 (fun _ => 1) a) :
    BeamAccumulationRev 1 (fun _ => 1) (fun i => rot φ (a i)) := by
  obtain ⟨θ₀, hθ⟩ := h
  refine ⟨θ₀ + φ, fun Δ hΔ q p b hej hb t₀ ht₀ δ hδ => ?_⟩
  have hej' := hej.rotate (-φ)
  have hL : (fun i => rot (-φ) (rot (θ₀ + φ + Δ) (lagrange0 i)))
      = fun i => rot (θ₀ + Δ) (lagrange0 i) := by
    funext i
    rw [rot_rot, show -φ + (θ₀ + φ + Δ) = θ₀ + Δ by ring]
  rw [hL] at hej'
  have hb' : (fun i => rot (-φ) (b i)) ∈ EnergySphere (fun _ => (1 : ℝ)) a := by
    have := energySphere_rot (-φ) hb
    rwa [energySphere_rot_eq] at this
  obtain ⟨Q, P, s, hsol, hlim, hQ, hP⟩ := hθ Δ hΔ _ _ _ hej' hb' t₀ ht₀ δ hδ
  refine ⟨fun t i => rot φ (Q t i), fun t i => rot φ (P t i), s, isSolution_rot hsol φ,
    fun i => ?_, ?_, ?_⟩
  · have h1 := ((rotCLM φ).continuous.tendsto _).comp (hlim i)
    have e : rotCLM φ (-a i) = -rot φ (a i) := by rw [map_neg]; rfl
    rw [e] at h1
    exact h1
  · have e : (fun i => rot φ (Q s i)) - q t₀
        = fun i => rot φ ((Q s - fun j => rot (-φ) (q t₀ j)) i) := by
      funext i
      simp only [Pi.sub_apply, rot_sub, rot_rot_neg]
    show ‖(fun i => rot φ (Q s i)) - q t₀‖ < δ
    rw [e, pi_norm_rot]
    exact hQ
  · have e : (fun i => rot φ (P s i)) + p t₀
        = fun i => rot φ ((P s + fun j => rot (-φ) (p t₀ j)) i) := by
      funext i
      simp only [Pi.add_apply, rot_add, rot_rot_neg]
    show ‖(fun i => rot φ (P s i)) + p t₀‖ < δ
    rw [e, pi_norm_rot]
    exact hP

/-- The unit vector along the first axis. -/
def e₀ : Pt := !₂[1, 0]

/-- The unit vector along the second axis. -/
def f₀ : Pt := !₂[0, 1]

lemma toC_e₀ : toC e₀ = 1 := by
  apply Complex.ext <;> simp [toC, e₀]

lemma toC_f₀ : toC f₀ = Complex.I := by
  apply Complex.ext <;> simp [toC, f₀]

/-- **Reduction to a decreasing beam along `toC e = 1`.** -/
theorem beamAccumulation_unit_of_decreasing
    (H : ∀ (α : Fin 3 → ℝ) (e : Pt), toC e = 1 → α 0 + α 1 + α 2 = 0 → α 1 < α 0 →
      α 2 < α 1 → BeamAccumulationRev 1 (fun _ => 1) (fun i => α i • e))
    (e : Pt) (v : Fin 3 → ℝ) (he : e ≠ 0) (hs : ∑ i, v i = 0) (hm : MiddleIsSecond v) :
    BeamAccumulation 1 (fun _ => 1) (fun i => v i • e) := by
  obtain ⟨α, e', he', hα, h01, h12, hv⟩ := BeamSide.exists_ordered_of_middle he hs hm
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = Complex.arg (toC e') := ⟨_, rfl⟩
  have hrot : rot φ e₀ = e' := by
    apply toC_injective
    rw [LagrangeSide.toC_rot, toC_e₀, mul_one, hφ]
    have h1 := Complex.norm_mul_exp_arg_mul_I (toC e')
    rw [abs_toC, he', Complex.ofReal_one, one_mul] at h1
    exact h1
  have ha : (fun i => v i • e) = fun i => rot φ (α i • e₀) := by
    funext i
    rw [hv i, rot_smul, hrot]
  rw [ha]
  exact beamAccumulation_of_rev (beamAccumulationRev_rot φ (H α e₀ toC_e₀ hα h01 h12))


/-! ## The boxes, and the reduced shadow with the data chosen before `ξ₁`, `μ₁`

The following are variants of `ReducedShadow.exists_boxes`, `ReducedShadow.exists_scheme_solution`
and `ReducedShadow.exists_reduced_shadow'` with two differences: the boxes have a prescribed small
Lipschitz constant at `Eplus`, and the data of the shadow (`τL, τE, A₀, B₀, e, r, W, C, tn` and
the forward orbit `(uS, sS)`) are chosen before the smallness parameters `ξ₁, μ₁`. The proofs are
those of `ReducedShadow.lean` (where `ξ₁, μ₁` are used only in the final call of
`Scheme.exists_solution`). -/

section Copies

open CollinearScattering.Reduced CollinearScattering.ConnectingData CollinearScattering.PassageBVP
open CollinearScattering.Reduced.EulerBendingNative
open CollinearScattering.PassageData CollinearScattering.TransitDefect
open CollinearScattering.EnergyCoordinate CollinearScattering.ReducedShadow

/-- **Boxes with all smallness facts and `2 LE (2 coneK) < 1`** (a variant of
`ReducedShadow.exists_boxes` with a prescribed bound on the Lipschitz constant at `Eplus`). -/
theorem exists_boxes_small :
    ∃ ℓL LL ℓE LE : ℝ, 2 * LE * (2 * CollinearSign.coneK) < 1 ∧ ∃ ρ₁ > 0, ∀ ρL ρE : ℝ, 0 < ρL → ρL ≤ ρ₁ → 0 < ρE → ρE ≤ ρ₁ →
      ∃ (ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3) (ΦE : EulerFrame.E2 → EulerFrame.E4)
        (ΨE : EulerFrame.E4 → EulerFrame.E2), Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE := by
  obtain ⟨ℓL, LL, -, -, hLL, ρL₁, hρL₁, HL⟩ := setup_Lminus (L₀ := 1) one_pos
  have hK := CollinearSign.coneK_pos
  obtain ⟨ℓE, LE, -, -, hLE', ρE₁, hρE₁, HE⟩ :=
    setup_Eplus (L₀ := min 1 (1 / (8 * CollinearSign.coneK))) (lt_min one_pos (by positivity))
  have hLE : LE ≤ 1 := hLE'.trans (min_le_left _ _)
  have hLK : 2 * LE * (2 * CollinearSign.coneK) < 1 := by
    have h1 : LE ≤ 1 / (8 * CollinearSign.coneK) := hLE'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨ρb, hρb, Hb⟩ := bend_exit_E (ε := 1 / 200) (by norm_num)
  obtain ⟨ρe, hρe, K, hK, He⟩ := ell_exit_E
  obtain ⟨ρl, hρl, C, hC, Hl⟩ := ell_lip_E
  obtain ⟨ρc, hρc, Hc⟩ := exists_radius_Eplus
  obtain ⟨ρd, hρd, Hd⟩ := exists_radius_transverse
  obtain ⟨ρ₁, hρ₁⟩ : ∃ ρ₁, ρ₁ = min (min (min ρL₁ ρE₁) (min ρb ρe)) (min ρl (min ρc ρd)) :=
    ⟨_, rfl⟩
  have hpos : 0 < ρ₁ := by
    rw [hρ₁]
    exact lt_min (lt_min (lt_min hρL₁ hρE₁) (lt_min hρb hρe)) (lt_min hρl (lt_min hρc hρd))
  refine ⟨ℓL, LL, ℓE, LE, hLK, ρ₁, hpos, fun ρL ρE h0L hL h0E hE => ?_⟩
  have h1 : ρ₁ ≤ ρL₁ := by rw [hρ₁]; exact (min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _))
  have h2 : ρ₁ ≤ ρE₁ := by rw [hρ₁]; exact (min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _))
  have h3 : ρ₁ ≤ ρb := by rw [hρ₁]; exact (min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _))
  have h4 : ρ₁ ≤ ρe := by rw [hρ₁]; exact (min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _))
  have h5 : ρ₁ ≤ ρl := by rw [hρ₁]; exact (min_le_right _ _).trans (min_le_left _ _)
  have h6 : ρ₁ ≤ ρc := by rw [hρ₁]; exact (min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _))
  have h7 : ρ₁ ≤ ρd := by rw [hρ₁]; exact (min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _))
  obtain ⟨hregL, ΦL, ΨL, hBL⟩ := HL ρL h0L (hL.trans h1)
  obtain ⟨hregE, ΦE, ΨE, hBE⟩ := HE ρE h0E (hE.trans h2)
  have hsub : ∀ ρ', ρE ≤ ρ' → ∀ z ∈ closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE,
      z ∈ closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ' := fun ρ' h z hz =>
    closedBall_subset_closedBall h hz
  refine ⟨ΦL, ΨL, ΦE, ΨE, hBL, hBE, hregL, hregE,
    fun z hz => Hc z (hsub ρc (hE.trans h6) z hz),
    fun z hz => Hd z (hsub ρd (hE.trans h7) z hz), hLL, hLE, ?_, ⟨K, hK, ?_⟩,
    ⟨C, hC, fun z z' hz hz' => (Hl z z' (hz.trans (hE.trans h5))
      (hz'.trans (hE.trans h5))).1⟩⟩
  · intro τ s₀ u₁ hτ hs hu
    exact Hb hBE (hE.trans h3) hτ hs hu
  · intro τ s₀ u₁ hτ hs hu
    exact He hBE (hE.trans h4) hτ hs hu

set_option maxHeartbeats 4000000 in
/-- **The matching scheme with the real maps, and its solution for every large winding index.**
For every large `n` there are unknowns `v = (ξ, x, y, τ, μ, σ)` in the control region solving
the six matching equations; for them the entrance point of the passage at `Eplus` is the end of
the transit (`UE = zT.1`) and the exit point of that passage is the chart point. -/
theorem exists_scheme_solution_unif {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (hq : IsConnecting q ψ Δ)
    (htr : Transversal q) (hslow : SlowApproach q)
    {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}
    (hB : Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE) (K : ChartData ℓE ρE ΦE)
    {sL : LagrangeFrame.E3} (hsL : ‖sL‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL)
    (hGL : 0 < Gvec (Lminus.toVec + LagrangeFrame.frame.symm (ΨL sL, sL))) :
    ∃ (τL τE : ℝ) (A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3)
      (B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2) (e : LagrangeFrame.E3) (μmax T₀ S₀ r W Cq : ℝ)
      (tn : ℕ → ℝ),
      τL ≤ τE ∧
      PastEnd fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame
        (√6 / 2) ℓL ρL LL ΦL τL A₀ ∧
      FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
        (vE / 4) ℓE ρE LE ΨE τE B₀ ∧
      ‖e‖ = 1 ∧ 0 ≤ T₀ ∧ 0 ≤ S₀ ∧ 0 < r ∧ 0 ≤ Cq ∧ Tendsto tn atTop atTop ∧
      ∀ ξ₁ μ₁ : ℝ, 0 < ξ₁ → 0 < μ₁ → ∃ N : ℕ, ∀ n ≥ N, ∃ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀,
        |v 0| ≤ ξ₁ ∧ r / 4 * Real.exp (-(vE / 4) * v 3) ≤ v 1 ∧
        v 1 ≤ 2 * r * Real.exp (-(vE / 4) * v 3) ∧
        |v 2| ≤ Real.exp (-((vE / 4 + vE / 2) / 2) * tn n) ∧
        |v 3 - tn n| ≤ Real.pi / (2 * RestMargins.omega) ∧ |v 4| ≤ μ₁ ∧
        |v 5 - vE * tn n / √6| ≤ W / √6 ∧
        ‖(baseL q τL).1 + v 4 • e‖ + ℓL * ρL / (√6 / 2) ≤ ρL ∧
        ‖(zTv q τL τE ρL e sL v).2‖ + ℓE * ρE / (vE / 4) ≤ ρE ∧ ‖u1v K.chart v‖ + ℓE * ρE / vE ≤ ρE ∧
        ‖zTv q τL τE ρL e sL v - baseE q τE‖ ≤ Cq * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) ∧
        UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) = (zTv q τL τE ρL e sL v).1 ∧
        ptE (u1v K.chart v, SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v)) = K.chart (v 0) (v 1) (v 2) ∧
        transitSol τL τE (zLv q τL ρL e sL v) τL = dataVec (zLv q τL ρL e sL v) ∧
        (∀ t ∈ Icc τL τE, HasDerivAt (transitSol τL τE (zLv q τL ρL e sL v))
            (fieldVec (transitSol τL τE (zLv q τL ρL e sL v) t)) t ∧
          (State.ofVec (transitSol τL τE (zLv q τL ρL e sL v) t)).Regular ∧
          ‖transitSol τL τE (zLv q τL ρL e sL v) t - (q t).toVec‖ ≤
            Cq * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5))) := by
  have hBL := hB.hBL
  have hBE := hB.hBE
  obtain ⟨τL, τE, A₀, B₀, hτ, hP, hF, hR, hz, hl⟩ := connection_setup hq htr hslow hBL hBE
  obtain ⟨Wv, Λ, hWv, hWL, hpast, hΛ, -, -, -, -, e, φ, he, hφ, hφe, -⟩ := hR
  obtain ⟨μmax, hμmax, T₀, hT₀, S₀, hS₀, C1, hC1, Cβ, hCβ, H, hH, Cq, hCq, hzc, htrv, Hd⟩ :=
    scheme_data hq hB K hsL hGL hτ hP hF hWv hWL hpast hΛ he hφ hφe hz hl
  obtain ⟨Kb, hKb, Hb⟩ := hB.ell
  have hv := vE_pos
  have hρE := hBE.hρ
  have hα : 0 < vE - 2 * ℓE := by linarith [hBE.gapa]
  have hbK : 0 < vE / 4 - 2 * ℓE := by linarith [hBE.gapb]
  have hβ : 0 < LagrangeFrame.bL - 2 * ℓL := by linarith [hBL.gapb]
  have hzn : 0 < ‖bendP (q τE)‖ := norm_pos_iff.mpr hz
  -- membership helpers
  have hT : ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀, 0 ≤ v 3 := fun v hv => hT₀.trans hv.2.2.2.1
  have hadm : ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀, ‖(zTv q τL τE ρL e sL v).2‖ + ℓE * ρE / (vE / 4) ≤ ρE :=
    fun v hv => (Hd v hv).2.1
  have hu1 : ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀, ‖u1v K.chart v‖ + ℓE * ρE / vE ≤ ρE :=
    fun v hv => K.adm (v 0) (v 1) (v 2) hv.1 hv.2.1 hv.2.2.1
  -- continuity of the basic pieces
  have hchart : ContinuousOn (fun v : MatchingScheme.V => K.chart (v 0) (v 1) (v 2)) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) := by
    have hm : Continuous fun v : MatchingScheme.V => (v 0, v 1, v 2) :=
      (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))
    exact ContinuousOn.comp (g := fun p : ℝ × ℝ × ℝ => K.chart p.1 p.2.1 p.2.2)
      (f := fun v : MatchingScheme.V => (v 0, v 1, v 2)) K.cont hm.continuousOn
      (fun v hv => ⟨hv.1, hv.2.1, hv.2.2.1⟩)
  have hgBc : ContinuousOn (fun v : MatchingScheme.V => K.gB (v 0) (v 1) (v 2)) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) := by
    have hm : Continuous fun v : MatchingScheme.V => (v 0, v 1, v 2) :=
      (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))
    exact ContinuousOn.comp (g := fun p : ℝ × ℝ × ℝ => K.gB p.1 p.2.1 p.2.2)
      (f := fun v : MatchingScheme.V => (v 0, v 1, v 2)) K.gB_cont hm.continuousOn
      (fun v hv => ⟨hv.1, hv.2.1, hv.2.2.1⟩)
  have hcE : Continuous cE := EulerFrame.frame.continuous.comp (continuous_id.sub continuous_const)
  have hu1c : ContinuousOn (fun v : MatchingScheme.V => u1v K.chart v) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    continuous_fst.comp_continuousOn (hcE.comp_continuousOn hchart)
  have hs0c : ContinuousOn (fun v : MatchingScheme.V => (zTv q τL τE ρL e sL v).2) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    continuous_snd.comp_continuousOn hzc
  have hT3c : ContinuousOn (fun v : MatchingScheme.V => v 3) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    (continuous_apply 3).continuousOn
  have hadm3 : ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀, 0 ≤ v 3 ∧ ‖(zTv q τL τE ρL e sL v).2‖ + ℓE * ρE / (vE / 4) ≤ ρE ∧
      ‖u1v K.chart v‖ + ℓE * ρE / vE ≤ ρE := fun v hv => ⟨hT v hv, hadm v hv, hu1 v hv⟩
  have hSEc : ContinuousOn (fun v : MatchingScheme.V => SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v)) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    continuousOn_passS_comp hBE hT3c hs0c hu1c hadm3
  have hUEc : ContinuousOn (fun v : MatchingScheme.V => UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v)) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    continuousOn_passU_comp hBE hT3c hs0c hu1c hadm3
  have hΦc : ContinuousOn ΦE {x | ‖x‖ + ℓE * ρE / vE ≤ ρE} :=
    continuousOn_of_lip hBE.hL.le fun x hx y hy => hBE.Φlip x y hx hy
  have hΨc : ContinuousOn ΨE {y | ‖y‖ + ℓE * ρE / (vE / 4) ≤ ρE} :=
    continuousOn_of_lip hBE.hL.le fun x hx y hy => hBE.Ψlip x y hx hy
  have hΦu : ContinuousOn (fun v : MatchingScheme.V => ΦE (u1v K.chart v)) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    hΦc.comp hu1c (fun v hv => hu1 v hv)
  have hΨs : ContinuousOn (fun v : MatchingScheme.V => ΨE (zTv q τL τE ρL e sL v).2) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    hΨc.comp hs0c (fun v hv => hadm v hv)
  -- the continuity fields
  have c_zB : ContinuousOn (fun v : MatchingScheme.V =>
      bendP (State.ofVec (K.chart (v 0) (v 1) (v 2)))) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    continuous_bendP_ofVec.comp_continuousOn hchart
  have c_ℓB : ContinuousOn (fun v : MatchingScheme.V =>
      (State.ofVec (K.chart (v 0) (v 1) (v 2))).ell) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    contDiff_ell.continuous.comp_continuousOn hchart
  have c_Λ : ContinuousOn (fun v : MatchingScheme.V => lam3 ΦE (K.chart (v 0) (v 1) (v 2))) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    continuous_proj3.comp_continuousOn ((continuous_snd.comp_continuousOn
      (hcE.comp_continuousOn hchart)).sub hΦu)
  have c_zS : ContinuousOn (fun v : MatchingScheme.V =>
      bendP (State.ofVec (ptE (u1v K.chart v, SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v))))) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    (continuous_bendP_ofVec.comp continuous_ptE).comp_continuousOn (hu1c.prodMk hSEc)
  have c_ℓS : ContinuousOn (fun v : MatchingScheme.V => ellE (u1v K.chart v, SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v))) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    continuous_ell_ptE.comp_continuousOn (hu1c.prodMk hSEc)
  have c_eK : ContinuousOn (fun v : MatchingScheme.V => (SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) - ΦE (u1v K.chart v)) 3) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    continuous_proj3.comp_continuousOn (hSEc.sub hΦu)
  have c_eU : ContinuousOn (fun v : MatchingScheme.V => φ (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) - ΨE (zTv q τL τE ρL e sL v).2)) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    φ.continuous.comp_continuousOn (hUEc.sub hΨs)
  have c_δ : ContinuousOn (fun v : MatchingScheme.V => φ ((zTv q τL τE ρL e sL v).1 - ΨE (zTv q τL τE ρL e sL v).2)) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    φ.continuous.comp_continuousOn ((continuous_fst.comp_continuousOn hzc).sub hΨs)
  have c_enE : ContinuousOn (fun v : MatchingScheme.V => gam (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2)) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) := by
    intro v hv
    obtain ⟨y, -, hym, hy0, -, -⟩ := (euler_passage hBE hB.regE).choose_spec.2 (hT v hv)
      (hadm v hv) (hu1 v hv)
    have hmem := (hym 0 ⟨le_rfl, hT v hv⟩).1
    rw [hy0, frame_ptE] at hmem
    exact ContinuousAt.comp_continuousWithinAt (g := gam)
      (f := fun v : MatchingScheme.V => (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2))
      ((contDiffAt_gam (hB.regE _ hmem)).continuousAt) ((hUEc v hv).prodMk (hs0c v hv))
  have c_enL : ContinuousOn (fun v : MatchingScheme.V => gam (zTv q τL τE ρL e sL v)) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) := by
    intro v hv
    have hreg := ((Hd v hv).2.2.2.2.2.2.2.2.2.2 τE ⟨hτ, le_rfl⟩).2.1
    have hpt : ptE (zTv q τL τE ρL e sL v) = transitSol τL τE (zLv q τL ρL e sL v) τE := ptE_cE _
    rw [← hpt] at hreg
    exact ContinuousAt.comp_continuousWithinAt (g := gam)
      (f := fun v : MatchingScheme.V => zTv q τL τE ρL e sL v) ((contDiffAt_gam hreg).continuousAt) (hzc v hv)
  -- the estimate fields
  have f_bend : ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀,
      ‖bendP (State.ofVec (ptE (u1v K.chart v, SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v)))) - (Real.exp (-(vE / 4) * v 3) : ℂ) *
        Complex.exp ((RestMargins.omega * v 3 : ℝ) * Complex.I) *
        bendP (State.ofVec (ptE (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2)))‖ ≤
      1 / 200 * Real.exp (-(vE / 4) * v 3) *
        (‖bendP (State.ofVec (ptE (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2)))‖ + |ellE (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2)|) :=
    fun v hv => hB.bend (hT v hv) (hadm v hv) (hu1 v hv)
  have f_z0 : ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀,
      ‖bendP (State.ofVec (ptE (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2)))‖ ≤ 2 * ‖bendP (q τE)‖ := fun v hv => by
    rw [bendP_ptE]; exact (Hd v hv).2.2.2.1
  have f_ℓ0 : ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀, |ellE (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2)| ≤ ‖bendP (q τE)‖ :=
    fun v hv => (Hd v hv).2.2.2.2.1
  have f_near : ∀ η > 0, ∃ μ₁ > 0, ∃ σ₁ : ℝ, ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀, |v 4| ≤ μ₁ → σ₁ ≤ v 5 →
      ‖bendP (State.ofVec (ptE (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2))) - bendP (q τE)‖ ≤ η := by
    intro η hη
    obtain ⟨μ₂, hμ₂, σ₁, H'⟩ := composite_z0_near hq.sol hτ hBL hP hF he hsL η hη
    exact ⟨μ₂, hμ₂, σ₁, fun v hv h4 h5 => by rw [bendP_ptE]; exact H' (v 5) (v 4) h4 h5⟩
  have f_ell : ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀, |ellE (u1v K.chart v, SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v))| ≤
      |ellE (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2)| * Real.exp (-(vE / 2) * v 3) * Real.exp (Kb * ρE) :=
    fun v hv => Hb (hT v hv) (hadm v hv) (hu1 v hv)
  have f_long : ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀, |(SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) - ΦE (u1v K.chart v)) 3| ≤
      2 * ρE * Real.exp (-(vE / 4 - 2 * ℓE) * v 3) :=
    fun v hv => (long_exit_E hBE (hT v hv) (hadm v hv) (hu1 v hv)).2
  have f_entr : ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀, |φ (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) - ΨE (zTv q τL τE ρL e sL v).2)| ≤
      2 * ρE * Real.exp (-(vE - 2 * ℓE) * v 3) :=
    fun v hv => (entr_unstable_E hBE (hT v hv) (hadm v hv) (hu1 v hv) hφ).2
  have f_enE : ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀, 0 < gam (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2) := fun v hv => (Hd v hv).2.2.2.2.2.1
  have f_enL : ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀, 0 < gam (zTv q τL τE ρL e sL v) := fun v hv => (Hd v hv).2.2.2.2.2.2.1
  have f_en : ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀, |Real.log (gam (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2)) - Real.log (gam (zTv q τL τE ρL e sL v))
      - (√6 * v 5 - vE * v 3)| ≤ H := fun v hv => (Hd v hv).2.2.2.2.2.2.2.1
  have f_budget : 1 / 200 * (2 * ‖bendP (q τE)‖ + ‖bendP (q τE)‖) ≤ ‖bendP (q τE)‖ / 40 := by
    linarith only [hzn]
  -- the scheme
  let S : MatchingScheme.Scheme :=
    { ν := vE / 4, ω := RestMargins.omega, ρ := vE / 2, bK := vE / 4 - 2 * ℓE,
      α := vE - 2 * ℓE, β := LagrangeFrame.bL - 2 * ℓL, γE := vE, γL := √6, H := H,
      ε := 1 / 200, Mz := 2 * ‖bendP (q τE)‖, Mℓ := ‖bendP (q τE)‖, Cb := K.Cb, Cℓ := K.Cℓ,
      LΛ := K.LΛ, CK := 2 * ρE, Cα := 2 * ρE, Cβ := Cβ, Kℓ := Kb * ρE, c := φ (Λ e),
      g₀ := K.g₀, zstar := bendP (q τE), Z₀ := K.Z₀, ξmax := K.ξmax, xmax := K.xmax,
      ymax := K.ymax, μmax := μmax, T₀ := T₀, S₀ := S₀,
      zB := fun ξ x y => bendP (State.ofVec (K.chart ξ x y)), gB := K.gB,
      ℓB := fun ξ x y => (State.ofVec (K.chart ξ x y)).ell,
      Λ := fun ξ x y => lam3 ΦE (K.chart ξ x y),
      zS := fun v => bendP (State.ofVec (ptE (u1v K.chart v, SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v)))),
      ℓS := fun v => ellE (u1v K.chart v, SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v)),
      eK := fun v => (SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) - ΦE (u1v K.chart v)) 3,
      z0 := fun v => bendP (State.ofVec (ptE (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2))),
      ℓ0 := fun v => ellE (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2),
      eU := fun v => φ (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) - ΨE (zTv q τL τE ρL e sL v).2),
      δ := fun v => φ ((zTv q τL τE ρL e sL v).1 - ΨE (zTv q τL τE ρL e sL v).2),
      enE := fun v => gam (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2),
      enL := fun v => gam (zTv q τL τE ρL e sL v),
      ν_pos := by linarith only [hv], ω_pos := RestMargins.omega_pos,
      ν_lt_ρ := by linarith only [hv], ρ_le_two_ν := by linarith only [hv],
      bK_pos := hbK, α_pos := hα, β_pos := hβ, γE_pos := hv,
      γL_pos := LagrangeFrame.sqrt_six_pos, H_nonneg := hH, ε_nonneg := by norm_num,
      Mℓ_nonneg := norm_nonneg _, Cb_nonneg := K.Cb_nonneg, Cℓ_nonneg := K.Cℓ_nonneg,
      LΛ_nonneg := K.LΛ_nonneg, CK_nonneg := by linarith only [hρE],
      Cα_nonneg := by linarith only [hρE], Cβ_nonneg := hCβ, c_ne := hφe, g₀_pos := K.g₀_pos,
      zstar_ne := hz, Z₀_ne := K.Z₀_ne, ξmax_pos := K.ξmax_pos, xmax_pos := K.xmax_pos,
      ymax_pos := K.ymax_pos, μmax_pos := hμmax,
      cont_zB := c_zB, cont_gB := hgBc, cont_ℓB := c_ℓB, cont_Λ := c_Λ, cont_zS := c_zS,
      cont_ℓS := c_ℓS, cont_eK := c_eK, cont_eU := c_eU, cont_δ := c_δ, cont_enE := c_enE,
      cont_enL := c_enL, bend_exit := f_bend, z0_bound := f_z0, ℓ0_bound := f_ℓ0,
      bend_budget := f_budget, z0_near := f_near, ell_exit := f_ell, long_exit := f_long,
      bend_family := fun v hv => K.bend _ _ _ hv.1 hv.2.1 hv.2.2.1,
      ell_family := fun v hv => K.gB_ge _ _ _ hv.1 hv.2.1 hv.2.2.1,
      ell_expand := fun v hv => K.ell _ _ _ hv.1 hv.2.1 hv.2.2.1,
      long_pos := K.long_pos, long_neg := K.long_neg,
      long_lip := fun v hv => K.long_lip _ _ _ hv.1 hv.2.1 hv.2.2.1,
      entr_unstable := f_entr, transversal := htrv, enE_pos := f_enE, enL_pos := f_enL,
      energy := f_en }
  refine ⟨τL, τE, A₀, B₀, e, μmax, T₀, S₀, S.r, S.W, C1 + Cq, S.tau, hτ, hP, hF, he, hT₀, hS₀,
    S.r_pos,
    by positivity, S.tendsto_tau, fun ξ₁ μ₁ hξ₁ hμ₁ => ?_⟩
  obtain ⟨N, hN⟩ := S.exists_solution hξ₁ hμ₁
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨v, hvD, h1, h2, h3, h4, h5, b0, bx1, bx2, by2, bτ, bμ, bσ⟩ := hN n hn
  have hv : v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀ := hvD
  obtain ⟨dκ, dadm, dzC, -, -, -, -, -, dinj, dst, dtr⟩ := Hd v hv
  -- E6 and E5 give one entrance point
  have h5' : φ (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) - ΨE (zTv q τL τE ρL e sL v).2) = φ ((zTv q τL τE ρL e sL v).1 - ΨE (zTv q τL τE ρL e sL v).2) := h5
  rw [map_sub, map_sub] at h5'
  have hUE : UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) = (zTv q τL τE ρL e sL v).1 := dinj (by linarith only [h5']) h4
  -- E1 to E4 give the chart point as the exit point
  have hpt : ptE (u1v K.chart v, (cE (K.chart (v 0) (v 1) (v 2))).2) = K.chart (v 0) (v 1) (v 2) := by
    show ptE ((cE (K.chart (v 0) (v 1) (v 2))).1, (cE (K.chart (v 0) (v 1) (v 2))).2) = _
    rw [Prod.mk.eta]; exact ptE_cE _
  have hb : bendP (State.ofVec (ptE (u1v K.chart v, SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v)))) =
      bendP (State.ofVec (ptE (u1v K.chart v, (cE (K.chart (v 0) (v 1) (v 2))).2))) := by
    rw [hpt]; exact h2.symm
  have h1' : ((cE (K.chart (v 0) (v 1) (v 2))).2 - ΦE (u1v K.chart v)) 3 = (SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) - ΦE (u1v K.chart v)) 3 := h1
  rw [PiLp.sub_apply, PiLp.sub_apply] at h1'
  have hl : ellE (u1v K.chart v, SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v)) = ellE (u1v K.chart v, (cE (K.chart (v 0) (v 1) (v 2))).2) := by
    show _ = (State.ofVec (ptE (u1v K.chart v, (cE (K.chart (v 0) (v 1) (v 2))).2))).ell
    rw [hpt]; exact h3.symm
  have hSE := stable_eq_of_data hb (by linarith only [h1']) hl
  have hX : 0 ≤ |v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5) := by positivity
  have hCX : C1 * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) ≤
      (C1 + Cq) * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) := by nlinarith only [hX, hCq]
  have hCX' : Cq * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) ≤
      (C1 + Cq) * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) := by nlinarith only [hX, hC1]
  refine ⟨v, hv, b0, bx1, bx2, by2, bτ, bμ, bσ, dκ, dadm, hu1 v hv, dzC.trans hCX, hUE,
    by rw [hSE]; exact hpt, dst, fun t ht => ⟨(dtr t ht).1, (dtr t ht).2.1,
      (dtr t ht).2.2.trans hCX'⟩⟩

/-- **The reduced shadowing orbit.** For a transversal connecting orbit `q` with slow approach to
`Eplus`, boxes with all smallness facts (`Boxes`, which exist for all small radii by
`exists_boxes`), an incoming chart at the exit of the box at `Eplus` (`ChartData`), and entrance
stable coordinates `sL` at `Lminus` with positive energy on the stable graph: for every large
winding index `n` there is one solution `Y` of `y' = fieldVec y` on `[0, σ + (τE - τL) + τ]`,
through regular states, which starts in the box at `Lminus` with stable coordinates `sL`
(exponentially close to the stable graph), follows the connecting orbit during the transit, and
ends exactly at the chart point with parameters `(ξ, x, y)`. -/
theorem exists_reduced_shadow_unif {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (hq : IsConnecting q ψ Δ)
    (htr : Transversal q) (hslow : SlowApproach q)
    {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}
    (hB : Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE) (K : ChartData ℓE ρE ΦE)
    {sL : LagrangeFrame.E3} (hsL : ‖sL‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL)
    (hGL : 0 < Gvec (Lminus.toVec + LagrangeFrame.frame.symm (ΨL sL, sL))) :
    ∃ (τL τE : ℝ) (A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3)
      (B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2) (e : LagrangeFrame.E3) (r W C : ℝ)
      (tn : ℕ → ℝ),
      τL ≤ τE ∧
      PastEnd fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame
        (√6 / 2) ℓL ρL LL ΦL τL A₀ ∧
      FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
        (vE / 4) ℓE ρE LE ΨE τE B₀ ∧
      (∃ (uS sS : ℝ → LagrangeFrame.E3), Cone.ForwardOrbit
        (fun z => LagrangeFrame.A z.1 + (adaptedU fieldVec Lminus.toVec LagrangeFrame.frame z
          - LagrangeFrame.A z.1))
        (fun z => LagrangeFrame.D z.2 + (adaptedS fieldVec Lminus.toVec LagrangeFrame.frame z
          - LagrangeFrame.D z.2))
        (closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL) uS sS 0 ∧ sS 0 = sL ∧
        uS 0 = ΨL sL) ∧
      ‖e‖ = 1 ∧ 0 < r ∧ 0 ≤ C ∧ Tendsto tn atTop atTop ∧
      ∀ ξ₁ μ₁ : ℝ, 0 < ξ₁ → 0 < μ₁ → ∃ N : ℕ, ∀ n ≥ N, ∃ (ξ x y τ μ σ : ℝ) (Y : ℝ → Fin 6 → ℝ),
        -- the parameters
        |ξ| ≤ ξ₁ ∧ |ξ| ≤ K.ξmax ∧ |x| ≤ K.xmax ∧ |y| ≤ K.ymax ∧
        r / 4 * Real.exp (-(vE / 4) * τ) ≤ x ∧ x ≤ 2 * r * Real.exp (-(vE / 4) * τ) ∧
        |y| ≤ Real.exp (-((vE / 4 + vE / 2) / 2) * tn n) ∧
        |τ - tn n| ≤ Real.pi / (2 * RestMargins.omega) ∧ |μ| ≤ μ₁ ∧
        |σ - vE * tn n / √6| ≤ W / √6 ∧ 0 ≤ τ ∧ 0 ≤ σ ∧
        -- (i) one solution through regular states
        (∀ t ∈ Icc 0 (σ + (τE - τL) + τ),
          HasDerivAt Y (fieldVec (Y t)) t ∧ (State.ofVec (Y t)).Regular) ∧
        -- (ii) it ends at the chart point
        Y (σ + (τE - τL) + τ) = K.chart ξ x y ∧
        -- (iii) it starts with stable coordinates `sL`, near the stable graph at `Lminus`
        LagrangeFrame.frame (Y 0 - Lminus.toVec) = (ULp ρL σ sL ((baseL q τL).1 + μ • e), sL) ∧
        ‖ULp ρL σ sL ((baseL q τL).1 + μ • e) - ΨL sL‖ ≤
          2 * ρL * Real.exp (-(√6 / 2 - 2 * ℓL) * σ) ∧
        -- (v) the three pieces
        (∀ t ∈ Icc 0 σ, LagrangeFrame.frame (Y t - Lminus.toVec) ∈
          closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL) ∧
        LagrangeFrame.frame (Y σ - Lminus.toVec) =
          ((baseL q τL).1 + μ • e, SL ρL σ sL ((baseL q τL).1 + μ • e)) ∧
        (∀ t ∈ Icc σ (σ + (τE - τL)), ‖Y t - (q (t + (τL - σ))).toVec‖ ≤
          C * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ))) ∧
        EulerFrame.frame (Y (σ + (τE - τL)) - Eplus.toVec) = zT q τL τE ρL e sL σ μ ∧
        ‖zT q τL τE ρL e sL σ μ - baseE q τE‖ ≤ C * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ)) ∧
        (∀ t ∈ Icc (σ + (τE - τL)) (σ + (τE - τL) + τ), EulerFrame.frame (Y t - Eplus.toVec) ∈
          closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE) ∧
        -- additional facts for the rotation bookkeeping
        ((LagrangeFrame.frame (Y σ - Lminus.toVec)).1 = (baseL q τL).1 + μ • e ∧
        ‖EulerFrame.frame (Y (σ + (τE - τL)) - Eplus.toVec) - baseE q τE‖ ≤
          C * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ)) ∧
        ‖(EulerFrame.frame (Y (σ + (τE - τL) + τ) - Eplus.toVec)).1‖ + ℓE * ρE / vE ≤ ρE ∧
        ‖(baseL q τL).1 + μ • e‖ + ℓL * ρL / (√6 / 2) ≤ ρL ∧
        ‖(zT q τL τE ρL e sL σ μ).2‖ + ℓE * ρE / (vE / 4) ≤ ρE) := by
  obtain ⟨τL, τE, A₀, B₀, e, μmax, T₀, S₀, r, W, C, tn, hτ, hP, hF, he, hT₀, hS₀, hr, hC, htn,
    Hsch⟩ := exists_scheme_solution_unif hq htr hslow hB K hsL hGL
  obtain ⟨HL, -, HLp⟩ := lagrange_passage hB.hBL hB.regL
  obtain ⟨HE, -, HEp⟩ := euler_passage hB.hBE hB.regE
  obtain ⟨uS, sS, oS, hsS, huS⟩ := hB.hBL.entrance_ex sL hsL
  refine ⟨τL, τE, A₀, B₀, e, r, W, C, tn, hτ, hP, hF, ⟨uS, sS, oS, hsS, huS⟩, he, hr, hC, htn,
    fun ξ₁ μ₁ hξ₁ hμ₁ => ?_⟩
  obtain ⟨N, hN⟩ := Hsch ξ₁ μ₁ hξ₁ hμ₁
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨v, hv, b0, bx1, bx2, by2, bτ, bμ, bσ, dκ, dadm, du1, dz, hUE, hpt, dst, dtr⟩ :=
    hN n hn
  have hτ0 : 0 ≤ v 3 := hT₀.trans hv.2.2.2.1
  have hσ0 : 0 ≤ v 5 := hS₀.trans hv.2.2.2.2.2
  obtain ⟨yL, hyL, hyLm, hyL0, hyLσ, -⟩ :=
    HLp (s₀ := sL) (κ := (baseL q τL).1 + v 4 • e) hσ0 hsL dκ
  obtain ⟨yE, hyE, hyEm, hyE0, hyEτ, -⟩ := HEp hτ0 dadm du1
  obtain ⟨tB, htB⟩ : ∃ t, t = v 5 + (τE - τL) := ⟨_, rfl⟩
  have hσB : v 5 ≤ tB := by rw [htB]; linarith only [hτ]
  -- the transit piece
  obtain ⟨f2, hf2d⟩ : ∃ f : ℝ → Fin 6 → ℝ, f = fun t => transitSol τL τE (zLv q τL ρL e sL v) (t + (τL - v 5)) := ⟨_, rfl⟩
  have hf2 : ∀ t ∈ Icc (v 5) tB, HasDerivAt f2 (fieldVec (f2 t)) t := by
    intro t ht
    rw [hf2d]
    exact shift_sol (c := τL - v 5) (fun t ht => (dtr t ht).1) t
      ⟨by linarith only [ht.1], by linarith only [ht.2, htB]⟩
  -- the passage at `Eplus`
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
  -- the values of `Y` on the three pieces
  have hYL : ∀ t, t ≤ v 5 → Y t = yL t := fun t ht => by rw [hYd]; exact if_pos ht
  have hYM : ∀ t, v 5 ≤ t → t ≤ tB → Y t = transitSol τL τE (zLv q τL ρL e sL v) (t + (τL - v 5)) := fun t h1 h2 => by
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
    show LagrangeFrame.frame (Lminus.toVec + LagrangeFrame.frame.symm (zLv q τL ρL e sL v) - Lminus.toVec) = _
    rw [add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply]
  have hBfr : EulerFrame.frame (Y (v 5 + (τE - τL)) - Eplus.toVec) = zT q τL τE ρL e sL (v 5) (v 4) := by
    rw [hYM _ hσB le_rfl, hTE]
    rfl
  refine ⟨v 0, v 1, v 2, v 3, v 4, v 5, Y, b0, hv.1, hv.2.1, hv.2.2.1, bx1, bx2, by2, bτ, bμ, bσ,
    hτ0, hσ0, fun t ht => ⟨hY t ht, hreg t ht⟩, ?_, ?_,
    lagrange_entrance hB.hBL hσ0 hsL dκ, ?_, hσfr, ?_, hBfr, dz, ?_,
    by rw [hσfr], by rw [hBfr]; exact dz,
    by rw [hend]; exact K.adm _ _ _ hv.1 hv.2.1 hv.2.2.1, dκ, dadm⟩
  · exact hend
  · rw [hYL 0 hσ0, hyL0, add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply]
  · intro t ht
    rw [hYL t ht.2]
    exact (hyLm t ht).1
  · intro t ht
    rw [hYM t ht.1 ht.2]
    exact (dtr _ ⟨by linarith only [ht.1], by linarith only [ht.2]⟩).2.2
  · intro t ht
    rw [hYR t ht.1]
    exact (hyEm _ ⟨by linarith only [ht.1], by linarith only [ht.2]⟩).1

end Copies


/-! ## Helper lemmas for the assembly -/

section Helpers

open CollinearScattering.Reduced CollinearScattering.GlobalGluing CollinearScattering.LagrangeSide

/-- **Extension of a reduced orbit on `[0, T]` to an open interval**, by local existence at the
two ends (the field is `C²` at regular states) and gluing. -/
theorem extend_open {Y : ℝ → Fin 6 → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hY : ∀ t ∈ Icc 0 T, HasDerivAt Y (fieldVec (Y t)) t ∧ (State.ofVec (Y t)).Regular) :
    ∃ Y' : ℝ → Fin 6 → ℝ, ∃ h > 0, (∀ t ∈ Icc 0 T, Y' t = Y t) ∧
      ∀ t ∈ Ioo (-h) (T + h), HasDerivAt Y' (fieldVec (Y' t)) t ∧ (State.ofVec (Y' t)).Regular := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hTm : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  obtain ⟨fR, hfR0, εR, hεR, hfR⟩ := ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
    ((FlowTaylor.contDiffAt_two_fieldVec (hY T hTm).2).of_le (by norm_num)) T
  obtain ⟨fL, hfL0, εL, hεL, hfL⟩ := ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
    ((FlowTaylor.contDiffAt_two_fieldVec (hY 0 h0).2).of_le (by norm_num)) 0
  have hTR : T ∈ Ioo (T - εR) (T + εR) := ⟨by linarith, by linarith⟩
  have h0L : (0 : ℝ) ∈ Ioo (0 - εL) (0 + εL) := ⟨by linarith, by linarith⟩
  have hRo := (hfR T hTR).continuousAt.preimage_mem_nhds
    (FlowTaylor.isOpen_regular.mem_nhds (show fR T ∈ {w : Fin 6 → ℝ | (State.ofVec w).Regular}
      by rw [hfR0]; exact (hY T hTm).2))
  have hLo := (hfL 0 h0L).continuousAt.preimage_mem_nhds
    (FlowTaylor.isOpen_regular.mem_nhds (show fL 0 ∈ {w : Fin 6 → ℝ | (State.ofVec w).Regular}
      by rw [hfL0]; exact (hY 0 h0).2))
  obtain ⟨δR, hδR, hballR⟩ := Metric.mem_nhds_iff.mp hRo
  obtain ⟨δL, hδL, hballL⟩ := Metric.mem_nhds_iff.mp hLo
  obtain ⟨h, hhd⟩ : ∃ h, h = min (min εR εL) (min δR δL) / 2 := ⟨_, rfl⟩
  have hh : 0 < h := by rw [hhd]; exact half_pos (lt_min (lt_min hεR hεL) (lt_min hδR hδL))
  have hhR : h < εR := by
    rw [hhd]; have := min_le_left (min εR εL) (min δR δL); have := min_le_left εR εL
    linarith [lt_min (lt_min hεR hεL) (lt_min hδR hδL)]
  have hhL : h < εL := by
    rw [hhd]; have := min_le_left (min εR εL) (min δR δL); have := min_le_right εR εL
    linarith [lt_min (lt_min hεR hεL) (lt_min hδR hδL)]
  have hhδR : h < δR := by
    rw [hhd]; have := min_le_right (min εR εL) (min δR δL); have := min_le_left δR δL
    linarith [lt_min (lt_min hεR hεL) (lt_min hδR hδL)]
  have hhδL : h < δL := by
    rw [hhd]; have := min_le_right (min εR εL) (min δR δL); have := min_le_right δR δL
    linarith [lt_min (lt_min hεR hεL) (lt_min hδR hδL)]
  have hregR : ∀ t, |t - T| < δR → (State.ofVec (fR t)).Regular := fun t ht =>
    hballR (show t ∈ Metric.ball T δR by rw [Metric.mem_ball, Real.dist_eq]; exact ht)
  have hregL : ∀ t, |t - 0| < δL → (State.ofVec (fL t)).Regular := fun t ht =>
    hballL (show t ∈ Metric.ball 0 δL by rw [Metric.mem_ball, Real.dist_eq]; exact ht)
  obtain ⟨g, hgd⟩ : ∃ g : ℝ → Fin 6 → ℝ, g = fun t => if t ≤ T then Y t else fR t := ⟨_, rfl⟩
  have hg : ∀ t ∈ Icc 0 (T + h), HasDerivAt g (fieldVec (g t)) t := by
    rw [hgd]
    exact ReducedShadow.glue_sol (fun t ht => (hY t ht).1)
      (fun t ht => hfR t ⟨by linarith [ht.1], by linarith [ht.2]⟩) hfR0.symm
  have hg0 : fL 0 = g 0 := by rw [hgd]; simp only [if_pos hT]; exact hfL0
  obtain ⟨Y', hY'd⟩ : ∃ Y' : ℝ → Fin 6 → ℝ, Y' = fun t => if t ≤ 0 then fL t else g t :=
    ⟨_, rfl⟩
  have hY' : ∀ t ∈ Icc (-h) (T + h), HasDerivAt Y' (fieldVec (Y' t)) t := by
    rw [hY'd]
    exact ReducedShadow.glue_sol (fun t ht => hfL t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      hg hg0
  have hval : ∀ t ∈ Icc 0 T, Y' t = Y t := by
    intro t ht
    rw [hY'd]
    show (if t ≤ 0 then fL t else g t) = Y t
    rw [ReducedShadow.ite_ge hg0 ht.1, hgd]
    exact if_pos ht.2
  refine ⟨Y', h, hh, hval, fun t ht => ⟨hY' t ⟨ht.1.le, ht.2.le⟩, ?_⟩⟩
  by_cases h1 : t ≤ 0
  · have e : Y' t = fL t := by rw [hY'd]; exact if_pos h1
    rw [e]
    apply hregL
    rw [sub_zero, abs_lt]
    constructor <;> linarith [ht.1]
  by_cases h2 : t ≤ T
  · rw [hval t ⟨le_of_not_ge h1, h2⟩]
    exact (hY t ⟨le_of_not_ge h1, h2⟩).2
  · have e : Y' t = fR t := by
      rw [hY'd]
      show (if t ≤ 0 then fL t else g t) = fR t
      rw [if_neg h1, hgd]
      exact if_neg h2
    rw [e]
    apply hregR
    rw [abs_lt]
    constructor <;> linarith [ht.2]

/-- The direction of a complex number close to a positive real `c`. -/
lemma abs_dir_sub_one {z : ℂ} {c : ℝ} (hc : 0 < c) (hz : ‖z - c‖ ≤ c / 2) :
    ‖dir z - 1‖ ≤ 4 * ‖z - c‖ / c := by
  have hcc : ‖(c : ℂ)‖ = c := Complex.norm_of_nonneg hc.le
  have h1 : c ≤ ‖z‖ + ‖z - c‖ := by
    have e : (c : ℂ) = z + -(z - c) := by ring
    have := norm_add_le z (-(z - c))
    rw [← e, norm_neg, hcc] at this
    exact this
  have hr : c / 2 ≤ ‖z‖ := by linarith
  have hr0 : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hr0; exact lt_irrefl 0 hr0
  have hR : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have e1 : dir z - 1 = (z - (‖z‖ : ℂ)) / (‖z‖ : ℂ) := by
    unfold dir
    rw [sub_div, div_self hR]
  have h2 : ‖z - (‖z‖ : ℂ)‖ ≤ 2 * ‖z - c‖ := by
    have e : z - (‖z‖ : ℂ) = (z - c) + ((c : ℂ) - (‖z‖ : ℂ)) := by ring
    have h3 := norm_add_le (z - c) ((c : ℂ) - (‖z‖ : ℂ))
    rw [← e] at h3
    have h4 : ‖(c : ℂ) - (‖z‖ : ℂ)‖ ≤ ‖z - c‖ := by
      have h5 := abs_norm_sub_norm_le (c : ℂ) z
      rw [hcc, norm_sub_rev] at h5
      have e2 : (c : ℂ) - (‖z‖ : ℂ) = ((c - ‖z‖ : ℝ) : ℂ) := by push_cast; ring
      rw [e2, Complex.norm_real, Real.norm_eq_abs]
      exact h5
    linarith
  rw [e1, norm_div, Complex.norm_of_nonneg hr0.le, div_le_div_iff₀ hr0 hc]
  have h6 : 0 ≤ ‖z - c‖ := norm_nonneg _
  calc ‖z - (‖z‖ : ℂ)‖ * c ≤ (2 * ‖z - c‖) * c :=
        mul_le_mul_of_nonneg_right h2 hc.le
    _ = 4 * ‖z - c‖ * (c / 2) := by ring
    _ ≤ 4 * ‖z - c‖ * ‖z‖ := mul_le_mul_of_nonneg_left hr (by positivity)

/-- `|exp (i x) - exp (i y)| ≤ 2 |x - y|` for `|x - y| ≤ 1`. -/
lemma abs_exp_I_sub_le {x y : ℝ} (hxy : |x - y| ≤ 1) :
    ‖Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)‖ ≤ 2 * |x - y| := by
  have e : Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)
      = Complex.exp (y * Complex.I) * (Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    push_cast
    ring_nf
  have habs : ‖((x - y : ℝ) : ℂ) * Complex.I‖ = |x - y| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have := Complex.norm_exp_sub_one_le (x := ((x - y : ℝ) : ℂ) * Complex.I) (by rw [habs]; exact hxy)
  rwa [habs] at this

/-- Eventual smallness of `M exp (-(a t - b))`. -/
lemma exists_exp_lt {a : ℝ} (ha : 0 < a) (b M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, ∀ t ≥ T, M * Real.exp (-(a * t - b)) < ε := by
  have h1 : Tendsto (fun t : ℝ => a * t - b) atTop atTop :=
    tendsto_atTop_add_const_right _ (-b) (tendsto_id.const_mul_atTop ha) |>.congr
      (fun t => by simp [sub_eq_add_neg])
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul M
  rw [mul_zero] at h2
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h2.eventually (gt_mem_nhds hε))
  exact ⟨T, fun t ht => hT t ht⟩

lemma xi_bound {C P : ℝ} (hC : 0 ≤ C) (hP : 0 ≤ P) : C * (P / (64 * (C + 1))) ≤ P / 64 := by
  have hC1 : 0 < C + 1 := by linarith
  have h1 : C / (C + 1) ≤ 1 := by rw [div_le_one hC1]; linarith
  calc C * (P / (64 * (C + 1))) = P / 64 * (C / (C + 1)) := by field_simp; try ring
    _ ≤ P / 64 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = P / 64 := mul_one _

/-- `ejEnergy` (with velocities not negated) is half of `energy2` for centre of mass and total
momentum zero. -/
lemma ejEnergy_eq_energy2 {Q P : ℝ → Fin 3 → Pt} {t : ℝ} (hQ : Q t 0 + Q t 1 + Q t 2 = 0)
    (hP : P t 0 + P t 1 + P t 2 = 0) (hfree : ∀ i j, i ≠ j → Q t i ≠ Q t j) :
    ejEnergy Q P t = energy2 1 (fun _ => 1) (Q t) (P t) / 2 := by
  rw [← BeamSide.energy_jacobi_eq hQ hP hfree]
  unfold ejEnergy
  rw [show (fun u i => -P u i) = negV P from rfl, jacobiZ₁_negV, jacobiZ₂_negV, energy_neg]

/-- Conservation of `energy2` along a motion on a set containing `[a, b]`. -/
lemma energy2_const {Q P : ℝ → Fin 3 → Pt} {S : Set ℝ} {a b : ℝ} (hab : a ≤ b)
    (hN : NewtonOn 1 (fun _ => 1) Q P S) (hsub : Icc a b ⊆ S) :
    energy2 1 (fun _ => 1) (Q b) (P b) = energy2 1 (fun _ => 1) (Q a) (P a) := by
  have hd : ∀ s ∈ Icc a b,
      HasDerivAt (fun s => energy2 1 (fun _ : Fin 3 => (1 : ℝ)) (Q s) (P s)) 0 s := by
    intro s hs
    obtain ⟨h1, h2, h3⟩ := hN s (hsub hs)
    exact BeamSide.hasDerivAt_energy2_at h2 h3 h1
  exact constant_of_has_deriv_right_zero (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) b ⟨hab, le_rfl⟩

end Helpers


/-! ## The main assembly -/

section Main

open CollinearScattering.Reduced CollinearScattering.ConnectingData CollinearScattering.PassageBVP
open CollinearScattering.PassageData CollinearScattering.TransitDefect
open CollinearScattering.ReducedShadow
open CollinearScattering.GlobalGluing CollinearScattering.LagrangeSide

set_option maxHeartbeats 4000000 in
/-- **Accumulation, reversed form, for a decreasing collinear beam along `toC e = 1`**, with
`θ₀ = 0`. The connecting orbit used for the rotation `Δ` is the one of rotation `-Δ`
(`neg_mem_AdmissibleRotations`). -/
theorem accumulationRev_decreasing (α : Fin 3 → ℝ) (e : Pt) (he : toC e = 1)
    (hα : α 0 + α 1 + α 2 = 0) (h01 : α 1 < α 0) (h12 : α 2 < α 1) :
    BeamAccumulationRev 1 (fun _ => 1) (fun i => α i • e) := by
  have he1 : ‖e‖ = 1 := norm_eq_one_of_toC he
  -- boxes and the beam chart (independent of the ejection)
  obtain ⟨ℓL, LL, ℓE, LE, hLK, ρ₁, hρ₁, HB⟩ := exists_boxes_small
  obtain ⟨ΦL, ΨL, ΦE, ΨE, hB⟩ := HB ρ₁ ρ₁ hρ₁ le_rfl hρ₁ le_rfl
  obtain ⟨K, η₁, hη₁, cZ, hcZ, CZ, hCZ, Hbeam⟩ :=
    BeamSide.exists_beam_chart hB hLK hα h01 h12 he toC_f₀
  refine ⟨0, fun Δ hΔ qe pe b hej hb t₀ ht₀ δ hδ => ?_⟩
  -- the connecting orbit of rotation `-Δ`
  obtain ⟨q, ψ, hq, htr, hslow⟩ := Reduced.neg_mem_AdmissibleRotations hΔ
  have hbsum : ∑ i, b i = 0 := by simpa using hb.1
  have hdist := hb.2.2
  -- the Lagrange side
  obtain ⟨θ, y, τs, ts, sL, hts0, hts1, hτs, hθts, hy, hfo, hsLd, hframe, hadm, hG, hEpos, hint,
    hdir⟩ := entrance_angle_rot (θ₀ := 0 + Δ) hej hbsum hdist hB.hBL ht₀
  obtain ⟨ε₁, hε₁, Hε₁⟩ := beamRev_of_near zero_le_one (fun _ => zero_le_one) hej hts0 hts1 hδ
  obtain ⟨δw, hδw, Hδw⟩ := backward_completion zero_le_one (fun _ => zero_le_one) hej hdist hts0
  obtain ⟨η, hη, Hη⟩ := ejection_physical_close hej hbsum hdist hts0 (lt_min hε₁ hδw)
  -- the reduced shadow data
  obtain ⟨τL, τE, A₀, B₀, e', r, W, C, tn, hτ, hP, hF, ⟨uS, sS, oS, hsS, huS⟩, he', hr, hC, htn,
    Hsh⟩ := exists_reduced_shadow_unif hq htr hslow hB K hadm hG
  -- the tail integral along the stable orbit is the one of the ejection
  have hfo' : Cone.ForwardOrbit
      (fun z => LagrangeFrame.A z.1 + (adaptedU fieldVec Lminus.toVec LagrangeFrame.frame z
        - LagrangeFrame.A z.1))
      (fun z => LagrangeFrame.D z.2 + (adaptedS fieldVec Lminus.toVec LagrangeFrame.frame z
        - LagrangeFrame.D z.2))
      (closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρ₁)
      (fun τ => (LagrangeFrame.frame (revLin (y (-(τ + τs))) - Lminus.toVec)).1)
      (fun τ => (LagrangeFrame.frame (revLin (y (-(τ + τs))) - Lminus.toVec)).2) 0 := by
    have e1 : (fun z : LagrangeFrame.E3 × LagrangeFrame.E3 => LagrangeFrame.A z.1
        + (adaptedU fieldVec Lminus.toVec LagrangeFrame.frame z - LagrangeFrame.A z.1))
        = adaptedU fieldVec Lminus.toVec LagrangeFrame.frame := funext fun z => by abel
    have e2 : (fun z : LagrangeFrame.E3 × LagrangeFrame.E3 => LagrangeFrame.D z.2
        + (adaptedS fieldVec Lminus.toVec LagrangeFrame.frame z - LagrangeFrame.D z.2))
        = adaptedS fieldVec Lminus.toVec LagrangeFrame.frame := funext fun z => by abel
    rw [e1, e2]; exact hfo
  have hIS : (∫ t in Ioi 0, RotationLimit.fbL (uS t, sS t))
      = ∫ τ in Ioi 0, revLin (y (-(τ + τs))) 3 := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have h := PassageRotation.forward_orbits_close hB.hBL.hyp hB.hBL.gap4 hB.hBL.gapa oS hfo'
      (le_of_lt ht)
    try simp only at h
    rw [hsS, hsLd, sub_self, norm_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at h
    show RotationLimit.fbL (uS t, sS t) = revLin (y (-(t + τs))) 3
    rw [h, Prod.mk.eta, RotationLimit.fbL_frame]
  -- the smallness parameters
  obtain ⟨ηs, hηsd⟩ : ∃ ηs, ηs = min η 1 := ⟨_, rfl⟩
  have hηs : 0 < ηs := by rw [hηsd]; exact lt_min hη one_pos
  have hηsη : ηs ≤ η := by rw [hηsd]; exact min_le_left _ _
  have hηs1 : ηs ≤ 1 := by rw [hηsd]; exact min_le_right _ _
  obtain ⟨μ₁, hμ₁, Trot, Hrot⟩ := RotationLimit.rotation_limit hq hB.hBL hB.hBE hτ hP hF he' hC
    (W := W) (ε := ηs / 8) (by positivity)
  have hCZ1 : 0 < CZ + 1 := by linarith only [hCZ]
  obtain ⟨ξ₁, hξ₁d⟩ : ∃ ξ₁, ξ₁ = ηs * cZ / (64 * (CZ + 1)) := ⟨_, rfl⟩
  have hξ₁ : 0 < ξ₁ := by rw [hξ₁d]; positivity
  obtain ⟨N, HN⟩ := Hsh ξ₁ μ₁ hξ₁ hμ₁
  -- thresholds for the winding time
  obtain ⟨d, hdd⟩ : ∃ d, d = Real.pi / (2 * RestMargins.omega) := ⟨_, rfl⟩
  have hvE := vE_pos
  have hcL : 0 < √6 / 2 - 2 * ℓL := by linarith only [hB.hBL.gapa]
  have h6 : 0 < √6 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨NF, hNFd⟩ : ∃ NF, NF = ‖(LagrangeFrame.frame.symm :
      LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ))‖ := ⟨_, rfl⟩
  have hNF : 0 ≤ NF := by rw [hNFd]; exact norm_nonneg _
  obtain ⟨T1, HT1⟩ := exists_exp_lt (a := vE / 4) (by positivity) (vE / 4 * d) (CZ * (2 * r))
    (ε := ηs * cZ / 64) (by positivity)
  obtain ⟨T2, HT2⟩ := exists_exp_lt (a := (vE / 4 + vE / 2) / 2) (by positivity) 0 CZ
    (ε := ηs * cZ / 64) (by positivity)
  obtain ⟨T3, HT3⟩ := exists_exp_lt (a := (√6 / 2 - 2 * ℓL) * (vE / √6)) (by positivity)
    ((√6 / 2 - 2 * ℓL) * (W / √6)) (NF * (2 * ρ₁)) (ε := ηs) hηs
  obtain ⟨Tall, hTall⟩ : ∃ Tall, Tall = max (max (max T1 T2) (max T3 Trot)) (d + 1) := ⟨_, rfl⟩
  obtain ⟨n, hnN, hnT⟩ : ∃ n, N ≤ n ∧ Tall ≤ tn n :=
    ((eventually_ge_atTop N).and (htn.eventually (eventually_ge_atTop Tall))).exists
  have hn1 : T1 ≤ tn n := by
    rw [hTall] at hnT
    exact le_trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hnT
  have hn2 : T2 ≤ tn n := by
    rw [hTall] at hnT
    exact le_trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hnT
  have hn3 : T3 ≤ tn n := by
    rw [hTall] at hnT
    exact le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hnT
  have hn4 : Trot ≤ tn n := by
    rw [hTall] at hnT
    exact le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hnT
  have hn5 : d + 1 ≤ tn n := by
    rw [hTall] at hnT
    exact le_trans (le_max_right _ _) hnT
  -- the reduced shadow orbit and the beam solution at its end
  obtain ⟨ξ, x, yy, τ, μ, σ, Y, hξ1, hξK, hxK, hyK, hx1, hx2, hy2, hτw, hμ, hσw, hτ0, hσ0, hYsol,
    hYend, hY0, hU, hLball, hYσ, htrans, hzT, hzTb, hEball, hYσ1, hzTb2, hexit, hκ, hzadm⟩ :=
    HN n hnN
  obtain ⟨Qb, Pb, hNb, hcm, hmom, hlimb, hred, hZb, hEb⟩ := Hbeam ξ x yy hξK hxK hyK
  have hrot := Hrot (tn n) hn4 σ τ μ Y uS sS hμ hσw hτw (fun t ht => (hYsol t ht).1) hLball hYσ1
    htrans hzTb2 hEball hexit oS (by rw [hY0, hsS])
  rw [hIS] at hrot
  have hτlow : tn n - d ≤ τ := by
    have := (abs_le.mp hτw).1; rw [hdd]; linarith only [this]
  have hσlow : vE * tn n / √6 - W / √6 ≤ σ := by linarith only [(abs_le.mp hσw).1]
  have hTpos : 0 < σ + (τE - τL) + τ := by linarith only [hσ0, hτ, hτlow, hn5]
  -- extension to an open interval and the physical motion
  obtain ⟨Y', h, hh, hYY', hY'⟩ := extend_open hTpos.le hYsol
  have hmem0 : (0 : ℝ) ∈ Ioo (-h) (σ + (τE - τL) + τ + h) :=
    ⟨by linarith only [hh], by linarith only [hTpos, hh]⟩
  have hmemT : σ + (τE - τL) + τ ∈ Ioo (-h) (σ + (τE - τL) + τ + h) :=
    ⟨by linarith only [hTpos, hh], by linarith only [hh]⟩
  obtain ⟨Q, P, Wset, T₀, hT₀, hWo, hTW, hNW, hEqb, hQT, hPT, hredT, hZT⟩ :=
    exists_extension_of_reduced hη₁ hNb hcm hmom isOpen_Ioo (convex_Ioo _ _) hmem0 hmemT hTpos
      (fun τ hτ => (hY' τ hτ).1) (fun τ hτ => (hY' τ hτ).2)
      (by rw [hYY' _ ⟨hTpos.le, le_rfl⟩, hYend, hred])
  have hT₀W : T₀ ∈ Wset := hTW Set.self_mem_Ici
  obtain ⟨hfreeT, hvelT, hnewT⟩ := hNW T₀ hT₀W
  have hcmT : Q T₀ 0 + Q T₀ 1 + Q T₀ 2 = 0 := by rw [hQT]; exact bodies_cm _ _
  have hmomT : P T₀ 0 + P T₀ 1 + P T₀ 2 = 0 := by rw [hPT]; exact bodies_cm _ _
  -- the energy
  have h0W : Icc T₀ 0 ⊆ Wset := fun t ht => hTW ht.1
  have hQ0 : Q 0 = Qb 0 := (hEqb 0 (by linarith only [hη₁])).1
  have hP0 : P 0 = Pb 0 := (hEqb 0 (by linarith only [hη₁])).2
  have hfree0 : ∀ i j, i ≠ j → Q 0 i ≠ Q 0 j := (hNW 0 (hTW hT₀.le)).1
  have hEQ0 : ejEnergy Q P 0 = (∑ i, α i ^ 2) / 2 := by
    unfold ejEnergy jacobiZ₁ jacobiZ₂
    rw [hQ0, hP0]
    have := hEb
    unfold jacobiZ₁ jacobiZ₂ at this
    exact this
  have hEn : ejEnergy Q P T₀ = ejEnergy qe pe ts := by
    rw [ejEnergy_eq_energy2 hcmT hmomT hfreeT, ← energy2_const hT₀.le hNW h0W,
      ← ejEnergy_eq_energy2 (by rw [hQ0]; exact hcm) (by rw [hP0]; exact hmom) hfree0,
      hej.energy_eq hbsum hdist hts0, hEQ0]
    have h2 := hb.2.1
    simp only [Fin.sum_univ_three, one_mul, norm_smul, he1, mul_one, Real.norm_eq_abs,
      sq_abs] at h2 ⊢
    rw [h2]
  -- the reduced vectors
  generalize hUg : ULp ρ₁ σ sL ((baseL q τL).1 + μ • e') = U at hY0 hU
  have hredq : redVec qe (negV pe) ts = Lminus.toVec + LagrangeFrame.frame.symm (ΨL sL, sL) := by
    rw [← hframe, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]
  have hY0v : Y 0 = Lminus.toVec + LagrangeFrame.frame.symm (U, sL) := by
    rw [← hY0, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]
  have hσexp : Real.exp (-(√6 / 2 - 2 * ℓL) * σ) ≤ Real.exp (-((√6 / 2 - 2 * ℓL) * (vE / √6)
      * tn n - (√6 / 2 - 2 * ℓL) * (W / √6))) := by
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left hσlow hcL.le
    have e1 : (√6 / 2 - 2 * ℓL) * (vE * tn n / √6 - W / √6)
        = (√6 / 2 - 2 * ℓL) * (vE / √6) * tn n - (√6 / 2 - 2 * ℓL) * (W / √6) := by ring
    rw [e1] at h1
    linarith only [h1]
  have hredc : ‖redVec Q P T₀ - redVec qe (negV pe) ts‖ < η := by
    rw [hredT, hYY' 0 ⟨le_rfl, hTpos.le⟩, hY0v, hredq, add_sub_add_left_eq_sub, ← map_sub,
      Prod.mk_sub_mk, sub_self]
    have h3 := HT3 (tn n) hn3
    calc ‖LagrangeFrame.frame.symm (U - ΨL sL, (0 : LagrangeFrame.E3))‖
        ≤ NF * ‖(U - ΨL sL, (0 : LagrangeFrame.E3))‖ := by
          rw [hNFd]
          exact (LagrangeFrame.frame.symm :
            LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ)).le_opNorm _
      _ = NF * ‖U - ΨL sL‖ := by rw [ReducedShadow.norm_pair_zero_right]
      _ ≤ NF * (2 * ρ₁ * Real.exp (-(√6 / 2 - 2 * ℓL) * σ)) :=
          mul_le_mul_of_nonneg_left hU hNF
      _ ≤ NF * (2 * ρ₁ * Real.exp (-((√6 / 2 - 2 * ℓL) * (vE / √6) * tn n
            - (√6 / 2 - 2 * ℓL) * (W / √6)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσexp (by positivity)) hNF
      _ = NF * (2 * ρ₁) * Real.exp (-((√6 / 2 - 2 * ℓL) * (vE / √6) * tn n
            - (√6 / 2 - 2 * ℓL) * (W / √6))) := by ring
      _ < η := lt_of_lt_of_le h3 hηsη
  -- the directions
  have hYc : ContinuousOn Y' (uIcc (σ + (τE - τL) + τ) 0) := by
    rw [uIcc_of_ge hTpos.le]
    exact fun t ht => (hY' t ⟨by linarith only [ht.1, hh], by linarith only [ht.2, hh]⟩).1.continuousAt.continuousWithinAt
  have hint' : (∫ t in (σ + (τE - τL) + τ)..0, Y' t 3)
      = -∫ t in (0 : ℝ)..(σ + (τE - τL) + τ), Y t 3 := by
    rw [intervalIntegral.integral_symm]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hTpos.le] at ht
    simp only [hYY' t ht]
  have hdirQ : dir (jacobiZ₁ Q T₀) = dir (jacobiZ₁ Qb 0)
      * Complex.exp (((-∫ t in (0 : ℝ)..(σ + (τE - τL) + τ), Y t 3 : ℝ)) * Complex.I) := by
    rw [hZT]
    unfold jacobiAlong
    rw [dir_mul, dir_exp, PassageRotation.im_integral_β₁ hYc, hint']
  obtain ⟨X, hXd⟩ : ∃ X, X = ∫ t in (0 : ℝ)..(σ + (τE - τL) + τ), Y t 3 := ⟨_, rfl⟩
  obtain ⟨IS, hISd⟩ : ∃ IS, IS = ∫ τ in Ioi 0, revLin (y (-(τ + τs))) 3 := ⟨_, rfl⟩
  rw [← hXd] at hdirQ hrot
  rw [← hISd] at hrot hdir
  have hcomb : Complex.exp (((0 + Δ : ℝ) : ℂ) * Complex.I) * Complex.exp (((-IS : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((-(IS + -Δ) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hcomb] at hdir
  have hXc : |(-X) - (-(IS + -Δ))| < ηs / 8 := by
    rw [show (-X) - (-(IS + -Δ)) = -(X - (IS + -Δ)) by ring, abs_neg]; exact hrot
  have hE1 := abs_exp_I_sub_le (x := -X) (y := -(IS + -Δ)) (by linarith only [hXc, hηs1])
  -- closeness of the first Jacobi vector of the beam member to `cZ`
  have hξc : CZ * |ξ| ≤ ηs * cZ / 64 := by
    have h1 := mul_le_mul_of_nonneg_left hξ1 hCZ
    rw [hξ₁d] at h1
    exact h1.trans (xi_bound hCZ (by positivity))
  have hx0 : 0 ≤ x := le_trans (mul_pos (div_pos hr (by norm_num)) (Real.exp_pos _)).le hx1
  have hxc : CZ * |x| < ηs * cZ / 64 := by
    rw [abs_of_nonneg hx0]
    have h1 : Real.exp (-(vE / 4) * τ) ≤ Real.exp (-(vE / 4 * tn n - vE / 4 * d)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hτlow (by positivity : (0 : ℝ) ≤ vE / 4)
      linarith only [this]
    have h2 : x ≤ 2 * r * Real.exp (-(vE / 4 * tn n - vE / 4 * d)) :=
      hx2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    calc CZ * x ≤ CZ * (2 * r * Real.exp (-(vE / 4 * tn n - vE / 4 * d))) :=
          mul_le_mul_of_nonneg_left h2 hCZ
      _ = CZ * (2 * r) * Real.exp (-(vE / 4 * tn n - vE / 4 * d)) := by ring
      _ < ηs * cZ / 64 := HT1 (tn n) hn1
  have hyc : CZ * |yy| < ηs * cZ / 64 := by
    have e1 : Real.exp (-((vE / 4 + vE / 2) / 2) * tn n)
        = Real.exp (-((vE / 4 + vE / 2) / 2 * tn n - 0)) := by congr 1; ring
    rw [e1] at hy2
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy2 hCZ) (HT2 (tn n) hn2)
  have hZc : ‖jacobiZ₁ Qb 0 - (cZ : ℂ)‖ ≤ 3 * (ηs * cZ / 64) := by
    have e1 : CZ * (|ξ| + |x| + |yy|) = CZ * |ξ| + CZ * |x| + CZ * |yy| := by ring
    linarith only [hZb, e1, hξc, hxc, hyc]
  have hηc := mul_le_mul_of_nonneg_right hηs1 hcZ.le
  have hdZ := abs_dir_sub_one hcZ (hZc.trans (by linarith only [hηc, hcZ]))
  have hdirc : ‖dir (jacobiZ₁ Q T₀) - dir (jacobiZ₁ qe ts)‖ < η := by
    rw [hdirQ, hdir]
    obtain ⟨E1, hE1d⟩ : ∃ E1, E1 = Complex.exp (((-X : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
    obtain ⟨E0, hE0d⟩ : ∃ E0, E0 = Complex.exp (((-(IS + -Δ) : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
    rw [← hE1d, ← hE0d]
    rw [← hE1d, ← hE0d] at hE1
    have habs1 : ‖E1‖ = 1 := by rw [hE1d]; exact Complex.norm_exp_ofReal_mul_I _
    have e2 : dir (jacobiZ₁ Qb 0) * E1 - E0 = (dir (jacobiZ₁ Qb 0) - 1) * E1 + (E1 - E0) := by
      ring
    rw [e2]
    have h1 := norm_add_le ((dir (jacobiZ₁ Qb 0) - 1) * E1) (E1 - E0)
    rw [norm_mul, habs1, mul_one] at h1
    have h2 : 4 * ‖jacobiZ₁ Qb 0 - (cZ : ℂ)‖ / cZ ≤ 3 * ηs / 16 := by
      rw [div_le_iff₀ hcZ]
      linarith only [hZc]
    linarith only [h1, h2, hdZ, hE1, hXc, hηs, hηsη]
  -- physical closeness at `T₀`, backward completion and transport to `t₀`
  obtain ⟨hc1, hc2⟩ := Hη Q P T₀ ⟨hfreeT, hvelT, hnewT, hcmT⟩ hmomT hEn hredc hdirc
  obtain ⟨Q', P', hsol, hE⟩ := Hδw Q P Wset T₀ hWo hTW hNW
    (lt_of_lt_of_le hc1 (min_le_right _ _)) (lt_of_lt_of_le hc2 (min_le_right _ _))
  obtain ⟨eQ, eP⟩ := hE T₀ le_rfl
  refine Hε₁ (fun i => α i • e) ⟨Q', P', T₀, hsol, fun i => ?_, ?_, ?_⟩
  · refine (hlimb i).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [(hE t (by linarith only [hT₀, ht])).2, (hEqb t (by linarith only [hη₁, ht])).2]
  · rw [eQ]; exact lt_of_lt_of_le hc1 (min_le_left _ _)
  · rw [eP]; exact lt_of_lt_of_le hc2 (min_le_left _ _)

end Main

/-! ## The final theorems -/

/-- **Accumulation of the beam for unit masses and unit constant.** -/
theorem beamAccumulation_unit (e : Pt) (v : Fin 3 → ℝ) (he : e ≠ 0) (hv : Function.Injective v)
    (hs : ∑ i, v i = 0) (hm : MiddleIsSecond v) :
    BeamAccumulation 1 (fun _ => 1) (fun i => v i • e) :=
  beamAccumulation_unit_of_decreasing
    (fun α e he hα h01 h12 => accumulationRev_decreasing α e he hα h01 h12) e v he hs hm

/-- **The density target from ejection coverage and rotation coverage.** -/
theorem collinearDensityEqualMasses_of_two_inputs
    (hII : ∀ (G μ : ℝ), 0 < G → 0 < μ → ∀ (e : Pt) (v : Fin 3 → ℝ), e ≠ 0 →
      Function.Injective v → ∑ i, v i = 0 → MiddleIsSecond v →
      EjectionCoverage G (fun _ => μ) (fun i => v i • e) e)
    (hIV : RotationCoverageMod) : CollinearDensityEqualMasses :=
  collinearDensityEqualMasses_of_unit_accumulation hII beamAccumulation_unit hIV

end

end CollinearScattering.AccumulationFinal
