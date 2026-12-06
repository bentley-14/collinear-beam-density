import CollinearScattering.HndDefs
import CollinearScattering.HndLCPiece
import CollinearScattering.HndClock
import CollinearScattering.HndTangency
import CollinearScattering.HndTimeChange
import CollinearScattering.HndLCSmooth
import CollinearScattering.HndLCPoint

/-!
# Transport across a regularized segment

Proofs of `HndDefs.LCStepLinear` (the duration step is linear) and `HndDefs.LCTransport` (the
variational transport across a regularized segment with the clock correction), from the chart
identity differentiated along the variational solution (`HndClock`), the propagation of energy
tangency (`HndTangency`) and the time change lemma (`HndTimeChange`).
-/

namespace CollinearScattering.HndLCSegment

open Set Filter Topology
open CollinearScattering.Reduced CollinearScattering.CertificateChart
  CollinearScattering.EndToEnd CollinearScattering.EndToEndContinuity
  CollinearScattering.FinalCertificate CollinearScattering.HndDefs

noncomputable section

local notation "V" => (Fin 6 → ℝ)

/-- The coefficient of the regularized variational equation is continuous on `J`. -/
lemma continuousOn_lcA {I : Set ℝ} (C : FinalCore I) {σ : ℝ} {i : ℕ} (hσ : σ ∈ I)
    (hi : i < C.N) (h : C.lc i = true) : ContinuousOn (lcA C σ i) (C.J σ i) := by
  intro s hs
  have hU := HndLCPiece.mem_UL C hσ hi h s hs
  have hd : ContinuousAt (fderiv ℝ fieldLC) (C.y σ i s) :=
    ((HndLCSmooth.contDiffAt_fieldLC hU.1 hU.2.1).fderiv_right (m := 1)
      (by norm_num)).continuousAt
  exact hd.comp_continuousWithinAt (HndLCPiece.continuousOn_y C hσ hi h s hs)

lemma continuousOn_lcA_Icc {I : Set ℝ} (C : FinalCore I) {σ : ℝ} {i : ℕ} (hσ : σ ∈ I)
    (hi : i < C.N) (h : C.lc i = true) : ContinuousOn (lcA C σ i) (Icc 0 (C.T i)) :=
  (continuousOn_lcA C hσ hi h).mono (HndLCPiece.Icc_sub_J C hσ hi h)

/-- The integrand of the duration step is continuous on `J`. -/
lemma continuousOn_kappa {I : Set ℝ} (C : FinalCore I) {σ : ℝ} {i : ℕ} (hσ : σ ∈ I)
    (hi : i < C.N) (h : C.lc i = true) (v : V) :
    ContinuousOn
      (fun s => fderiv ℝ thetaLC (C.y σ i s) (HndSolOp.sol (lcA C σ i) (C.T i) v s))
      (C.J σ i) := by
  have hT := HndLCPiece.T_nonneg C hσ hi h
  have hA := continuousOn_lcA_Icc C hσ hi h
  have hη : Continuous (HndSolOp.sol (lcA C σ i) (C.T i) v) :=
    continuous_iff_continuousAt.2 fun t => (HndSolOp.sol_hasDerivAt_ext hT hA v t).continuousAt
  have hθ : ContinuousOn (fun s => fderiv ℝ thetaLC (C.y σ i s)) (C.J σ i) := fun s hs =>
    (((HndLCSmooth.contDiffAt_thetaLC _).fderiv_right (m := 1) (by norm_num)).continuousAt).comp_continuousWithinAt
      (HndLCPiece.continuousOn_y C hσ hi h s hs)
  exact hθ.clm_apply hη.continuousOn

/-- **The duration step is linear.** -/
theorem lcStepLinear {I : Set ℝ} (C : FinalCore I) : HndDefs.LCStepLinear C := by
  intro σ hσ i hi h
  have hT := HndLCPiece.T_nonneg C hσ hi h
  have hA := continuousOn_lcA_Icc C hσ hi h
  have hint : ∀ v : V, IntervalIntegrable
      (fun s => fderiv ℝ thetaLC (C.y σ i s) (HndSolOp.sol (lcA C σ i) (C.T i) v s))
      MeasureTheory.volume 0 (C.T i) := fun v =>
    ((continuousOn_kappa C hσ hi h v).mono
      (HndLCPiece.Icc_sub_J C hσ hi h)).intervalIntegrable_of_Icc hT
  constructor
  · intro v w
    simp only [lcStepFun, HndSolOp.sol_add hT hA, map_add]
    exact intervalIntegral.integral_add (hint v) (hint w)
  · intro c v
    simp only [lcStepFun, HndSolOp.sol_smul hT hA, map_smul, smul_eq_mul]
    exact intervalIntegral.integral_const_mul c _

/-- **Transport across a regularized segment with the clock correction.** -/
theorem lcTransport {I : Set ℝ} (C : FinalCore I) : HndDefs.LCTransport C := by
  intro σ hσ i hi h wi c0 v hwi h0 hG0
  have hT := HndLCPiece.T_nonneg C hσ hi h
  have hA := continuousOn_lcA_Icc C hσ hi h
  have hJ := HndLCPiece.isOpen_J C hσ hi h
  have hTJ := HndLCPiece.Icc_sub_J C hσ hi h
  have hUL := HndLCPiece.mem_UL C hσ hi h
  have hGz := HndLCPiece.GLC_zero C hσ hi h
  have hysol := HndLCPiece.sol C hσ hi h
  have hJ0 := HndLCPiece.zero_mem_J C hσ hi h
  obtain ⟨hx0, hxT⟩ := HndLCPiece.x_eq_fromLC C hσ hi h
  set η := HndSolOp.sol (lcA C σ i) (C.T i) v with hηdef
  have hη0 : η 0 = v := HndSolOp.sol_zero hT hA v
  have hη : ∀ s ∈ Icc 0 (C.T i), HasDerivAt η (fderiv ℝ fieldLC (C.y σ i s) (η s)) s :=
    HndSolOp.sol_hasDerivAt hT hA v
  -- tangency at the initial point
  have htan0 : fderiv ℝ GLC (C.y σ i 0) v = 0 := by
    obtain ⟨hLp, hLm, hxi, hE⟩ := hUL 0 hJ0
    have hreg := regular_fromLC23 hxi hE hLp
    have hGv0 := Gvec_fromLC23_eq_zero hxi hE hLp (hGz 0 hJ0)
    rw [HndTangency.fderiv_GLC_eq_zero_iff hxi hE hLp
      ((HndLCSmooth.contDiffAt_fromLC pair23 hxi hE).differentiableAt (by norm_num))
      ((contDiffAt_Gvec hreg).differentiableAt (by norm_num))
      ((HndLCSmooth.contDiffAt_GLC hLp hLm).differentiableAt (by norm_num)) (hGz 0 hJ0), h0,
      ← hx0, map_add, map_smul, hG0, fderiv_Gvec_field (hx0 ▸ hreg),
      hx0, hGv0]
    simp
  -- tangency along the segment
  have htan : ∀ s ∈ Icc 0 (C.T i), fderiv ℝ GLC (C.y σ i s) (η s) = 0 :=
    HndTangency.dGLC_variation_eq_zero
      (fun s hs => HndLCSmooth.contDiffAt_GLC (hUL s (hTJ hs)).1 (hUL s (hTJ hs)).2.1)
      (fun s hs => (HndLCSmooth.contDiffAt_fieldLC (hUL s (hTJ hs)).1
        (hUL s (hTJ hs)).2.1).differentiableAt (by norm_num))
      (fun s hs => (hUL s (hTJ hs)).1) (fun s hs => (hUL s (hTJ hs)).2.1)
      (fun s hs => hysol s (hTJ hs)) hη (by rw [hη0]; exact htan0)
  -- the pushed variation
  have hW : ∀ s ∈ Icc 0 (C.T i),
      HasDerivAt (fun s => fderiv ℝ (fromLC pair23) (C.y σ i s) (η s))
        (thetaLC (C.y σ i s) • fderiv ℝ fieldVec (fromLC pair23 (C.y σ i s))
            (fderiv ℝ (fromLC pair23) (C.y σ i s) (η s))
          + fderiv ℝ thetaLC (C.y σ i s) (η s) • fieldVec (fromLC pair23 (C.y σ i s))) s := by
    intro s hs
    have hsJ := hTJ hs
    obtain ⟨hLp, hLm, hxi, hE⟩ := hUL s hsJ
    exact HndClock.hasDerivAt_push_variation (B := fieldLC) (Bx := ChartIdentities.fieldLCx)
      (HndLCSmooth.contDiffAt_fromLC pair23 hxi hE) (HndLCPoint.differentiableAt_fieldLCx (hUL s hsJ))
      ((FlowTaylor.contDiffAt_two_fieldVec
        (HndLCPiece.regular C hσ hi h hsJ)).differentiableAt (by norm_num))
      ((HndLCSmooth.contDiffAt_thetaLC _).differentiableAt (by norm_num))
      (HndLCPoint.eventually_chart (hUL s hsJ)) (hysol s hsJ) (hη s hs) (HndLCPoint.fieldLCx_eq (hGz s hsJ))
      (HndLCPoint.fderiv_fieldLCx_eq (hUL s hsJ) (hGz s hsJ) (htan s hs))
  have hx : ∀ s ∈ Icc 0 (C.T i), HasDerivAt (fun s => fromLC pair23 (C.y σ i s))
      (thetaLC (C.y σ i s) • fieldVec (fromLC pair23 (C.y σ i s))) s := by
    intro s hs
    have hsJ := hTJ hs
    obtain ⟨hLp, hLm, hxi, hE⟩ := hUL s hsJ
    exact ChartIdentities.chartIdentity_pair23 (C.y σ i) s (hysol s hsJ) (hGz s hsJ) hxi hE
      hLp hLm
  have hw : ∀ t ∈ Icc 0 (HndLCPiece.tau (C.y σ i) (C.T i)),
      HasDerivAt wi (fderiv ℝ fieldVec (lcPiece (C.y σ i) (C.T i) t) (wi t)) t := by
    rw [HndLCPiece.tau_T C h]; exact hwi
  have hf : ∀ s ∈ Icc 0 (C.T i), DifferentiableAt ℝ fieldVec (fromLC pair23 (C.y σ i s)) :=
    fun s hs => (FlowTaylor.contDiffAt_two_fieldVec
      (HndLCPiece.regular C hσ hi h (hTJ hs))).differentiableAt (by norm_num)
  have hM : ContinuousOn
      (fun s => thetaLC (C.y σ i s) • fderiv ℝ fieldVec (fromLC pair23 (C.y σ i s)))
      (Icc 0 (C.T i)) := by
    intro s hs
    have hsJ := hTJ hs
    obtain ⟨hLp, hLm, hxi, hE⟩ := hUL s hsJ
    have hfv : ContinuousAt (fderiv ℝ fieldVec) (fromLC pair23 (C.y σ i s)) :=
      ((FlowTaylor.contDiffAt_two_fieldVec (HndLCPiece.regular C hσ hi h hsJ)).fderiv_right
        (m := 1) (by norm_num)).continuousAt
    have h1 : ContinuousAt (fun z => thetaLC z • fderiv ℝ fieldVec (fromLC pair23 z))
        (C.y σ i s) :=
      BranchInteger.continuous_thetaLC.continuousAt.smul
        (hfv.comp (HndLCSmooth.contDiffAt_fromLC pair23 hxi hE).continuousAt)
    exact h1.comp_continuousWithinAt (hysol s hsJ).continuousAt.continuousWithinAt
  have h0' : (fun s => fderiv ℝ (fromLC pair23) (C.y σ i s) (η s)) 0
      = wi 0 + c0 • fieldVec ((fun s => fromLC pair23 (C.y σ i s)) 0) := by
    show fderiv ℝ (fromLC pair23) (C.y σ i 0) (η 0) = wi 0 + c0 • fieldVec (fromLC pair23 (C.y σ i 0))
    rw [hη0, h0, hx0]
  have key := HndTimeChange.timeChange_variation_integral hT hJ hTJ
    (continuousOn_kappa C hσ hi h v) (fun s _ => HndLCPiece.thetaLC_nonneg (C.y σ i s)) hx hW
    (HndLCPiece.tau_zero _) (fun s hs => HndLCPiece.hasDerivAt_tau C hσ hi h (hTJ hs))
    (fun s hs => HndLCPiece.lcPiece_tau C hσ hi h hs) hw hf hM h0'
  rw [HndSolOp.solOp_apply hT hA, hxT, ← HndLCPiece.tau_T C h]
  exact key

end

end CollinearScattering.HndLCSegment
