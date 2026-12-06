import CollinearScattering.HndCore

/-!
# The Levi-Civita piece of one certified interval

For `C : FinalCore I`, `σ ∈ I`, `i < C.N`, `C.lc i = true`: the regularized segment
`C.y σ i` on `C.J σ i`, its energy `GLC = 0`, its clock `τ s = ∫_0^s thetaLC`, and the
reparametrization `lcPiece (C.y σ i) (C.T i) (τ s) = fromLC pair23 (C.y σ i s)` (from
`JoinAndPieces.lcPiece_timeChange`), plus node bookkeeping.
-/

namespace CollinearScattering.HndLCPiece

open Set MeasureTheory
open CollinearScattering.Reduced CollinearScattering.CertificateChart
  CollinearScattering.BranchInteger CollinearScattering.EndToEnd
  CollinearScattering.EndToEndContinuity CollinearScattering.JoinAndPieces
  CollinearScattering.FinalCertificate

noncomputable section

variable {I : Set ℝ} (C : FinalCore I) {σ : ℝ} {i : ℕ}

/-- The clock of the regularized segment. -/
def tau (y : ℝ → Fin 6 → ℝ) (s : ℝ) : ℝ := ∫ r in (0 : ℝ)..s, thetaLC (y r)

lemma flow (hσ : σ ∈ I) (hi : i < C.N) (h : C.lc i = true) :
    LCFlow pair23 (C.y σ i) (C.J σ i) (C.T i) := (C.hLC σ hσ i hi h).1

lemma isOpen_J (hσ : σ ∈ I) (hi : i < C.N) (h : C.lc i = true) : IsOpen (C.J σ i) :=
  (flow C hσ hi h).isOpen

lemma convex_J (hσ : σ ∈ I) (hi : i < C.N) (h : C.lc i = true) : Convex ℝ (C.J σ i) :=
  (flow C hσ hi h).convex

lemma T_nonneg (hσ : σ ∈ I) (hi : i < C.N) (h : C.lc i = true) : 0 ≤ C.T i :=
  (flow C hσ hi h).nonneg

lemma Icc_sub_J (hσ : σ ∈ I) (hi : i < C.N) (h : C.lc i = true) : Icc 0 (C.T i) ⊆ C.J σ i :=
  (flow C hσ hi h).sub

lemma zero_mem_J (hσ : σ ∈ I) (hi : i < C.N) (h : C.lc i = true) : (0 : ℝ) ∈ C.J σ i :=
  Icc_sub_J C hσ hi h (left_mem_Icc.mpr (T_nonneg C hσ hi h))

lemma sol (hσ : σ ∈ I) (hi : i < C.N) (h : C.lc i = true) :
    ∀ s ∈ C.J σ i, HasDerivAt (C.y σ i) (fieldLC (C.y σ i s)) s :=
  (flow C hσ hi h).sol

/-- The segment stays in `UL` on its whole time set `J`. -/
theorem mem_UL (hσ : σ ∈ I) (hi : i < C.N) (h : C.lc i = true) :
    ∀ s ∈ C.J σ i, C.y σ i s ∈ UL := fun s hs =>
  ⟨C.hLp σ hσ i hi h s hs, Lm_ne ((flow C hσ hi h).E1_ne s hs), (flow C hσ hi h).xi_ne s hs,
    (flow C hσ hi h).E1_ne s hs⟩

theorem mem_UL_Icc (hσ : σ ∈ I) (hi : i < C.N) (h : C.lc i = true) :
    ∀ s ∈ Icc 0 (C.T i), C.y σ i s ∈ UL := fun s hs =>
  mem_UL C hσ hi h s (Icc_sub_J C hσ hi h hs)

/-- Continuity of the segment on `J`. -/
theorem continuousOn_y (hσ : σ ∈ I) (hi : i < C.N) (h : C.lc i = true) :
    ContinuousOn (C.y σ i) (C.J σ i) := fun s hs =>
  (sol C hσ hi h s hs).continuousAt.continuousWithinAt

/-- The energy vanishes on all of `J`. -/
theorem GLC_zero (hσ : σ ∈ I) (hi : i < C.N) (h : C.lc i = true) :
    ∀ s ∈ C.J σ i, GLC (C.y σ i s) = 0 := by
  have hfl := flow C hσ hi h
  have hGd : ∀ s ∈ C.J σ i, HasDerivAt (fun s => GLC (C.y σ i s)) 0 s := fun s hs =>
    ChartIdentities.firstIntegralGLC _ s (hfl.sol s hs) (C.hLp σ hσ i hi h s hs)
      (Lm_ne (hfl.E1_ne s hs))
  have key : ∀ a b, a ∈ C.J σ i → b ∈ C.J σ i → a ≤ b →
      GLC (C.y σ i b) = GLC (C.y σ i a) := by
    intro a b ha hb hab
    have hsubab : Icc a b ⊆ C.J σ i := hfl.convex.ordConnected.out ha hb
    exact constant_of_has_deriv_right_zero (f := fun s => GLC (C.y σ i s))
      (fun u hu => (hGd u (hsubab hu)).continuousAt.continuousWithinAt)
      (fun u hu => (hGd u (hsubab (Ico_subset_Icc_self hu))).hasDerivWithinAt) b
      (right_mem_Icc.mpr hab)
  have h0 := zero_mem_J C hσ hi h
  have hG0 := C.hG0 σ hσ i hi h
  intro s hs
  rcases le_total 0 s with hle | hle
  · rw [key 0 s h0 hs hle, hG0]
  · rw [← key s 0 hs h0 hle, hG0]

/-- `thetaLC` is nonnegative everywhere. -/
lemma thetaLC_nonneg (z : Fin 6 → ℝ) : 0 ≤ thetaLC z := by
  unfold thetaLC
  exact div_nonneg (Complex.normSq_nonneg _) (Real.rpow_nonneg (by positivity) _)

lemma theta_continuousOn_J (hσ : σ ∈ I) (hi : i < C.N) (h : C.lc i = true) :
    ContinuousOn (fun s => thetaLC (C.y σ i s)) (C.J σ i) :=
  continuous_thetaLC.comp_continuousOn (continuousOn_y C hσ hi h)

lemma tau_zero (y : ℝ → Fin 6 → ℝ) : tau y 0 = 0 := intervalIntegral.integral_same

/-- The clock is differentiable on `J` with derivative `thetaLC (y s)`. -/
theorem hasDerivAt_tau (hσ : σ ∈ I) (hi : i < C.N) (h : C.lc i = true) {s : ℝ}
    (hs : s ∈ C.J σ i) : HasDerivAt (tau (C.y σ i)) (thetaLC (C.y σ i s)) s := by
  have hc := theta_continuousOn_J C hσ hi h
  have hJo := isOpen_J C hσ hi h
  have hsub : uIcc 0 s ⊆ C.J σ i :=
    (convex_J C hσ hi h).ordConnected.uIcc_subset (zero_mem_J C hσ hi h) hs
  have hcs : ContinuousAt (fun r => thetaLC (C.y σ i r)) s := hc.continuousAt (hJo.mem_nhds hs)
  exact intervalIntegral.integral_hasDerivAt_right
    ((hc.mono hsub).intervalIntegrable)
    (hc.stronglyMeasurableAtFilter hJo s hs) hcs

/-- The clock at the end of the segment is the Lean duration. -/
theorem tau_T (h : C.lc i = true) :
    tau (C.y σ i) (C.T i) = segDur C.lc C.dR (C.y σ) C.T i := by
  simp [tau, segDur, h]

/-- **The reparametrization.** The Lean piece at the clock time is the chart image. -/
theorem lcPiece_tau (hσ : σ ∈ I) (hi : i < C.N) (h : C.lc i = true) {s : ℝ}
    (hs : s ∈ Icc 0 (C.T i)) :
    lcPiece (C.y σ i) (C.T i) (tau (C.y σ i) s) = fromLC pair23 (C.y σ i s) :=
  lcPiece_timeChange (flow C hσ hi h) (C.hG0 σ hσ i hi h) (C.hLp σ hσ i hi h) hs

/-- The specification of the Lean piece. -/
theorem lcPiece_spec' (hσ : σ ∈ I) (hi : i < C.N) (h : C.lc i = true) :
    LCPieceSpec (C.y σ i) (C.T i) (lcPiece (C.y σ i) (C.T i)) :=
  lcPiece_spec (flow C hσ hi h) (C.hG0 σ hσ i hi h) (C.hLp σ hσ i hi h)

/-- The clock maps `[0, T]` into `[0, τ T]`. -/
theorem tau_mem_Icc (hσ : σ ∈ I) (hi : i < C.N) (h : C.lc i = true) {s : ℝ}
    (hs : s ∈ Icc 0 (C.T i)) : tau (C.y σ i) s ∈ Icc 0 (tau (C.y σ i) (C.T i)) :=
  tau_mem (flow C hσ hi h) hs

/-- The end nodes are the chart images of the segment ends. -/
theorem x_eq_fromLC (hσ : σ ∈ I) (hi : i < C.N) (h : C.lc i = true) :
    C.x σ i = fromLC pair23 (C.y σ i 0) ∧ C.x σ (i + 1) = fromLC pair23 (C.y σ i (C.T i)) :=
  C.hxLC σ hσ i hi h

/-- The chart image of the segment is regular on `J`. -/
theorem regular (hσ : σ ∈ I) (hi : i < C.N) (h : C.lc i = true) {s : ℝ} (hs : s ∈ C.J σ i) :
    (State.ofVec (fromLC pair23 (C.y σ i s))).Regular :=
  regular_fromLC23 ((flow C hσ hi h).xi_ne s hs) ((flow C hσ hi h).E1_ne s hs)
    (C.hLp σ hσ i hi h s hs)

/-- Two consecutive regular segments join. -/
theorem y_T_eq_next (hσ : σ ∈ I) (hi : i < C.N) (h : C.lc i = true)
    (h1 : C.lc (i + 1) = true) : C.y σ i (C.T i) = C.y σ (i + 1) 0 := by
  have hi1 : i + 1 < C.N := lt_of_lc_true C.hN hi h1
  rw [(C.hLL σ hσ i hi h h1).1, (C.hLC σ hσ (i + 1) hi1 h1).2]

/-- Node bookkeeping at a regular node `j ≤ N`. -/
theorem node_lc (hσ : σ ∈ I) {j : ℕ} (hj : j ≤ C.N) (h : C.lc j = true) :
    j < C.N ∧ C.x σ j = fromLC pair23 (C.ynode σ j) ∧ C.ynode σ j = C.y σ j 0 ∧
      C.ynode σ j ∈ UL := by
  have hjN : j < C.N := lt_of_lc_true C.hN hj h
  have e : C.y σ j 0 = C.ynode σ j := (C.hLC σ hσ j hjN h).2
  refine ⟨hjN, ?_, e.symm, ?_⟩
  · rw [← e]; exact (C.hxLC σ hσ j hjN h).1
  · rw [← e]; exact mem_UL C hσ hjN h 0 (zero_mem_J C hσ hjN h)

end

end CollinearScattering.HndLCPiece
