import CollinearScattering.HndDefs
import CollinearScattering.HndOrbit
import CollinearScattering.HndLCPiece
import CollinearScattering.HndTangency
import CollinearScattering.HndChartInv
import CollinearScattering.HndLCSmooth
import CollinearScattering.EnergyTangency

/-!
# The transversality field `hnd` from the finite shooting hypothesis

For the data `C : FinalCore I` of one interval, the computed claim `HndDefs.ShootHyp C drop`
(with the two proved facts `HndDefs.LCStepLinear C` and `HndDefs.LCTransport C`) implies the
field `hnd` of `FinalInterval` for the functionals `Λ₁ := HndDefs.Lam1 C`,
`Λ₂ := HndDefs.Lam2 C` (`hnd_of_shoot`), and `toFinalInterval` builds the `FinalInterval`.

The proof: the nodal vectors `X j = HndDefs.nodal C σ j w` of a variation `w` with the premises
of `hnd` satisfy all rows of the homogeneous shooting system (transition, energy, end cones,
phase, family), hence vanish; so `w 0 = X 0 = 0` and `w` vanishes.
-/

namespace CollinearScattering.HndFinal

open Set
open CollinearScattering.Reduced CollinearScattering.CertificateChart
  CollinearScattering.EndToEnd CollinearScattering.EndToEndContinuity
  CollinearScattering.FinalCertificate

noncomputable section

local notation "V" => (Fin 6 → ℝ)

variable {I : Set ℝ} (C : FinalCore I) {σ : ℝ}

/-! ## Unfolding the case distinctions -/

lemma pull_red {j : ℕ} (h : C.lc j = false) (v : V) : HndDefs.pull C σ j v = v := by
  simp [HndDefs.pull, h]

lemma dChart_pull {j : ℕ} (h : C.lc j = true)
    (hinj : Function.Injective (HndDefs.dChart C σ j)) (v : V) :
    fderiv ℝ (fromLC pair23) (C.ynode σ j) (HndDefs.pull C σ j v) = v := by
  simp only [HndDefs.pull, h, if_true, dif_pos hinj]
  exact (LinearEquiv.ofInjectiveEndo _ hinj).apply_symm_apply v

lemma pull_dChart {j : ℕ} (h : C.lc j = true)
    (hinj : Function.Injective (HndDefs.dChart C σ j)) (v : V) :
    HndDefs.pull C σ j (fderiv ℝ (fromLC pair23) (C.ynode σ j) v) = v := by
  simp only [HndDefs.pull, h, if_true, dif_pos hinj]
  exact (LinearEquiv.ofInjectiveEndo _ hinj).symm_apply_apply v

lemma trans_red {i : ℕ} (h : C.lc i = false) :
    HndDefs.trans C σ i
      = HndDefs.pull C σ (i + 1) ∘ₗ HndSolOp.solOp (HndDefs.redA C σ i) (C.dR i) := by
  simp [HndDefs.trans, h]

lemma trans_lc_lc {i : ℕ} (h : C.lc i = true) (h1 : C.lc (i + 1) = true) :
    HndDefs.trans C σ i = HndSolOp.solOp (HndDefs.lcA C σ i) (C.T i) := by
  simp [HndDefs.trans, h, h1]

lemma trans_lc_red {i : ℕ} (h : C.lc i = true) (h1 : C.lc (i + 1) = false) :
    HndDefs.trans C σ i = (fderiv ℝ (fromLC pair23) (C.y σ i (C.T i))).toLinearMap ∘ₗ
      HndSolOp.solOp (HndDefs.lcA C σ i) (C.T i) := by
  simp [HndDefs.trans, h, h1]

lemma dG_red {j : ℕ} (h : C.lc j = false) :
    HndDefs.dG C σ j = fderiv ℝ Gvec (C.x σ j) := by
  simp [HndDefs.dG, h]

lemma dG_lc {j : ℕ} (h : C.lc j = true) :
    HndDefs.dG C σ j = fderiv ℝ GLC (C.ynode σ j) := by
  simp [HndDefs.dG, h]

lemma step_red {i : ℕ} (h : C.lc i = false) : HndDefs.step C σ i = 0 := by
  simp [HndDefs.step, h]

lemma step_lc {i : ℕ} (h : C.lc i = true) : HndDefs.step C σ i = HndDefs.lcStep C σ i := by
  simp [HndDefs.step, h]

lemma lcStep_apply {i : ℕ} (hl : IsLinearMap ℝ (HndDefs.lcStepFun C σ i)) (v : V) :
    HndDefs.lcStep C σ i v = HndDefs.lcStepFun C σ i v := by
  simp only [HndDefs.lcStep, dif_pos hl]
  rfl

/-! ## The clock correction and the nodal vectors -/

/-- The accumulated clock correction at node `j`. -/
abbrev cc (w : ℝ → V) (j : ℕ) : ℝ :=
  HndShooting.correction (HndDefs.pull C σ) (HndDefs.velocity C σ) (HndDefs.step C σ)
    (fun j => w (HndDefs.times C σ j)) j

/-- The time corrected reduced vector at node `j`. -/
abbrev uu (w : ℝ → V) (j : ℕ) : V := w (HndOrbit.tt C σ j) + cc C (σ := σ) w j • fieldVec (C.x σ j)

lemma correction_zero (w : ℝ → V) : cc C (σ := σ) w 0 = 0 := rfl

lemma correction_succ (w : ℝ → V) (i : ℕ) :
    cc C (σ := σ) w (i + 1) = cc C (σ := σ) w i + HndDefs.step C σ i (HndDefs.nodal C σ i w) :=
  rfl

lemma nodal_eq (w : ℝ → V) (j : ℕ) :
    HndDefs.nodal C σ j w = HndDefs.pull C σ j (uu C (σ := σ) w j) := rfl

lemma nodal_red (w : ℝ → V) {j : ℕ} (h : C.lc j = false) :
    HndDefs.nodal C σ j w = uu C (σ := σ) w j := by
  rw [nodal_eq, pull_red C h]

lemma nodal_zero (w : ℝ → V) : HndDefs.nodal C σ 0 w = w 0 := by
  rw [nodal_red C w C.h0]
  simp [uu, correction_zero, HndOrbit.tt]

/-! ## Facts at the nodes -/

section nodes

variable {Q w : ℝ → V} (hσ : σ ∈ I)
  (hpieces : ∀ i < C.N, ∀ t ∈ Icc 0 (HndOrbit.dur C σ i),
    Q (HndOrbit.tt C σ i + t) = HndOrbit.piece C σ i t)
  (hw : ∀ t ∈ Icc 0 (HndOrbit.tt C σ C.N), HasDerivAt w (fderiv ℝ fieldVec (Q t) (w t)) t)
  (htan : ∀ t ∈ Icc 0 (HndOrbit.tt C σ C.N), fderiv ℝ Gvec (Q t) (w t) = 0)
  (hN : 0 < C.N)

include hσ in
lemma tt_mem {j : ℕ} (hj : j ≤ C.N) : HndOrbit.tt C σ j ∈ Icc 0 (HndOrbit.tt C σ C.N) :=
  ⟨HndOrbit.psum_nonneg (HndOrbit.dur_nonneg C hσ) hj, HndOrbit.tt_mono C hσ hj le_rfl⟩

include hσ hpieces hN in
lemma regular_node {j : ℕ} (hj : j ≤ C.N) : (State.ofVec (C.x σ j)).Regular := by
  have := HndOrbit.Q_regular C hσ hpieces hN _ (tt_mem C hσ hj)
  rwa [HndOrbit.Q_node C hσ hpieces hN hj] at this

lemma mem_UL' {z : V} (h : z ∈ UL) : Lp z ≠ 0 ∧ Lm z ≠ 0 ∧ xi z ≠ 0 ∧ E1 pair23 z ≠ 0 := h

include hσ in
lemma Gvec_node {j : ℕ} (hj : j ≤ C.N) : Gvec (C.x σ j) = 0 := by
  cases h : C.lc j
  · exact C.hGR σ hσ j hj h
  · obtain ⟨hjN, hx, hy, hUL⟩ := HndLCPiece.node_lc C hσ hj h
    obtain ⟨hLp, -, hxi, hE⟩ := mem_UL' hUL
    have h0 : GLC (C.ynode σ j) = 0 := by rw [hy]; exact C.hG0 σ hσ j hjN h
    have key := Gvec_fromLC23 hxi hE hLp
    rw [h0, mul_zero, ← hx] at key
    have ha : 0 < Complex.normSq (E1 pair23 (C.ynode σ j)) * Complex.normSq (xi (C.ynode σ j)) :=
      mul_pos (Complex.normSq_pos.mpr hE) (Complex.normSq_pos.mpr hxi)
    exact (mul_eq_zero.mp key).resolve_right ha.ne'

include hσ in
lemma injective_node {j : ℕ} (hj : j ≤ C.N) (h : C.lc j = true) :
    Function.Injective (HndDefs.dChart C σ j) := by
  obtain ⟨-, -, -, hUL⟩ := HndLCPiece.node_lc C hσ hj h
  obtain ⟨-, -, hxi, hE⟩ := mem_UL' hUL
  exact HndChartInv.fderiv_fromLC_injective hxi hE

include hσ hpieces htan hN in
/-- (a) The time corrected vector is tangent to the energy level. -/
lemma tan_uu {j : ℕ} (hj : j ≤ C.N) : fderiv ℝ Gvec (C.x σ j) (uu C (σ := σ) w j) = 0 := by
  have h1 := htan _ (tt_mem C hσ hj)
  rw [HndOrbit.Q_node C hσ hpieces hN hj] at h1
  rw [uu, map_add, map_smul, fderiv_Gvec_field (regular_node C hσ hpieces hN hj),
    Gvec_node C hσ hj, h1]
  simp

include hσ in
/-- (b) At a regularized node, the chart derivative maps the nodal vector to `uu`. -/
lemma dChart_nodal {j : ℕ} (hj : j ≤ C.N) (h : C.lc j = true) :
    fderiv ℝ (fromLC pair23) (C.ynode σ j) (HndDefs.nodal C σ j w) = uu C (σ := σ) w j := by
  rw [nodal_eq]
  exact dChart_pull C h (injective_node C hσ hj h) _

include hσ hpieces htan hN in
/-- (c) The energy rows. -/
lemma energy_row {j : ℕ} (hj : j ≤ C.N) : HndDefs.dG C σ j (HndDefs.nodal C σ j w) = 0 := by
  cases h : C.lc j
  · rw [dG_red C h, nodal_red C w h]
    exact tan_uu C hσ hpieces htan hN hj
  · rw [dG_lc C h]
    obtain ⟨hjN, hx, hy, hUL⟩ := HndLCPiece.node_lc C hσ hj h
    obtain ⟨hLp, hLm, hxi, hE⟩ := mem_UL' hUL
    have h0 : GLC (C.ynode σ j) = 0 := by rw [hy]; exact C.hG0 σ hσ j hjN h
    have hreg : (State.ofVec (fromLC pair23 (C.ynode σ j))).Regular := by
      rw [← hx]; exact regular_node C hσ hpieces hN hj
    rw [HndTangency.fderiv_GLC_eq_zero_iff hxi hE hLp
      ((HndLCSmooth.contDiffAt_fromLC pair23 hxi hE).differentiableAt (by norm_num))
      ((contDiffAt_Gvec hreg).differentiableAt (by norm_num))
      ((HndLCSmooth.contDiffAt_GLC hLp hLm).differentiableAt (by norm_num)) h0,
      dChart_nodal C hσ hj h, ← hx]
    exact tan_uu C hσ hpieces htan hN hj

lemma tt_succ (i : ℕ) : HndOrbit.tt C σ (i + 1) = HndOrbit.tt C σ i + HndOrbit.dur C σ i := by
  simp only [HndOrbit.tt, Finset.sum_range_succ]

include hσ hpieces hw in
/-- (d) The transition across a segment of red.py. -/
lemma trans_red_row {i : ℕ} (hi : i < C.N) (h : C.lc i = false) :
    HndDefs.trans C σ i (HndDefs.nodal C σ i w) = HndDefs.nodal C σ (i + 1) w := by
  have hp : HndOrbit.piece C σ i = C.γR σ i := by simp [HndOrbit.piece, segPiece, h]
  have hd : HndOrbit.dur C σ i = C.dR i := by simp [HndOrbit.dur, segDur, h]
  obtain ⟨hdR, hsol, hx0, hx1⟩ := C.hsegR σ hσ i hi h
  have hreg := C.hregR σ hσ i hi h
  have hpc : ContinuousOn (C.γR σ i) (Icc 0 (C.dR i)) :=
    fun t ht => (hsol t ht).continuousWithinAt
  have hA : ContinuousOn (HndDefs.redA C σ i) (Icc 0 (C.dR i)) :=
    (FlowTaylor.contDiffOn_two_fieldVec.continuousOn_fderiv_of_isOpen FlowTaylor.isOpen_regular
      (by norm_num)).comp hpc (fun t ht => hreg t ht)
  have hvar := HndOrbit.restrict_variation C hσ hpieces hw hi
  have hfv := HndOrbit.field_variation_piece C hσ hi
  rw [hp, hd] at hvar hfv
  set c := cc C (σ := σ) w i
  have key := HndSolOp.eq_solOp hdR hA
    (w := fun r => w (HndOrbit.tt C σ i + r) + c • fieldVec (C.γR σ i r))
    (v := uu C (σ := σ) w i)
    (fun t ht => by
      rw [show HndDefs.redA C σ i t = fderiv ℝ fieldVec (C.γR σ i t) from rfl, map_add, map_smul]
      exact (hvar t ht).hasDerivWithinAt.add ((hfv t ht).const_smul c))
    (by simp [uu, hx0, c])
  rw [trans_red C h, LinearMap.comp_apply, nodal_red C w h, ← key, nodal_eq]
  congr 1
  simp only [uu, tt_succ, hd, correction_succ, step_red C h, LinearMap.zero_apply, add_zero, hx1,
    c]

include hσ hpieces hw htan hN in
/-- (d) The transition across a regularized segment. -/
lemma trans_lc_row (hlin : HndDefs.LCStepLinear C) (hT : HndDefs.LCTransport C)
    {i : ℕ} (hi : i < C.N) (h : C.lc i = true) :
    HndDefs.trans C σ i (HndDefs.nodal C σ i w) = HndDefs.nodal C σ (i + 1) w := by
  have hp : HndOrbit.piece C σ i = lcPiece (C.y σ i) (C.T i) := by
    simp [HndOrbit.piece, segPiece, h]
  have hvar := HndOrbit.restrict_variation C hσ hpieces hw hi
  rw [hp] at hvar
  have hy0 : C.y σ i 0 = C.ynode σ i := (C.hLC σ hσ i hi h).2
  have hb : fderiv ℝ (fromLC pair23) (C.y σ i 0) (HndDefs.nodal C σ i w)
      = w (HndOrbit.tt C σ i + 0) + cc C (σ := σ) w i • fieldVec (C.x σ i) := by
    rw [hy0, dChart_nodal C hσ hi.le h, add_zero]
  have htn : fderiv ℝ Gvec (C.x σ i) (w (HndOrbit.tt C σ i + 0)) = 0 := by
    have h1 := htan _ (tt_mem C hσ hi.le)
    rwa [HndOrbit.Q_node C hσ hpieces hN hi.le, ← add_zero (HndOrbit.tt C σ i)] at h1
  have key := hT σ hσ i hi h (fun r => w (HndOrbit.tt C σ i + r)) (cc C (σ := σ) w i)
    (HndDefs.nodal C σ i w) hvar hb htn
  have hu : w (HndOrbit.tt C σ i + segDur C.lc C.dR (C.y σ) C.T i)
      + (cc C (σ := σ) w i + HndDefs.lcStepFun C σ i (HndDefs.nodal C σ i w))
        • fieldVec (C.x σ (i + 1)) = uu C (σ := σ) w (i + 1) := by
    rw [uu, correction_succ, step_lc C h, lcStep_apply C (hlin σ hσ i hi h), tt_succ]
  rw [hu] at key
  cases h1 : C.lc (i + 1)
  · rw [trans_lc_red C h h1, LinearMap.comp_apply, nodal_red C w h1]
    exact key
  · rw [trans_lc_lc C h h1, nodal_eq C w (i + 1), ← key, HndLCPiece.y_T_eq_next C hσ hi h h1,
      (C.hLC σ hσ (i + 1) (lt_of_lc_true C.hN (Nat.succ_le_of_lt hi) h1) h1).2,
      pull_dChart C h1 (injective_node C hσ (Nat.succ_le_of_lt hi) h1)]

end nodes

/-! ## The transversality field -/

theorem hnd_of_shoot (C : FinalCore I) (hNpos : 0 < C.N) (drop : Fin (C.N + 1) → Fin 6)
    (hshoot : HndDefs.ShootHyp C drop) (hlin : HndDefs.LCStepLinear C)
    (hT : HndDefs.LCTransport C) :
    ∀ σ ∈ I, ∀ Q w : ℝ → Fin 6 → ℝ,
    (∀ i < C.N, ∀ t ∈ Icc 0 (segDur C.lc C.dR (C.y σ) C.T i),
      Q (∑ j ∈ Finset.range i, segDur C.lc C.dR (C.y σ) C.T j + t)
        = segPiece C.lc (C.γR σ) (C.y σ) C.T i t) →
    (∀ t ∈ Icc 0 (∑ j ∈ Finset.range C.N, segDur C.lc C.dR (C.y σ) C.T j),
      HasDerivAt w (fderiv ℝ fieldVec (Q t) (w t)) t) →
    (∀ t ∈ Icc 0 (∑ j ∈ Finset.range C.N, segDur C.lc C.dR (C.y σ) C.T j),
      fderiv ℝ Gvec (Q t) (w t) = 0) →
    ‖(RadiusLminus.frame (w 0)).2‖ ≤ C.L₁ * ‖(RadiusLminus.frame (w 0)).1‖ →
    (∀ c : ℝ,
      ‖(RadiusEplus.frame (w (∑ j ∈ Finset.range C.N, segDur C.lc C.dR (C.y σ) C.T j)
          + c • fieldVec (C.x σ C.N))).1‖
        ≤ C.L₂ * ‖(RadiusEplus.frame (w (∑ j ∈ Finset.range C.N, segDur C.lc C.dR (C.y σ) C.T j)
          + c • fieldVec (C.x σ C.N))).2‖) →
    HndDefs.Lam1 C σ w = 0 → HndDefs.Lam2 C σ w = 0 →
    ∀ t ∈ Icc 0 (∑ j ∈ Finset.range C.N, segDur C.lc C.dR (C.y σ) C.T j), w t = 0 := by
  intro σ hσ Q w hpieces hw htan hL hE hΛ₁ hΛ₂
  have hL₁ : 0 ≤ C.L₁ := by
    have := CertificateExplicit.ellL_pos C.hρ₁
    linarith [C.hL₁lo]
  have hL₂ : 0 ≤ C.L₂ := by
    have := CertificateExplicit.ellE_pos C.hρ₂
    linarith [C.hL₂lo]
  have hX := HndShooting.zero_of_transport (hshoot σ hσ) hL₁ hL₂
    (fun j : Fin (C.N + 1) => HndDefs.nodal C σ j w)
    (fun i => by
      show HndDefs.trans C σ i (HndDefs.nodal C σ i w) = HndDefs.nodal C σ (i + 1) w
      cases h : C.lc i
      · exact trans_red_row C hσ hpieces hw i.isLt h
      · exact trans_lc_row C hσ hpieces hw htan hNpos hlin hT i.isLt h)
    (fun j => energy_row C hσ hpieces htan hNpos (Nat.lt_succ_iff.mp j.isLt))
    (by simp only [Fin.val_zero]; rw [nodal_zero]; exact hL)
    (by
      simp only [Fin.val_last]
      rw [nodal_red C w C.hN]
      exact hE _)
    hΛ₁ hΛ₂
  have h0 : w 0 = 0 := by
    have := congrFun hX 0
    simp only [Fin.val_zero, Pi.zero_apply] at this
    rwa [nodal_zero] at this
  exact HndOrbit.variation_eq_zero C hσ hpieces hw h0

/-- **The certified interval** built from its data and the finite shooting hypothesis. -/
def toFinalInterval (C : FinalCore I) (hNpos : 0 < C.N) (drop : Fin (C.N + 1) → Fin 6)
    (hshoot : HndDefs.ShootHyp C drop) (hlin : HndDefs.LCStepLinear C)
    (hT : HndDefs.LCTransport C) : FinalInterval I where
  ρ₁ := C.ρ₁
  ρ₂ := C.ρ₂
  L₁ := C.L₁
  L₂ := C.L₂
  hρ₁ := C.hρ₁
  hR₁ := C.hR₁
  hρ₂ := C.hρ₂
  hR₂ := C.hR₂
  hL₁lo := C.hL₁lo
  hL₁hi := C.hL₁hi
  hL₂lo := C.hL₂lo
  hL₂hi := C.hL₂hi
  N := C.N
  lc := C.lc
  h0 := C.h0
  hN := C.hN
  T := C.T
  g := C.g
  kb := C.kb
  x := C.x
  ynode := C.ynode
  dR := C.dR
  γR := C.γR
  hsegR := C.hsegR
  hregR := C.hregR
  y := C.y
  J := C.J
  hLC := C.hLC
  hG0 := C.hG0
  hLp := C.hLp
  hxLC := C.hxLC
  hball₁ := C.hball₁
  hrow₁ := C.hrow₁
  hball₂ := C.hball₂
  hrow₂ := C.hrow₂
  hslow := C.hslow
  hp0 := C.hp0
  Λ₁ := HndDefs.Lam1 C
  Λ₂ := HndDefs.Lam2 C
  hnd := hnd_of_shoot C hNpos drop hshoot hlin hT
  n := C.n
  δ := C.δ
  B := C.B
  hδ := C.hδ
  hSR := C.hSR
  hSL := C.hSL
  code := C.code
  hRR := C.hRR
  hRL := C.hRL
  hLL := C.hLL
  hLR := C.hLR
  blo := C.blo
  bhi := C.bhi
  xh := C.xh
  th := C.th
  t2h := C.t2h
  rad := C.rad
  mid := C.mid
  vhat := C.vhat
  sval := C.sval
  dvec := C.dvec
  hBR := C.hBR
  hBL := C.hBL
  hexR := C.hexR
  hexL := C.hexL
  hin := C.hin
  hGR := C.hGR
  hph := C.hph
  hfam := C.hfam
  hB₁ := C.hB₁
  hB₂ := C.hB₂
  huniq := C.huniq

section toFinalInterval

variable (C : FinalCore I) (hNpos : 0 < C.N) (drop : Fin (C.N + 1) → Fin 6)
  (hshoot : HndDefs.ShootHyp C drop) (hlin : HndDefs.LCStepLinear C) (hT : HndDefs.LCTransport C)

@[simp] lemma toFinalInterval_N : (toFinalInterval C hNpos drop hshoot hlin hT).N = C.N := rfl

@[simp] lemma toFinalInterval_lc : (toFinalInterval C hNpos drop hshoot hlin hT).lc = C.lc := rfl

@[simp] lemma toFinalInterval_T : (toFinalInterval C hNpos drop hshoot hlin hT).T = C.T := rfl

@[simp] lemma toFinalInterval_g : (toFinalInterval C hNpos drop hshoot hlin hT).g = C.g := rfl

@[simp] lemma toFinalInterval_kb : (toFinalInterval C hNpos drop hshoot hlin hT).kb = C.kb := rfl

@[simp] lemma toFinalInterval_x : (toFinalInterval C hNpos drop hshoot hlin hT).x = C.x := rfl

@[simp] lemma toFinalInterval_ynode : (toFinalInterval C hNpos drop hshoot hlin hT).ynode = C.ynode := rfl

@[simp] lemma toFinalInterval_dR : (toFinalInterval C hNpos drop hshoot hlin hT).dR = C.dR := rfl

@[simp] lemma toFinalInterval_γR : (toFinalInterval C hNpos drop hshoot hlin hT).γR = C.γR := rfl

@[simp] lemma toFinalInterval_y : (toFinalInterval C hNpos drop hshoot hlin hT).y = C.y := rfl

@[simp] lemma toFinalInterval_J : (toFinalInterval C hNpos drop hshoot hlin hT).J = C.J := rfl

@[simp] lemma toFinalInterval_code : (toFinalInterval C hNpos drop hshoot hlin hT).code = C.code := rfl

@[simp] lemma toFinalInterval_blo : (toFinalInterval C hNpos drop hshoot hlin hT).blo = C.blo := rfl

@[simp] lemma toFinalInterval_bhi : (toFinalInterval C hNpos drop hshoot hlin hT).bhi = C.bhi := rfl

@[simp] lemma toFinalInterval_xh : (toFinalInterval C hNpos drop hshoot hlin hT).xh = C.xh := rfl

@[simp] lemma toFinalInterval_th : (toFinalInterval C hNpos drop hshoot hlin hT).th = C.th := rfl

@[simp] lemma toFinalInterval_t2h : (toFinalInterval C hNpos drop hshoot hlin hT).t2h = C.t2h := rfl

@[simp] lemma toFinalInterval_rad : (toFinalInterval C hNpos drop hshoot hlin hT).rad = C.rad := rfl

@[simp] lemma toFinalInterval_mid :
    ((toFinalInterval C hNpos drop hshoot hlin hT).mid : ℕ) = (C.mid : ℕ) := rfl

@[simp] lemma toFinalInterval_vhat : (toFinalInterval C hNpos drop hshoot hlin hT).vhat = C.vhat := rfl

@[simp] lemma toFinalInterval_sval : (toFinalInterval C hNpos drop hshoot hlin hT).sval = C.sval := rfl

@[simp] lemma toFinalInterval_dvec : (toFinalInterval C hNpos drop hshoot hlin hT).dvec = C.dvec := rfl

@[simp] lemma toFinalInterval_ρ₁ : (toFinalInterval C hNpos drop hshoot hlin hT).ρ₁ = C.ρ₁ := rfl

@[simp] lemma toFinalInterval_ρ₂ : (toFinalInterval C hNpos drop hshoot hlin hT).ρ₂ = C.ρ₂ := rfl

@[simp] lemma toFinalInterval_L₁ : (toFinalInterval C hNpos drop hshoot hlin hT).L₁ = C.L₁ := rfl

@[simp] lemma toFinalInterval_L₂ : (toFinalInterval C hNpos drop hshoot hlin hT).L₂ = C.L₂ := rfl

@[simp] lemma toFinalInterval_n : (toFinalInterval C hNpos drop hshoot hlin hT).n = C.n := rfl

@[simp] lemma toFinalInterval_δ : (toFinalInterval C hNpos drop hshoot hlin hT).δ = C.δ := rfl

@[simp] lemma toFinalInterval_B : (toFinalInterval C hNpos drop hshoot hlin hT).B = C.B := rfl

@[simp] lemma toFinalInterval_Λ₁ : (toFinalInterval C hNpos drop hshoot hlin hT).Λ₁ = HndDefs.Lam1 C := rfl

@[simp] lemma toFinalInterval_Λ₂ : (toFinalInterval C hNpos drop hshoot hlin hT).Λ₂ = HndDefs.Lam2 C := rfl

end toFinalInterval

end

end CollinearScattering.HndFinal
