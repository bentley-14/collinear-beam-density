import CollinearScattering.ChainCommonEnds
import CollinearScattering.ChainRankOne
import CollinearScattering.ChainJointContinuity
import CollinearScattering.SlowBendingUniform
import CollinearScattering.GraphC1

/-!
# A window family from a continuous family of certified orbits

For a family `Q θ` (`θ ∈ [θ₀, θ₁]`) of admissible connecting orbits that is jointly continuous,
has a continuous rotation, and enters the balls at both rest points uniformly, all fields of
`ChainFamily.WindowFamily` are constructed:

* the ends at common times (`ChainCommonEnds.window_ends`), `A₀`, `B₀` the derivatives of the
  graphs, continuous by `GraphC1`;
* the rank data by `TransitRank.transit_rank` at each `θ`, the variations continuous in `θ` by
  the flow derivative (`variation_cont`, forward by `FlowDeriv.dflow_eq_of_variation` and
  `continuousOn_dflow`, backward by the same for the reversed field);
* the selection (`ChainSelection2.exists_continuous_selection`, `ChainRankOne.rank_one_of_ends`);
* the slow bending (`SlowBendingUniform.window_common_time`) and the phase
  (`ChainSelection.exists_phase_lift`).

* `var_cont`, `variation_cont`: continuity of variations in the parameter.
* `window_of_family`: the window family, with `W.Δ θ = rot (Q θ)`.
-/

open Set Filter Topology Metric

namespace CollinearScattering.ChainWindowFamily

open CollinearScattering CollinearScattering.Reduced CollinearScattering.ConnectingData
open CollinearScattering.FlowDeriv CollinearScattering.ChainFamily

noncomputable section

/-- **Variations depend continuously on the parameter** (forward in time). -/
theorem var_cont {F : (Fin 6 → ℝ) → (Fin 6 → ℝ)} {U : Set (Fin 6 → ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 2 F U) {S : Set ℝ} {y w : ℝ → ℝ → Fin 6 → ℝ} {l r : ℝ} (hlr : l ≤ r)
    (hy : ∀ θ ∈ S, IsSolIn F U l r (y θ)) (hy0 : ContinuousOn (fun θ => y θ l) S)
    (hw : ∀ θ ∈ S, ∀ t ∈ Icc l r, HasDerivAt (w θ) (fderiv ℝ F (y θ t) (w θ t)) t)
    (hw0 : ContinuousOn (fun θ => w θ l) S) : ContinuousOn (fun θ => w θ r) S := by
  have hgood : ∀ θ ∈ S, y θ l ∈ Good F U l r := fun θ hθ => ⟨y θ, rfl, hy θ hθ⟩
  have heq : ∀ θ ∈ S, dflow F U l r (y θ l) (w θ l) = w θ r := by
    intro θ hθ
    refine dflow_eq_of_variation hU hF hlr (hgood θ hθ) (fun t ht => ?_) rfl
    rw [fsol_eqOn hU hF (hy θ hθ) rfl t ht]
    exact hw θ hθ t ht
  have hd : ContinuousOn (fun θ => dflow F U l r (y θ l)) S :=
    (continuousOn_dflow hU hF hlr).comp hy0 fun θ hθ => hgood θ hθ
  exact (hd.clm_apply hw0).congr fun θ hθ => (heq θ hθ).symm

/-- **Variations along a family of reduced solutions depend continuously on the parameter**, at
every time, when their values at one time do. -/
theorem variation_cont {S : Set ℝ} {q : ℝ → ℝ → State} (hq : ∀ θ ∈ S, IsSol (q θ))
    (hc : ∀ t, ContinuousOn (fun θ => (q θ t).toVec) S) {w : ℝ → ℝ → Fin 6 → ℝ}
    (hw : ∀ θ ∈ S, IsVariation (q θ) (w θ)) {τ : ℝ}
    (hw0 : ContinuousOn (fun θ => w θ τ) S) : ∀ t, ContinuousOn (fun θ => w θ t) S := by
  intro t
  rcases le_total τ t with h | h
  · exact var_cont (y := fun θ s => (q θ s).toVec) FlowTaylor.isOpen_regular
      FlowTaylor.contDiffOn_two_fieldVec h
      (fun θ hθ => ⟨fun s _ => (hq θ hθ).hasDerivAt_toVec s, fun s _ => (hq θ hθ).reg s⟩)
      (hc τ) (fun θ hθ s _ => hw θ hθ s) hw0
  · -- the reversed field
    have hF : ContDiffOn ℝ 2 (fun x => -fieldVec x) {w | (State.ofVec w).Regular} :=
      FlowTaylor.contDiffOn_two_fieldVec.neg
    have hneg : -τ ≤ -t := neg_le_neg h
    have key := var_cont (F := fun x => -fieldVec x) (y := fun θ s => (q θ (-s)).toVec)
      (w := fun θ s => w θ (-s)) FlowTaylor.isOpen_regular hF hneg
      (fun θ hθ => ⟨fun s _ => by
          have h1 := ((hq θ hθ).hasDerivAt_toVec (-s)).scomp s (hasDerivAt_neg s)
          simpa [Function.comp_def] using h1,
        fun s _ => (hq θ hθ).reg (-s)⟩)
      (by simpa using hc τ)
      (fun θ hθ s _ => by
        have h1 := (hw θ hθ (-s)).scomp s (hasDerivAt_neg s)
        have hfn : (fun x => -fieldVec x) = -fieldVec := rfl
        rw [hfn, fderiv_neg]
        simpa [Function.comp_def] using h1)
      (by simpa using hw0)
    simpa using key

variable {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
  {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}

/-- **A window family from a continuous family of certified orbits.** -/
theorem window_of_family (hB : ReducedShadow.Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE)
    {θ₀ θ₁ : ℝ} (hθ : θ₀ ≤ θ₁) {Q : ℝ → ℝ → Fin 6 → ℝ}
    (hadm : ∀ θ ∈ Icc θ₀ θ₁, ∃ ψ : ℝ → ℝ,
      IsConnecting (fun t => State.ofVec (Q θ t)) ψ (CertificateRanges.rot (Q θ)) ∧
      Transversal (fun t => State.ofVec (Q θ t)) ∧ SlowApproach (fun t => State.ofVec (Q θ t)))
    (hcont : ContinuousOn (fun p : ℝ × ℝ => Q p.1 p.2) (Icc θ₀ θ₁ ×ˢ univ))
    (hΔ : ContinuousOn (fun θ => CertificateRanges.rot (Q θ)) (Icc θ₀ θ₁))
    (hpastB : ∀ r > 0, ∃ T ≤ (0 : ℝ), ∀ θ ∈ Icc θ₀ θ₁, ∀ t ≤ T, ‖Q θ t - Lminus.toVec‖ ≤ r)
    (hfutB : ∀ r > 0, ∃ T ≥ (0 : ℝ), ∀ θ ∈ Icc θ₀ θ₁, ∀ t ≥ T, ‖Q θ t - Eplus.toVec‖ ≤ r) :
    ∃ W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE)
      (ρE := ρE) ΨE, ∀ θ, W.Δ θ = CertificateRanges.rot (Q θ) := by
  classical
  set S := Icc θ₀ θ₁ with hS
  choose! ψ hconn htr hslow using hadm
  have e : ∀ θ, (fun t => (State.ofVec (Q θ t)).toVec) = Q θ := fun θ =>
    funext fun t => ChainJointContinuity.toVec_ofVec _
  have hsol : ∀ θ ∈ S, ∀ t, HasDerivAt (Q θ) (fieldVec (Q θ t)) t := by
    intro θ hθ t
    have h := (hconn θ hθ).sol.hasDerivAt_toVec t
    simpa only [ChainJointContinuity.toVec_ofVec] using h
  have hct : ∀ t, ContinuousOn (fun θ => Q θ t) S := fun t =>
    hcont.comp (continuousOn_id.prodMk continuousOn_const) fun θ hθ => ⟨hθ, mem_univ _⟩
  have hct' : ∀ t, ContinuousOn (fun θ => (State.ofVec (Q θ t)).toVec) S := fun t => by
    simpa only [ChainJointContinuity.toVec_ofVec] using hct t
  -- the ends
  obtain ⟨τL, hτL, τE₀, hτE₀, hP, hF⟩ := ChainCommonEnds.window_ends hB hsol hpastB hfutB
  set A₀ : ℝ → LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3 :=
    fun θ => fderiv ℝ ΦL (LagrangeFrame.frame (Q θ τL - Lminus.toVec)).1 with hA₀
  have hPv : ∀ θ ∈ S, PastEnd fieldVec (fun t => (State.ofVec (Q θ t)).toVec) Lminus.toVec
      LagrangeFrame.frame (√6 / 2) ℓL ρL LL ΦL τL (A₀ θ) := fun θ hθ => by
    rw [e θ]; exact hP θ hθ
  -- the slow bending gives the common time
  have hF₀ : ∀ θ ∈ S, FutureEnd fieldVec (fun t => (State.ofVec (Q θ t)).toVec) Eplus.toVec
      EulerFrame.frame (vE / 4) ℓE ρE LE ΨE τE₀
      (fderiv ℝ ΨE (EulerFrame.frame (Q θ τE₀ - Eplus.toVec)).2) := fun θ hθ => by
    rw [e θ]; exact hF τE₀ le_rfl θ hθ
  obtain ⟨T, hT⟩ := SlowBendingUniform.window_common_time hconn hslow hct' hB.hBE hF₀
  set τE := max τE₀ T with hτE
  obtain ⟨cz, hcz, hbend⟩ := hT τE (le_max_right _ _)
  set B₀ : ℝ → EulerFrame.E4 →L[ℝ] EulerFrame.E2 :=
    fun θ => fderiv ℝ ΨE (EulerFrame.frame (Q θ τE - Eplus.toVec)).2 with hB₀
  have hFv : ∀ θ ∈ S, FutureEnd fieldVec (fun t => (State.ofVec (Q θ t)).toVec) Eplus.toVec
      EulerFrame.frame (vE / 4) ℓE ρE LE ΨE τE (B₀ θ) := fun θ hθ => by
    rw [e θ]; exact hF τE (le_max_left _ _) θ hθ
  have hτ : τL ≤ τE := hτL.trans (hτE₀.trans (le_max_left _ _))
  -- continuity of `A₀`, `B₀`
  have hA₀c : ∀ κ, ContinuousOn (fun θ => A₀ θ κ) S := by
    intro κ
    obtain ⟨-, hcd, -⟩ := GraphC1.box_unstable_contDiffOn hB.hBL
    have hb : ContinuousOn (fun θ => (LagrangeFrame.frame (Q θ τL - Lminus.toVec)).1) S :=
      (continuous_fst.comp LagrangeFrame.frame.continuous).comp_continuousOn
        ((hct τL).sub continuousOn_const)
    have hin : MapsTo (fun θ => (LagrangeFrame.frame (Q θ τL - Lminus.toVec)).1) S
        {x | ‖x‖ + ℓL * ρL / (√6 / 2) < ρL} := fun θ hθ => by
      have h := (hP θ hθ).strict
      exact h
    exact (hcd.comp hb hin).clm_apply continuousOn_const
  have hB₀c : ∀ κ, ContinuousOn (fun θ => B₀ θ κ) S := by
    intro κ
    obtain ⟨-, hcd, -⟩ := GraphC1.box_stable_contDiffOn hB.hBE
    have hb : ContinuousOn (fun θ => (EulerFrame.frame (Q θ τE - Eplus.toVec)).2) S :=
      (continuous_snd.comp EulerFrame.frame.continuous).comp_continuousOn
        ((hct τE).sub continuousOn_const)
    have hin : MapsTo (fun θ => (EulerFrame.frame (Q θ τE - Eplus.toVec)).2) S
        {y | ‖y‖ + ℓE * ρE / (vE / 4) < ρE} := fun θ hθ => by
      have h := (hF τE (le_max_left _ _) θ hθ).strict
      exact h
    exact (hcd.comp hb hin).clm_apply continuousOn_const
  -- the rank data
  have hrk : ∀ θ ∈ S, ∃ (Wv : LagrangeFrame.E3 →ₗ[ℝ] (ℝ → Fin 6 → ℝ))
      (Λ : LagrangeFrame.E3 →ₗ[ℝ] EulerFrame.E2),
      (∀ κ, IsVariation (fun t => State.ofVec (Q θ t)) (Wv κ)) ∧
      (∀ κ, LagrangeFrame.frame (Wv κ τL) = (κ, A₀ θ κ)) ∧
      (∀ κ, Tendsto (Wv κ) atBot (𝓝 0)) ∧
      (∀ κ, Λ κ = (EulerFrame.frame (Wv κ τE)).1 - B₀ θ (EulerFrame.frame (Wv κ τE)).2) := by
    intro θ hθ
    obtain ⟨Wv, Λ, h1, h2, h3, h4, -⟩ :=
      TransitRank.transit_rank (hconn θ hθ) (htr θ hθ) (hPv θ hθ).data (hFv θ hθ).data
    exact ⟨Wv, Λ, h1, h2, h3, h4⟩
  choose! Wv Λ hWv hWL hpast hΛ using hrk
  have hWc : ∀ κ t, ContinuousOn (fun θ => Wv θ κ t) S := by
    intro κ
    refine variation_cont (q := fun θ t => State.ofVec (Q θ t)) (fun θ hθ => (hconn θ hθ).sol)
      hct' (w := fun θ => Wv θ κ) (fun θ hθ => hWv θ hθ κ) (τ := τL) ?_
    have hc0 : ContinuousOn (fun θ => LagrangeFrame.frame.symm (κ, A₀ θ κ)) S :=
      LagrangeFrame.frame.symm.continuous.comp_continuousOn
        (continuousOn_const.prodMk (hA₀c κ))
    refine hc0.congr fun θ hθ => ?_
    show Wv θ κ τL = LagrangeFrame.frame.symm (κ, A₀ θ κ)
    rw [← hWL θ hθ κ, ContinuousLinearEquiv.symm_apply_apply]
  have hΛc := ChainSelection.continuousOn_Λ hΛ hWc hB₀c
  -- the selection
  obtain ⟨ev, φ, cφ, he, hφ, hec, hφc, hcφ, hlow⟩ :=
    ChainSelection2.exists_continuous_selection hθ hΛc fun θ hθ =>
      ChainRankOne.rank_one_of_ends (hconn θ hθ) (htr θ hθ) hB.hBE hB.regE hB.cE hB.dE
        (hPv θ hθ) (hFv θ hθ) (hWv θ hθ) (hWL θ hθ) (hpast θ hθ) (hΛ θ hθ)
  -- the phase
  have hzc : ContinuousOn (fun θ => EulerBendingNative.bendP (State.ofVec (Q θ τE))) S :=
    SlowBendingUniform.continuous_bendP_vec.comp_continuousOn (hct τE)
  obtain ⟨ph, hphc, hph⟩ := ChainSelection.exists_phase_lift hθ hzc fun θ hθ h0 => by
    have h := (hbend θ hθ).1
    rw [h0, norm_zero] at h
    linarith
  exact ⟨{ q := fun θ t => State.ofVec (Q θ t)
           ψ := ψ
           Δ := fun θ => CertificateRanges.rot (Q θ)
           conn := hconn
           tr := htr
           slow := hslow
           cont := by simpa only [ChainJointContinuity.toVec_ofVec] using hcont
           Δ_cont := hΔ
           τL := τL
           τE := τE
           hτ := hτ
           A₀ := A₀
           B₀ := B₀
           past := hPv
           future := hFv
           A₀_cont := hA₀c
           B₀_cont := hB₀c
           Wv := Wv
           Λ := Λ
           hWv := hWv
           hWL := hWL
           hpast := hpast
           hΛ := hΛ
           Wv_cont := hWc
           e := ev
           φ := φ
           he := he
           hφ := hφ
           e_cont := hec
           φ_cont := hφc
           cφ := cφ
           cφ_pos := hcφ
           rank_lower := hlow
           cz := cz
           cz_pos := hcz
           bend_lower := fun θ hθ => (hbend θ hθ).1
           ell_le := fun θ hθ => (hbend θ hθ).2
           ph := ph
           ph_cont := hphc
           phase := hph }, fun θ => rfl⟩

end

end CollinearScattering.ChainWindowFamily
