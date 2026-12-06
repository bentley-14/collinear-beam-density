import CollinearScattering.ParamUniform
import CollinearScattering.GraphC1

/-!
# Uniform transversality over the window

* `transit_base`: the transit of the base point at `Lminus` is the orbit itself.
* `transitMap_hasStrictFDerivAt`: the transit map is strictly differentiable at the base point
  (two-point Taylor expansion `FlowTaylor.reduced_flow_taylor`).
* `Dmap`: the defect `κ ↦ T(κ, ΦL κ).1 - ΨE (T(κ, ΦL κ).2)`, which does not depend on `θ`;
  `Dmap_strict`: it is strictly differentiable at `κ₀ θ` with derivative `Λ θ`.
* `graph_transversal_uniform`: for every `ε > 0` one `δ > 0` over the window with
  `|φ θ (Dmap (κ₀ θ + μ e θ)) - μ φ θ (Λ θ (e θ))| ≤ ε |μ|` for `|μ| ≤ δ`.
* `transit_unif`: one radius and one constant for the transit around `baseL (W.q θ)`, with the
  bounds relative to the orbit and the admissibility at `Eplus`.
* `composite_core_u`: `PassageData.composite_core` with the margin as an explicit input.
* `transversal_uniform`: the field `transversal` (`PassageData.composite_transversal`) with
  constants uniform over the window and the admissible entrance data.
-/

open Set Filter Topology Metric Asymptotics

namespace CollinearScattering.ParamScheme

open CollinearScattering CollinearScattering.Reduced CollinearScattering.ConnectingData
open CollinearScattering.PassageBVP CollinearScattering.Reduced.EulerBendingNative
open CollinearScattering.PassageData CollinearScattering.TransitDefect
open CollinearScattering.EnergyCoordinate CollinearScattering.ReducedShadow
open CollinearScattering.ChainFamily CollinearScattering.UniformCompact
open CollinearScattering.FlowTaylor CollinearScattering.GraphC1

noncomputable section

/-! ## The transit at the base point -/

lemma transit_base {q : ℝ → State} (hq : IsSol q) {τL τE : ℝ} (hτ : τL ≤ τE) :
    (∀ t ∈ Icc τL τE, transitSol τL τE (baseL q τL) t = (q t).toVec) ∧
    transitMap τL τE (baseL q τL) = baseE q τE := by
  obtain ⟨δ₁, hδ₁, C, hC, H1, -, -⟩ := transit_lipschitz hq hτ
  have h0 : ‖baseL q τL - baseL q τL‖ ≤ δ₁ := by rw [sub_self, norm_zero]; exact hδ₁.le
  have hs : ∀ t ∈ Icc τL τE, transitSol τL τE (baseL q τL) t = (q t).toVec := fun t ht => by
    have h := (H1 _ h0).2.2.1 t ht
    rw [sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  refine ⟨hs, ?_⟩
  rw [transitMap, baseE, hs τE ⟨hτ, le_rfl⟩]

/-! ## Strict differentiability of the transit map -/

theorem transitMap_hasStrictFDerivAt {q : ℝ → State} (hq : IsSol q) {τL τE : ℝ}
    (hτ : τL ≤ τE) :
    HasStrictFDerivAt (transitMap τL τE)
      ((EulerFrame.frame : (Fin 6 → ℝ) →L[ℝ] EulerFrame.E2 × EulerFrame.E4).comp
        ((transit q τL τE).comp (LagrangeFrame.frame.symm :
          LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ)))) (baseL q τL) := by
  obtain ⟨δ₁, hδ₁, C₁, hC₁, H1, -, -⟩ := transit_lipschitz hq hτ
  obtain ⟨δb, hδb, Cb, hCb, htay⟩ := reduced_flow_taylor hq τL τE
  obtain ⟨P, hPn⟩ : ∃ P, P = ‖(LagrangeFrame.frame.symm :
      LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ))‖ := ⟨_, rfl⟩
  obtain ⟨NQ, hNQ⟩ : ∃ N, N = ‖(EulerFrame.frame :
      (Fin 6 → ℝ) →L[ℝ] EulerFrame.E2 × EulerFrame.E4)‖ := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hPn ▸ norm_nonneg _
  have hNQ0 : 0 ≤ NQ := hNQ ▸ norm_nonneg _
  have hPv : ∀ v, ‖LagrangeFrame.frame.symm v‖ ≤ P * ‖v‖ := fun v => by
    rw [hPn]; exact ContinuousLinearMap.le_opNorm
      (LagrangeFrame.frame.symm : LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ)) v
  have hQv : ∀ v, ‖EulerFrame.frame v‖ ≤ NQ * ‖v‖ := fun v => by
    rw [hNQ]; exact ContinuousLinearMap.le_opNorm
      (EulerFrame.frame : (Fin 6 → ℝ) →L[ℝ] EulerFrame.E2 × EulerFrame.E4) v
  have key : ∀ z z' : LagrangeFrame.E3 × LagrangeFrame.E3,
      ‖z - baseL q τL‖ ≤ δ₁ → ‖z' - baseL q τL‖ ≤ δ₁ →
      P * ‖z - baseL q τL‖ ≤ δb → P * ‖z' - baseL q τL‖ ≤ δb →
      ‖transitMap τL τE z' - transitMap τL τE z -
          ((EulerFrame.frame : (Fin 6 → ℝ) →L[ℝ] EulerFrame.E2 × EulerFrame.E4).comp
            ((transit q τL τE).comp (LagrangeFrame.frame.symm :
              LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ)))) (z' - z)‖ ≤
        NQ * (Cb * (P * ‖z - baseL q τL‖ + P * ‖z' - baseL q τL‖) * (P * ‖z' - z‖)) := by
    intro z z' hz hz' hPz hPz'
    obtain ⟨⟨h0, hd⟩, -⟩ := H1 z hz
    obtain ⟨⟨h0', hd'⟩, -⟩ := H1 z' hz'
    have n1 : ‖transitSol τL τE z τL - (q τL).toVec‖ ≤ P * ‖z - baseL q τL‖ := by
      rw [h0, dataVec_sub]; exact hPv _
    have n1' : ‖transitSol τL τE z' τL - (q τL).toVec‖ ≤ P * ‖z' - baseL q τL‖ := by
      rw [h0', dataVec_sub]; exact hPv _
    have e2 : transitSol τL τE z' τL - transitSol τL τE z τL =
        LagrangeFrame.frame.symm (z' - z) := by rw [h0, h0', dataVec_sub_dataVec]
    have hw := varSol_spec hq τL (LagrangeFrame.frame.symm (z' - z))
    have ht := (htay _ _ hd hd' (n1.trans hPz) (n1'.trans hPz')).2 _ hw.1
      (by rw [hw.2, e2]) τE ⟨hτ, le_rfl⟩
    have e3 : ((EulerFrame.frame : (Fin 6 → ℝ) →L[ℝ] EulerFrame.E2 × EulerFrame.E4).comp
        ((transit q τL τE).comp (LagrangeFrame.frame.symm :
          LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ)))) (z' - z) =
        EulerFrame.frame (varSol q τL (LagrangeFrame.frame.symm (z' - z)) τE) := rfl
    rw [transitMap_sub_transitMap, e3, ← map_sub]
    refine (hQv _).trans (mul_le_mul_of_nonneg_left ?_ hNQ0)
    refine ht.trans ?_
    rw [e2]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add n1 n1') hCb) (hPv _)
      (norm_nonneg _) (by positivity)
  rw [hasStrictFDerivAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  obtain ⟨Kc, hKc⟩ : ∃ K, K = NQ * Cb * P * P := ⟨_, rfl⟩
  have hK0 : 0 ≤ Kc := by rw [hKc]; positivity
  obtain ⟨η, hηd⟩ : ∃ η, η = min (min δ₁ (δb / (P + 1))) (c / (2 * Kc + 1)) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηd]; exact lt_min (lt_min hδ₁ (by positivity)) (by positivity)
  have hη1 : η ≤ δ₁ := by rw [hηd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : P * η ≤ δb := by
    have h : η ≤ δb / (P + 1) := by rw [hηd]; exact (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hη3 : Kc * (2 * η) ≤ c := by
    have h : η ≤ c / (2 * Kc + 1) := by rw [hηd]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  filter_upwards [Metric.ball_mem_nhds (baseL q τL, baseL q τL) hη] with p hp
  rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hp
  obtain ⟨hp1, hp2⟩ := hp
  have h := key p.2 p.1 (hp2.le.trans hη1) (hp1.le.trans hη1)
    ((mul_le_mul_of_nonneg_left hp2.le hP0).trans hη2)
    ((mul_le_mul_of_nonneg_left hp1.le hP0).trans hη2)
  refine h.trans ?_
  have e : NQ * (Cb * (P * ‖p.2 - baseL q τL‖ + P * ‖p.1 - baseL q τL‖) * (P * ‖p.1 - p.2‖)) =
      Kc * (‖p.2 - baseL q τL‖ + ‖p.1 - baseL q τL‖) * ‖p.1 - p.2‖ := by rw [hKc]; ring
  rw [e]
  have h2 : Kc * (‖p.2 - baseL q τL‖ + ‖p.1 - baseL q τL‖) ≤ c :=
    (mul_le_mul_of_nonneg_left (by linarith) hK0).trans hη3
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

/-! ## The defect map -/

/-- The defect of the transit of the unstable graph at `Lminus` from the stable graph at
`Eplus`, as a function of the unstable coordinate `κ`. -/
def Dmap (ΦL : LagrangeFrame.E3 → LagrangeFrame.E3) (ΨE : EulerFrame.E4 → EulerFrame.E2)
    (τL τE : ℝ) (κ : LagrangeFrame.E3) : EulerFrame.E2 :=
  (transitMap τL τE (κ, ΦL κ)).1 - ΨE (transitMap τL τE (κ, ΦL κ)).2

section Defect

variable {q : ℝ → State} {τL τE : ℝ} {ℓL LL ρL ℓE LE ρE : ℝ}
  {ΦL : LagrangeFrame.E3 → LagrangeFrame.E3} {ΨE : EulerFrame.E4 → EulerFrame.E2}
  {A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3} {B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2}

lemma graph_baseL
    (hP : PastEnd fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame
      (√6 / 2) ℓL ρL LL ΦL τL A₀) :
    ((baseL q τL).1, ΦL (baseL q τL).1) = baseL q τL := by
  have hg : (baseL q τL).2 = ΦL (baseL q τL).1 := hP.graph
  rw [← hg]

lemma Dmap_base (hq : IsSol q) (hτ : τL ≤ τE)
    (hP : PastEnd fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame
      (√6 / 2) ℓL ρL LL ΦL τL A₀)
    (hF : FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
      (vE / 4) ℓE ρE LE ΨE τE B₀) :
    Dmap ΦL ΨE τL τE (baseL q τL).1 = 0 := by
  have hgE : (baseE q τE).1 = ΨE (baseE q τE).2 := hF.graph
  rw [Dmap, graph_baseL hP, (transit_base hq hτ).2, sub_eq_zero]
  exact hgE

theorem Dmap_strict {ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    {ΦE : EulerFrame.E2 → EulerFrame.E4} (hq : IsSol q) (hτ : τL ≤ τE)
    (hBL : ConnectingData.Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A
      LagrangeFrame.D (√6 / 2) LagrangeFrame.bL ℓL LL ρL ΦL ΨL)
    (hBE : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      vE (vE / 4) ℓE LE ρE ΦE ΨE)
    (hP : PastEnd fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame
      (√6 / 2) ℓL ρL LL ΦL τL A₀)
    (hF : FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
      (vE / 4) ℓE ρE LE ΨE τE B₀)
    {Wv : LagrangeFrame.E3 →ₗ[ℝ] (ℝ → Fin 6 → ℝ)} {Λ : LagrangeFrame.E3 →ₗ[ℝ] EulerFrame.E2}
    (hWv : ∀ κ, IsVariation q (Wv κ)) (hWL : ∀ κ, LagrangeFrame.frame (Wv κ τL) = (κ, A₀ κ))
    (hΛ : ∀ κ, Λ κ = (EulerFrame.frame (Wv κ τE)).1 - B₀ (EulerFrame.frame (Wv κ τE)).2) :
    HasStrictFDerivAt (Dmap ΦL ΨE τL τE) (LinearMap.toContinuousLinearMap Λ)
      (baseL q τL).1 := by
  have hΦ : HasStrictFDerivAt ΦL (fderiv ℝ ΦL (baseL q τL).1) (baseL q τL).1 :=
    ((box_unstable_contDiffOn hBL).1 _ hP.strict).1
  have hT := transitMap_hasStrictFDerivAt hq hτ
  rw [← graph_baseL hP] at hT
  have h1 : HasStrictFDerivAt (fun κ : LagrangeFrame.E3 => (κ, ΦL κ))
      ((ContinuousLinearMap.id ℝ LagrangeFrame.E3).prod (fderiv ℝ ΦL (baseL q τL).1))
      (baseL q τL).1 := (hasStrictFDerivAt_id _).prodMk hΦ
  have h2 := hT.comp (baseL q τL).1 h1
  have hΨ : HasStrictFDerivAt ΨE (fderiv ℝ ΨE (baseE q τE).2) (baseE q τE).2 :=
    ((box_stable_contDiffOn hBE).1 _ hF.strict).1
  rw [← (transit_base hq hτ).2, ← graph_baseL hP] at hΨ
  have hD := h2.fst.sub (hΨ.comp (baseL q τL).1 h2.snd)
  have hD' : HasStrictFDerivAt (Dmap ΦL ΨE τL τE) _ (baseL q τL).1 := hD
  -- the derivative is `Λ`
  have hF1 : HasFDerivAt (Dmap ΦL ΨE τL τE) (LinearMap.toContinuousLinearMap Λ)
      (baseL q τL).1 := by
    rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
    intro c hc
    obtain ⟨C, hC, H⟩ := transit_first_order hq hτ hP hF hWv hWL hΛ
    obtain ⟨δ₂, hδ₂, H2⟩ := H c hc
    filter_upwards [Metric.closedBall_mem_nhds (baseL q τL).1 hδ₂] with κ hκ
    rw [mem_closedBall, dist_eq_norm] at hκ
    have h := H2 κ (ΦL κ) hκ (by rw [sub_self, norm_zero]; exact hδ₂.le)
    rw [sub_self, norm_zero, mul_zero, add_zero] at h
    rw [Dmap_base hq hτ hP hF, sub_zero]
    exact h
  have huniq := hD'.hasFDerivAt.unique hF1
  rw [huniq] at hD'
  exact hD'

end Defect

/-! ## Uniform transversality of the graph part -/

variable {θ₀ θ₁ ℓL LL ρL ℓE LE ρE : ℝ} {ΦL : LagrangeFrame.E3 → LagrangeFrame.E3}
  {ΨE : EulerFrame.E4 → EulerFrame.E2}

lemma continuousOn_Λ_apply
    (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE)
      (ρE := ρE) ΨE) {g : ℝ → LagrangeFrame.E3} (hg : ContinuousOn g (Icc θ₀ θ₁)) :
    ContinuousOn (fun θ => W.Λ θ (g θ)) (Icc θ₀ θ₁) := by
  have hWv : ContinuousOn (fun θ => W.Wv θ (g θ) W.τE) (Icc θ₀ θ₁) :=
    continuousOn_linear_apply
      (fun θ => (LinearMap.proj (R := ℝ) (φ := fun _ : ℝ => Fin 6 → ℝ) W.τE).comp (W.Wv θ))
      (fun κ => W.Wv_cont κ W.τE) hg
  have hfr : ContinuousOn (fun θ => EulerFrame.frame (W.Wv θ (g θ) W.τE)) (Icc θ₀ θ₁) :=
    EulerFrame.frame.continuous.comp_continuousOn hWv
  have hB0 : ContinuousOn (fun θ => W.B₀ θ (EulerFrame.frame (W.Wv θ (g θ) W.τE)).2)
      (Icc θ₀ θ₁) :=
    continuousOn_linear_apply (fun θ => (W.B₀ θ : EulerFrame.E4 →ₗ[ℝ] EulerFrame.E2))
      W.B₀_cont (continuous_snd.comp_continuousOn hfr)
  refine ((continuous_fst.comp_continuousOn hfr).sub hB0).congr fun θ hθ => ?_
  show W.Λ θ (g θ) = _
  rw [W.hΛ θ hθ]
  rfl

lemma continuousOn_φ_apply
    (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE)
      (ρE := ρE) ΨE) {g : ℝ → EulerFrame.E2} (hg : ContinuousOn g (Icc θ₀ θ₁)) :
    ContinuousOn (fun θ => W.φ θ (g θ)) (Icc θ₀ θ₁) :=
  continuousOn_linear_apply (fun θ => (W.φ θ : EulerFrame.E2 →ₗ[ℝ] ℝ)) W.φ_cont hg

/-- **Local uniformity of the graph transversality** near one parameter `ϑ`. -/
theorem graph_transversal_local {ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    {ΦE : EulerFrame.E2 → EulerFrame.E4} (hB : Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE)
    (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE)
      (ρE := ρE) ΨE) {ϑ : ℝ} (hϑ : ϑ ∈ Icc θ₀ θ₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ θ in 𝓝[Icc θ₀ θ₁] ϑ, ∀ μ : ℝ, |μ| ≤ δ →
      |W.φ θ (Dmap ΦL ΨE W.τL W.τE ((baseL (W.q θ) W.τL).1 + μ • W.e θ)) -
        μ * W.φ θ (W.Λ θ (W.e θ))| ≤ ε * |μ| := by
  have hs := Dmap_strict (W.conn ϑ hϑ).sol W.hτ hB.hBL hB.hBE (W.past ϑ hϑ) (W.future ϑ hϑ)
    (W.hWv ϑ hϑ) (W.hWL ϑ hϑ) (W.hΛ ϑ hϑ)
  obtain ⟨η, hη, Hη⟩ := Metric.eventually_nhds_iff.mp
    (isLittleO_iff.mp (hasStrictFDerivAt_iff_isLittleO.mp hs) (half_pos hε))
  refine ⟨η / 4, by positivity, ?_⟩
  have hb : ∀ᶠ θ in 𝓝[Icc θ₀ θ₁] ϑ,
      dist (baseL (W.q θ) W.τL) (baseL (W.q ϑ) W.τL) < η / 2 :=
    Metric.tendsto_nhds.mp (continuousOn_baseL W ϑ hϑ) _ (by positivity)
  have hgc : ContinuousOn (fun θ => W.φ θ (W.Λ ϑ (W.e θ)) - W.φ θ (W.Λ θ (W.e θ)))
      (Icc θ₀ θ₁) :=
    (continuousOn_φ_apply W ((LinearMap.continuous_of_finiteDimensional (W.Λ ϑ)).comp_continuousOn
      W.e_cont)).sub (continuousOn_φ_apply W (continuousOn_Λ_apply W W.e_cont))
  have hc : ∀ᶠ θ in 𝓝[Icc θ₀ θ₁] ϑ,
      dist (W.φ θ (W.Λ ϑ (W.e θ)) - W.φ θ (W.Λ θ (W.e θ)))
        (W.φ ϑ (W.Λ ϑ (W.e ϑ)) - W.φ ϑ (W.Λ ϑ (W.e ϑ))) < ε / 2 :=
    Metric.tendsto_nhds.mp (hgc ϑ hϑ) _ (by positivity)
  filter_upwards [hb, hc, self_mem_nhdsWithin] with θ h1 h2 hθ μ hμ
  rw [sub_self, Real.dist_eq, sub_zero] at h2
  rw [dist_eq_norm] at h1
  have hne : ‖μ • W.e θ‖ = |μ| := by rw [norm_smul, W.he θ hθ, mul_one, Real.norm_eq_abs]
  have hb1 : ‖(baseL (W.q θ) W.τL).1 - (baseL (W.q ϑ) W.τL).1‖ < η / 2 :=
    (norm_fst_le (baseL (W.q θ) W.τL - baseL (W.q ϑ) W.τL)).trans_lt h1
  have hin : dist ((baseL (W.q θ) W.τL).1 + μ • W.e θ, (baseL (W.q θ) W.τL).1)
      ((baseL (W.q ϑ) W.τL).1, (baseL (W.q ϑ) W.τL).1) < η := by
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    constructor
    · have e : (baseL (W.q θ) W.τL).1 + μ • W.e θ - (baseL (W.q ϑ) W.τL).1 =
          ((baseL (W.q θ) W.τL).1 - (baseL (W.q ϑ) W.τL).1) + μ • W.e θ := by abel
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      rw [hne]
      have : |μ| ≤ η / 4 := hμ
      linarith
    · linarith
  have H := Hη hin
  simp only at H
  rw [Dmap_base (W.conn θ hθ).sol W.hτ (W.past θ hθ) (W.future θ hθ), sub_zero,
    add_sub_cancel_left, hne, LinearMap.coe_toContinuousLinearMap'] at H
  obtain ⟨d, hd⟩ : ∃ d, d = Dmap ΦL ΨE W.τL W.τE ((baseL (W.q θ) W.τL).1 + μ • W.e θ) :=
    ⟨_, rfl⟩
  rw [← hd] at H ⊢
  have hφd : |W.φ θ (d - W.Λ ϑ (μ • W.e θ))| ≤ ε / 2 * |μ| := by
    rw [← Real.norm_eq_abs]
    exact ((W.φ θ).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (W.hφ θ hθ)).trans H)
  have e : W.φ θ d - μ * W.φ θ (W.Λ θ (W.e θ)) = W.φ θ (d - W.Λ ϑ (μ • W.e θ)) +
      μ * (W.φ θ (W.Λ ϑ (W.e θ)) - W.φ θ (W.Λ θ (W.e θ))) := by
    rw [map_smul, map_sub, map_smul, smul_eq_mul]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have := mul_le_mul_of_nonneg_left h2.le (abs_nonneg μ)
  linarith

/-- **Uniform transversality of the graph part**: one `δ` over the window for each `ε`. -/
theorem graph_transversal_uniform {ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    {ΦE : EulerFrame.E2 → EulerFrame.E4} (hB : Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE)
    (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE)
      (ρE := ρE) ΨE) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ θ ∈ Icc θ₀ θ₁, ∀ μ : ℝ, |μ| ≤ δ →
      |W.φ θ (Dmap ΦL ΨE W.τL W.τE ((baseL (W.q θ) W.τL).1 + μ • W.e θ)) -
        μ * W.φ θ (W.Λ θ (W.e θ))| ≤ ε * |μ| := by
  suffices hU : ∃ δ > 0, ∃ _C : ℝ, ∀ θ ∈ Icc θ₀ θ₁, ∀ μ : ℝ, |μ| ≤ δ →
      |W.φ θ (Dmap ΦL ΨE W.τL W.τE ((baseL (W.q θ) W.τL).1 + μ • W.e θ)) -
        μ * W.φ θ (W.Λ θ (W.e θ))| ≤ ε * |μ| by
    obtain ⟨δ, hδ, -, H⟩ := hU
    exact ⟨δ, hδ, H⟩
  refine uniform_of_local isCompact_Icc (fun δ _ θ => ∀ μ : ℝ, |μ| ≤ δ →
      |W.φ θ (Dmap ΦL ΨE W.τL W.τE ((baseL (W.q θ) W.τL).1 + μ • W.e θ)) -
        μ * W.φ θ (W.Λ θ (W.e θ))| ≤ ε * |μ|) ?_ ?_
  · intro δ δ' C C' θ _ hδ _ H μ hμ
    exact H μ (hμ.trans hδ)
  · intro ϑ hϑ
    obtain ⟨δ, hδ, H⟩ := graph_transversal_local hB W hϑ hε
    exact ⟨δ, hδ, 0, H⟩

/-! ## The transit around the orbits, uniformly -/

/-- **The transit around `baseL (W.q θ)`** with one radius and one constant: existence, the
bounds relative to the orbit, the admissibility at `Eplus`, the two-point bounds. -/
theorem transit_unif
    (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE)
      (ρE := ρE) ΨE) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ θ ∈ Icc θ₀ θ₁, ∀ z z' : LagrangeFrame.E3 × LagrangeFrame.E3,
      ‖z - baseL (W.q θ) W.τL‖ ≤ δ → ‖z' - baseL (W.q θ) W.τL‖ ≤ δ →
      IsTransitSol W.τL W.τE z (transitSol W.τL W.τE z) ∧
      (∀ t ∈ Icc W.τL W.τE, ‖transitSol W.τL W.τE z t - (W.q θ t).toVec‖ ≤
        C * ‖z - baseL (W.q θ) W.τL‖) ∧
      ‖transitMap W.τL W.τE z - baseE (W.q θ) W.τE‖ ≤ C * ‖z - baseL (W.q θ) W.τL‖ ∧
      ‖(transitMap W.τL W.τE z).2‖ + ℓE * ρE / (vE / 4) ≤ ρE ∧
      (∀ t ∈ Icc W.τL W.τE,
        ‖transitSol W.τL W.τE z' t - transitSol W.τL W.τE z t‖ ≤ C * ‖z' - z‖) ∧
      ‖transitMap W.τL W.τE z' - transitMap W.τL W.τE z‖ ≤ C * ‖z' - z‖ := by
  obtain ⟨δ, hδ, C, HT⟩ := transit_uniform W
  obtain ⟨m, hm, Hm⟩ := margin_E W
  obtain ⟨C', hC'⟩ : ∃ C', C' = max C 0 := ⟨_, rfl⟩
  have hC'0 : 0 ≤ C' := by rw [hC']; exact le_max_right _ _
  have hCC' : C ≤ C' := by rw [hC']; exact le_max_left _ _
  refine ⟨min δ (m / (C' + 1)), lt_min hδ (by positivity), C', hC'0,
    fun θ hθ z z' hz hz' => ?_⟩
  obtain ⟨-, H⟩ := HT θ hθ
  have hzδ : ‖z - baseL (W.q θ) W.τL‖ ≤ δ := hz.trans (min_le_left _ _)
  have hzδ' : ‖z' - baseL (W.q θ) W.τL‖ ≤ δ := hz'.trans (min_le_left _ _)
  have h0 : ‖baseL (W.q θ) W.τL - baseL (W.q θ) W.τL‖ ≤ δ := by
    rw [sub_self, norm_zero]; exact hδ.le
  obtain ⟨hs, h2, h3⟩ := H z z' hzδ hzδ'
  obtain ⟨-, h2b, h3b⟩ := H (baseL (W.q θ) W.τL) z h0 hzδ
  obtain ⟨hbase, hmap⟩ := transit_base (W.conn θ hθ).sol W.hτ
  have up : ∀ x : ℝ, 0 ≤ x → C * x ≤ C' * x := fun x hx => mul_le_mul_of_nonneg_right hCC' hx
  have hT : ‖transitMap W.τL W.τE z - baseE (W.q θ) W.τE‖ ≤ C' * ‖z - baseL (W.q θ) W.τL‖ := by
    rw [← hmap]; exact h3b.trans (up _ (norm_nonneg _))
  refine ⟨hs, fun t ht => ?_, hT, ?_, fun t ht => (h2 t ht).trans (up _ (norm_nonneg _)),
    h3.trans (up _ (norm_nonneg _))⟩
  · rw [← hbase t ht]; exact (h2b t ht).trans (up _ (norm_nonneg _))
  · have h4 : ‖(transitMap W.τL W.τE z).2 - (baseE (W.q θ) W.τE).2‖ ≤
        ‖transitMap W.τL W.τE z - baseE (W.q θ) W.τE‖ :=
      norm_snd_le (transitMap W.τL W.τE z - baseE (W.q θ) W.τE)
    have h5 := norm_le_insert' (transitMap W.τL W.τE z).2 (baseE (W.q θ) W.τE).2
    have h6 : C' * ‖z - baseL (W.q θ) W.τL‖ ≤ m := by
      have h7 : ‖z - baseL (W.q θ) W.τL‖ ≤ m / (C' + 1) := hz.trans (min_le_right _ _)
      have h8 := mul_le_mul_of_nonneg_left h7 hC'0
      have h9 : C' * (m / (C' + 1)) ≤ m := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      linarith
    have := Hm θ hθ
    linarith

/-! ## The composite data with an explicit margin -/

/-- **`PassageData.composite_core` with the margin of the base point as an input**: the
constants depend only on the box, the margin `m` and the target `δ`. -/
theorem composite_core_u {ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hBL : ConnectingData.Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A
      LagrangeFrame.D (√6 / 2) LagrangeFrame.bL ℓL LL ρL ΦL ΨL)
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    ∃ μa > 0, ∃ σa ≥ 0, ∀ (b : LagrangeFrame.E3 × LagrangeFrame.E3) (e sL : LagrangeFrame.E3),
      ‖b.1‖ + ℓL * ρL / (√6 / 2) + m ≤ ρL → b.2 = ΦL b.1 → ‖e‖ = 1 →
      ‖sL‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL → ∀ σ μ : ℝ, σa ≤ σ → |μ| ≤ μa →
      ‖b.1 + μ • e‖ + ℓL * ρL / (√6 / 2) ≤ ρL ∧
      ‖SL ρL σ sL (b.1 + μ • e) - ΦL (b.1 + μ • e)‖
        ≤ 2 * ρL * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ) ∧
      ‖(b.1 + μ • e, SL ρL σ sL (b.1 + μ • e)) - b‖
        ≤ (1 + LL) * |μ| + 2 * ρL * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ) ∧
      (1 + LL) * |μ| + 2 * ρL * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ) ≤ δ ∧
      ‖(b.1 + μ • e, ΦL (b.1 + μ • e)) - b‖ ≤ (1 + LL) * |μ| := by
  have hL := hBL.hL
  have hβ : 0 < LagrangeFrame.bL - 2 * ℓL := by linarith [hBL.gapb]
  obtain ⟨σa, hσa, Hσ⟩ := exists_exp_small (K := 2 * ρL) hβ (half_pos hδ)
  refine ⟨min m (δ / (2 * (1 + LL))), lt_min hm (by positivity), σa, hσa,
    fun b e sL hbm hg he hsL σ μ hσ hμ => ?_⟩
  have hstrict : ‖b.1‖ + ℓL * ρL / (√6 / 2) ≤ ρL := by linarith
  have hμm : |μ| ≤ m := hμ.trans (min_le_left _ _)
  have hμδ : |μ| ≤ δ / (2 * (1 + LL)) := hμ.trans (min_le_right _ _)
  have hne : ‖μ • e‖ = |μ| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  have hκ : ‖b.1 + μ • e‖ + ℓL * ρL / (√6 / 2) ≤ ρL := by
    have h := norm_add_le b.1 (μ • e)
    rw [hne] at h
    linarith
  have hS : ‖SL ρL σ sL (b.1 + μ • e) - ΦL (b.1 + μ • e)‖
      ≤ 2 * ρL * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ) :=
    lagrange_exit hBL (le_trans hσa hσ) hsL hκ
  have hΦ := hBL.Φlip _ _ hκ hstrict
  have hk : b.1 + μ • e - b.1 = μ • e := by abel
  rw [hk, hne] at hΦ
  have hE := Hσ σ hσ
  have hμ0 := abs_nonneg μ
  have hLμ : 0 ≤ LL * |μ| := mul_nonneg hL.le hμ0
  have hρL := hBL.hρ
  have hρe : 0 ≤ 2 * ρL * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ) := by positivity
  have h1 : (1 + LL) * |μ| ≤ δ / 2 := by
    have h := mul_le_mul_of_nonneg_left hμδ (by positivity : (0 : ℝ) ≤ 1 + LL)
    have e2 : (1 + LL) * (δ / (2 * (1 + LL))) = δ / 2 := by
      field_simp
      try ring
    linarith
  refine ⟨hκ, hS, ?_, by linarith, ?_⟩
  · rw [Prod.norm_def, max_le_iff]
    constructor
    · show ‖b.1 + μ • e - b.1‖ ≤ _
      rw [hk, hne]
      linarith
    · show ‖SL ρL σ sL (b.1 + μ • e) - b.2‖ ≤ _
      rw [hg]
      have h3 := norm_sub_le_norm_sub_add_norm_sub (SL ρL σ sL (b.1 + μ • e))
        (ΦL (b.1 + μ • e)) (ΦL b.1)
      linarith
  · rw [Prod.norm_def, max_le_iff]
    constructor
    · show ‖b.1 + μ • e - b.1‖ ≤ _
      rw [hk, hne]
      linarith
    · show ‖ΦL (b.1 + μ • e) - b.2‖ ≤ _
      rw [hg]
      linarith

/-! ## The field `transversal`, uniformly -/

/-- **The field `transversal` over the window** (`PassageData.composite_transversal` with
uniform constants): there are `C ≥ 0` and `σa ≥ 0` such that for every `ε' > 0` there is
`μ₁ > 0` with, for all `θ` of the window and all admissible entrance data `sL`,
`|φ θ (zT.1 - ΨE zT.2) - μ φ θ (Λ θ (e θ))| ≤ ε' |μ| + C e^{-(bL - 2ℓL) σ}` for
`|μ| ≤ μ₁`, `σ ≥ σa`. -/
theorem transversal_uniform {ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    {ΦE : EulerFrame.E2 → EulerFrame.E4} (hB : Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE)
    (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE)
      (ρE := ρE) ΨE) :
    ∃ C ≥ 0, ∃ σa ≥ 0, ∀ ε' > 0, ∃ μ₁ > 0, ∀ θ ∈ Icc θ₀ θ₁, ∀ sL : LagrangeFrame.E3,
      ‖sL‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL → ∀ σ μ : ℝ, σa ≤ σ → |μ| ≤ μ₁ →
      |W.φ θ ((zT (W.q θ) W.τL W.τE ρL (W.e θ) sL σ μ).1 -
          ΨE (zT (W.q θ) W.τL W.τE ρL (W.e θ) sL σ μ).2) - μ * W.φ θ (W.Λ θ (W.e θ))| ≤
        ε' * |μ| + C * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ) := by
  have hBL := hB.hBL
  have hBE := hB.hBE
  obtain ⟨δ, hδ, Ct, hCt, HT⟩ := transit_unif W
  obtain ⟨m, hm, Hm⟩ := margin_L W
  obtain ⟨μa, hμa, σa, hσa, Hc⟩ := composite_core_u hBL hm hδ
  have hLE := hBE.hL
  have hρL := hBL.hρ
  refine ⟨(1 + LE) * Ct * (2 * ρL), by positivity, σa, hσa, fun ε' hε' => ?_⟩
  obtain ⟨μ₂, hμ₂, Hg⟩ := graph_transversal_uniform hB W hε'
  refine ⟨min μa μ₂, lt_min hμa hμ₂, fun θ hθ sL hsL σ μ hσ hμ => ?_⟩
  have hg : (baseL (W.q θ) W.τL).2 = ΦL (baseL (W.q θ) W.τL).1 := (W.past θ hθ).graph
  obtain ⟨-, hS, h3, h4, h5⟩ := Hc (baseL (W.q θ) W.τL) (W.e θ) sL (Hm θ hθ) hg (W.he θ hθ)
    hsL σ μ hσ (hμ.trans (min_le_left _ _))
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (baseL (W.q θ) W.τL).1 + μ • W.e θ := ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S, S = SL ρL σ sL κ := ⟨_, rfl⟩
  rw [← hκ] at hS h3 h5
  rw [← hSd] at hS h3
  have hz1 : ‖(κ, S) - baseL (W.q θ) W.τL‖ ≤ δ := by linarith
  have hz2 : ‖(κ, ΦL κ) - baseL (W.q θ) W.τL‖ ≤ δ := by
    have := abs_nonneg μ
    have : 0 ≤ 2 * ρL * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ) := by positivity
    linarith
  have hzT : zT (W.q θ) W.τL W.τE ρL (W.e θ) sL σ μ = transitMap W.τL W.τE (κ, S) := by
    rw [zT, hSd, hκ]
  rw [hzT]
  have hA := Hg θ hθ μ (hμ.trans (min_le_right _ _))
  rw [← hκ] at hA
  obtain ⟨-, -, -, hadm1, -, hT⟩ := HT θ hθ (κ, ΦL κ) (κ, S) hz2 hz1
  obtain ⟨-, -, -, hadm2, -, -⟩ := HT θ hθ (κ, S) (κ, ΦL κ) hz1 hz2
  have hzz : ‖(κ, S) - (κ, ΦL κ)‖ = ‖S - ΦL κ‖ := by
    rw [Prod.mk_sub_mk, sub_self, norm_pair_zero_left]
  rw [hzz] at hT
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = transitMap W.τL W.τE (κ, S) := ⟨_, rfl⟩
  obtain ⟨Z', hZ'⟩ : ∃ Z', Z' = transitMap W.τL W.τE (κ, ΦL κ) := ⟨_, rfl⟩
  rw [← hZ, ← hZ'] at hT
  rw [← hZ] at hadm2
  rw [← hZ'] at hadm1
  have hAD : Dmap ΦL ΨE W.τL W.τE κ = Z'.1 - ΨE Z'.2 := by rw [Dmap, hZ']
  rw [hAD] at hA
  rw [← hZ]
  have hΨ := hBE.Ψlip Z.2 Z'.2 hadm2 hadm1
  have h1 : ‖Z.1 - Z'.1‖ ≤ ‖Z - Z'‖ := norm_fst_le (Z - Z')
  have h2 : ‖Z.2 - Z'.2‖ ≤ ‖Z - Z'‖ := norm_snd_le (Z - Z')
  have hD : ‖(Z.1 - ΨE Z.2) - (Z'.1 - ΨE Z'.2)‖ ≤ (1 + LE) * (Ct * ‖S - ΦL κ‖) := by
    have e1 : (Z.1 - ΨE Z.2) - (Z'.1 - ΨE Z'.2) = (Z.1 - Z'.1) - (ΨE Z.2 - ΨE Z'.2) := by abel
    rw [e1]
    have h6 := norm_sub_le (Z.1 - Z'.1) (ΨE Z.2 - ΨE Z'.2)
    have h7 : LE * ‖Z.2 - Z'.2‖ ≤ LE * ‖Z - Z'‖ := mul_le_mul_of_nonneg_left h2 hLE.le
    have h8 : ‖Z - Z'‖ ≤ Ct * ‖S - ΦL κ‖ := hT
    nlinarith
  have hφD : |W.φ θ ((Z.1 - ΨE Z.2) - (Z'.1 - ΨE Z'.2))| ≤ (1 + LE) * (Ct * ‖S - ΦL κ‖) := by
    rw [← Real.norm_eq_abs]
    exact ((W.φ θ).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (W.hφ θ hθ)).trans hD)
  rw [map_sub] at hφD
  have hfin : (1 + LE) * (Ct * ‖S - ΦL κ‖) ≤
      (1 + LE) * Ct * (2 * ρL) * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ) := by
    have h9 := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ (1 + LE) * Ct)
    linarith
  have htri := abs_sub_le (W.φ θ (Z.1 - ΨE Z.2)) (W.φ θ (Z'.1 - ΨE Z'.2))
    (μ * W.φ θ (W.Λ θ (W.e θ)))
  linarith

end

end CollinearScattering.ParamScheme
