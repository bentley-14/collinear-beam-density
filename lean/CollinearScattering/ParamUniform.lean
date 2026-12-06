import CollinearScattering.ParamResiduals

/-!
# Uniform constants over the window for the parametric scheme

* `exists_pos_lower`, `exists_upper`: a continuous positive function on a compact set has a
  positive lower bound; a continuous function an upper bound.
* `margin_L`, `margin_E`, `bend_upper`: uniform strict admissibility margins of the base points
  `baseL (W.q θ) W.τL`, `baseE (W.q θ) W.τE`, and an upper bound of `|z*(θ)|`.
* `transit_energy_uniform`: the regularity and the energy law along the transit with one
  radius and one bound of the integral of the rate (from `transit_energy` at each `θ`).
* `inj_near_family`: `EnergyCoordinate.inj_near` with the functional allowed to vary in a
  ball; `inj_uniform`: one injectivity radius for `u ↦ (φ θ u, gam (u, s))` over the window.
* `gvec_uniform`: the energy near the entrance points at `Lminus`, with one radius and one
  two-sided bound over the compact set `Sb`.
-/

open Set Filter Topology Metric

namespace CollinearScattering.ParamScheme

open CollinearScattering CollinearScattering.Reduced CollinearScattering.ConnectingData
open CollinearScattering.PassageBVP CollinearScattering.Reduced.EulerBendingNative
open CollinearScattering.PassageData CollinearScattering.TransitDefect
open CollinearScattering.EnergyCoordinate CollinearScattering.ReducedShadow
open CollinearScattering.ChainFamily CollinearScattering.UniformCompact

noncomputable section

/-! ## Bounds on compact sets -/

lemma exists_pos_lower {α : Type*} [TopologicalSpace α] {K : Set α} (hK : IsCompact K)
    {f : α → ℝ} (hf : ContinuousOn f K) (hpos : ∀ x ∈ K, 0 < f x) :
    ∃ m > 0, ∀ x ∈ K, m ≤ f x := by
  rcases K.eq_empty_or_nonempty with h | hne
  · exact ⟨1, one_pos, fun x hx => by rw [h] at hx; exact absurd hx (notMem_empty x)⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hf
    exact ⟨f x₀, hpos x₀ hx₀, fun x hx => hmin hx⟩

lemma exists_upper {α : Type*} [TopologicalSpace α] {K : Set α} (hK : IsCompact K)
    {f : α → ℝ} (hf : ContinuousOn f K) : ∃ M, ∀ x ∈ K, f x ≤ M := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  exact ⟨C, fun x hx => (le_abs_self _).trans (hC x hx)⟩

/-- A base point moving continuously: a ball of half the radius around the moving point lies
in the ball around the limit point, eventually. -/
lemma ball_transfer {E : Type*} [SeminormedAddCommGroup E] {b : ℝ → E} {S : Set ℝ} {θ₀ : ℝ}
    (hb : ContinuousWithinAt b S θ₀) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ θ in 𝓝[S] θ₀, ∀ z, ‖z - b θ‖ ≤ δ / 2 → ‖z - b θ₀‖ < δ := by
  have hev : ∀ᶠ θ in 𝓝[S] θ₀, dist (b θ) (b θ₀) < δ / 2 :=
    Metric.tendsto_nhds.mp hb (δ / 2) (by positivity)
  filter_upwards [hev] with θ h z hz
  rw [dist_eq_norm] at h
  have e : z - b θ₀ = (z - b θ) + (b θ - b θ₀) := by abel
  rw [e]
  exact (norm_add_le _ _).trans_lt (by linarith)

variable {θ₀ θ₁ ℓL LL ρL ℓE LE ρE : ℝ} {ΦL : LagrangeFrame.E3 → LagrangeFrame.E3}
  {ΨE : EulerFrame.E4 → EulerFrame.E2}

lemma continuousOn_baseE
    (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE)
      (ρE := ρE) ΨE) :
    ContinuousOn (fun θ => baseE (W.q θ) W.τE) (Icc θ₀ θ₁) :=
  EulerFrame.frame.continuous.comp_continuousOn
    ((continuousOn_orbit_at W W.τE).sub continuousOn_const)

/-- Uniform strict admissibility of the base points at `Lminus`. -/
lemma margin_L
    (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE)
      (ρE := ρE) ΨE) :
    ∃ m > 0, ∀ θ ∈ Icc θ₀ θ₁, ‖(baseL (W.q θ) W.τL).1‖ + ℓL * ρL / (√6 / 2) + m ≤ ρL := by
  obtain ⟨m, hm, H⟩ := exists_pos_lower (f := fun θ => ρL - ‖(baseL (W.q θ) W.τL).1‖ -
    ℓL * ρL / (√6 / 2)) isCompact_Icc
    ((continuousOn_const.sub (continuous_norm.comp_continuousOn
      (continuous_fst.comp_continuousOn (continuousOn_baseL W)))).sub continuousOn_const)
    (fun θ hθ => by
      have h : ‖(baseL (W.q θ) W.τL).1‖ + ℓL * ρL / (√6 / 2) < ρL := (W.past θ hθ).strict
      linarith)
  exact ⟨m, hm, fun θ hθ => by have := H θ hθ; linarith⟩

/-- Uniform strict admissibility of the base points at `Eplus`. -/
lemma margin_E
    (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE)
      (ρE := ρE) ΨE) :
    ∃ m > 0, ∀ θ ∈ Icc θ₀ θ₁, ‖(baseE (W.q θ) W.τE).2‖ + ℓE * ρE / (vE / 4) + m ≤ ρE := by
  obtain ⟨m, hm, H⟩ := exists_pos_lower (f := fun θ => ρE - ‖(baseE (W.q θ) W.τE).2‖ -
    ℓE * ρE / (vE / 4)) isCompact_Icc
    ((continuousOn_const.sub (continuous_norm.comp_continuousOn
      (continuous_snd.comp_continuousOn (continuousOn_baseE W)))).sub continuousOn_const)
    (fun θ hθ => by
      have h : ‖(baseE (W.q θ) W.τE).2‖ + ℓE * ρE / (vE / 4) < ρE := (W.future θ hθ).strict
      linarith)
  exact ⟨m, hm, fun θ hθ => by have := H θ hθ; linarith⟩

/-- An upper bound of `|z*(θ)|`. -/
lemma bend_upper
    (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE)
      (ρE := ρE) ΨE) :
    ∃ M, ∀ θ ∈ Icc θ₀ θ₁, ‖bendP (W.q θ W.τE)‖ ≤ M :=
  exists_upper isCompact_Icc (continuousOn_norm_bend W)

/-! ## The energy along the transit -/

/-- **Regularity and the energy law along the transit**, one radius and one bound. -/
theorem transit_energy_uniform
    (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE)
      (ρE := ρE) ΨE) :
    ∃ δ > 0, ∃ C : ℝ, ∀ θ ∈ Icc θ₀ θ₁, ∀ z : LagrangeFrame.E3 × LagrangeFrame.E3,
      ‖z - baseL (W.q θ) W.τL‖ ≤ δ →
      (∀ t ∈ Icc W.τL W.τE, (State.ofVec (transitSol W.τL W.τE z t)).Regular) ∧
      Gv (transitSol W.τL W.τE z W.τE) =
        Gv (dataVec z) * Real.exp (∫ t in W.τL..W.τE, lam (transitSol W.τL W.τE z t)) ∧
      |∫ t in W.τL..W.τE, lam (transitSol W.τL W.τE z t)| ≤ C := by
  refine uniform_of_local isCompact_Icc
    (fun δ C θ => ∀ z : LagrangeFrame.E3 × LagrangeFrame.E3,
      ‖z - baseL (W.q θ) W.τL‖ ≤ δ →
      (∀ t ∈ Icc W.τL W.τE, (State.ofVec (transitSol W.τL W.τE z t)).Regular) ∧
      Gv (transitSol W.τL W.τE z W.τE) =
        Gv (dataVec z) * Real.exp (∫ t in W.τL..W.τE, lam (transitSol W.τL W.τE z t)) ∧
      |∫ t in W.τL..W.τE, lam (transitSol W.τL W.τE z t)| ≤ C) ?_ ?_
  · intro δ δ' C C' θ _ hδ hC H z hz
    obtain ⟨h1, h2, h3⟩ := H z (hz.trans hδ)
    exact ⟨h1, h2, h3.trans hC⟩
  · intro θ hθ
    obtain ⟨-, δ₃, hδ₃, C3, hC3, HT3⟩ := transit_energy (W.conn θ hθ).sol W.hτ
    refine ⟨δ₃ / 2, by positivity, |∫ t in W.τL..W.τE, lam (W.q θ t).toVec| + C3 * δ₃, ?_⟩
    filter_upwards [ball_transfer (continuousOn_baseL W θ hθ) hδ₃] with θ' h' z hz
    have hz' := (h' z hz).le
    obtain ⟨hreg, hG, hI, -⟩ := HT3 z hz'
    refine ⟨hreg, hG, ?_⟩
    have h1 := mul_le_mul_of_nonneg_left hz' hC3
    have h2 := abs_sub_abs_le_abs_sub (∫ t in W.τL..W.τE, lam (transitSol W.τL W.τE z t))
      (∫ t in W.τL..W.τE, lam (W.q θ t).toVec)
    linarith

/-! ## Injectivity at the entrance of `Eplus` -/

theorem inj_near_family {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X × Y → ℝ} {z₀ : X × Y}
    (hd : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ f z) (hc : ContinuousAt (fderiv ℝ f) z₀)
    (φ : X →L[ℝ] ℝ) (hφ : ∀ v, φ v = 0 → fderiv ℝ f z₀ (v, 0) = 0 → v = 0) :
    ∃ r > 0, ∃ η > 0, ∀ φ' : X →L[ℝ] ℝ, ‖φ' - φ‖ ≤ η →
      ∀ s : Y, ‖s - z₀.2‖ < r → ∀ u u' : X, ‖u - z₀.1‖ < r → ‖u' - z₀.1‖ < r →
      φ' u = φ' u' → f (u, s) = f (u', s) → u = u' := by
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : X →L[ℝ] ℝ, L₀ = (fderiv ℝ f z₀).comp (ContinuousLinearMap.inl ℝ X Y) :=
    ⟨_, rfl⟩
  have hL₀v : ∀ v, L₀ v = fderiv ℝ f z₀ (v, 0) := fun v => by rw [hL₀]; rfl
  obtain ⟨T, hT⟩ : ∃ T : X →L[ℝ] ℝ × ℝ, T = φ.prod L₀ := ⟨_, rfl⟩
  have hTv : ∀ v, T v = (φ v, L₀ v) := fun v => by rw [hT]; rfl
  have hker : LinearMap.ker (T : X →ₗ[ℝ] ℝ × ℝ) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hv' : T v = 0 := hv
    rw [hTv, Prod.mk_eq_zero] at hv'
    exact hφ v hv'.1 (by rw [← hL₀v]; exact hv'.2)
  obtain ⟨K, hK, hA⟩ := LinearMap.exists_antilipschitzWith _ hker
  have hb : ∀ v, ‖v‖ ≤ K * ‖T v‖ := fun v => ContinuousLinearMap.bound_of_antilipschitz T hA v
  have hKr : (0 : ℝ) < K := NNReal.coe_pos.mpr hK
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1 / (4 * K) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hKε : (K : ℝ) * ε = 1 / 4 := by rw [hεdef]; field_simp; try ring
  obtain ⟨δ₁, hδ₁, H1⟩ := Metric.continuousAt_iff.mp hc ε hε
  obtain ⟨δ₂, hδ₂, H2⟩ := Metric.eventually_nhds_iff.mp hd
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ε, hε, fun φ' hφ' s hs u u' hu hu' hφu hfu => ?_⟩
  have hball : ∀ v ∈ Metric.ball z₀.1 (min δ₁ δ₂), dist (v, s) z₀ < min δ₁ δ₂ := by
    intro v hv
    rw [Prod.dist_eq]
    exact max_lt hv (by rw [dist_eq_norm]; exact hs)
  have hderiv : ∀ v ∈ Metric.ball z₀.1 (min δ₁ δ₂), HasFDerivWithinAt (fun v => f (v, s))
      ((fderiv ℝ f (v, s)).comp (ContinuousLinearMap.inl ℝ X Y)) (Metric.ball z₀.1 (min δ₁ δ₂)) v :=
    fun v hv => ((H2 (lt_of_lt_of_le (hball v hv) (min_le_right _ _))).hasFDerivAt.comp v
      (hasFDerivAt_prodMk_left v s)).hasFDerivWithinAt
  have hinl : ‖ContinuousLinearMap.inl ℝ X Y‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
    rw [ContinuousLinearMap.inl_apply, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg x),
      one_mul]
  have hbound : ∀ v ∈ Metric.ball z₀.1 (min δ₁ δ₂),
      ‖(fderiv ℝ f (v, s)).comp (ContinuousLinearMap.inl ℝ X Y) - L₀‖ ≤ ε := by
    intro v hv
    have h1 := H1 (lt_of_lt_of_le (hball v hv) (min_le_left _ _))
    rw [dist_eq_norm] at h1
    rw [hL₀, ← ContinuousLinearMap.sub_comp]
    calc ‖(fderiv ℝ f (v, s) - fderiv ℝ f z₀).comp (ContinuousLinearMap.inl ℝ X Y)‖
        ≤ ‖fderiv ℝ f (v, s) - fderiv ℝ f z₀‖ * ‖ContinuousLinearMap.inl ℝ X Y‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ε * 1 := mul_le_mul h1.le hinl (norm_nonneg _) hε.le
      _ = ε := mul_one ε
  have hmv : ‖f (u', s) - f (u, s) - L₀ (u' - u)‖ ≤ ε * ‖u' - u‖ :=
    (convex_ball z₀.1 (min δ₁ δ₂)).norm_image_sub_le_of_norm_hasFDerivWithin_le' hderiv hbound
      (mem_ball_iff_norm.mpr hu) (mem_ball_iff_norm.mpr hu')
  rw [hfu, sub_self, zero_sub, norm_neg] at hmv
  have hφd : |φ (u' - u)| ≤ ε * ‖u' - u‖ := by
    have e : φ (u' - u) = -((φ' - φ) (u' - u)) := by
      rw [ContinuousLinearMap.sub_apply, map_sub, map_sub, hφu]; ring
    rw [e, abs_neg, ← Real.norm_eq_abs]
    exact ((φ' - φ).le_opNorm _).trans (mul_le_mul_of_nonneg_right hφ' (norm_nonneg _))
  have hTn : ‖T (u' - u)‖ ≤ ε * ‖u' - u‖ := by
    rw [hTv, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
    exact ⟨hφd, hmv⟩
  have h1 := hb (u' - u)
  have h2 : ‖u' - u‖ ≤ ‖u' - u‖ / 4 := by
    calc ‖u' - u‖ ≤ K * ‖T (u' - u)‖ := h1
      _ ≤ K * (ε * ‖u' - u‖) := mul_le_mul_of_nonneg_left hTn hKr.le
      _ = (K * ε) * ‖u' - u‖ := by ring
      _ = ‖u' - u‖ / 4 := by rw [hKε]; ring
  have h3 : ‖u' - u‖ = 0 := by linarith [norm_nonneg (u' - u)]
  rw [norm_eq_zero, sub_eq_zero] at h3
  exact h3.symm


/-- **One injectivity radius over the window** for `u ↦ (φ θ u, gam (u, s))` near the base
point `baseE (W.q θ) W.τE`. -/
theorem inj_uniform {ΨL : LagrangeFrame.E3 → LagrangeFrame.E3} {ΦE : EulerFrame.E2 → EulerFrame.E4}
    (hB : Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE)
    (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE)
      (ρE := ρE) ΨE) :
    ∃ r > 0, ∀ θ ∈ Icc θ₀ θ₁, ∀ (s : EulerFrame.E4) (u u' : EulerFrame.E2),
      ‖s - (baseE (W.q θ) W.τE).2‖ < r → ‖u - (baseE (W.q θ) W.τE).1‖ < r →
      ‖u' - (baseE (W.q θ) W.τE).1‖ < r → W.φ θ u = W.φ θ u' → gam (u, s) = gam (u', s) →
      u = u' := by
  suffices hU : ∃ r > 0, ∃ _C : ℝ, ∀ θ ∈ Icc θ₀ θ₁, ∀ (s : EulerFrame.E4) (u u' : EulerFrame.E2),
      ‖s - (baseE (W.q θ) W.τE).2‖ < r → ‖u - (baseE (W.q θ) W.τE).1‖ < r →
      ‖u' - (baseE (W.q θ) W.τE).1‖ < r → W.φ θ u = W.φ θ u' → gam (u, s) = gam (u', s) →
      u = u' by
    obtain ⟨r, hr, -, H⟩ := hU
    exact ⟨r, hr, H⟩
  refine uniform_of_local isCompact_Icc (fun r _ θ => ∀ (s : EulerFrame.E4) (u u' : EulerFrame.E2),
      ‖s - (baseE (W.q θ) W.τE).2‖ < r → ‖u - (baseE (W.q θ) W.τE).1‖ < r →
      ‖u' - (baseE (W.q θ) W.τE).1‖ < r → W.φ θ u = W.φ θ u' → gam (u, s) = gam (u', s) →
      u = u') ?_ ?_
  · intro r r' C C' θ _ hr _ H s u u' hs hu hu'
    exact H s u u' (hs.trans_le hr) (hu.trans_le hr) (hu'.trans_le hr)
  · intro θ hθ
    have hq := W.conn θ hθ
    have hF := W.future θ hθ
    obtain ⟨zE, hzE⟩ : ∃ z, z = baseE (W.q θ) W.τE := ⟨_, rfl⟩
    have hpt : Eplus.toVec + EulerFrame.frame.symm zE = (W.q θ W.τE).toVec := by
      rw [hzE, baseE, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]
    have hregE : (State.ofVec (Eplus.toVec + EulerFrame.frame.symm zE)).Regular := by
      rw [hpt]; exact hq.sol.reg W.τE
    have hd : ∀ᶠ z in 𝓝 zE, DifferentiableAt ℝ gam z := by
      have hev := eventually_regular hregE
      have hct : ContinuousAt (fun z : EulerFrame.E2 × EulerFrame.E4 =>
          Eplus.toVec + EulerFrame.frame.symm z) zE :=
        (continuous_const.add EulerFrame.frame.symm.continuous).continuousAt
      exact (hct.eventually hev).mono fun z hz => (contDiffAt_gam hz).differentiableAt (by norm_num)
    have hcd : ContinuousAt (fderiv ℝ gam) zE :=
      ((contDiffAt_gam hregE).fderiv_right (m := 1) (by norm_num)).continuousAt
    have hzmem : zE ∈ Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE := by
      have h := hF.orbit.mem 0 (le_refl 0)
      simp only [zero_add, Prod.mk.eta] at h
      rw [hzE]; exact h
    have hann : (fderiv ℝ gam zE).comp (ContinuousLinearMap.inl ℝ EulerFrame.E2 EulerFrame.E4)
        (W.Λ θ (W.e θ)) = 0 := by
      have h := dgam_defect hq hB.hBE hB.regE hB.cE hF (W.hWv θ hθ (W.e θ)) (W.hpast θ hθ (W.e θ))
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, W.hΛ θ hθ, hzE]
      exact h
    have hℓ0 : (fderiv ℝ gam zE).comp (ContinuousLinearMap.inl ℝ EulerFrame.E2 EulerFrame.E4) ≠ 0 := by
      intro h
      have h1 : ((fderiv ℝ gam zE).comp (ContinuousLinearMap.inl ℝ EulerFrame.E2 EulerFrame.E4))
          (EuclideanSpace.single 0 1) = fderiv ℝ gam zE (EuclideanSpace.single 0 1, 0) := rfl
      rw [h, ContinuousLinearMap.zero_apply] at h1
      linarith [hB.dE zE hzmem, vE_pos]
    have hφw : W.φ θ (W.Λ θ (W.e θ)) ≠ 0 := fun h => by
      have h1 := W.rank_lower θ hθ
      rw [h, abs_zero] at h1
      linarith [W.cφ_pos]
    have hjoint := joint_inj_of_kernel finrank_euclideanSpace_fin (W.φ θ)
      ((fderiv ℝ gam zE).comp (ContinuousLinearMap.inl ℝ EulerFrame.E2 EulerFrame.E4)) hφw hann hℓ0
    obtain ⟨r, hr, η, hη, H⟩ := inj_near_family hd hcd (W.φ θ) (fun v h1 h2 => hjoint v h1 h2)
    refine ⟨r / 2, by positivity, 0, ?_⟩
    have hφc : ContinuousWithinAt W.φ (Icc θ₀ θ₁) θ :=
      (continuousOn_clm_apply.mpr W.φ_cont) θ hθ
    have hev : ∀ᶠ θ' in 𝓝[Icc θ₀ θ₁] θ, dist (W.φ θ') (W.φ θ) < η :=
      Metric.tendsto_nhds.mp hφc η hη
    have hev2 : ∀ᶠ θ' in 𝓝[Icc θ₀ θ₁] θ,
        dist (baseE (W.q θ') W.τE) (baseE (W.q θ) W.τE) < r / 2 :=
      Metric.tendsto_nhds.mp (continuousOn_baseE W θ hθ) (r / 2) (by positivity)
    filter_upwards [hev, hev2] with θ' h1 h2 s u u' hs hu hu' hφu hg
    rw [dist_eq_norm] at h1 h2
    have h21 : ‖(baseE (W.q θ') W.τE).1 - zE.1‖ < r / 2 := by
      rw [hzE]; exact (norm_fst_le _).trans_lt h2
    have h22 : ‖(baseE (W.q θ') W.τE).2 - zE.2‖ < r / 2 := by
      rw [hzE]; exact (norm_snd_le _).trans_lt h2
    have tri : ∀ {X : Type} [SeminormedAddCommGroup X] (a b c : X), ‖a - b‖ < r / 2 →
        ‖b - c‖ < r / 2 → ‖a - c‖ < r := fun a b c h h' => by
      have e : a - c = (a - b) + (b - c) := by abel
      rw [e]; exact (norm_add_le _ _).trans_lt (by linarith)
    exact H (W.φ θ') h1.le s (tri _ _ _ hs h22) u u' (tri _ _ _ hu h21) (tri _ _ _ hu' h21) hφu hg

/-! ## The energy at the entrance of `Lminus` -/

/-- The entrance point at `Lminus` with stable coordinate `sL s`. -/
abbrev ptL (ΨL : LagrangeFrame.E3 → LagrangeFrame.E3) {P : Type*} (sL : P → LagrangeFrame.E3)
    (s : P) : Fin 6 → ℝ :=
  Lminus.toVec + LagrangeFrame.frame.symm (ΨL (sL s), sL s)

/-- **The energy near the entrance points at `Lminus`**, one radius and one two-sided bound
over the compact set `Sb`. -/
theorem gvec_uniform {ΨL : LagrangeFrame.E3 → LagrangeFrame.E3} {ΦE : EulerFrame.E2 → EulerFrame.E4}
    (hB : Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE) {P : Type*} [TopologicalSpace P] {Sb : Set P}
    (hSb : IsCompact Sb) {sL : P → LagrangeFrame.E3} (hsLc : ContinuousOn sL Sb)
    (hsL : ∀ s ∈ Sb, ‖sL s‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL)
    (hG : ∀ s ∈ Sb, 0 < Gvec (ptL ΨL sL s)) :
    ∃ δ > 0, ∃ C : ℝ, ∀ s ∈ Sb, 0 < C ∧
      ∀ x, ‖x - ptL ΨL sL s‖ ≤ δ → C⁻¹ ≤ Gvec x ∧ Gvec x ≤ C := by
  have hBL := hB.hBL
  have hΨc : ContinuousOn ΨL {y | ‖y‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL} :=
    continuousOn_of_lip hBL.hL.le fun x hx y hy => hBL.Ψlip x y hx hy
  have hptc : ContinuousOn (ptL ΨL sL) Sb :=
    continuousOn_const.add (LagrangeFrame.frame.symm.continuous.comp_continuousOn
      ((hΨc.comp hsLc hsL).prodMk hsLc))
  refine uniform_of_local hSb
    (fun δ C s => 0 < C ∧ ∀ x, ‖x - ptL ΨL sL s‖ ≤ δ → C⁻¹ ≤ Gvec x ∧ Gvec x ≤ C) ?_ ?_
  · intro δ δ' C C' s _ hδ hC ⟨hC0, H⟩
    refine ⟨hC0.trans_le hC, fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := H x (hx.trans hδ)
    exact ⟨(inv_anti₀ hC0 hC).trans h1, h2.trans hC⟩
  · intro s hs
    have hρL := hBL.hρ
    have hbL0 : 0 < LagrangeFrame.bL := by linarith [hBL.gapb, hBL.hℓ]
    have hℓLρ : 0 ≤ ℓL * ρL / LagrangeFrame.bL :=
      div_nonneg (mul_nonneg hBL.hℓ.le hρL.le) hbL0.le
    have hsLρ : ‖sL s‖ ≤ ρL := by linarith [hsL s hs]
    have h0adm : ‖(0 : LagrangeFrame.E3)‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL := by
      rw [norm_zero]; linarith [norm_nonneg (sL s), hsL s hs]
    have hΨsL : ‖ΨL (sL s)‖ ≤ ‖sL s‖ := by
      have h := hBL.Ψlip (sL s) 0 (hsL s hs) h0adm
      rw [hBL.Ψzero, sub_zero, sub_zero] at h
      nlinarith [norm_nonneg (sL s), hB.LL1]
    have hp0mem : (ΨL (sL s), sL s) ∈ closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL := by
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
      exact ⟨hΨsL.trans hsLρ, hsLρ⟩
    obtain ⟨G0, hG0⟩ : ∃ G0, G0 = Gvec (ptL ΨL sL s) := ⟨_, rfl⟩
    have hG0pos : 0 < G0 := by rw [hG0]; exact hG s hs
    have hGc : ContinuousAt Gvec (ptL ΨL sL s) := (contDiffAt_Gvec (hB.regL _ hp0mem)).continuousAt
    obtain ⟨δG, hδG, HδG⟩ := Metric.continuousAt_iff.mp hGc (G0 / 2) (by linarith)
    refine ⟨δG / 2, by positivity, max (2 / G0) (3 * G0 / 2), ?_⟩
    have hev : ∀ᶠ s' in 𝓝[Sb] s, dist (ptL ΨL sL s') (ptL ΨL sL s) < δG / 2 :=
      Metric.tendsto_nhds.mp (hptc s hs) (δG / 2) (by positivity)
    filter_upwards [hev] with s' h'
    have hC0 : 0 < max (2 / G0) (3 * G0 / 2) := lt_max_of_lt_left (by positivity)
    refine ⟨hC0, fun x hx => ?_⟩
    rw [dist_eq_norm] at h'
    have hd : dist x (ptL ΨL sL s) < δG := by
      rw [dist_eq_norm]
      have e : x - ptL ΨL sL s = (x - ptL ΨL sL s') + (ptL ΨL sL s' - ptL ΨL sL s) := by abel
      rw [e]; exact (norm_add_le _ _).trans_lt (by linarith)
    have h1 := HδG hd
    rw [Real.dist_eq, ← hG0] at h1
    have h2 := abs_lt.mp h1
    constructor
    · have h3 : (max (2 / G0) (3 * G0 / 2))⁻¹ ≤ (2 / G0)⁻¹ :=
        inv_anti₀ (by positivity) (le_max_left _ _)
      rw [inv_div] at h3
      linarith
    · exact (show Gvec x ≤ 3 * G0 / 2 by linarith).trans (le_max_right _ _)

end

end CollinearScattering.ParamScheme
