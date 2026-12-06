import CollinearScattering.LCVariational
import CollinearScattering.HndLCSmooth

/-!
# Pointwise form of the chart identity off the energy level

From `ChartIdentities.chartIdentityX_pair23` (along curves) we get the pointwise identity
`D(fromLC pair23)(z) (fieldLCx z) = thetaLC z • fieldVec (fromLC pair23 z)` on `UL`, its germ form,
and the facts on `fieldLCx` used to differentiate it: differentiability on `UL`, and on the level
`G_R = 0` the equalities `fieldLCx = fieldLC` and `D fieldLCx η = D fieldLC η` for `η` tangent to
the level.
-/

open Filter Topology Complex

namespace CollinearScattering.HndLCPoint

open CollinearScattering.Reduced CollinearScattering.CertificateChart
  CollinearScattering.ChartIdentities CollinearScattering.EndToEndContinuity
  CollinearScattering.HndLCSmooth

/-- **The chart identity at a point**, from `chartIdentityX_pair23` along the straight line
`t ↦ z + t • fieldLCx z` and the chain rule. -/
theorem fderiv_fromLC_fieldLCx {z : Fin 6 → ℝ} (hz : z ∈ UL) :
    fderiv ℝ (fromLC pair23) z (fieldLCx z) = thetaLC z • fieldVec (fromLC pair23 z) := by
  obtain ⟨hLp, hLm, hxi, hE⟩ := hz
  set v := fieldLCx z
  have hl : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hci := chartIdentityX_pair23 (fun t : ℝ => z + t • v) 0
    (by simp only [zero_smul, add_zero]; exact hl) (by simp only [zero_smul, add_zero]; exact hxi)
    (by simp only [zero_smul, add_zero]; exact hE) (by simp only [zero_smul, add_zero]; exact hLp)
    (by simp only [zero_smul, add_zero]; exact hLm)
  simp only [zero_smul, add_zero] at hci
  have hF : HasFDerivAt (fromLC pair23) (fderiv ℝ (fromLC pair23) z) (z + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact ((contDiffAt_fromLC pair23 hxi hE).differentiableAt (by norm_num)).hasFDerivAt
  have hc : HasDerivAt (fun t : ℝ => fromLC pair23 (z + t • v))
      (fderiv ℝ (fromLC pair23) z v) 0 := by
    have h := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hF hl
    exact h
  exact hc.unique hci

/-- **The chart identity as an equality of germs** at every point of the open set `UL`. -/
theorem eventually_chart {y : Fin 6 → ℝ} (hy : y ∈ UL) :
    (fun z => fderiv ℝ (fromLC pair23) z (fieldLCx z)) =ᶠ[𝓝 y]
      fun z => thetaLC z • fieldVec (fromLC pair23 z) := by
  filter_upwards [EndToEndContinuity.isOpen_UL.mem_nhds hy] with z hz using fderiv_fromLC_fieldLCx hz

/-- The real-linear map `w ↦ vecC 0 w 0`. -/
noncomputable def midCLM : ℂ →L[ℝ] (Fin 6 → ℝ) :=
  ContinuousLinearMap.pi ![0, 0, reCLM, imCLM, 0, 0]

lemma midCLM_apply (w : ℂ) : midCLM w = vecC 0 w 0 := by
  ext i; fin_cases i <;> simp [midCLM, vecC]

/-- The correction `G_R / conj ξ` as a real multiple of `(conj ξ)⁻¹`. -/
noncomputable def corr (y : Fin 6 → ℝ) : ℂ := GLC y • ((starRingEnd ℂ) (xi y))⁻¹

lemma fieldLCx_eq_add : fieldLCx = fun y => fieldLC y + midCLM (corr y) := by
  funext y
  rw [midCLM_apply, corr, Complex.real_smul, ← div_eq_mul_inv]
  rfl

lemma hasFDerivAt_corr {y : Fin 6 → ℝ} (hy : y ∈ UL) :
    HasFDerivAt corr (GLC y • fderiv ℝ (fun y => ((starRingEnd ℂ) (xi y))⁻¹) y
      + (fderiv ℝ GLC y).smulRight (((starRingEnd ℂ) (xi y))⁻¹)) y := by
  obtain ⟨hLp, hLm, hxi, _⟩ := hy
  have hc : (starRingEnd ℂ) (xi y) ≠ 0 := by simpa using hxi
  have hw : DifferentiableAt ℝ (fun y => ((starRingEnd ℂ) (xi y))⁻¹) y :=
    ((contDiff2_conj.contDiffAt.comp y contDiff2_xi.contDiffAt).inv hc).differentiableAt
      (by norm_num)
  have hG : DifferentiableAt ℝ GLC y := (contDiffAt_GLC hLp hLm).differentiableAt (by norm_num)
  exact hG.hasFDerivAt.smul hw.hasFDerivAt

/-- **`fieldLCx` is differentiable on `UL`.** -/
theorem differentiableAt_fieldLCx {y : Fin 6 → ℝ} (hy : y ∈ UL) :
    DifferentiableAt ℝ fieldLCx y := by
  rw [fieldLCx_eq_add]
  exact ((contDiffAt_fieldLC hy.1 hy.2.1).differentiableAt (by norm_num)).add
    (midCLM.differentiableAt.comp y (hasFDerivAt_corr hy).differentiableAt)

/-- **On the level `G_R = 0`, `fieldLCx = fieldLC`.** -/
theorem fieldLCx_eq {y : Fin 6 → ℝ} (hG : GLC y = 0) : fieldLCx y = fieldLC y := by
  have h := congrFun fieldLCx_eq_add y
  simp only [corr, hG, zero_smul, map_zero, add_zero] at h
  exact h

/-- **On the level `G_R = 0`, along directions tangent to the level, `D fieldLCx = D fieldLC`.** -/
theorem fderiv_fieldLCx_eq {y : Fin 6 → ℝ} (hy : y ∈ UL) (hG : GLC y = 0) {η : Fin 6 → ℝ}
    (hη : fderiv ℝ GLC y η = 0) : fderiv ℝ fieldLCx y η = fderiv ℝ fieldLC y η := by
  have hf : HasFDerivAt fieldLC (fderiv ℝ fieldLC y) y :=
    ((contDiffAt_fieldLC hy.1 hy.2.1).differentiableAt (by norm_num)).hasFDerivAt
  have hm := midCLM.hasFDerivAt.comp y (hasFDerivAt_corr hy)
  have hs : HasFDerivAt (fun y => fieldLC y + midCLM (corr y)) _ y := hf.add hm
  rw [fieldLCx_eq_add, hs.fderiv]
  simp [hG, hη]

end CollinearScattering.HndLCPoint
