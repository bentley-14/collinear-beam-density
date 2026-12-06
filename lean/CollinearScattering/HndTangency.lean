import CollinearScattering.ChartIdentities
import CollinearScattering.EnergyTangency

/-!
# Tangency to the energy level in the regularized chart

A. `GLC` is a pointwise first integral of `fieldLC` (`fderiv_GLC_fieldLC`), so `DGLC · η` is
constant along a solution of the variational equation (`hasDerivAt_dGLC_variation`,
`dGLC_variation_eq_zero`).

B. At a point of the level `GLC = 0`, a vector is tangent to the level iff its image under the
chart map is tangent to the level `Gvec = 0` (`fderiv_GLC_eq`, `fderiv_GLC_eq_zero_iff`).
-/

namespace CollinearScattering.HndTangency

open Set Filter Topology Complex
open CollinearScattering.Reduced CollinearScattering.CertificateChart

lemma xi_eq_fun : xi = fun y : Fin 6 → ℝ => ((y 0 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * I := by
  funext y
  apply Complex.ext <;> simp [xi]

lemma contDiff_xi' : ContDiff ℝ 2 xi := by
  rw [xi_eq_fun]
  exact (ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 0)).add
    ((ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 1)).mul contDiff_const)

lemma continuous_xi' : Continuous xi := contDiff_xi'.continuous

lemma continuous_Lp' : Continuous Lp := by
  unfold Lp; exact continuous_const.add (continuous_const.mul (continuous_xi'.pow 2))

lemma continuous_Lm' : Continuous Lm := by
  unfold Lm; exact continuous_const.sub (continuous_const.mul (continuous_xi'.pow 2))

lemma continuous_E1 (c : PairMatrix) : Continuous (E1 c) := by
  unfold E1; exact (continuous_const.mul (continuous_xi'.pow 2)).add continuous_const

lemma differentiableAt_normSq_comp {f : (Fin 6 → ℝ) → ℂ} {y : Fin 6 → ℝ}
    (hf : DifferentiableAt ℝ f y) : DifferentiableAt ℝ (fun z => normSq (f z)) y := by
  have hr : DifferentiableAt ℝ (fun z => (f z).re) y := reCLM.differentiableAt.comp y hf
  have hi : DifferentiableAt ℝ (fun z => (f z).im) y := imCLM.differentiableAt.comp y hf
  simp only [Complex.normSq_apply]
  exact (hr.mul hr).add (hi.mul hi)

/-! ### A. The first integral and its variational form -/

/-- **Pointwise first integral.** `DGLC(z) · fieldLC z = 0` away from `L± = 0`. -/
theorem fderiv_GLC_fieldLC {z : Fin 6 → ℝ} (hd : DifferentiableAt ℝ GLC z) (hLp : Lp z ≠ 0)
    (hLm : Lm z ≠ 0) : fderiv ℝ GLC z (fieldLC z) = 0 := by
  set γ : ℝ → Fin 6 → ℝ := fun t => z + t • fieldLC z with hγ
  have hγ0 : γ 0 = z := by simp [γ]
  have hγd : HasDerivAt γ (fieldLC (γ 0)) 0 := by
    rw [hγ0]
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (fieldLC z)).const_add z
    simp only [id, one_smul] at h
    exact h
  have h1 := ChartIdentities.firstIntegralGLC γ 0 hγd (by rw [hγ0]; exact hLp)
    (by rw [hγ0]; exact hLm)
  have h2 : HasDerivAt (fun t => GLC (γ t)) (fderiv ℝ GLC z (fieldLC z)) 0 := by
    have hd' : HasFDerivAt GLC (fderiv ℝ GLC (γ 0)) (γ 0) := by rw [hγ0]; exact hd.hasFDerivAt
    have := hd'.comp_hasDerivAt (0 : ℝ) hγd
    rw [hγ0] at this
    exact this
  exact h2.unique h1

lemma eventually_ULC {z : Fin 6 → ℝ} (hLp : Lp z ≠ 0) (hLm : Lm z ≠ 0) :
    ∀ᶠ w in 𝓝 z, Lp w ≠ 0 ∧ Lm w ≠ 0 :=
  (continuous_Lp'.continuousAt.eventually_ne hLp).and
    (continuous_Lm'.continuousAt.eventually_ne hLm)

/-- **The variational form of the first integral.** Along a solution `y` of `fieldLC` and a
solution `η` of its variational equation, `DGLC(y) · η` has derivative zero. -/
theorem hasDerivAt_dGLC_variation {y η : ℝ → Fin 6 → ℝ} {s : ℝ}
    (hG : ContDiffAt ℝ 2 GLC (y s)) (hF : DifferentiableAt ℝ fieldLC (y s))
    (hLp : Lp (y s) ≠ 0) (hLm : Lm (y s) ≠ 0)
    (hy : HasDerivAt y (fieldLC (y s)) s)
    (hη : HasDerivAt η (fderiv ℝ fieldLC (y s) (η s)) s) :
    HasDerivAt (fun r => fderiv ℝ GLC (y r) (η r)) 0 s := by
  have hev := (eventually_ULC hLp hLm).and (hG.eventually (by simp))
  have hG1 : ∀ᶠ w in 𝓝 (y s), HasFDerivAt GLC (fderiv ℝ GLC w) w :=
    hev.mono fun w hw => (hw.2.differentiableAt (by norm_num)).hasFDerivAt
  have hD2 : HasFDerivAt (fderiv ℝ GLC) (fderiv ℝ (fderiv ℝ GLC) (y s)) (y s) :=
    ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hsym := second_derivative_symmetric_of_eventually_of_real hG1 hD2
  have hFd : HasFDerivAt fieldLC (fderiv ℝ fieldLC (y s)) (y s) := hF.hasFDerivAt
  have hid : (fun w => fderiv ℝ GLC w (fieldLC w)) =ᶠ[𝓝 (y s)] fun _ => 0 :=
    hev.mono fun w hw =>
      fderiv_GLC_fieldLC (hw.2.differentiableAt (by norm_num)) hw.1.1 hw.1.2
  have h0 : HasFDerivAt (fun w => fderiv ℝ GLC w (fieldLC w))
      (0 : (Fin 6 → ℝ) →L[ℝ] ℝ) (y s) :=
    (hasFDerivAt_const (0 : ℝ) (y s)).congr_of_eventuallyEq hid
  have h1 := hD2.clm_apply hFd
  have huniq := h1.unique h0
  have hval := congrArg (fun L : (Fin 6 → ℝ) →L[ℝ] ℝ => L (η s)) huniq
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply] at hval
  have h2 := (hD2.comp_hasDerivAt s hy).clm_apply hη
  have h3 : (fderiv ℝ (fderiv ℝ GLC) (y s) (fieldLC (y s))) (η s)
      = (fderiv ℝ (fderiv ℝ GLC) (y s) (η s)) (fieldLC (y s)) := hsym _ _
  have h4 : (fderiv ℝ (fderiv ℝ GLC) (y s) (fieldLC (y s))) (η s)
      + (fderiv ℝ GLC (y s)) (fderiv ℝ fieldLC (y s) (η s)) = 0 := by
    rw [h3]
    linarith
  rw [← h4]
  exact h2

/-- **Tangency is preserved along the variational flow.** -/
theorem dGLC_variation_eq_zero {y η : ℝ → Fin 6 → ℝ} {T : ℝ}
    (hG : ∀ s ∈ Icc 0 T, ContDiffAt ℝ 2 GLC (y s))
    (hF : ∀ s ∈ Icc 0 T, DifferentiableAt ℝ fieldLC (y s))
    (hLp : ∀ s ∈ Icc 0 T, Lp (y s) ≠ 0) (hLm : ∀ s ∈ Icc 0 T, Lm (y s) ≠ 0)
    (hy : ∀ s ∈ Icc 0 T, HasDerivAt y (fieldLC (y s)) s)
    (hη : ∀ s ∈ Icc 0 T, HasDerivAt η (fderiv ℝ fieldLC (y s) (η s)) s)
    (h0 : fderiv ℝ GLC (y 0) (η 0) = 0) :
    ∀ s ∈ Icc 0 T, fderiv ℝ GLC (y s) (η s) = 0 := by
  have hd : ∀ s ∈ Icc 0 T, HasDerivAt (fun r => fderiv ℝ GLC (y r) (η r)) 0 s := fun s hs =>
    hasDerivAt_dGLC_variation (hG s hs) (hF s hs) (hLp s hs) (hLm s hs) (hy s hs) (hη s hs)
  have hc := constant_of_has_deriv_right_zero (f := fun r => fderiv ℝ GLC (y r) (η r))
    (a := 0) (b := T) (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
  intro s hs
  rw [hc s hs]
  exact h0

/-! ### B. Tangency through the chart map at a point of the level -/

lemma differentiableAt_xi (y : Fin 6 → ℝ) : DifferentiableAt ℝ xi y :=
  contDiff_xi'.differentiable (by norm_num) y

lemma differentiableAt_chart_a (y : Fin 6 → ℝ) :
    DifferentiableAt ℝ (fun z => normSq (E1 pair23 z) * normSq (xi z)) y := by
  have hE : DifferentiableAt ℝ (E1 pair23) y := by
    unfold E1
    exact ((differentiableAt_const _).mul ((differentiableAt_xi y).pow 2)).add
      (differentiableAt_const _)
  exact (differentiableAt_normSq_comp hE).mul (differentiableAt_normSq_comp (differentiableAt_xi y))

lemma differentiableAt_chart_b (y : Fin 6 → ℝ) :
    DifferentiableAt ℝ (fun z => 2 * mPrime z ^ 2) y := by
  have hq : DifferentiableAt ℝ (fun z => 1 + normSq (xi z) ^ 2) y :=
    (differentiableAt_const _).add ((differentiableAt_normSq_comp (differentiableAt_xi y)).pow 2)
  have hm : DifferentiableAt ℝ mPrime y := by
    unfold mPrime
    exact hq.rpow_const (Or.inl (by positivity))
  exact (hm.pow 2).const_mul 2

lemma mPrime_pos (y : Fin 6 → ℝ) : 0 < mPrime y := by
  unfold mPrime; positivity

/-- **The derivative of `GLC` through the chart.** At a point of the level `GLC = 0` (away from
`ξ = 0`, `E1 = 0`, `L+ = 0`), `DGLC · η` is a positive multiple of `DGvec · (DfromLC · η)`. -/
theorem fderiv_GLC_eq {y η : Fin 6 → ℝ} (hxi : xi y ≠ 0) (hE : E1 pair23 y ≠ 0)
    (hLp : Lp y ≠ 0)
    (hC : DifferentiableAt ℝ (fromLC pair23) y)
    (hGv : DifferentiableAt ℝ Reduced.Gvec (fromLC pair23 y))
    (hG : DifferentiableAt ℝ GLC y) (h0 : GLC y = 0) :
    fderiv ℝ GLC y η * (2 * mPrime y ^ 2)
      = (Complex.normSq (E1 pair23 y) * Complex.normSq (xi y))
        * fderiv ℝ Reduced.Gvec (fromLC pair23 y) (fderiv ℝ (fromLC pair23) y η) := by
  have hev : ∀ᶠ z in 𝓝 y, xi z ≠ 0 ∧ E1 pair23 z ≠ 0 ∧ Lp z ≠ 0 :=
    (continuous_xi'.continuousAt.eventually_ne hxi).and
      (((continuous_E1 pair23).continuousAt.eventually_ne hE).and
        (continuous_Lp'.continuousAt.eventually_ne hLp))
  have hid : (fun z => 2 * mPrime z ^ 2 * GLC z)
      =ᶠ[𝓝 y] fun z => Gvec (fromLC pair23 z) * (normSq (E1 pair23 z) * normSq (xi z)) :=
    hev.mono fun z hz => (Gvec_fromLC23 hz.1 hz.2.1 hz.2.2).symm
  have hL := (hGv.hasFDerivAt.comp y hC.hasFDerivAt).mul
    (differentiableAt_chart_a y).hasFDerivAt
  have hR := ((differentiableAt_chart_b y).hasFDerivAt.mul hG.hasFDerivAt).congr_of_eventuallyEq
    hid.symm
  have hu := hL.unique hR
  have hval := congrArg (fun L : (Fin 6 → ℝ) →L[ℝ] ℝ => L η) hu
  have ha : 0 < normSq (E1 pair23 y) * normSq (xi y) :=
    mul_pos (Complex.normSq_pos.mpr hE) (Complex.normSq_pos.mpr hxi)
  have hGv0 : Gvec (fromLC pair23 y) = 0 := by
    have h := Gvec_fromLC23 hxi hE hLp
    rw [h0, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right ha.ne'
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, Function.comp_apply, hGv0, h0] at hval
  linear_combination -hval

/-- **Tangency transfers through the chart.** -/
theorem fderiv_GLC_eq_zero_iff {y η : Fin 6 → ℝ} (hxi : xi y ≠ 0) (hE : E1 pair23 y ≠ 0)
    (hLp : Lp y ≠ 0)
    (hC : DifferentiableAt ℝ (fromLC pair23) y)
    (hGv : DifferentiableAt ℝ Reduced.Gvec (fromLC pair23 y))
    (hG : DifferentiableAt ℝ GLC y) (h0 : GLC y = 0) :
    fderiv ℝ GLC y η = 0
      ↔ fderiv ℝ Reduced.Gvec (fromLC pair23 y) (fderiv ℝ (fromLC pair23) y η) = 0 := by
  have h := fderiv_GLC_eq (η := η) hxi hE hLp hC hGv hG h0
  have ha : 0 < normSq (E1 pair23 y) * normSq (xi y) :=
    mul_pos (Complex.normSq_pos.mpr hE) (Complex.normSq_pos.mpr hxi)
  have hb : 0 < 2 * mPrime y ^ 2 := by have := mPrime_pos y; positivity
  constructor
  · intro h1
    rw [h1, zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left ha.ne'
  · intro h1
    rw [h1, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hb.ne'

end CollinearScattering.HndTangency
