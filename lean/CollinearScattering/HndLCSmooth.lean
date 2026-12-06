import CollinearScattering.EndToEndContinuity

/-!
# `C²` smoothness of the Levi-Civita chart data

`fromLC pair23`, `thetaLC`, `fieldLC` and `GLC` are `C²` at every point of `UL` (each under the
minimal non-vanishing conditions it needs). This is the order 2 form of
`LCFlowContinuity.contDiffAt_fieldLC`, together with the chart map and the time change.
-/

open Complex

namespace CollinearScattering.HndLCSmooth

open CollinearScattering.CertificateChart CollinearScattering.LCFlowContinuity

lemma contDiff2_cplx (j k : Fin 6) :
    ContDiff ℝ 2 (fun y : Fin 6 → ℝ => (y j : ℂ) + (y k : ℂ) * I) :=
  (ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ j)).add
    ((ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ k)).mul contDiff_const)

lemma contDiff2_xi : ContDiff ℝ 2 xi := by
  have : xi = fun y : Fin 6 → ℝ => (y 0 : ℂ) + (y 1 : ℂ) * I := funext xi_eq
  rw [this]; exact contDiff2_cplx 0 1

lemma contDiff2_om : ContDiff ℝ 2 om := by
  have : om = fun y : Fin 6 → ℝ => (y 2 : ℂ) + (y 3 : ℂ) * I := funext om_eq
  rw [this]; exact contDiff2_cplx 2 3

lemma contDiff2_nu : ContDiff ℝ 2 nu := by
  have : nu = fun y : Fin 6 → ℝ => (y 4 : ℂ) + (y 5 : ℂ) * I := funext nu_eq
  rw [this]; exact contDiff2_cplx 4 5

lemma contDiff2_re : ContDiff ℝ 2 (fun z : ℂ => z.re) := reCLM.contDiff
lemma contDiff2_im : ContDiff ℝ 2 (fun z : ℂ => z.im) := imCLM.contDiff
lemma contDiff2_conj : ContDiff ℝ 2 (fun z : ℂ => (starRingEnd ℂ) z) := conjCLE.contDiff
lemma contDiff2_ofReal : ContDiff ℝ 2 (fun x : ℝ => (x : ℂ)) := ofRealCLM.contDiff

lemma contDiff2_normSq : ContDiff ℝ 2 (fun z : ℂ => normSq z) := by
  have : (fun z : ℂ => normSq z) = fun z => z.re * z.re + z.im * z.im := funext normSq_apply
  rw [this]
  exact (contDiff2_re.mul contDiff2_re).add (contDiff2_im.mul contDiff2_im)

lemma contDiffAt2_abs {f : (Fin 6 → ℝ) → ℂ} {y : Fin 6 → ℝ} (hf : ContDiffAt ℝ 2 f y)
    (h : f y ≠ 0) : ContDiffAt ℝ 2 (fun y => ‖f y‖) y := by
  have e : (fun y => ‖f y‖) = fun y => Real.sqrt (normSq (f y)) :=
    funext fun y => Complex.norm_def _
  rw [e]
  exact (contDiff2_normSq.contDiffAt.comp y hf).sqrt (by simpa [normSq_eq_zero] using h)

lemma contDiffAt2_vecC {u v w : (Fin 6 → ℝ) → ℂ} {y : Fin 6 → ℝ} (hu : ContDiffAt ℝ 2 u y)
    (hv : ContDiffAt ℝ 2 v y) (hw : ContDiffAt ℝ 2 w y) :
    ContDiffAt ℝ 2 (fun y => vecC (u y) (v y) (w y)) y := by
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · exact contDiff2_re.contDiffAt.comp y hu
  · exact contDiff2_im.contDiffAt.comp y hu
  · exact contDiff2_re.contDiffAt.comp y hv
  · exact contDiff2_im.contDiffAt.comp y hv
  · exact contDiff2_re.contDiffAt.comp y hw
  · exact contDiff2_im.contDiffAt.comp y hw

lemma contDiffAt_Wlc {y : Fin 6 → ℝ} (hp : Lp y ≠ 0) (hm : Lm y ≠ 0) :
    ContDiffAt ℝ 2 Wlc y := by
  have dxi : ContDiffAt ℝ 2 xi y := contDiff2_xi.contDiffAt
  have dLp : ContDiffAt ℝ 2 Lp y := contDiffAt_const.add (contDiffAt_const.mul (dxi.pow 2))
  have dLm : ContDiffAt ℝ 2 Lm y := contDiffAt_const.sub (contDiffAt_const.mul (dxi.pow 2))
  have hAp : ‖Lp y‖ ≠ 0 := by simpa using hp
  have hAm : ‖Lm y‖ ≠ 0 := by simpa using hm
  exact (((contDiffAt_const.div (contDiffAt2_abs dLp hp) hAp).add
    (contDiffAt_const.div (contDiffAt2_abs dLm hm) hAm)).div_const 2).sub
      ((contDiff2_normSq.contDiffAt.comp y contDiff2_nu.contDiffAt).div_const 4)

/-- **The regularized field is `C²` wherever `L+ ≠ 0` and `L- ≠ 0`.** -/
theorem contDiffAt_fieldLC {y : Fin 6 → ℝ} (hp : Lp y ≠ 0) (hm : Lm y ≠ 0) :
    ContDiffAt ℝ 2 fieldLC y := by
  have dxi : ContDiffAt ℝ 2 xi y := contDiff2_xi.contDiffAt
  have dom : ContDiffAt ℝ 2 om y := contDiff2_om.contDiffAt
  have dnu : ContDiffAt ℝ 2 nu y := contDiff2_nu.contDiffAt
  have dLp : ContDiffAt ℝ 2 Lp y := contDiffAt_const.add (contDiffAt_const.mul (dxi.pow 2))
  have dLm : ContDiffAt ℝ 2 Lm y := contDiffAt_const.sub (contDiffAt_const.mul (dxi.pow 2))
  have dAp : ContDiffAt ℝ 2 (fun y => ‖Lp y‖) y := contDiffAt2_abs dLp hp
  have dAm : ContDiffAt ℝ 2 (fun y => ‖Lm y‖) y := contDiffAt2_abs dLm hm
  have hAp : ‖Lp y‖ ≠ 0 := by simpa using hp
  have hAm : ‖Lm y‖ ≠ 0 := by simpa using hm
  have dN : ContDiffAt ℝ 2 (fun y => ((normSq (xi y) : ℝ) : ℂ)) y :=
    contDiff2_ofReal.contDiffAt.comp y (contDiff2_normSq.contDiffAt.comp y dxi)
  have dWC : ContDiffAt ℝ 2 (fun y => ((Wlc y : ℝ) : ℂ)) y :=
    contDiff2_ofReal.contDiffAt.comp y (contDiffAt_Wlc hp hm)
  have dwp : ContDiffAt ℝ 2 wp y := by
    have h3 : ((‖Lp y‖ ^ 3 : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]; exact pow_ne_zero 3 hAp
    have e : wp = fun y => Lp y * (((‖Lp y‖ ^ 3 : ℝ) : ℂ))⁻¹ :=
      funext fun y => div_eq_mul_inv _ _
    rw [e]
    exact dLp.mul ((contDiff2_ofReal.contDiffAt.comp y (dAp.pow 3)).inv h3)
  have dwm : ContDiffAt ℝ 2 wm y := by
    have h3 : ((‖Lm y‖ ^ 3 : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]; exact pow_ne_zero 3 hAm
    have e : wm = fun y => Lm y * (((‖Lm y‖ ^ 3 : ℝ) : ℂ))⁻¹ :=
      funext fun y => div_eq_mul_inv _ _
    rw [e]
    exact dLm.mul ((contDiff2_ofReal.contDiffAt.comp y (dAm.pow 3)).inv h3)
  have dnuim : ContDiffAt ℝ 2 (fun y => (((nu y).im : ℝ) : ℂ)) y :=
    contDiff2_ofReal.contDiffAt.comp y (contDiff2_im.contDiffAt.comp y dnu)
  have dnure : ContDiffAt ℝ 2 (fun y => (((nu y).re : ℝ) : ℂ)) y :=
    contDiff2_ofReal.contDiffAt.comp y (contDiff2_re.contDiffAt.comp y dnu)
  have dcxi : ContDiffAt ℝ 2 (fun y => (starRingEnd ℂ) (xi y)) y :=
    contDiff2_conj.contDiffAt.comp y dxi
  unfold fieldLC
  apply contDiffAt2_vecC
  · exact dom.sub (((contDiffAt_const.mul dN).mul dxi).mul dnu)
  · exact ((dxi.mul dWC).sub (((contDiffAt_const.mul dN).mul dnuim).mul dom)).sub
      (((contDiffAt_const.mul dN).mul dcxi).mul (dwp.sub dwm))
  · exact dN.mul ((((contDiffAt_const.mul dnu).mul dnure).sub (dnu.pow 2)).sub
      (contDiffAt_const.mul (dwp.add dwm)))

/-- **The energy relation `G_R` is `C²` wherever `L+ ≠ 0` and `L- ≠ 0`.** -/
theorem contDiffAt_GLC {y : Fin 6 → ℝ} (hp : Lp y ≠ 0) (hm : Lm y ≠ 0) :
    ContDiffAt ℝ 2 GLC y :=
  ((contDiff2_normSq.contDiffAt.comp y contDiff2_om.contDiffAt).sub contDiffAt_const).sub
    ((contDiff2_normSq.contDiffAt.comp y contDiff2_xi.contDiffAt).mul (contDiffAt_Wlc hp hm))

lemma contDiff_mPrime : ContDiff ℝ 2 mPrime := by
  rw [contDiff_iff_contDiffAt]
  intro y
  have d : ContDiffAt ℝ 2 (fun y => 1 + normSq (xi y) ^ 2) y :=
    contDiffAt_const.add ((contDiff2_normSq.contDiffAt.comp y contDiff2_xi.contDiffAt).pow 2)
  exact d.rpow_const_of_ne (by positivity)

/-- **The time change is `C²` everywhere** (`1 + |ξ|⁴ > 0`). -/
theorem contDiffAt_thetaLC (y : Fin 6 → ℝ) : ContDiffAt ℝ 2 thetaLC y := by
  have dn : ContDiffAt ℝ 2 (fun y => normSq (xi y)) y :=
    contDiff2_normSq.contDiffAt.comp y contDiff2_xi.contDiffAt
  have d : ContDiffAt ℝ 2 (fun y => (1 + normSq (xi y) ^ 2) ^ (3 / 4 : ℝ)) y :=
    (contDiffAt_const.add (dn.pow 2)).rpow_const_of_ne (by positivity)
  exact dn.div d (Real.rpow_pos_of_pos (by positivity) _).ne'

/-- **The chart map is `C²` wherever `ξ ≠ 0` and `E1 ≠ 0`.** -/
theorem contDiffAt_fromLC (c : PairMatrix) {y : Fin 6 → ℝ} (hxi : xi y ≠ 0)
    (hE : E1 c y ≠ 0) : ContDiffAt ℝ 2 (fromLC c) y := by
  have dxi : ContDiffAt ℝ 2 xi y := contDiff2_xi.contDiffAt
  have dom : ContDiffAt ℝ 2 om y := contDiff2_om.contDiffAt
  have dnu : ContDiffAt ℝ 2 nu y := contDiff2_nu.contDiffAt
  have dE1 : ContDiffAt ℝ 2 (E1 c) y := (contDiffAt_const.mul (dxi.pow 2)).add contDiffAt_const
  have dE2 : ContDiffAt ℝ 2 (E2 c) y := (contDiffAt_const.mul (dxi.pow 2)).add contDiffAt_const
  have dm : ContDiffAt ℝ 2 (fun y => ((mPrime y : ℝ) : ℂ)) y :=
    contDiff2_ofReal.contDiffAt.comp y contDiff_mPrime.contDiffAt
  have dcxi : ContDiffAt ℝ 2 (fun y => (starRingEnd ℂ) (xi y)) y :=
    contDiff2_conj.contDiffAt.comp y dxi
  have hc : (starRingEnd ℂ) (xi y) ≠ 0 := by simpa using hxi
  unfold fromLC
  simp only [div_eq_mul_inv]
  apply contDiffAt2_vecC
  · exact dE2.mul (dE1.inv hE)
  · exact (dm.mul (((contDiffAt_const.mul dom).mul (dcxi.inv hc)).add
      (contDiffAt_const.mul dnu))).mul (dE1.inv hE)
  · exact (dm.mul (((contDiffAt_const.mul dom).mul (dcxi.inv hc)).add
      (contDiffAt_const.mul dnu))).mul (dE1.inv hE)

/-- `UL` is open (re-export of `EndToEndContinuity.isOpen_UL`). -/
lemma isOpen_UL : IsOpen EndToEndContinuity.UL := EndToEndContinuity.isOpen_UL

end CollinearScattering.HndLCSmooth
