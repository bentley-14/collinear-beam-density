import CollinearScattering.HndLCSmooth
import CollinearScattering.ChartIdentities

/-!
# The derivative of the Levi-Civita chart is invertible

At every point with `ξ ≠ 0` and `E1 ≠ 0`, the derivative of `fromLC pair23` is injective, hence
a linear automorphism of `Fin 6 → ℝ`.
-/

open Complex ComplexConjugate

namespace CollinearScattering.HndChartInv

open CollinearScattering.CertificateChart CollinearScattering.ChartIdentities

lemma vecC_eq_zero {a b c : ℂ} (h : vecC a b c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  simp only [vecC, Pi.zero_apply] at h0 h1 h2 h3 h4 h5
  exact ⟨Complex.ext h0 h1, Complex.ext h2 h3, Complex.ext h4 h5⟩

lemma eq_zero_of_xi_om_nu {η : Fin 6 → ℝ} (h1 : xi η = 0) (h2 : om η = 0) (h3 : nu η = 0) :
    η = 0 := by
  have a0 := congrArg Complex.re h1
  have a1 := congrArg Complex.im h1
  have a2 := congrArg Complex.re h2
  have a3 := congrArg Complex.im h2
  have a4 := congrArg Complex.re h3
  have a5 := congrArg Complex.im h3
  simp only [xi, om, nu, Complex.zero_re, Complex.zero_im] at a0 a1 a2 a3 a4 a5
  funext i
  fin_cases i <;> simpa

set_option maxHeartbeats 1000000 in
/-- **The derivative of the chart is injective** wherever `ξ ≠ 0` and `E1 ≠ 0`. -/
theorem fderiv_fromLC_injective {y : Fin 6 → ℝ} (hxi : xi y ≠ 0) (hE : E1 pair23 y ≠ 0) :
    Function.Injective (fderiv ℝ (fromLC pair23) y) := by
  rw [injective_iff_map_eq_zero]
  intro η hη
  set z : ℝ → Fin 6 → ℝ := fun t => y + t • η with hz
  have hz0 : z 0 = y := by simp [hz]
  have hzd : HasDerivAt z η 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add y
    rwa [one_smul] at h
  have hFd : HasDerivAt (fun t => fromLC pair23 (z t)) (fderiv ℝ (fromLC pair23) y η) 0 := by
    have hd : HasFDerivAt (fromLC pair23) (fderiv ℝ (fromLC pair23) y) (z 0) := by
      rw [hz0]
      exact ((HndLCSmooth.contDiffAt_fromLC pair23 hxi hE).differentiableAt
        (by norm_num)).hasFDerivAt
    exact hd.comp_hasDerivAt (0 : ℝ) hzd
  rw [hη] at hFd
  have hX := hasDerivAt_xi hzd
  have hO := hasDerivAt_om hzd
  have hV := hasDerivAt_nu hzd
  have hXb := hasDerivAt_conj hX
  have hm := hasDerivAt_mPrime hX
  have hE1d := hasDerivAt_E1 pair23 hX
  have hE2d := hasDerivAt_E2 pair23 hX
  have hE' : E1 pair23 (z 0) ≠ 0 := by rwa [hz0]
  have hxi' : xi (z 0) ≠ 0 := by rwa [hz0]
  have hXb0 : conj (xi (z 0)) ≠ 0 := (map_ne_zero _).mpr hxi'
  have hζ := hE2d.fun_div hE1d hE'
  have hβ1 := (hm.fun_mul (((hO.const_mul (2 * (pair23.c11 : ℂ))).fun_div hXb hXb0).fun_add
    (hV.const_mul (pair23.c12 : ℂ)))).fun_div hE1d hE'
  have hβ2 := (hm.fun_mul (((hO.const_mul (2 * (pair23.c21 : ℂ))).fun_div hXb hXb0).fun_add
    (hV.const_mul (pair23.c22 : ℂ)))).fun_div hE1d hE'
  have hF := hasDerivAt_vecC hζ hβ1 hβ2
  have huniq := hFd.unique hF
  obtain ⟨ha, hb, hc⟩ := vecC_eq_zero huniq.symm
  rw [hz0] at ha hb hc
  have hXb : conj (xi y) ≠ 0 := (map_ne_zero _).mpr hxi
  have hdX : xi η = 0 := by
    have h := (div_eq_zero_iff.1 ha).resolve_right (pow_ne_zero 2 hE)
    rw [E1_eq, E2_eq, c11_C, c21_C] at h
    have h2 : 2 * xi y * xi η = 0 := by
      linear_combination h - (2 * xi y * xi η / 4) * sqrt3_sq_C
    simpa [hxi] using h2
  simp only [hdX, map_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_div]
    at hb hc
  have hmne : ((mPrime y : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hmE : ((mPrime y : ℝ) : ℂ) / E1 pair23 y ≠ 0 := div_ne_zero hmne hE
  have k1 : ((mPrime y : ℝ) : ℂ) / E1 pair23 y * (2 * (pair23.c11 : ℂ) * (om η / conj (xi y))
      + (pair23.c12 : ℂ) * nu η) = 0 := by
    rw [← hb]; field_simp
  have k2 : ((mPrime y : ℝ) : ℂ) / E1 pair23 y * (2 * (pair23.c21 : ℂ) * (om η / conj (xi y))
      + (pair23.c22 : ℂ) * nu η) = 0 := by
    rw [← hc]; field_simp
  have e1 := (mul_eq_zero.1 k1).resolve_left hmE
  have e2 := (mul_eq_zero.1 k2).resolve_left hmE
  rw [c11_C, c12_C] at e1
  rw [c21_C, c22_C] at e2
  have hdV : nu η = 0 := by
    linear_combination -(1 / 2 : ℂ) * ((√3 : ℂ) * e1 + e2) - (nu η / 4) * sqrt3_sq_C
  have hA : om η / conj (xi y) = 0 := by
    linear_combination e1 + ((√3 : ℂ) / 2) * hdV
  have hdO : om η = 0 := (div_eq_zero_iff.1 hA).resolve_right hXb
  exact eq_zero_of_xi_om_nu hdX hdO hdV

/-- **The derivative of the chart as a linear automorphism** of `Fin 6 → ℝ`. -/
noncomputable def dFromLC (y : Fin 6 → ℝ) (hxi : xi y ≠ 0) (hE : E1 pair23 y ≠ 0) :
    (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ) :=
  LinearEquiv.ofInjectiveEndo (fderiv ℝ (fromLC pair23) y : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ))
    (fderiv_fromLC_injective hxi hE)

lemma dFromLC_apply (y : Fin 6 → ℝ) (hxi : xi y ≠ 0) (hE : E1 pair23 y ≠ 0) (v : Fin 6 → ℝ) :
    dFromLC y hxi hE v = fderiv ℝ (fromLC pair23) y v := rfl

end CollinearScattering.HndChartInv
