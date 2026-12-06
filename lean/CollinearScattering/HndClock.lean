import CollinearScattering.EnergyTangency

/-!
# Differentiating a regularized clock

The corrected field induces the reduced field multiplied by the clock rate. The correction and
its derivative in an energy tangent direction vanish along the reference orbit.
-/

namespace CollinearScattering.HndClock

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiation of a local chart identity along a variational solution. -/
theorem hasDerivAt_push_variation {C : E → F} {B Bx : E → E} {f : F → F}
    {θ : E → ℝ} {y η : ℝ → E} {t : ℝ}
    (hC : ContDiffAt ℝ 2 C (y t))
    (hBx : DifferentiableAt ℝ Bx (y t))
    (hf : DifferentiableAt ℝ f (C (y t)))
    (hθ : DifferentiableAt ℝ θ (y t))
    (hid : (fun z => fderiv ℝ C z (Bx z)) =ᶠ[𝓝 (y t)] fun z => θ z • f (C z))
    (hy : HasDerivAt y (B (y t)) t)
    (hη : HasDerivAt η (fderiv ℝ B (y t) (η t)) t)
    (hpoint : Bx (y t) = B (y t))
    (htangent : fderiv ℝ Bx (y t) (η t) = fderiv ℝ B (y t) (η t)) :
    HasDerivAt (fun s => fderiv ℝ C (y s) (η s))
      (θ (y t) • fderiv ℝ f (C (y t)) (fderiv ℝ C (y t) (η t)) +
        fderiv ℝ θ (y t) (η t) • f (C (y t))) t := by
  have hC1 := (hC.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasFDerivAt
  have hNear : ∀ᶠ z in 𝓝 (y t), HasFDerivAt C (fderiv ℝ C z) z :=
    (hC.eventually (by simp)).mono fun z hz =>
      (hz.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasFDerivAt
  have hC2 : HasFDerivAt (fderiv ℝ C) (fderiv ℝ (fderiv ℝ C) (y t)) (y t) :=
    ((hC.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).hasFDerivAt
  have hsym := second_derivative_symmetric_of_eventually_of_real hNear hC2
  have hleft := hC2.clm_apply hBx.hasFDerivAt
  have hright := hθ.hasFDerivAt.smul (hf.hasFDerivAt.comp (y t) hC1)
  have heq := congrArg (fun L : E →L[ℝ] F => L (η t))
    (hleft.unique (hright.congr_of_eventuallyEq hid))
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Function.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, hpoint, htangent] at heq
  have hcurve := (hC2.comp_hasDerivAt t hy).clm_apply hη
  have hs : fderiv ℝ (fderiv ℝ C) (y t) (B (y t)) (η t) =
      fderiv ℝ (fderiv ℝ C) (y t) (η t) (B (y t)) := hsym _ _
  refine hcurve.congr_deriv ?_
  rw [hs, Function.comp_apply, add_comm, heq]

end CollinearScattering.HndClock
