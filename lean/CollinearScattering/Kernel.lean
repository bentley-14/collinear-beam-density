/-
Analytic facts about the pair kernel `g(x) = x / ‖x‖³`: the size estimate (E1) and the pair
identity.
-/
import Mathlib

namespace CollinearScattering

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The pair kernel. -/
noncomputable def pairKernel (x : E) : E := (‖x‖ ^ 3)⁻¹ • x

/-- (E1): `‖g(x)‖ = ‖x‖⁻²` away from the origin. -/
theorem norm_pairKernel {x : E} (hx : x ≠ 0) : ‖pairKernel x‖ = (‖x‖ ^ 2)⁻¹ := by
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  unfold pairKernel
  rw [norm_smul, norm_inv, norm_pow, norm_norm]
  field_simp

/-- (E1) as a bound: if `r ≤ ‖x‖` with `r > 0` then `‖g(x)‖ ≤ r⁻²`. -/
theorem norm_pairKernel_le {x : E} {r : ℝ} (hr : 0 < r) (hx : r ≤ ‖x‖) :
    ‖pairKernel x‖ ≤ (r ^ 2)⁻¹ := by
  have hx0 : x ≠ 0 := by
    intro h; rw [h, norm_zero] at hx; linarith
  rw [norm_pairKernel hx0]
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_left₀ hr.le hx 2

/-- The pair identity: along a differentiable curve `r` avoiding the origin,
`d/dt ‖r‖⁻¹ = -⟪g(r), r'⟫`. Integrated over all time between two ends where `‖r‖ → ∞`, this is
the identity that turns the longitudinal impulse into a second-order quantity. -/
theorem hasDerivAt_inv_norm {r : ℝ → E} {r' : E} {t : ℝ}
    (hr : HasDerivAt r r' t) (h0 : r t ≠ 0) :
    HasDerivAt (fun s => ‖r s‖⁻¹) (-(inner ℝ (pairKernel (r t)) r' : ℝ)) t := by
  have hn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have h1 : HasDerivAt (fun s => ‖r s‖) ((inner ℝ (r t) r' : ℝ) / ‖r t‖) t := by
    have := (hasStrictFDerivAt_norm_sq (r t)).hasFDerivAt.comp_hasDerivAt t hr
    have hsq : HasDerivAt (fun s => ‖r s‖ ^ 2) (2 * (inner ℝ (r t) r' : ℝ)) t := by
      convert this using 1
      all_goals first | rfl | simp
    have hsqrt := hsq.sqrt (by positivity)
    have e : (fun s => Real.sqrt (‖r s‖ ^ 2)) = fun s => ‖r s‖ := by
      funext s; exact Real.sqrt_sq (norm_nonneg _)
    rw [e, Real.sqrt_sq (norm_nonneg _)] at hsqrt
    convert hsqrt using 1
    field_simp
  have h2 := h1.inv hn
  convert h2 using 1
  all_goals try rfl
  unfold pairKernel
  rw [inner_smul_left]
  simp only [RCLike.conj_to_real]
  have key : (‖r t‖ ^ 3)⁻¹ * (inner ℝ (r t) r' : ℝ)
      = (inner ℝ (r t) r' : ℝ) / ‖r t‖ / ‖r t‖ ^ 2 := by
    rw [div_div, inv_mul_eq_div]
    congr 1
    ring
  rw [key, neg_div]

end CollinearScattering
