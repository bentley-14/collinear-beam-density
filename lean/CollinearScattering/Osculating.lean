/-
Drift of the two-body invariants under a perturbing force.
If `r' = w` and `w' = -μ g(r) + π`, then
  (energy)'            = 2 ⟨w, π⟩,
  (angular momentum)'  = ⟨perp r, π⟩,
  (eccentricity vec.)' = ⟨perp r, π⟩ perp w + L perp π,
so the invariants move by at most `2‖w‖‖π‖`, `‖r‖‖π‖` and `2‖r‖‖w‖‖π‖` per unit time.
There is no amplification: the bounds are linear in the perturbation.
-/
import CollinearScattering.KeplerInvariants

open Filter Topology Set

namespace CollinearScattering

/-- The eccentricity vector of a relative state. -/
noncomputable def eccV (μ : ℝ) (r w : Pt) : Pt := kAng r w • perp w + μ • unitVec r

variable {μ : ℝ} {r w π : ℝ → Pt}

theorem hasDerivAt_kEnergy_pert {t : ℝ} (hr : HasDerivAt r (w t) t)
    (hw : HasDerivAt w (-μ • pairKernel (r t) + π t) t) (h0 : r t ≠ 0) :
    HasDerivAt (fun τ => kEnergy μ (r τ) (w τ)) (2 * (inner ℝ (w t) (π t) : ℝ)) t := by
  have h1 := hw.norm_sq
  have h2 := (hasDerivAt_inv_norm hr h0).const_mul (2 * μ)
  have h3 := h1.sub h2
  unfold kEnergy
  convert h3 using 1
  all_goals try rfl
  rw [inner_add_right, inner_smul_right, real_inner_comm (pairKernel (r t)) (w t)]
  ring

theorem hasDerivAt_kAng_pert {t : ℝ} (hr : HasDerivAt r (w t) t)
    (hw : HasDerivAt w (-μ • pairKernel (r t) + π t) t) :
    HasDerivAt (fun τ => kAng (r τ) (w τ)) (inner ℝ (perp (r t)) (π t) : ℝ) t := by
  have h1 : HasDerivAt (fun τ => perpL (r τ)) (perpL (w t)) t :=
    perpL.hasFDerivAt.comp_hasDerivAt t hr
  have h2 := h1.inner ℝ hw
  unfold kAng
  convert h2 using 1
  all_goals try rfl
  rw [perpL_apply, perpL_apply, inner_perp_self, inner_add_right]
  unfold pairKernel
  rw [inner_smul_right, inner_smul_right, inner_perp_self]
  ring

theorem hasDerivAt_eccV_pert {t : ℝ} (hr : HasDerivAt r (w t) t)
    (hw : HasDerivAt w (-μ • pairKernel (r t) + π t) t) (h0 : r t ≠ 0) :
    HasDerivAt (fun τ => eccV μ (r τ) (w τ))
      ((inner ℝ (perp (r t)) (π t) : ℝ) • perp (w t) + kAng (r t) (w t) • perp (π t)) t := by
  have hn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have hL := hasDerivAt_kAng_pert hr hw
  have h1 : HasDerivAt (fun τ => perpL (w τ)) (perpL (-μ • pairKernel (r t) + π t)) t :=
    perpL.hasFDerivAt.comp_hasDerivAt t hw
  have h2 : HasDerivAt (fun τ => ‖r τ‖⁻¹ • r τ)
      (‖r t‖⁻¹ • w t + (-(inner ℝ (pairKernel (r t)) (w t) : ℝ)) • r t) t :=
    (hasDerivAt_inv_norm hr h0).smul hr
  have h3 := (hL.smul h1).add (h2.const_smul μ)
  unfold eccV unitVec
  convert h3 using 1
  all_goals try rfl
  have hg : (inner ℝ (pairKernel (r t)) (w t) : ℝ) = (‖r t‖ ^ 3)⁻¹ * (inner ℝ (r t) (w t) : ℝ) := by
    unfold pairKernel; rw [inner_smul_left]; simp
  have hinv : (‖r t‖ ^ 3)⁻¹ * ‖r t‖ ^ 2 = ‖r t‖⁻¹ := by
    rw [pow_succ, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hn), one_mul]
  have key : ‖r t‖⁻¹ • w t = (‖r t‖ ^ 3)⁻¹ • ((inner ℝ (r t) (w t) : ℝ) • r t
      + (inner ℝ (perp (r t)) (w t) : ℝ) • perp (r t)) := by
    rw [← frame_expansion_sq, smul_smul, hinv]
  rw [perpL_apply, perpL_apply, perp_add, perp_smul, perp_pairKernel, hg, key]
  unfold kAng
  module

/-- Bounds for the three drifts. -/
theorem abs_kEnergy_drift_le (x y z : Pt) : |2 * (inner ℝ y z : ℝ)| ≤ 2 * ‖y‖ * ‖z‖ := by
  have := abs_real_inner_le_norm y z
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith

theorem abs_kAng_drift_le (x z : Pt) : |(inner ℝ (perp x) z : ℝ)| ≤ ‖x‖ * ‖z‖ := by
  have := abs_real_inner_le_norm (perp x) z
  rwa [norm_perp] at this

theorem norm_eccV_drift_le (x y z : Pt) :
    ‖(inner ℝ (perp x) z : ℝ) • perp y + kAng x y • perp z‖ ≤ 2 * ‖x‖ * ‖y‖ * ‖z‖ := by
  have h1 := abs_kAng_drift_le x z
  have h2 : |kAng x y| ≤ ‖x‖ * ‖y‖ := abs_kAng_drift_le x y
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_perp, norm_perp, Real.norm_eq_abs, Real.norm_eq_abs]
  have a1 := mul_le_mul_of_nonneg_right h1 (norm_nonneg y)
  have a2 := mul_le_mul_of_nonneg_right h2 (norm_nonneg z)
  nlinarith

end CollinearScattering
