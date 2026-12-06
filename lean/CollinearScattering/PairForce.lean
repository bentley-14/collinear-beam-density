/-
Three bodies: the force seen by a pair `(α, β)` with third body `γ`.
* relative acceleration = two-body term + tidal term from `γ`;
* acceleration of the pair's centre of mass = pull of `γ` only;
with bounds in terms of the distance `D` from `γ` to the pair.
-/
import CollinearScattering.Triangle
import CollinearScattering.Force

namespace CollinearScattering

variable {G : ℝ} {m : Fin 3 → ℝ} {α β γ : Fin 3}

theorem accel_three (hαβ : α ≠ β) (hβγ : β ≠ γ) (hαγ : α ≠ γ) (x : Fin 3 → Pt) :
    accel G m x α = G • (m β • pairKernel (x β - x α) + m γ • pairKernel (x γ - x α)) := by
  rw [accel_eq, sum_three hαβ hβγ hαγ]
  simp [hαβ.symm, hαγ.symm]

/-- Tidal acceleration of the pair `(α, β)` due to `γ`. -/
noncomputable def tidal (G : ℝ) (m : Fin 3 → ℝ) (x : Fin 3 → Pt) (α β γ : Fin 3) : Pt :=
  (G * m γ) • (pairKernel (x γ - x β) - pairKernel (x γ - x α))

theorem rel_accel (hαβ : α ≠ β) (hβγ : β ≠ γ) (hαγ : α ≠ γ) (x : Fin 3 → Pt) :
    accel G m x β - accel G m x α
      = -(G * (m α + m β)) • pairKernel (x β - x α) + tidal G m x α β γ := by
  rw [accel_three hαβ hβγ hαγ, accel_three hαβ.symm hαγ hβγ]
  have h : pairKernel (x α - x β) = -pairKernel (x β - x α) := by
    rw [← neg_sub (x β) (x α), pairKernel_neg]
  rw [h]
  unfold tidal
  module

theorem com_accel (hαβ : α ≠ β) (hβγ : β ≠ γ) (hαγ : α ≠ γ) (x : Fin 3 → Pt) :
    m α • accel G m x α + m β • accel G m x β
      = (G * m γ) • (m α • pairKernel (x γ - x α) + m β • pairKernel (x γ - x β)) := by
  rw [accel_three hαβ hβγ hαγ, accel_three hαβ.symm hαγ hβγ]
  have h : pairKernel (x α - x β) = -pairKernel (x β - x α) := by
    rw [← neg_sub (x β) (x α), pairKernel_neg]
  rw [h]
  module

variable {x : Fin 3 → Pt} {D ρ : ℝ}

theorem norm_tidal_le (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hD : 0 < D)
    (h1 : D ≤ ‖x γ - x α‖) (h2 : D ≤ ‖x γ - x β‖) :
    ‖tidal G m x α β γ‖ ≤ G * m γ * (2 * (D ^ 2)⁻¹) := by
  unfold tidal
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hG (hm γ))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hG (hm γ))
  have a := norm_pairKernel_le hD h1
  have b := norm_pairKernel_le hD h2
  exact (norm_sub_le _ _).trans (by linarith)

theorem norm_accel_third_le (hαβ : α ≠ β) (hβγ : β ≠ γ) (hαγ : α ≠ γ) (hG : 0 ≤ G)
    (hm : ∀ j, 0 ≤ m j) (hD : 0 < D) (h1 : D ≤ ‖x γ - x α‖) (h2 : D ≤ ‖x γ - x β‖) :
    ‖accel G m x γ‖ ≤ G * (m α + m β) * (D ^ 2)⁻¹ := by
  rw [accel_three hαγ.symm hαβ hβγ.symm, norm_smul, Real.norm_of_nonneg hG, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hG
  have a := norm_pairKernel_le hD (by rwa [norm_sub_rev] at h1 : D ≤ ‖x α - x γ‖)
  have b := norm_pairKernel_le hD (by rwa [norm_sub_rev] at h2 : D ≤ ‖x β - x γ‖)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (hm α), Real.norm_of_nonneg (hm β)]
  have := mul_le_mul_of_nonneg_left a (hm α)
  have := mul_le_mul_of_nonneg_left b (hm β)
  linarith

theorem norm_com_accel_le (hαβ : α ≠ β) (hβγ : β ≠ γ) (hαγ : α ≠ γ) (hG : 0 ≤ G)
    (hm : ∀ j, 0 ≤ m j) (hD : 0 < D) (h1 : D ≤ ‖x γ - x α‖) (h2 : D ≤ ‖x γ - x β‖) :
    ‖m α • accel G m x α + m β • accel G m x β‖ ≤ G * m γ * ((m α + m β) * (D ^ 2)⁻¹) := by
  rw [com_accel hαβ hβγ hαγ, norm_smul, Real.norm_of_nonneg (mul_nonneg hG (hm γ))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hG (hm γ))
  have a := norm_pairKernel_le hD h1
  have b := norm_pairKernel_le hD h2
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (hm α), Real.norm_of_nonneg (hm β)]
  have := mul_le_mul_of_nonneg_left a (hm α)
  have := mul_le_mul_of_nonneg_left b (hm β)
  linarith

theorem norm_accel_member_le (hαβ : α ≠ β) (hβγ : β ≠ γ) (hαγ : α ≠ γ) (hG : 0 ≤ G)
    (hm : ∀ j, 0 ≤ m j) (hD : 0 < D) (hρ : 0 < ρ) (h0 : ρ ≤ ‖x β - x α‖)
    (h1 : D ≤ ‖x γ - x α‖) :
    ‖accel G m x α‖ ≤ G * (m β * (ρ ^ 2)⁻¹ + m γ * (D ^ 2)⁻¹) := by
  rw [accel_three hαβ hβγ hαγ, norm_smul, Real.norm_of_nonneg hG]
  apply mul_le_mul_of_nonneg_left _ hG
  have a := norm_pairKernel_le hρ h0
  have b := norm_pairKernel_le hD h1
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (hm β), Real.norm_of_nonneg (hm γ)]
  have := mul_le_mul_of_nonneg_left a (hm β)
  have := mul_le_mul_of_nonneg_left b (hm γ)
  linarith

end CollinearScattering
