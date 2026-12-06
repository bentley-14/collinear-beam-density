/-
Bounds on the n-body acceleration from the pair-kernel bounds: (E1) of `Kernel.lean` and (E2) of
`KernelLipschitz.lean` for the full force, in the sup norm on configurations.
-/
import CollinearScattering.Statement
import CollinearScattering.KernelLipschitz

namespace CollinearScattering

variable {n : ℕ}

theorem accel_eq (G : ℝ) (m : Fin n → ℝ) (q : Fin n → Pt) (i : Fin n) :
    accel G m q i = G • ∑ j, if j = i then 0 else m j • pairKernel (q j - q i) := by
  unfold accel pairKernel
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split_ifs
  · rfl
  · rw [smul_smul, div_eq_mul_inv]

/-- (E1) for the force: if every other body is at distance at least `r` from body `i`, the
acceleration of body `i` is at most `G (∑ m) / r²`. -/
theorem norm_accel_le {G r : ℝ} {m : Fin n → ℝ} {q : Fin n → Pt} {i : Fin n}
    (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hr : 0 < r)
    (hsep : ∀ j, j ≠ i → r ≤ ‖q j - q i‖) :
    ‖accel G m q i‖ ≤ G * (∑ j, m j) / r ^ 2 := by
  rw [accel_eq, norm_smul, Real.norm_of_nonneg hG]
  have hsum : ‖∑ j, if j = i then 0 else m j • pairKernel (q j - q i)‖
      ≤ ∑ j, m j * (r ^ 2)⁻¹ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    split_ifs with h
    · rw [norm_zero]
      exact mul_nonneg (hm j) (by positivity)
    · rw [norm_smul, Real.norm_of_nonneg (hm j)]
      exact mul_le_mul_of_nonneg_left (norm_pairKernel_le hr (hsep j h)) (hm j)
  calc G * ‖∑ j, if j = i then 0 else m j • pairKernel (q j - q i)‖
      ≤ G * ∑ j, m j * (r ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hsum hG
    _ = G * (∑ j, m j) / r ^ 2 := by rw [← Finset.sum_mul]; ring

/-- (E2) for the force: Lipschitz in the sup norm with constant `8 G (∑ m) / r³` on
configurations where every other body is at distance at least `r` from body `i`. -/
theorem norm_accel_sub_le {G r : ℝ} {m : Fin n → ℝ} {q q' : Fin n → Pt} {i : Fin n}
    (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hr : 0 < r)
    (hsep : ∀ j, j ≠ i → r ≤ ‖q j - q i‖) (hsep' : ∀ j, j ≠ i → r ≤ ‖q' j - q' i‖) :
    ‖accel G m q i - accel G m q' i‖ ≤ G * (∑ j, m j) * (8 * ‖q - q'‖ / r ^ 3) := by
  rw [accel_eq, accel_eq, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg hG]
  have hr3 : 0 < r ^ 3 := by positivity
  have hsum : ‖∑ j, ((if j = i then 0 else m j • pairKernel (q j - q i))
        - (if j = i then 0 else m j • pairKernel (q' j - q' i)))‖
      ≤ ∑ j, m j * (8 * ‖q - q'‖ / r ^ 3) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    split_ifs with h
    · rw [sub_zero, norm_zero]
      exact mul_nonneg (hm j) (by positivity)
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hm j)]
      apply mul_le_mul_of_nonneg_left _ (hm j)
      have h1 := pairKernel_sub_le hr (hsep j h) (hsep' j h)
      have h2 : ‖(q j - q i) - (q' j - q' i)‖ ≤ 2 * ‖q - q'‖ := by
        have e : (q j - q i) - (q' j - q' i) = (q - q') j - (q - q') i := by
          simp only [Pi.sub_apply]; abel
        rw [e]
        calc ‖(q - q') j - (q - q') i‖ ≤ ‖(q - q') j‖ + ‖(q - q') i‖ := norm_sub_le _ _
          _ ≤ ‖q - q'‖ + ‖q - q'‖ := add_le_add (norm_le_pi_norm _ j) (norm_le_pi_norm _ i)
          _ = 2 * ‖q - q'‖ := by ring
      calc ‖pairKernel (q j - q i) - pairKernel (q' j - q' i)‖
          ≤ 4 * ‖(q j - q i) - (q' j - q' i)‖ / r ^ 3 := h1
        _ ≤ 4 * (2 * ‖q - q'‖) / r ^ 3 := by
            apply div_le_div_of_nonneg_right _ hr3.le
            exact mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = 8 * ‖q - q'‖ / r ^ 3 := by ring
  calc G * ‖∑ j, ((if j = i then 0 else m j • pairKernel (q j - q i))
        - (if j = i then 0 else m j • pairKernel (q' j - q' i)))‖
      ≤ G * ∑ j, m j * (8 * ‖q - q'‖ / r ^ 3) := mul_le_mul_of_nonneg_left hsum hG
    _ = G * (∑ j, m j) * (8 * ‖q - q'‖ / r ^ 3) := by rw [← Finset.sum_mul]; ring

end CollinearScattering
