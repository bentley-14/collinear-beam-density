/-
Second-difference estimates for the pair kernel and for the n-body force:
  F(x + h) - F(x) - F(x' + h') + F(x')
is bounded by `μ ‖x - x'‖ / r⁴ + ‖h - h'‖ / r³` up to constants, when `‖h‖, ‖h'‖ ≤ μ`.
-/
import CollinearScattering.KernelC2
import CollinearScattering.Force

open Set

namespace CollinearScattering

section Kernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem pairKernelD_add (u k l : E) :
    pairKernelD u (k + l) = pairKernelD u k + pairKernelD u l := by
  unfold pairKernelD
  rw [inner_add_right]
  module

theorem pairKernel_second_diff {u u' k k' : E} {r μ : ℝ} (hr : 0 < r) (hu' : 2 * r ≤ ‖u'‖)
    (hδ : ‖u - u'‖ ≤ r / 2) (hk : ‖k‖ ≤ μ) (hk' : ‖k'‖ ≤ μ) (hμ : μ ≤ r / 2) :
    ‖(pairKernel (u + k) - pairKernel u) - (pairKernel (u' + k') - pairKernel u')‖
      ≤ 24 * μ * ‖u - u'‖ / r ^ 4 + 4 * ‖k - k'‖ / r ^ 3 := by
  set U : ℝ → E := fun s => u' + s • (u - u') with hU
  set K : ℝ → E := fun s => k' + s • (k - k') with hK
  have hUd : ∀ s, HasDerivAt U (u - u') s := fun s => by
    simpa [hU] using ((hasDerivAt_id s).smul_const (u - u')).const_add u'
  have hKd : ∀ s, HasDerivAt K (k - k') s := fun s => by
    simpa [hK] using ((hasDerivAt_id s).smul_const (k - k')).const_add k'
  have hUn : ∀ s ∈ Icc (0:ℝ) 1, 3 / 2 * r ≤ ‖U s‖ := by
    intro s hs
    have h1 : ‖u'‖ ≤ ‖U s‖ + ‖s • (u - u')‖ := by
      calc ‖u'‖ = ‖U s - s • (u - u')‖ := by simp [hU]
        _ ≤ _ := norm_sub_le _ _
    have h2 : ‖s • (u - u')‖ ≤ r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      calc s * ‖u - u'‖ ≤ 1 * (r / 2) := mul_le_mul hs.2 hδ (norm_nonneg _) zero_le_one
        _ = r / 2 := one_mul _
    linarith
  have hKn : ∀ s ∈ Icc (0:ℝ) 1, ‖K s‖ ≤ μ := by
    intro s hs
    have e : K s = (1 - s) • k' + s • k := by simp only [hK]; module
    rw [e]
    calc ‖(1 - s) • k' + s • k‖ ≤ ‖(1 - s) • k'‖ + ‖s • k‖ := norm_add_le _ _
      _ = (1 - s) * ‖k'‖ + s * ‖k‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1,
            Real.norm_of_nonneg (by linarith [hs.2])]
      _ ≤ (1 - s) * μ + s * μ :=
          add_le_add (mul_le_mul_of_nonneg_left hk' (by linarith [hs.2]))
            (mul_le_mul_of_nonneg_left hk hs.1)
      _ = μ := by ring
  have hUKn : ∀ s ∈ Icc (0:ℝ) 1, r ≤ ‖U s + K s‖ := by
    intro s hs
    have h1 : ‖U s‖ ≤ ‖U s + K s‖ + ‖K s‖ := by
      calc ‖U s‖ = ‖(U s + K s) - K s‖ := by simp
        _ ≤ _ := norm_sub_le _ _
    have := hUn s hs; have := hKn s hs
    linarith
  set ψ : ℝ → E := fun s => pairKernel (U s + K s) - pairKernel (U s) with hψ
  have hψd : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt ψ
      (pairKernelD (U s + K s) ((u - u') + (k - k')) - pairKernelD (U s) (u - u')) s := by
    intro s hs
    have hr1 : 0 < ‖U s + K s‖ := lt_of_lt_of_le hr (hUKn s hs)
    have hr2 : 0 < ‖U s‖ := lt_of_lt_of_le (by positivity) (hUn s hs)
    exact (hasDerivAt_pairKernel ((hUd s).add (hKd s)) (norm_pos_iff.mp hr1)).sub
      (hasDerivAt_pairKernel (hUd s) (norm_pos_iff.mp hr2))
  have hμ0 : 0 ≤ μ := (norm_nonneg k).trans hk
  have hbound : ∀ s ∈ Ico (0:ℝ) 1,
      ‖pairKernelD (U s + K s) ((u - u') + (k - k')) - pairKernelD (U s) (u - u')‖
        ≤ 24 * μ * ‖u - u'‖ / r ^ 4 + 4 * ‖k - k'‖ / r ^ 3 := by
    intro s hs0
    have hs : s ∈ Icc (0:ℝ) 1 := Ico_subset_Icc_self hs0
    have hUr : r ≤ ‖U s‖ := by have := hUn s hs; linarith
    have h1 := norm_pairKernelD_sub_le (k := u - u') hr (hUKn s hs) hUr
    have h2 := norm_pairKernelD_le (k := k - k') hr (hUKn s hs)
    have h3 : ‖(U s + K s) - U s‖ ≤ μ := by simpa using hKn s hs
    have hr4 : 0 < r ^ 4 := by positivity
    rw [pairKernelD_add]
    calc ‖pairKernelD (U s + K s) (u - u') + pairKernelD (U s + K s) (k - k')
            - pairKernelD (U s) (u - u')‖
        = ‖(pairKernelD (U s + K s) (u - u') - pairKernelD (U s) (u - u'))
            + pairKernelD (U s + K s) (k - k')‖ := by congr 1; abel
      _ ≤ 24 * ‖(U s + K s) - U s‖ * ‖u - u'‖ / r ^ 4 + 4 * ‖k - k'‖ / r ^ 3 :=
          (norm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ 24 * μ * ‖u - u'‖ / r ^ 4 + 4 * ‖k - k'‖ / r ^ 3 := by
          gcongr
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := ψ)
    (fun s hs => (hψd s hs).hasDerivWithinAt) hbound
  have e1 : ψ 1 = pairKernel (u + k) - pairKernel u := by
    simp [hψ, hU, hK]
  have e0 : ψ 0 = pairKernel (u' + k') - pairKernel u' := by
    simp [hψ, hU, hK]
  rw [e1, e0] at key
  exact key

end Kernel

variable {n : ℕ} {G : ℝ} {m : Fin n → ℝ}

theorem norm_coord_sub_le (x : Fin n → Pt) (i j : Fin n) : ‖x j - x i‖ ≤ 2 * ‖x‖ := by
  have := norm_le_pi_norm x i
  have := norm_le_pi_norm x j
  exact (norm_sub_le _ _).trans (by linarith)

/-- Second difference of the n-body force. -/
theorem accel_second_diff {x x' h h' : Fin n → Pt} {r μ : ℝ} (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    (hr : 0 < r) (hsep : ∀ i j, i ≠ j → 2 * r ≤ ‖x' j - x' i‖)
    (hx : ‖x - x'‖ ≤ r / 4) (hh : ‖h‖ ≤ μ) (hh' : ‖h'‖ ≤ μ) (hμ : μ ≤ r / 4) :
    ‖(accel G m (x + h) - accel G m x) - (accel G m (x' + h') - accel G m x')‖
      ≤ G * (∑ j, m j) * (96 * μ * ‖x - x'‖ / r ^ 4 + 8 * ‖h - h'‖ / r ^ 3) := by
  have hM : 0 ≤ ∑ j, m j := Finset.sum_nonneg fun j _ => hm j
  have hμ0 : 0 ≤ μ := (norm_nonneg h).trans hh
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  simp only [Pi.sub_apply, accel_eq]
  rw [← smul_sub, ← smul_sub, ← smul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg hG, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hG
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  by_cases hj : j = i
  · simp only [if_pos hj, sub_self, norm_zero]
    have := hm j
    positivity
  · simp only [if_neg hj, ← smul_sub]
    rw [norm_smul, Real.norm_of_nonneg (hm j)]
    apply mul_le_mul_of_nonneg_left _ (hm j)
    have hd := norm_coord_sub_le (x - x') i j
    have hk := norm_coord_sub_le h i j
    have hk' := norm_coord_sub_le h' i j
    have hkk := norm_coord_sub_le (h - h') i j
    have key := pairKernel_second_diff (u := x j - x i) (u' := x' j - x' i)
      (k := h j - h i) (k' := h' j - h' i) (μ := 2 * μ) hr (hsep i j (Ne.symm hj))
      (by
        have e : (x j - x i) - (x' j - x' i) = (x - x') j - (x - x') i := by
          simp only [Pi.sub_apply]; abel
        rw [e]; linarith)
      (by linarith) (by linarith) (by linarith)
    have e1 : (x + h) j - (x + h) i = (x j - x i) + (h j - h i) := by
      simp only [Pi.add_apply]; abel
    have e2 : (x' + h') j - (x' + h') i = (x' j - x' i) + (h' j - h' i) := by
      simp only [Pi.add_apply]; abel
    have e3 : (x j - x i) - (x' j - x' i) = (x - x') j - (x - x') i := by
      simp only [Pi.sub_apply]; abel
    have e4 : (h j - h i) - (h' j - h' i) = (h - h') j - (h - h') i := by
      simp only [Pi.sub_apply]; abel
    rw [e1, e2]
    rw [e3, e4] at key
    have hr4 : 0 < r ^ 4 := by positivity
    have hr3 : 0 < r ^ 3 := by positivity
    calc _ ≤ 24 * (2 * μ) * ‖(x - x') j - (x - x') i‖ / r ^ 4
            + 4 * ‖(h - h') j - (h - h') i‖ / r ^ 3 := key
      _ ≤ 24 * (2 * μ) * (2 * ‖x - x'‖) / r ^ 4 + 4 * (2 * ‖h - h'‖) / r ^ 3 := by
          gcongr
      _ = 96 * μ * ‖x - x'‖ / r ^ 4 + 8 * ‖h - h'‖ / r ^ 3 := by ring

end CollinearScattering
