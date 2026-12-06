import CollinearScattering.PastEstimates
import CollinearScattering.SecondDiff

/-!
# The beam is differentiable in its offsets, with a quadratic remainder

Entry of the beam. The solutions with prescribed incoming velocities `a` are
parametrized, far from the encounter, by their configuration at one time (`exists_past_solution`,
with Lipschitz dependence `past_diff`). The matching argument needs more than Lipschitz
dependence: the first-order term, with a remainder of second order. This file proves it.

* `halfline_apriori`: the a-priori estimate behind everything here. If `e'' = f` on the past
  half-line, `e' → 0` in the past and `|f| ≤ K |e| / (R + |t|)³ + c / (R + |t|)²` with
  `4 K ≤ R`, then `|e(t)| ≤ (2 |e(0)| + 2 c / R)(1 + |t|)` and `e'` is bounded accordingly.
  With `c = 0` and `e(0) = 0` it is uniqueness from infinity.
* `pairKernel_taylor`, `accelD`, `accel_taylor`, `norm_accelD_le`: the derivative of Newton's
  acceleration and its first-order Taylor remainder, `|h|² / r⁴`.
* `beam_taylor`: let `(q, p)` and `(q', p')` be two solutions on the past half-line with the
  same incoming velocities, and `Y` a solution of the linearized equation along `q` with
  `Y(0) = q'(0) - q(0)` and `Y' → 0` in the past. Then
  `|q'(t) - q(t) - Y(t)| ≤ C |q'(0) - q(0)|² |t| / R` and
  `|p'(t) - p(t) - Y'(t)| ≤ C |q'(0) - q(0)|² / R`, with `C = 2 · 6144 G (∑ m) / κ⁴`.

So the beam is differentiable in the far configuration, its derivative in the direction `h` is
the Jacobi field with value `h` at time `0` and velocity tending to zero in the past, and the
remainder is quadratic, uniformly along the family. The existence of that Jacobi field (a
hypothesis of `beam_taylor`) is proved in `JacobiExistence.lean` as `exists_jacobi_field`; the
passage to the reduced variables is in `BeamChart.lean`.
-/

open Filter Topology Set
open scoped BoundedContinuousFunction

namespace CollinearScattering

section apriori

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function that is continuous on the past half-line and tends to zero in the past is
bounded there. -/
lemma exists_bound_Iic_of_tendsto {W : ℝ → E} (hc : ContinuousOn W (Iic 0))
    (hl : Tendsto W atBot (𝓝 0)) : ∃ B, 0 ≤ B ∧ ∀ t, t ≤ 0 → ‖W t‖ ≤ B := by
  have h2 : Tendsto (fun t => ‖W t‖) atBot (𝓝 0) := by simpa using hl.norm
  have h1 : ∀ᶠ t in atBot, ‖W t‖ ≤ 1 :=
    (h2.eventually (eventually_lt_nhds one_pos)).mono fun t ht => ht.le
  obtain ⟨T, hT⟩ := eventually_atBot.mp h1
  have hcn : ContinuousOn (fun t => ‖W t‖) (Icc (min T 0) 0) :=
    (hc.mono fun t ht => ht.2).norm
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hcn
  refine ⟨max 1 C, le_trans zero_le_one (le_max_left _ _), fun t ht => ?_⟩
  by_cases h : t ≤ min T 0
  · exact le_trans (hT t (le_trans h (min_le_left _ _))) (le_max_left _ _)
  · push_neg at h
    exact le_trans (hC ⟨t, ⟨h.le, ht⟩, rfl⟩) (le_max_right _ _)

/-- **The a-priori estimate on the past half-line.** -/
theorem halfline_apriori {e e' f : ℝ → E} {K c R : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (hR : 1 ≤ R)
    (hKR : 4 * K ≤ R)
    (he : ∀ t, t ≤ 0 → HasDerivAt e (e' t) t) (he' : ∀ t, t ≤ 0 → HasDerivAt e' (f t) t)
    (hf : ∀ t, t ≤ 0 → ‖f t‖ ≤ K * ‖e t‖ * ((R + |t|) ^ 3)⁻¹ + c * ((R + |t|) ^ 2)⁻¹)
    (hlim : Tendsto e' atBot (𝓝 0)) :
    (∀ t, t ≤ 0 → ‖e t‖ ≤ (2 * ‖e 0‖ + 2 * c / R) * (1 + |t|)) ∧
    (∀ t, t ≤ 0 → ‖e' t‖ ≤ (K * (2 * ‖e 0‖ + 2 * c / R) + c) / R) ∧
    (∀ t, t ≤ 0 → ‖e t - e 0‖ ≤ (K * (2 * ‖e 0‖ + 2 * c / R) + c) / R * |t|) := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  obtain ⟨β, hβ⟩ : ∃ β, β = ‖e 0‖ := ⟨_, rfl⟩
  rw [← hβ]
  have hβ0 : 0 ≤ β := by rw [hβ]; exact norm_nonneg _
  obtain ⟨B, hB0, hB⟩ := exists_bound_Iic_of_tendsto
    (fun t ht => (he' t ht).continuousAt.continuousWithinAt) hlim
  have hgrow : ∀ c' : ℝ, (∀ s, s ≤ 0 → ‖e' s‖ ≤ c') → ∀ s, s ≤ 0 →
      ‖e s - e 0‖ ≤ c' * |s| := by
    intro c' hc' s hs
    have key := norm_sub_le_mul_of_deriv_le (f := e) (c := c') hs
      (fun x hx => he x hx.2) (fun x hx => hc' x hx.2)
    rw [abs_of_nonpos hs, norm_sub_rev]
    linarith
  have hnz : ∀ s, ‖e s‖ ≤ β + ‖e s - e 0‖ := by
    intro s
    rw [hβ]
    calc ‖e s‖ = ‖e 0 + (e s - e 0)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have hecon : ContinuousOn e (Iic 0) := fun s hs => (he s hs).continuousAt.continuousWithinAt
  have hzc : Continuous fun s : ℝ => e (-|s|) :=
    hecon.comp_continuous continuous_abs.neg (fun s => by simp)
  have hcont : Continuous fun s : ℝ => (1 + |s|)⁻¹ • e (-|s|) :=
    ((continuous_const.add continuous_abs).inv₀ fun s => by show (1:ℝ) + |s| ≠ 0; positivity).smul hzc
  have hbound : ∀ s : ℝ, ‖(1 + |s|)⁻¹ • e (-|s|)‖ ≤ β + B := by
    intro s
    have hs : 0 ≤ |s| := abs_nonneg s
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    have h1 := hnz (-|s|)
    have h2 := hgrow B hB (-|s|) (by simp)
    rw [abs_neg, abs_abs] at h2
    nlinarith [mul_nonneg hβ0 hs]
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ →ᵇ E, ∀ s, ζ s = (1 + |s|)⁻¹ • e (-|s|) :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hcont (β + B) hbound, fun _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ‖ζ‖ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact norm_nonneg _
  have hzM : ∀ s, s ≤ 0 → ‖e s‖ ≤ (1 + |s|) * M := by
    intro s hs
    have hs' : 0 ≤ |s| := abs_nonneg s
    have h1 : ‖ζ s‖ ≤ M := by rw [hM]; exact ζ.norm_coe_le_norm s
    have e1 : -|s| = s := by rw [abs_of_nonpos hs, neg_neg]
    rw [hζ, e1, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity)] at h1
    exact h1
  have hW : ∀ s, s ≤ 0 → ‖e' s‖ ≤ (K * M + c) * R⁻¹ :=
    fun s hs => norm_le_of_deriv_decay_past (by positivity) hR0 he' (fun x hx => by
      have hx' : 0 ≤ |x| := abs_nonneg x
      have hpos : 0 < R + |x| := by positivity
      have h2 : ‖e x‖ ≤ (R + |x|) * M := (hzM x hx).trans (by nlinarith)
      calc ‖f x‖ ≤ K * ‖e x‖ * ((R + |x|) ^ 3)⁻¹ + c * ((R + |x|) ^ 2)⁻¹ := hf x hx
        _ ≤ K * ((R + |x|) * M) * ((R + |x|) ^ 3)⁻¹ + c * ((R + |x|) ^ 2)⁻¹ := by
            gcongr
        _ = (K * M + c) * ((R + |x|) ^ 2)⁻¹ := by
            have : R + |x| ≠ 0 := hpos.ne'
            field_simp
            ) hlim hs
  have hD0 : 0 ≤ (K * M + c) * R⁻¹ := by positivity
  have hMle : M ≤ β + (K * M + c) * R⁻¹ := by
    rw [hM]
    refine (BoundedContinuousFunction.norm_le (by rw [← hM]; positivity)).2 fun s => ?_
    rw [← hM]
    have hs : 0 ≤ |s| := abs_nonneg s
    rw [hζ, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    have h1 := hnz (-|s|)
    have h2 := hgrow _ hW (-|s|) (by simp)
    rw [abs_neg, abs_abs] at h2
    nlinarith [mul_nonneg hβ0 hs]
  have hKq : K * R⁻¹ ≤ 1 / 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hR0]
    linarith
  have hcR : 0 ≤ c * R⁻¹ := by positivity
  have hM2 : M ≤ 2 * β + 2 * c / R := by
    have h1 : (K * M + c) * R⁻¹ = K * R⁻¹ * M + c * R⁻¹ := by ring
    have h2 : K * R⁻¹ * M ≤ 1 / 4 * M := mul_le_mul_of_nonneg_right hKq hM0
    rw [h1] at hMle
    rw [div_eq_mul_inv]
    linarith
  have hW' : ∀ s, s ≤ 0 → ‖e' s‖ ≤ (K * (2 * β + 2 * c / R) + c) / R := by
    intro s hs
    calc ‖e' s‖ ≤ (K * M + c) * R⁻¹ := hW s hs
      _ ≤ (K * (2 * β + 2 * c / R) + c) * R⁻¹ := by gcongr
      _ = (K * (2 * β + 2 * c / R) + c) / R := (div_eq_mul_inv _ _).symm
  refine ⟨fun t ht => ?_, hW', fun t ht => hgrow _ hW' t ht⟩
  calc ‖e t‖ ≤ (1 + |t|) * M := hzM t ht
    _ ≤ (1 + |t|) * (2 * β + 2 * c / R) :=
      mul_le_mul_of_nonneg_left hM2 (by have := abs_nonneg t; linarith)
    _ = (2 * β + 2 * c / R) * (1 + |t|) := by ring

end apriori

/-! ## The derivative of the acceleration -/

section kernel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem pairKernelD_sub (u k l : F) :
    pairKernelD u (k - l) = pairKernelD u k - pairKernelD u l := by
  unfold pairKernelD
  rw [inner_sub_right]
  module

/-- First-order Taylor remainder of the pair kernel. -/
theorem pairKernel_taylor {u k : F} {r : ℝ} (hr : 0 < r) (hu : 2 * r ≤ ‖u‖) (hk : ‖k‖ ≤ r) :
    ‖pairKernel (u + k) - pairKernel u - pairKernelD u k‖ ≤ 24 * ‖k‖ ^ 2 / r ^ 4 := by
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, r ≤ ‖u + s • k‖ := by
    intro s hs
    have h1 : ‖s • k‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      calc s * ‖k‖ ≤ 1 * ‖k‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ ≤ r := by rw [one_mul]; exact hk
    have h2 : ‖u‖ - ‖s • k‖ ≤ ‖u + s • k‖ := by
      have h3 := norm_sub_norm_le u (-(s • k))
      simpa [sub_neg_eq_add] using h3
    linarith
  have hd : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => pairKernel (u + s • k) - s • pairKernelD u k)
        (pairKernelD (u + s • k) k - pairKernelD u k) s := by
    intro s hs
    have hγ : HasDerivAt (fun s : ℝ => u + s • k) k s := by
      have h := ((hasDerivAt_id s).smul_const k).const_add u
      simpa using h
    have h0 : u + s • k ≠ 0 := by
      intro h
      have h4 := hseg s hs
      rw [h, norm_zero] at h4
      linarith
    have h1 := hasDerivAt_pairKernel hγ h0
    have h2 : HasDerivAt (fun s : ℝ => s • pairKernelD u k) (pairKernelD u k) s := by
      have h := (hasDerivAt_id s).smul_const (pairKernelD u k)
      simpa using h
    exact h1.sub h2
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s : ℝ => pairKernel (u + s • k) - s • pairKernelD u k)
    (f' := fun s => pairKernelD (u + s • k) k - pairKernelD u k) (C := 24 * ‖k‖ ^ 2 / r ^ 4)
    (fun s hs => (hd s hs).hasDerivWithinAt)
    (fun s hs => by
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
      have h1 := norm_pairKernelD_sub_le (k := k) hr (hseg s hs')
        (by linarith : r ≤ ‖u‖)
      have e1 : u + s • k - u = s • k := by abel
      rw [e1, norm_smul, Real.norm_of_nonneg hs.1] at h1
      have h5 : s * ‖k‖ ≤ 1 * ‖k‖ := mul_le_mul_of_nonneg_right hs.2.le (norm_nonneg _)
      calc ‖pairKernelD (u + s • k) k - pairKernelD u k‖
          ≤ 24 * (s * ‖k‖) * ‖k‖ / r ^ 4 := h1
        _ ≤ 24 * (1 * ‖k‖) * ‖k‖ / r ^ 4 := by gcongr
        _ = 24 * ‖k‖ ^ 2 / r ^ 4 := by ring)
  simp only [one_smul, zero_smul, add_zero, sub_zero] at key
  have e2 : pairKernel (u + k) - pairKernel u - pairKernelD u k
      = pairKernel (u + k) - pairKernelD u k - pairKernel u := by abel
  rw [e2]
  exact key

end kernel

variable {n : ℕ} {G κ R : ℝ} {m : Fin n → ℝ}

/-- The derivative of Newton's acceleration at the configuration `q`, applied to `h`. -/
noncomputable def accelD (G : ℝ) (m : Fin n → ℝ) (q h : Fin n → Pt) (i : Fin n) : Pt :=
  G • ∑ j, if j = i then 0 else m j • pairKernelD (q j - q i) (h j - h i)

theorem accelD_sub (G : ℝ) (m : Fin n → ℝ) (q h h' : Fin n → Pt) :
    accelD G m q (h - h') = accelD G m q h - accelD G m q h' := by
  funext i
  simp only [accelD, Pi.sub_apply]
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp
  · rw [← smul_sub]
    congr 1
    have e : h j - h' j - (h i - h' i) = (h j - h i) - (h' j - h' i) := by abel
    rw [e, pairKernelD_sub]

theorem norm_accelD_le {q h : Fin n → Pt} {r : ℝ} (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hr : 0 < r)
    (hsep : ∀ i j, i ≠ j → r ≤ ‖q j - q i‖) :
    ‖accelD G m q h‖ ≤ G * (∑ j, m j) * (8 * ‖h‖ / r ^ 3) := by
  have hM : 0 ≤ ∑ j, m j := Finset.sum_nonneg fun j _ => hm j
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  unfold accelD
  rw [norm_smul, Real.norm_of_nonneg hG, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hG
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  by_cases hj : j = i
  · simp only [if_pos hj, norm_zero]
    have := hm j
    positivity
  · simp only [if_neg hj]
    rw [norm_smul, Real.norm_of_nonneg (hm j)]
    apply mul_le_mul_of_nonneg_left _ (hm j)
    have hk := norm_coord_sub_le h i j
    have key := norm_pairKernelD_le (k := h j - h i) hr (hsep i j (Ne.symm hj))
    have hr3 : 0 < r ^ 3 := by positivity
    calc ‖pairKernelD (q j - q i) (h j - h i)‖ ≤ 4 * ‖h j - h i‖ / r ^ 3 := key
      _ ≤ 4 * (2 * ‖h‖) / r ^ 3 := by gcongr
      _ = 8 * ‖h‖ / r ^ 3 := by ring

/-- First-order Taylor remainder of the acceleration. -/
theorem accel_taylor {q h : Fin n → Pt} {r : ℝ} (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hr : 0 < r)
    (hsep : ∀ i j, i ≠ j → 2 * r ≤ ‖q j - q i‖) (hh : 2 * ‖h‖ ≤ r) :
    ‖accel G m (q + h) - accel G m q - accelD G m q h‖
      ≤ G * (∑ j, m j) * (96 * ‖h‖ ^ 2 / r ^ 4) := by
  have hM : 0 ≤ ∑ j, m j := Finset.sum_nonneg fun j _ => hm j
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  simp only [Pi.sub_apply, accel_eq, accelD]
  rw [← smul_sub, ← smul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg hG, mul_assoc]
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
    have hk := norm_coord_sub_le h i j
    have e1 : (q + h) j - (q + h) i = (q j - q i) + (h j - h i) := by
      simp only [Pi.add_apply]; abel
    rw [e1]
    have key := pairKernel_taylor (u := q j - q i) (k := h j - h i) hr
      (hsep i j (Ne.symm hj)) (by linarith)
    have hr4 : 0 < r ^ 4 := by positivity
    calc ‖pairKernel (q j - q i + (h j - h i)) - pairKernel (q j - q i)
          - pairKernelD (q j - q i) (h j - h i)‖
        ≤ 24 * ‖h j - h i‖ ^ 2 / r ^ 4 := key
      _ ≤ 24 * (2 * ‖h‖) ^ 2 / r ^ 4 := by gcongr
      _ = 96 * ‖h‖ ^ 2 / r ^ 4 := by ring

/-- The constant of the quadratic remainder. -/
noncomputable def taylorK (G κ : ℝ) (m : Fin n → ℝ) : ℝ := 6144 * G * (∑ j, m j) / κ ^ 4

/-- **The beam is differentiable in the far configuration, with a quadratic remainder.** See
the header of the file. -/
theorem beam_taylor {q p q' p' Y Y' : ℝ → Fin n → Pt} {a : Fin n → Pt}
    (hq : ∀ t, t ≤ 0 → HasDerivAt q (p t) t) (hp : ∀ t, t ≤ 0 → HasDerivAt p (accel G m (q t)) t)
    (hq' : ∀ t, t ≤ 0 → HasDerivAt q' (p' t) t)
    (hp' : ∀ t, t ≤ 0 → HasDerivAt p' (accel G m (q' t)) t)
    (hY : ∀ t, t ≤ 0 → HasDerivAt Y (Y' t) t)
    (hY' : ∀ t, t ≤ 0 → HasDerivAt Y' (accelD G m (q t) (Y t)) t)
    (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 1 ≤ R)
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hsep' : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q' t j - q' t i‖)
    (hlim : Tendsto p atBot (𝓝 a)) (hlim' : Tendsto p' atBot (𝓝 a))
    (hYlim : Tendsto Y' atBot (𝓝 0)) (hY0 : Y 0 = q' 0 - q 0)
    (hL : 4 * lipK G κ m ≤ R) (hsmall : 8 * ‖q' 0 - q 0‖ ≤ κ) :
    ∀ t, t ≤ 0 →
      ‖q' t - q t - Y t‖ ≤ 2 * taylorK G κ m * ‖q' 0 - q 0‖ ^ 2 / R * |t| ∧
      ‖p' t - p t - Y' t‖ ≤ 2 * taylorK G κ m * ‖q' 0 - q 0‖ ^ 2 / R := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hLk := lipK_nonneg (m := m) hG hm hκ
  have hM : 0 ≤ ∑ j, m j := Finset.sum_nonneg fun j _ => hm j
  obtain ⟨β, hβ⟩ : ∃ β, β = ‖q' 0 - q 0‖ := ⟨_, rfl⟩
  rw [← hβ] at hsmall ⊢
  have hβ0 : 0 ≤ β := by rw [hβ]; exact norm_nonneg _
  -- the difference of the two solutions grows at most linearly
  have hw : ∀ t, t ≤ 0 → HasDerivAt (fun t => q' t - q t) (p' t - p t) t :=
    fun t ht => (hq' t ht).sub (hq t ht)
  have hw' : ∀ t, t ≤ 0 → HasDerivAt (fun t => p' t - p t)
      (accel G m (q' t) - accel G m (q t)) t := fun t ht => (hp' t ht).sub (hp t ht)
  have hwlim : Tendsto (fun t => p' t - p t) atBot (𝓝 0) := by
    simpa using hlim'.sub hlim
  have h1 := halfline_apriori (e := fun t => q' t - q t) (e' := fun t => p' t - p t)
    (f := fun t => accel G m (q' t) - accel G m (q t)) (K := lipK G κ m) (c := 0) (R := R)
    hLk le_rfl hR hL hw hw'
    (fun t ht => by
      have h := norm_accel_sol_sub_le (G := G) (m := m) hG hm hκ hR0 (hsep' t ht) (hsep t ht)
      simpa using h) hwlim
  have hwb : ∀ t, t ≤ 0 → ‖q' t - q t‖ ≤ 2 * β * (1 + |t|) := by
    intro t ht
    have h : ‖q' t - q t‖ ≤ (2 * ‖q' 0 - q 0‖ + 2 * 0 / R) * (1 + |t|) := h1.1 t ht
    rw [← hβ] at h
    simpa using h
  -- the error of the linear approximation
  obtain ⟨c, hcdef⟩ : ∃ c, c = taylorK G κ m * β ^ 2 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hcdef]
    unfold taylorK
    positivity
  have he : ∀ t, t ≤ 0 → HasDerivAt (fun t => q' t - q t - Y t) (p' t - p t - Y' t) t :=
    fun t ht => (hw t ht).sub (hY t ht)
  have he' : ∀ t, t ≤ 0 → HasDerivAt (fun t => p' t - p t - Y' t)
      (accel G m (q' t) - accel G m (q t) - accelD G m (q t) (Y t)) t :=
    fun t ht => (hw' t ht).sub (hY' t ht)
  have helim : Tendsto (fun t => p' t - p t - Y' t) atBot (𝓝 0) := by
    simpa using hwlim.sub hYlim
  have h2 := halfline_apriori (e := fun t => q' t - q t - Y t)
    (e' := fun t => p' t - p t - Y' t)
    (f := fun t => accel G m (q' t) - accel G m (q t) - accelD G m (q t) (Y t))
    (K := lipK G κ m) (c := c) (R := R) hLk hc0 hR hL he he'
    (fun t ht => by
      have ht' : 0 ≤ |t| := abs_nonneg t
      have hpos : 0 < R + |t| := by positivity
      have hr : 0 < κ * (R + |t|) / 2 := by positivity
      have hwt := hwb t ht
      have hwt2 : ‖q' t - q t‖ ≤ 2 * β * (R + |t|) :=
        hwt.trans (by nlinarith [mul_nonneg hβ0 ht'])
      have esplit : accel G m (q' t) - accel G m (q t) - accelD G m (q t) (Y t)
          = (accel G m (q t + (q' t - q t)) - accel G m (q t)
              - accelD G m (q t) (q' t - q t))
            + accelD G m (q t) (q' t - q t - Y t) := by
        have e3 : q t + (q' t - q t) = q' t := by abel
        rw [accelD_sub G m (q t) (q' t - q t) (Y t), e3]
        abel
      have T1 := accel_taylor (G := G) (m := m) (q := q t) (h := q' t - q t)
        (r := κ * (R + |t|) / 2) hG hm hr
        (fun i j hij => by have h := hsep t ht i j hij; linarith)
        (by nlinarith [mul_nonneg hβ0 ht'])
      have T2 := norm_accelD_le (G := G) (m := m) (q := q t) (h := q' t - q t - Y t)
        (r := κ * (R + |t|)) hG hm (by positivity) (hsep t ht)
      have hw2 : ‖q' t - q t‖ ^ 2 ≤ (2 * β * (R + |t|)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hwt2 2
      have B1 : G * (∑ j, m j) * (96 * ‖q' t - q t‖ ^ 2 / (κ * (R + |t|) / 2) ^ 4)
          ≤ c * ((R + |t|) ^ 2)⁻¹ := by
        calc G * (∑ j, m j) * (96 * ‖q' t - q t‖ ^ 2 / (κ * (R + |t|) / 2) ^ 4)
            ≤ G * (∑ j, m j) * (96 * (2 * β * (R + |t|)) ^ 2 / (κ * (R + |t|) / 2) ^ 4) := by
              gcongr
          _ = c * ((R + |t|) ^ 2)⁻¹ := by
              rw [hcdef]
              unfold taylorK
              have h3 : R + |t| ≠ 0 := hpos.ne'
              have h4 : κ ≠ 0 := hκ.ne'
              field_simp
              ring
      have B2 : G * (∑ j, m j) * (8 * ‖q' t - q t - Y t‖ / (κ * (R + |t|)) ^ 3)
          = lipK G κ m * ‖q' t - q t - Y t‖ * ((R + |t|) ^ 3)⁻¹ := by
        unfold lipK
        have h3 : R + |t| ≠ 0 := hpos.ne'
        have h4 : κ ≠ 0 := hκ.ne'
        field_simp
      show ‖accel G m (q' t) - accel G m (q t) - accelD G m (q t) (Y t)‖
        ≤ lipK G κ m * ‖q' t - q t - Y t‖ * ((R + |t|) ^ 3)⁻¹ + c * ((R + |t|) ^ 2)⁻¹
      rw [esplit]
      calc _ ≤ ‖accel G m (q t + (q' t - q t)) - accel G m (q t)
              - accelD G m (q t) (q' t - q t)‖
            + ‖accelD G m (q t) (q' t - q t - Y t)‖ := norm_add_le _ _
        _ ≤ c * ((R + |t|) ^ 2)⁻¹
            + lipK G κ m * ‖q' t - q t - Y t‖ * ((R + |t|) ^ 3)⁻¹ :=
          add_le_add (T1.trans B1) (T2.trans B2.le)
        _ = _ := by ring) helim
  have hq4 : lipK G κ m / R ≤ 1 / 4 := by
    rw [div_le_iff₀ hR0]
    linarith
  have hX : lipK G κ m * (2 * 0 + 2 * c / R) + c ≤ 2 * c := by
    have e4 : lipK G κ m * (2 * 0 + 2 * c / R) = 2 * c * (lipK G κ m / R) := by ring
    have h5 := mul_le_mul_of_nonneg_left hq4 (by positivity : (0 : ℝ) ≤ 2 * c)
    rw [e4]
    linarith
  have hfin : (lipK G κ m * (2 * 0 + 2 * c / R) + c) / R ≤ 2 * taylorK G κ m * β ^ 2 / R := by
    have e5 : 2 * taylorK G κ m * β ^ 2 = 2 * c := by rw [hcdef]; ring
    rw [e5]
    gcongr
  intro t ht
  refine ⟨?_, ?_⟩
  · have h3 : ‖(q' t - q t - Y t) - (q' 0 - q 0 - Y 0)‖
        ≤ (lipK G κ m * (2 * ‖q' 0 - q 0 - Y 0‖ + 2 * c / R) + c) / R * |t| := h2.2.2 t ht
    rw [hY0, sub_self, norm_zero, sub_zero] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right hfin (abs_nonneg t))
  · have h4 : ‖p' t - p t - Y' t‖
        ≤ (lipK G κ m * (2 * ‖q' 0 - q 0 - Y 0‖ + 2 * c / R) + c) / R := h2.2.1 t ht
    rw [hY0, sub_self, norm_zero] at h4
    exact h4.trans hfin

end CollinearScattering
