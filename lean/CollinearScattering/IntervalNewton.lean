import Mathlib

/-!
# The interval Newton (Krawczyk) test with slopes

The computer-assisted part of the density argument proves existence and uniqueness of connecting
orbits by evaluating, with interval arithmetic, the hypotheses of the theorem below
(`numerics/validated/krawczyk.py`; Appendix B of the paper).
This file proves the theorem. The arithmetic is the interval computation in `numerics/validated`.

Setting: `F : ℝⁿ → ℝⁿ`, a box with centre `c` and radii `r`, a matrix `C` (an approximate inverse of
the Jacobian) and a nonnegative matrix `Z`. Hypotheses:

* slopes: for any two points `x, y` of the box there is a matrix `A` with `F x - F y = A (x - y)`
  and `|(1 - C A) i j| ≤ Z i j` (for a differentiable `F` the mean value matrix; for the unknown
  manifold functions only a Lipschitz bound is needed);
* the test: `|(C F c) i| + Σ j, Z i j * r j < r i` for every `i`.

Conclusion: `F` has exactly one zero in the box. The proof is the contraction mapping theorem for
`x ↦ x - C F x` in the norm weighted by the radii, so Brouwer's theorem is not needed.
-/

namespace CollinearScattering

open Matrix Finset

variable {n : ℕ}

/-- The box with centre `c` and radii `r`. -/
def Box (c r : Fin n → ℝ) : Set (Fin n → ℝ) := {x | ∀ i, |x i - c i| ≤ r i}

/-- Componentwise bound for a matrix whose entries are bounded by `Z`, on a vector bounded by
`t * r`. -/
lemma abs_mulVec_le {M Z : Matrix (Fin n) (Fin n) ℝ} {v r : Fin n → ℝ} {t : ℝ}
    (hM : ∀ i j, |M i j| ≤ Z i j) (hv : ∀ j, |v j| ≤ t * r j) (i : Fin n) :
    |(M *ᵥ v) i| ≤ t * ∑ j, Z i j * r j := by
  have hZ : ∀ j, 0 ≤ Z i j := fun j => le_trans (abs_nonneg _) (hM i j)
  calc |(M *ᵥ v) i| = |∑ j, M i j * v j| := by simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ j, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, Z i j * (t * r j) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hM i j) (hv j) (abs_nonneg _) (hZ j)
    _ = t * ∑ j, Z i j * r j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring

/-- **Interval Newton test with slopes.** -/
theorem exists_unique_zero_of_krawczyk
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (c r : Fin n → ℝ) (C Z : Matrix (Fin n) (Fin n) ℝ)
    (hr : ∀ i, 0 < r i)
    (hslope : ∀ x ∈ Box c r, ∀ y ∈ Box c r, ∃ A : Matrix (Fin n) (Fin n) ℝ,
      F x - F y = A *ᵥ (x - y) ∧ ∀ i j, |(1 - C * A) i j| ≤ Z i j)
    (htest : ∀ i, |(C *ᵥ F c) i| + ∑ j, Z i j * r j < r i) :
    ∃! x, x ∈ Box c r ∧ F x = 0 := by
  classical
  have hc : c ∈ Box c r := fun i => by simpa using (hr i).le
  -- the Newton-like map and its basic identity
  set K : (Fin n → ℝ) → (Fin n → ℝ) := fun x => x - C *ᵥ F x with hK
  have hKdiff : ∀ x y A, F x - F y = A *ᵥ (x - y) →
      K x - K y = (1 - C * A) *ᵥ (x - y) := by
    intro x y A hA
    simp only [hK]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← hA, Matrix.mulVec_sub]
    abel
  -- the contraction factor
  have hsum_nonneg : ∀ i, 0 ≤ ∑ j, Z i j * r j := by
    intro i
    obtain ⟨A, -, hA⟩ := hslope c hc c hc
    exact Finset.sum_nonneg fun j _ => mul_nonneg (le_trans (abs_nonneg _) (hA i j)) (hr j).le
  have hlt : ∀ i, ∑ j, Z i j * r j < r i := fun i =>
    lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) (htest i)
  -- K maps the box into itself
  have hmaps : ∀ x ∈ Box c r, K x ∈ Box c r := by
    intro x hx i
    obtain ⟨A, hA, hAZ⟩ := hslope x hx c hc
    have h1 : K x - c = (1 - C * A) *ᵥ (x - c) - C *ᵥ F c := by
      have := hKdiff x c A hA
      have hKc : K c = c - C *ᵥ F c := rfl
      rw [hKc] at this
      rw [← this]; abel
    have h2 : |((1 - C * A) *ᵥ (x - c)) i| ≤ 1 * ∑ j, Z i j * r j :=
      abs_mulVec_le hAZ (fun j => by simpa using hx j) i
    have h3 : (K x - c) i = ((1 - C * A) *ᵥ (x - c)) i - (C *ᵥ F c) i := by rw [h1]; rfl
    have h4 : K x i - c i = (K x - c) i := rfl
    rw [h4, h3]
    calc |((1 - C * A) *ᵥ (x - c)) i - (C *ᵥ F c) i|
        ≤ |((1 - C * A) *ᵥ (x - c)) i| + |(C *ᵥ F c) i| := abs_sub _ _
      _ ≤ ∑ j, Z i j * r j + |(C *ᵥ F c) i| := by linarith
      _ ≤ r i := by linarith [htest i]
  -- any matrix with |1 - C A| ≤ Z annihilates only the zero vector, in the weighted sense
  have hinj : ∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ i j, |(1 - C * A) i j| ≤ Z i j) →
      ∀ u : Fin n → ℝ, (C * A) *ᵥ u = 0 → u = 0 := by
    intro A hAZ u hu
    by_contra hne
    -- the index where |u i| / r i is largest
    obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
      (fun i => |u i| / r i) (by
        by_contra hempty
        apply hne
        funext i
        exact absurd ⟨i, Finset.mem_univ i⟩ hempty)
    set t : ℝ := |u i0| / r i0 with ht
    have hub : ∀ j, |u j| ≤ t * r j := by
      intro j
      have := hi0 j (Finset.mem_univ j)
      rwa [div_le_iff₀ (hr j)] at this
    have hfix : u = (1 - C * A) *ᵥ u := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hu, sub_zero]
    have h5 : |u i0| ≤ t * ∑ j, Z i0 j * r j := by
      have := abs_mulVec_le hAZ hub i0
      rwa [← hfix] at this
    have ht0 : 0 ≤ t := div_nonneg (abs_nonneg _) (hr i0).le
    have h6 : |u i0| = t * r i0 := by rw [ht, div_mul_cancel₀ _ (hr i0).ne']
    have h7 : t * r i0 ≤ t * ∑ j, Z i0 j * r j := h6 ▸ h5
    have ht' : t = 0 := by
      by_contra htne
      have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htne)
      have := le_of_mul_le_mul_left h7 htpos
      linarith [hlt i0]
    apply hne
    funext j
    have := hub j
    rw [ht', zero_mul] at this
    simpa using abs_nonpos_iff.mp this
  -- hence C is injective
  have hCinj : ∀ v : Fin n → ℝ, C *ᵥ v = 0 → v = 0 := by
    obtain ⟨A, -, hAZ⟩ := hslope c hc c hc
    have hdet : (C * A).det ≠ 0 := by
      intro h0
      obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      exact hu0 (hinj A hAZ u hu)
    have hCdet : C.det ≠ 0 := by
      intro h0
      apply hdet
      rw [Matrix.det_mul, h0, zero_mul]
    intro v hv
    exact Matrix.eq_zero_of_mulVec_eq_zero hCdet hv
  -- uniqueness of the zero
  have huniq : ∀ x ∈ Box c r, ∀ y ∈ Box c r, F x = 0 → F y = 0 → x = y := by
    intro x hx y hy hFx hFy
    obtain ⟨A, hA, hAZ⟩ := hslope x hx y hy
    have h0 : (C * A) *ᵥ (x - y) = 0 := by
      rw [← Matrix.mulVec_mulVec, ← hA, hFx, hFy, sub_zero, Matrix.mulVec_zero]
    exact sub_eq_zero.mp (hinj A hAZ _ h0)
  -- existence: Picard iteration in the weighted norm
  -- contraction estimate in the weighted sup distance
  obtain ⟨q, hq0, hq1, hq⟩ : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ i, ∑ j, Z i j * r j ≤ q * r i := by
    by_cases hn : Nonempty (Fin n)
    · obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
        (fun i => (∑ j, Z i j * r j) / r i) Finset.univ_nonempty
      refine ⟨(∑ j, Z i0 j * r j) / r i0, div_nonneg (hsum_nonneg i0) (hr i0).le, ?_, ?_⟩
      · rw [div_lt_one (hr i0)]; exact hlt i0
      · intro i
        have := hi0 i (Finset.mem_univ i)
        rwa [div_le_iff₀ (hr i)] at this
    · exact ⟨0, le_refl 0, one_pos, fun i => absurd ⟨i⟩ hn⟩
  -- the weighted distance is used through bounds: "distance at most t" means ∀ j, |x j - y j| ≤ t * r j
  have hstep : ∀ x ∈ Box c r, ∀ y ∈ Box c r, ∀ t : ℝ, (∀ j, |(x - y) j| ≤ t * r j) →
      ∀ i, |(K x - K y) i| ≤ (q * t) * r i := by
    intro x hx y hy t ht i
    obtain ⟨A, hA, hAZ⟩ := hslope x hx y hy
    rw [hKdiff x y A hA]
    have h8 := abs_mulVec_le hAZ ht i
    have ht0 : 0 ≤ t := by
      by_contra hneg
      push_neg at hneg
      have := ht i
      have : |(x - y) i| < 0 := lt_of_le_of_lt this (mul_neg_of_neg_of_pos hneg (hr i))
      exact absurd (abs_nonneg _) (not_le.mpr this)
    calc |((1 - C * A) *ᵥ (x - y)) i| ≤ t * ∑ j, Z i j * r j := h8
      _ ≤ t * (q * r i) := mul_le_mul_of_nonneg_left (hq i) ht0
      _ = (q * t) * r i := by ring
  -- the iterates
  set xs : ℕ → (Fin n → ℝ) := fun k => K^[k] c with hxs
  have hxs_mem : ∀ k, xs k ∈ Box c r := by
    intro k
    induction k with
    | zero => exact hc
    | succ k ih =>
      have : xs (k + 1) = K (xs k) := by simp [hxs, Function.iterate_succ_apply']
      rw [this]; exact hmaps _ ih
  have hxs_succ : ∀ k, xs (k + 1) = K (xs k) := fun k => by
    simp [hxs, Function.iterate_succ_apply']
  -- consecutive iterates: |xs (k+1) - xs k| ≤ 2 q^k r
  have hcons : ∀ k, ∀ j, |(xs (k + 1) - xs k) j| ≤ (q ^ k * 2) * r j := by
    intro k
    induction k with
    | zero =>
      intro j
      have h1 := hxs_mem 1 j
      have h0 : xs 0 = c := rfl
      have : (xs (0 + 1) - xs 0) j = xs 1 j - c j := by rw [h0]; rfl
      rw [this]
      have := hr j
      simp only [pow_zero, one_mul]
      linarith
    | succ k ih =>
      intro j
      have := hstep (xs (k + 1)) (hxs_mem _) (xs k) (hxs_mem _) (q ^ k * 2) ih j
      rw [← hxs_succ (k + 1), ← hxs_succ k] at this
      calc |(xs (k + 1 + 1) - xs (k + 1)) j| ≤ q * (q ^ k * 2) * r j := this
        _ = (q ^ (k + 1) * 2) * r j := by ring
  -- each coordinate sequence is Cauchy, with a geometric bound
  have hcauchy : ∀ j, CauchySeq (fun k => xs k j) := by
    intro j
    apply cauchySeq_of_le_geometric q (2 * r j) hq1
    intro k
    rw [Real.dist_eq, abs_sub_comm]
    have := hcons k j
    have h9 : (xs (k + 1) - xs k) j = xs (k + 1) j - xs k j := rfl
    rw [h9] at this
    calc |xs (k + 1) j - xs k j| ≤ (q ^ k * 2) * r j := this
      _ = 2 * r j * q ^ k := by ring
  choose xlim hxlim using fun j => cauchySeq_tendsto_of_complete (hcauchy j)
  have htend : Filter.Tendsto xs Filter.atTop (nhds xlim) := tendsto_pi_nhds.mpr hxlim
  -- the limit is in the box
  have hlim_mem : xlim ∈ Box c r := by
    intro i
    have h10 : Filter.Tendsto (fun k => |xs k i - c i|) Filter.atTop (nhds |xlim i - c i|) :=
      ((hxlim i).sub_const (c i)).abs
    exact le_of_tendsto' h10 (fun k => hxs_mem k i)
  -- K is continuous along the sequence: |K (xs k) - K xlim| ≤ q t r whenever |xs k - xlim| ≤ t r
  have hKlim : K xlim = xlim := by
    -- |K xlim - xs (k+1)| → 0
    funext i
    have hbd : ∀ k, ∀ j, |(xs k - xlim) j| ≤ (2 / (1 - q) * q ^ k) * r j := by
      intro k j
      have h11 : dist (xs k j) (xlim j) ≤ 2 * r j * q ^ k / (1 - q) :=
        dist_le_of_le_geometric_of_tendsto q (2 * r j) hq1
          (f := fun k => xs k j) (by
            intro m
            rw [Real.dist_eq, abs_sub_comm]
            have := hcons m j
            have h9 : (xs (m + 1) - xs m) j = xs (m + 1) j - xs m j := rfl
            rw [h9] at this
            calc |xs (m + 1) j - xs m j| ≤ (q ^ m * 2) * r j := this
              _ = 2 * r j * q ^ m := by ring) (hxlim j) k
      have h12 : (xs k - xlim) j = xs k j - xlim j := rfl
      rw [h12, ← Real.dist_eq]
      calc dist (xs k j) (xlim j) ≤ 2 * r j * q ^ k / (1 - q) := h11
        _ = (2 / (1 - q) * q ^ k) * r j := by ring
    have hK1 : ∀ k, |(K (xs k) - K xlim) i| ≤ (q * (2 / (1 - q) * q ^ k)) * r i :=
      fun k => hstep (xs k) (hxs_mem k) xlim hlim_mem _ (hbd k) i
    have hgeo : Filter.Tendsto (fun k : ℕ => (q * (2 / (1 - q) * q ^ k)) * r i) Filter.atTop (nhds 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (q * (2 / (1 - q)) * r i)
      simp only [mul_zero] at this
      refine this.congr (fun k => by ring)
    have hK2 : Filter.Tendsto (fun k => xs (k + 1) i) Filter.atTop (nhds (K xlim i)) := by
      have h13 : ∀ k, |xs (k + 1) i - K xlim i| ≤ (q * (2 / (1 - q) * q ^ k)) * r i := by
        intro k
        have := hK1 k
        rwa [← hxs_succ k] at this
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hgeo
      rw [Real.dist_eq]; exact h13 k
    have hK3 : Filter.Tendsto (fun k => xs (k + 1) i) Filter.atTop (nhds (xlim i)) :=
      (hxlim i).comp (Filter.tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hK2 hK3
  have hFlim : F xlim = 0 := by
    apply hCinj
    have : xlim - C *ᵥ F xlim = xlim := hKlim
    have h14 : C *ᵥ F xlim = xlim - (xlim - C *ᵥ F xlim) := by abel
    rw [h14, this, sub_self]
  exact ⟨xlim, ⟨hlim_mem, hFlim⟩, fun y hy => huniq y hy.1 xlim hlim_mem hy.2 hFlim⟩

end CollinearScattering
