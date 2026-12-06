import CollinearScattering.FullImageSpine
import CollinearScattering.CutoffKernel

/-!
# Statement M: the matrix kernel

Proof of `FullImage.MatrixKernelStatement`. The route:

1. `S = X⁻¹ X'` is symmetric and satisfies `S' + S S = A(X)` (`riccati_S_symm`,
   `riccati_of_newton`).
2. `riccati_cutoff`: the integrated Riccati identity for `H = η J` with `η` a cutoff of
   `CutoffKernel` (differentiable off a countable set), by the fundamental theorem of calculus
   with countably many exceptional points applied to `tr (H S Hᵀ)`.
3. Transport to the inner product space `EV = EuclideanSpace ℝ (Fin 2 × Fin 2)` by `toV`, where
   `‖toV M‖² = frobSq M` and the Jacobi operator `jacCLM` satisfies
   `⟪jacCLM X (toV H), toV H⟫ = hessU X H`. Then `riccatiBound_of_density` and
   `nonpos_of_riccatiBound` give `q = 0` for `q = frobSq (J' - J S) + posTerm X J`.
4. Hence `J' = J S` and `(X c)·(J c) = 0` for the three positive labels; `kernel_const` gives
   `J = K X`; `skew_of_side_vectors` makes `K` skew; `J' = K X' → K B` gives `K B = 0`, so `K = 0`.
-/

open Filter Topology Set Matrix MeasureTheory intervalIntegral
open scoped RealInnerProductSpace

namespace CollinearScattering.MatrixKernelProof

open CollinearScattering.RiccatiIndex CollinearScattering.FullImage
  CollinearScattering.CutoffKernel

variable {ι : Type*} [Fintype ι]

/-! ## Elementary facts -/

lemma vnorm_nonneg' (v : Fin 2 → ℝ) : 0 ≤ vnorm v := Real.sqrt_nonneg _

lemma vnorm_pos' {v : Fin 2 → ℝ} (h : v ≠ 0) : 0 < vnorm v := Real.sqrt_pos.2 (dot_self_pos h)

lemma eq_zero_of_frobSq {M : M2} (h : frobSq M = 0) : M = 0 := by
  rw [frobSq_eq] at h
  have e00 : M 0 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by
    nlinarith [sq_nonneg (M 0 0), sq_nonneg (M 0 1), sq_nonneg (M 1 0), sq_nonneg (M 1 1)])
  have e01 : M 0 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by
    nlinarith [sq_nonneg (M 0 0), sq_nonneg (M 0 1), sq_nonneg (M 1 0), sq_nonneg (M 1 1)])
  have e10 : M 1 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by
    nlinarith [sq_nonneg (M 0 0), sq_nonneg (M 0 1), sq_nonneg (M 1 0), sq_nonneg (M 1 1)])
  have e11 : M 1 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by
    nlinarith [sq_nonneg (M 0 0), sq_nonneg (M 0 1), sq_nonneg (M 1 0), sq_nonneg (M 1 1)])
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e00, e01, e10, e11]

lemma dot_zero_of_posTerm {k : ι → ℝ} {c : ι → Fin 2 → ℝ} {X H : M2} (hk : ∀ i, 0 ≤ k i)
    (hX : ∀ i, X *ᵥ c i ≠ 0) (h : posTerm k c X H = 0) (i : ι) (hki : 0 < k i) :
    (X *ᵥ c i) ⬝ᵥ (H *ᵥ c i) = 0 := by
  unfold posTerm at h
  have hs : ∑ j, k j * ((X *ᵥ c j) ⬝ᵥ (H *ᵥ c j)) ^ 2 / vnorm (X *ᵥ c j) ^ 5 = 0 := by linarith
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ k j * ((X *ᵥ c j) ⬝ᵥ (H *ᵥ c j)) ^ 2 / vnorm (X *ᵥ c j) ^ 5 :=
    fun j _ => div_nonneg (mul_nonneg (hk j) (sq_nonneg _)) (pow_nonneg (vnorm_nonneg' _) 5)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hs i (Finset.mem_univ i)
  have hv := vnorm_pos' (hX i)
  rcases div_eq_zero_iff.1 hi with hi | hi
  · rcases mul_eq_zero.1 hi with h' | h'
    · linarith
    · exact pow_eq_zero_iff two_ne_zero |>.1 h'
  · exact absurd hi (pow_pos hv 5).ne'

/-! ## Linearity of the Jacobi operator and its pairing -/

lemma jacobiAcc_add (k : ι → ℝ) (c : ι → Fin 2 → ℝ) (X J₁ J₂ : M2) :
    jacobiAcc k c X (J₁ + J₂) = jacobiAcc k c X J₁ + jacobiAcc k c X J₂ := by
  unfold jacobiAcc
  simp only [Matrix.add_mul, add_mulVec, dotProduct_add, mul_add, add_div, add_smul,
    Finset.sum_add_distrib]
  abel

lemma jacobiAcc_smul (k : ι → ℝ) (c : ι → Fin 2 → ℝ) (X J : M2) (r : ℝ) :
    jacobiAcc k c X (r • J) = r • jacobiAcc k c X J := by
  unfold jacobiAcc
  simp only [Matrix.smul_mul, smul_mulVec, dotProduct_smul, smul_eq_mul, smul_add,
    Finset.smul_sum, smul_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  ring

lemma trace_vecMulVec_mul (x u : Fin 2 → ℝ) (H : M2) :
    (vecMulVec x u * Hᵀ).trace = x ⬝ᵥ (H *ᵥ u) := by
  simp [Matrix.trace, Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Fin.sum_univ_two]
  ring

lemma jacobiAcc_pair (k : ι → ℝ) (c : ι → Fin 2 → ℝ) (X H : M2) :
    (jacobiAcc k c X H * Hᵀ).trace = hessU k c X H := by
  unfold jacobiAcc hessU posTerm
  rw [Matrix.add_mul, Matrix.trace_add, Finset.sum_mul, Matrix.trace_sum]
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_vecMulVec_mul]
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-! ## Transport to a Euclidean space -/

/-- The Euclidean space of `2 × 2` matrices with the Frobenius inner product. -/
abbrev EV := EuclideanSpace ℝ (Fin 2 × Fin 2)

noncomputable def toV (M : M2) : EV := WithLp.toLp 2 (fun p : Fin 2 × Fin 2 => M p.1 p.2)

def ofV (v : EV) : M2 := Matrix.of fun i j => v (i, j)

lemma ofV_toV (M : M2) : ofV (toV M) = M := by ext i j; simp [ofV, toV]

lemma ofV_add (v w : EV) : ofV (v + w) = ofV v + ofV w := by ext i j; simp [ofV]

lemma ofV_smul (r : ℝ) (v : EV) : ofV (r • v) = r • ofV v := by ext i j; simp [ofV]

lemma toV_add (M N : M2) : toV (M + N) = toV M + toV N := by ext p; simp [toV]

lemma toV_smul (r : ℝ) (M : M2) : toV (r • M) = r • toV M := by ext p; simp [toV]

lemma inner_toV (M N : M2) : ⟪toV M, toV N⟫ = (M * Nᵀ).trace := by
  unfold toV
  rw [EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.trace, Matrix.mul_apply]
  ring

lemma norm_toV_sq (M : M2) : ‖toV M‖ ^ 2 = frobSq M := by
  rw [← real_inner_self_eq_norm_sq, inner_toV]; rfl

lemma continuous_toV : Continuous toV :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 × Fin 2 => ℝ)).symm.continuous.comp
    (continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1))

lemma hasDerivAt_toV {M : ℝ → M2} {M' : M2} {t : ℝ} (h : HasEntryDeriv M M' t) :
    HasDerivAt (fun τ => toV (M τ)) (toV M') t := by
  have h1 : HasDerivAt (fun τ => fun p : Fin 2 × Fin 2 => M τ p.1 p.2)
      (fun p => M' p.1 p.2) t := hasDerivAt_pi.2 fun p => h p.1 p.2
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 × Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt
    t h1

/-- The Jacobi operator `H ↦ jacobiAcc X H` on `EV`. -/
noncomputable def jacL (k : ι → ℝ) (c : ι → Fin 2 → ℝ) (X : M2) : EV →ₗ[ℝ] EV where
  toFun v := toV (jacobiAcc k c X (ofV v))
  map_add' v w := by rw [ofV_add, jacobiAcc_add, toV_add]
  map_smul' r v := by simp only [ofV_smul, jacobiAcc_smul, toV_smul, RingHom.id_apply]

noncomputable def jacCLM (k : ι → ℝ) (c : ι → Fin 2 → ℝ) (X : M2) : EV →L[ℝ] EV :=
  LinearMap.toContinuousLinearMap (jacL k c X)

lemma jacCLM_apply (k : ι → ℝ) (c : ι → Fin 2 → ℝ) (X : M2) (v : EV) :
    jacCLM k c X v = toV (jacobiAcc k c X (ofV v)) := rfl

lemma jacCLM_toV (k : ι → ℝ) (c : ι → Fin 2 → ℝ) (X H : M2) :
    jacCLM k c X (toV H) = toV (jacobiAcc k c X H) := by
  rw [jacCLM_apply, ofV_toV]

/-! ## Continuity -/

section Cont

variable {α : Type*} [TopologicalSpace α]

lemma continuous_vnorm_comp {Y : α → M2} (hY : Continuous Y) (u : Fin 2 → ℝ) :
    Continuous fun x => vnorm (Y x *ᵥ u) := by
  unfold vnorm; fun_prop

lemma continuous_accA (k : ι → ℝ) (c : ι → Fin 2 → ℝ) {Y : α → M2} (hY : Continuous Y)
    (hne : ∀ x i, Y x *ᵥ c i ≠ 0) : Continuous fun x => accA k c (Y x) := by
  unfold accA
  refine (continuous_finsetSum _ fun i _ => ?_).neg
  exact (continuous_const.div ((continuous_vnorm_comp hY (c i)).pow 3)
    fun x => pow_ne_zero _ (vnorm_pos' (hne x i)).ne').smul continuous_const

lemma continuous_posTerm (k : ι → ℝ) (c : ι → Fin 2 → ℝ) {Y H : α → M2} (hY : Continuous Y)
    (hH : Continuous H) (hne : ∀ x i, Y x *ᵥ c i ≠ 0) :
    Continuous fun x => posTerm k c (Y x) (H x) := by
  unfold posTerm
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  have hd : Continuous fun x => (Y x *ᵥ c i) ⬝ᵥ (H x *ᵥ c i) := by fun_prop
  exact (continuous_const.mul (hd.pow 2)).div ((continuous_vnorm_comp hY (c i)).pow 5)
    fun x => pow_ne_zero _ (vnorm_pos' (hne x i)).ne'

lemma continuous_jacobiAcc (k : ι → ℝ) (c : ι → Fin 2 → ℝ) {Y : α → M2} (hY : Continuous Y)
    (hne : ∀ x i, Y x *ᵥ c i ≠ 0) (J0 : M2) : Continuous fun x => jacobiAcc k c (Y x) J0 := by
  unfold jacobiAcc
  refine (continuous_const.mul (continuous_accA k c hY hne)).add
    (continuous_finsetSum _ fun i _ => ?_)
  have hd : Continuous fun x => (Y x *ᵥ c i) ⬝ᵥ (J0 *ᵥ c i) := by fun_prop
  have hv : Continuous fun x => vecMulVec (Y x *ᵥ c i) (c i) := by fun_prop
  exact ((continuous_const.mul hd).div ((continuous_vnorm_comp hY (c i)).pow 5)
    fun x => pow_ne_zero _ (vnorm_pos' (hne x i)).ne').smul hv

end Cont

/-! ## The integrated Riccati identity for cutoff variations -/

theorem riccati_cutoff {k : ι → ℝ} {c : ι → Fin 2 → ℝ} {X J Jd S S' : ℝ → M2}
    (hJ : ∀ t, 1 < t → HasEntryDeriv J (Jd t) t)
    (hS : ∀ t, 1 < t → HasEntryDeriv S (S' t) t)
    (cX : ContinuousOn X (Ioi 1)) (cJd : ContinuousOn Jd (Ioi 1))
    (cS' : ContinuousOn S' (Ioi 1))
    (hne : ∀ t, 1 < t → ∀ i, X t *ᵥ c i ≠ 0)
    (hsym : ∀ t, 1 < t → (S t)ᵀ = S t)
    (hric : ∀ t, 1 < t → S' t + S t * S t = accA k c (X t))
    {a b : ℝ} {η η1 : ℝ → ℝ} (hη : IsCutoff a b η η1) :
    (∫ t in a..b, (frobSq (η1 t • J t + η t • Jd t) + hessU k c (X t) (η t • J t)))
      = (∫ t in a..b, (frobSq (η1 t • J t + η t • Jd t - (η t • J t) * S t)
          + posTerm k c (X t) (η t • J t)))
    ∧ IntervalIntegrable (fun t => frobSq (η1 t • J t + η t • Jd t - (η t • J t) * S t)
          + posTerm k c (X t) (η t • J t)) volume a b := by
  obtain ⟨s, hs, hd⟩ := hη.hasDeriv
  obtain ⟨M, hM⟩ := hη.bdd
  have hab := hη.le
  have hsub : Icc a b ⊆ Ioi 1 := fun t ht => lt_of_lt_of_le hη.one_lt ht.1
  have cJ0 : ContinuousOn J (Ioi 1) :=
    continuousOn_iff_continuous_domRestrict.2 (continuous_restrict_of_deriv fun t ht => hJ t ht)
  have cS0 : ContinuousOn S (Ioi 1) :=
    continuousOn_iff_continuous_domRestrict.2 (continuous_restrict_of_deriv fun t ht => hS t ht)
  have rJ : Continuous ((Icc a b).domRestrict J) := continuousOn_iff_continuous_domRestrict.1 (cJ0.mono hsub)
  have rJd : Continuous ((Icc a b).domRestrict Jd) :=
    continuousOn_iff_continuous_domRestrict.1 (cJd.mono hsub)
  have rS : Continuous ((Icc a b).domRestrict S) := continuousOn_iff_continuous_domRestrict.1 (cS0.mono hsub)
  have rS' : Continuous ((Icc a b).domRestrict S') :=
    continuousOn_iff_continuous_domRestrict.1 (cS'.mono hsub)
  have rX : Continuous ((Icc a b).domRestrict X) := continuousOn_iff_continuous_domRestrict.1 (cX.mono hsub)
  have rη : Continuous ((Icc a b).domRestrict η) := hη.cont.comp continuous_subtype_val
  have hH : ∀ t, 1 < t → t ∉ s →
      HasEntryDeriv (fun τ => η τ • J τ) (η1 t • J t + η t • Jd t) t := by
    intro t ht hts i j
    have e : (fun τ => (η τ • J τ) i j) = fun τ => η τ * J τ i j := by
      funext τ; simp [Matrix.smul_apply]
    rw [e]
    refine ((hd t hts).mul (hJ t ht i j)).congr_deriv ?_
    simp [Matrix.add_apply, Matrix.smul_apply]
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun t =>
      ((η1 t • J t + η t • Jd t) * S t * (η t • J t)ᵀ).trace
      + ((η t • J t) * S' t * (η t • J t)ᵀ).trace
      + ((η t • J t) * S t * (η1 t • J t + η t • Jd t)ᵀ).trace := ⟨_, rfl⟩
  have hFd : ∀ t ∈ Ioo a b \ s,
      HasDerivAt (fun τ => ((η τ • J τ) * S τ * (η τ • J τ)ᵀ).trace) (G t) t := by
    intro t ht
    have h1 : 1 < t := hsub (Ioo_subset_Icc_self ht.1)
    rw [hG]
    exact hasDerivAt_trace_HSHt (hH t h1 ht.2) (hS t h1)
  have hFc : ContinuousOn (fun τ => ((η τ • J τ) * S τ * (η τ • J τ)ᵀ).trace) (Icc a b) := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    show Continuous fun x : Icc a b =>
      (((Icc a b).domRestrict η x • (Icc a b).domRestrict J x) * (Icc a b).domRestrict S x
        * ((Icc a b).domRestrict η x • (Icc a b).domRestrict J x)ᵀ).trace
    fun_prop
  have hGe : ∀ t, G t = η1 t * ((J t * S t * (η t • J t)ᵀ).trace
        + ((η t • J t) * S t * (J t)ᵀ).trace)
      + (η t * ((Jd t * S t * (η t • J t)ᵀ).trace + ((η t • J t) * S t * (Jd t)ᵀ).trace)
        + ((η t • J t) * S' t * (η t • J t)ᵀ).trace) := by
    intro t
    simp only [hG, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.transpose_add, Matrix.transpose_smul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul]
    ring
  have hGi : IntervalIntegrable G volume a b := by
    rw [funext hGe]
    refine IntervalIntegrable.add (intervalIntegrable_bdd_mul hab hη.meas hM ?_)
      (ContinuousOn.intervalIntegrable_of_Icc hab ?_)
    · refine continuousOn_iff_continuous_domRestrict.2 ?_
      show Continuous fun x : Icc a b =>
        ((Icc a b).domRestrict J x * (Icc a b).domRestrict S x
          * ((Icc a b).domRestrict η x • (Icc a b).domRestrict J x)ᵀ).trace
        + (((Icc a b).domRestrict η x • (Icc a b).domRestrict J x) * (Icc a b).domRestrict S x
          * ((Icc a b).domRestrict J x)ᵀ).trace
      fun_prop
    · refine continuousOn_iff_continuous_domRestrict.2 ?_
      show Continuous fun x : Icc a b =>
        (Icc a b).domRestrict η x * (((Icc a b).domRestrict Jd x * (Icc a b).domRestrict S x
          * ((Icc a b).domRestrict η x • (Icc a b).domRestrict J x)ᵀ).trace
        + (((Icc a b).domRestrict η x • (Icc a b).domRestrict J x) * (Icc a b).domRestrict S x
          * ((Icc a b).domRestrict Jd x)ᵀ).trace)
        + (((Icc a b).domRestrict η x • (Icc a b).domRestrict J x) * (Icc a b).domRestrict S' x
          * ((Icc a b).domRestrict η x • (Icc a b).domRestrict J x)ᵀ).trace
      fun_prop
  have hRe : ∀ t, frobSq (η1 t • J t + η t • Jd t - (η t • J t) * S t)
      = η1 t ^ 2 * frobSq (J t)
        + η1 t * ((J t * (η t • Jd t - (η t • J t) * S t)ᵀ).trace
          + ((η t • Jd t - (η t • J t) * S t) * (J t)ᵀ).trace)
        + frobSq (η t • Jd t - (η t • J t) * S t) := by
    intro t
    rw [add_sub_assoc]
    generalize η t • Jd t - (η t • J t) * S t = W
    simp only [frobSq, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, smul_add]
    ring
  have hPc : ContinuousOn (fun t => posTerm k c (X t) (η t • J t)) (Icc a b) := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have hHc : Continuous fun x : Icc a b => (Icc a b).domRestrict η x • (Icc a b).domRestrict J x := by
      fun_prop
    exact continuous_posTerm k c rX hHc (fun x i => hne x (hsub x.2) i)
  have hRi : IntervalIntegrable (fun t => frobSq (η1 t • J t + η t • Jd t - (η t • J t) * S t)
      + posTerm k c (X t) (η t • J t)) volume a b := by
    have e : (fun t => frobSq (η1 t • J t + η t • Jd t - (η t • J t) * S t)
        + posTerm k c (X t) (η t • J t)) = fun t => η1 t ^ 2 * frobSq (J t)
        + η1 t * ((J t * (η t • Jd t - (η t • J t) * S t)ᵀ).trace
          + ((η t • Jd t - (η t • J t) * S t) * (J t)ᵀ).trace)
        + frobSq (η t • Jd t - (η t • J t) * S t) + posTerm k c (X t) (η t • J t) := by
      funext t; rw [hRe t]
    rw [e]
    refine (((hη.intervalIntegrable_sq_mul ?_).add
      (intervalIntegrable_bdd_mul hab hη.meas hM ?_)).add
      (ContinuousOn.intervalIntegrable_of_Icc hab ?_)).add (hPc.intervalIntegrable_of_Icc hab)
    · refine continuousOn_iff_continuous_domRestrict.2 ?_
      show Continuous fun x : Icc a b => ((Icc a b).domRestrict J x * ((Icc a b).domRestrict J x)ᵀ).trace
      fun_prop
    · refine continuousOn_iff_continuous_domRestrict.2 ?_
      show Continuous fun x : Icc a b =>
        ((Icc a b).domRestrict J x * ((Icc a b).domRestrict η x • (Icc a b).domRestrict Jd x
          - ((Icc a b).domRestrict η x • (Icc a b).domRestrict J x) * (Icc a b).domRestrict S x)ᵀ).trace
        + (((Icc a b).domRestrict η x • (Icc a b).domRestrict Jd x
          - ((Icc a b).domRestrict η x • (Icc a b).domRestrict J x) * (Icc a b).domRestrict S x)
          * ((Icc a b).domRestrict J x)ᵀ).trace
      fun_prop
    · refine continuousOn_iff_continuous_domRestrict.2 ?_
      show Continuous fun x : Icc a b =>
        (((Icc a b).domRestrict η x • (Icc a b).domRestrict Jd x
          - ((Icc a b).domRestrict η x • (Icc a b).domRestrict J x) * (Icc a b).domRestrict S x)
        * ((Icc a b).domRestrict η x • (Icc a b).domRestrict Jd x
          - ((Icc a b).domRestrict η x • (Icc a b).domRestrict J x) * (Icc a b).domRestrict S x)ᵀ).trace
      fun_prop
  have hQe : ∀ t ∈ uIcc a b, frobSq (η1 t • J t + η t • Jd t) + hessU k c (X t) (η t • J t)
      = (frobSq (η1 t • J t + η t • Jd t - (η t • J t) * S t) + posTerm k c (X t) (η t • J t))
        + G t := by
    intro t ht
    have h1 : 1 < t := hsub (by rwa [uIcc_of_le hab] at ht)
    simp only [hG]
    rw [hessU, riccati_pointwise (η t • J t) (η1 t • J t + η t • Jd t) (S t) (S' t)
      (accA k c (X t)) (hsym t h1) (hric t h1)]
    ring
  have hFTC : ∫ t in a..b, G t = 0 := by
    rw [integral_eq_of_hasDerivAt_off_countable_of_le _ G hab hs hFc hFd hGi]
    simp [hη.zero_left a le_rfl, hη.zero_right b le_rfl]
  refine ⟨?_, hRi⟩
  rw [integral_congr hQe, integral_add hRi hGi, hFTC, add_zero]

/-! ## Statement M -/

theorem matrixKernel : MatrixKernelStatement := by
  intro ι _ k c i₁ i₂ i₃ X Xd J Jd B hk hk1 hk2 hk3 hc3 huv hX hXd hdet hne hang hJ hJd hb0
    hbinf hJlim hXlim hB
  -- the Riccati matrix
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ → M2, S = fun t => (X t)⁻¹ * Xd t := ⟨_, rfl⟩
  obtain ⟨S', hS'def⟩ : ∃ S' : ℝ → M2, S' = fun t => accA k c (X t) - S t * S t := ⟨_, rfl⟩
  have hSd : ∀ t, 1 < t → HasEntryDeriv S (S' t) t := by
    intro t ht
    obtain ⟨S'', hS'', heq⟩ := riccati_of_newton (hX t ht) (hXd t ht) (hdet t ht) rfl
    have e : S'' = accA k c (X t) - ((X t)⁻¹ * Xd t) * ((X t)⁻¹ * Xd t) := eq_sub_of_add_eq heq
    rw [e] at hS''
    rw [hS'def, hSdef]
    exact hS''
  have hsym : ∀ t, 1 < t → (S t)ᵀ = S t := by
    intro t ht
    rw [hSdef]
    exact riccati_S_symm (isUnit_iff_ne_zero.2 (hdet t ht)) (hang t ht)
  have hric : ∀ t, 1 < t → S' t + S t * S t = accA k c (X t) := by
    intro t _
    rw [hS'def]
    exact sub_add_cancel _ _
  have hXS : ∀ t, 1 < t → Xd t = X t * S t := by
    intro t ht
    rw [hSdef]
    exact (Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 (hdet t ht))).symm
  -- continuity on `(1, ∞)`
  have rX : Continuous ((Ioi (1 : ℝ)).domRestrict X) := continuous_restrict_of_deriv fun t ht => hX t ht
  have rJ : Continuous ((Ioi (1 : ℝ)).domRestrict J) := continuous_restrict_of_deriv fun t ht => hJ t ht
  have rJd : Continuous ((Ioi (1 : ℝ)).domRestrict Jd) :=
    continuous_restrict_of_deriv fun t ht => hJd t ht
  have rS : Continuous ((Ioi (1 : ℝ)).domRestrict S) := continuous_restrict_of_deriv fun t ht => hSd t ht
  have hne' : ∀ (x : Ioi (1 : ℝ)) i, (Ioi (1 : ℝ)).domRestrict X x *ᵥ c i ≠ 0 :=
    fun x i => hne x x.2 i
  have cS' : ContinuousOn S' (Ioi 1) := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    rw [hS'def]
    show Continuous fun x : Ioi (1 : ℝ) => accA k c ((Ioi (1 : ℝ)).domRestrict X x)
      - (Ioi (1 : ℝ)).domRestrict S x * (Ioi (1 : ℝ)).domRestrict S x
    exact (continuous_accA k c rX hne').sub (rS.mul rS)
  -- the density
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ → ℝ, q = fun t => frobSq (Jd t - J t * S t) + posTerm k c (X t) (J t) :=
    ⟨_, rfl⟩
  have hq : ContinuousOn q (Ioi 1) := by
    rw [hqdef]
    exact (continuousOn_frobSq_sub rJ rJd rS).add
      (continuousOn_iff_continuous_domRestrict.2 (continuous_posTerm k c rX rJ hne'))
  have hq0 : ∀ t, 1 < t → 0 ≤ q t := fun t _ => by
    rw [hqdef]; exact add_nonneg (frobSq_nonneg _) (posTerm_nonneg k c _ _ hk)
  -- transport
  have hJV : ∀ t, 1 < t → HasDerivAt (fun τ => toV (J τ)) (toV (Jd t)) t :=
    fun t ht => hasDerivAt_toV (hJ t ht)
  have hJ1V : ∀ t, 1 < t →
      HasDerivAt (fun τ => toV (Jd τ)) (jacCLM k c (X t) (toV (J t))) t := by
    intro t ht
    rw [jacCLM_toV]
    exact hasDerivAt_toV (hJd t ht)
  have hP : ContinuousOn (fun t => jacCLM k c (X t)) (Ioi 1) := by
    refine continuousOn_clm_apply.2 fun v => ?_
    have e : (fun t => jacCLM k c (X t) v) = fun t => toV (jacobiAcc k c (X t) (ofV v)) :=
      funext fun t => jacCLM_apply k c (X t) v
    rw [e]
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    exact continuous_toV.comp (continuous_jacobiAcc k c rX hne' (ofV v))
  have hR : RiccatiBound (fun t => jacCLM k c (X t)) (fun t => toV (J t)) (fun t => toV (Jd t))
      q := by
    refine riccatiBound_of_density hq
      (fun η η1 t => frobSq (η1 t • J t + η t • Jd t - (η t • J t) * S t)
        + posTerm k c (X t) (η t • J t)) ?_ ?_ ?_ ?_
    · intro a b η η1 hη
      have hrc := riccati_cutoff hJ hSd (continuousOn_iff_continuous_domRestrict.2 rX)
        (continuousOn_iff_continuous_domRestrict.2 rJd) cS' hne hsym hric hη
      rw [← hrc.1]
      unfold indexForm
      refine integral_congr fun t _ => ?_
      simp only [← toV_smul, ← toV_add, norm_toV_sq, jacCLM_toV, inner_toV, jacobiAcc_pair]
    · intro a b η η1 hη
      exact (riccati_cutoff hJ hSd (continuousOn_iff_continuous_domRestrict.2 rX)
        (continuousOn_iff_continuous_domRestrict.2 rJd) cS' hne hsym hric hη).2
    · intro a b η η1 _ t _
      exact add_nonneg (frobSq_nonneg _) (posTerm_nonneg k c _ _ hk)
    · intro a b η η1 _ t h1 h0
      rw [hqdef]
      simp [h1, h0]
  -- the growth conditions
  have h0 : Tendsto (fun t => ‖toV (J t)‖ ^ 2 / (t - 1)) (𝓝[>] 1) (𝓝 0) := by
    simp only [norm_toV_sq]
    obtain ⟨C0, r, hr, hb⟩ := hb0
    have hlim : Tendsto (fun t : ℝ => C0 * (t - 1) ^ ((1 : ℝ) / 3)) (𝓝[>] 1) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ => C0 * (t - 1) ^ ((1 : ℝ) / 3)) 1 := by
        apply ContinuousAt.mul continuousAt_const
        exact (continuousAt_id.sub continuousAt_const).rpow_const (Or.inr (by norm_num))
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 1))
      simpa [Real.zero_rpow (by norm_num : (1 : ℝ) / 3 ≠ 0)] using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have : (1 : ℝ) < t := ht
      exact div_nonneg (frobSq_nonneg _) (by linarith)
    · filter_upwards [Ioo_mem_nhdsGT hr] with t ht
      have hu : 0 < t - 1 := by linarith [ht.1]
      have e : (t - 1) ^ ((4 : ℝ) / 3) = (t - 1) ^ ((1 : ℝ) / 3) * (t - 1) := by
        rw [← Real.rpow_add_one hu.ne']; norm_num
      rw [div_le_iff₀ hu]
      calc frobSq (J t) ≤ C0 * (t - 1) ^ ((4 : ℝ) / 3) := hb t ht
        _ = C0 * (t - 1) ^ ((1 : ℝ) / 3) * (t - 1) := by rw [e]; ring
  have hinf : Tendsto (fun t => ‖toV (J t)‖ ^ 2 / t) atTop (𝓝 0) := by
    simp only [norm_toV_sq]
    obtain ⟨C1, T1, hb⟩ := hbinf
    have hL : Tendsto (fun t : ℝ => C1 * (1 + Real.log t) ^ 2 / t) atTop (𝓝 0) := by
      have l0 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero
      have l1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have l2 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
      have := ((l0.add (l1.const_mul 2)).add l2).const_mul C1
      rw [show C1 * (0 + 2 * 0 + 0 : ℝ) = 0 by ring] at this
      refine this.congr' (Eventually.of_forall fun t => ?_)
      simp only [one_mul, add_zero, pow_zero, pow_one]
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact div_nonneg (frobSq_nonneg _) ht
    · filter_upwards [eventually_ge_atTop T1, eventually_ge_atTop 0] with t ht ht0
      exact div_le_div_of_nonneg_right (hb t ht) ht0
  -- the density vanishes
  have hqz := nonpos_of_riccatiBound hJV hJ1V hP hq hR h0 hinf
  have hparts : ∀ t, 1 < t → frobSq (Jd t - J t * S t) = 0 ∧ posTerm k c (X t) (J t) = 0 := by
    intro t ht
    have h1 := hqz t ht
    have h2 := hq0 t ht
    rw [hqdef] at h1 h2
    have a1 := frobSq_nonneg (Jd t - J t * S t)
    have a2 := posTerm_nonneg k c (X t) (J t) hk
    constructor <;> linarith
  have hJS : ∀ t, 1 < t → Jd t = J t * S t :=
    fun t ht => sub_eq_zero.1 (eq_zero_of_frobSq (hparts t ht).1)
  -- `J = K X`
  have hK : ∀ t, 1 < t → J t = (J 2 * (X 2)⁻¹) * X t := by
    intro t ht
    have hsub' : Icc (min t 2) (max t 2) ⊆ Ioi 1 :=
      fun s hs => lt_of_lt_of_le (lt_min ht one_lt_two) hs.1
    obtain ⟨K, hKK⟩ := kernel_const (a := min t 2) (b := max t 2) (S := S)
      (fun s hs => hX s (hsub' hs)) (fun s hs => hJ s (hsub' hs)) (fun s hs => hdet s (hsub' hs))
      (fun s hs => hXS s (hsub' hs)) (fun s hs => hJS s (hsub' hs))
    have h2 := hKK 2 ⟨min_le_right _ _, le_max_right _ _⟩
    have ht' := hKK t ⟨min_le_left _ _, le_max_left _ _⟩
    have hK2 : K = J 2 * (X 2)⁻¹ := by
      rw [h2, Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 (hdet 2 one_lt_two))]
    rw [ht', hK2]
  obtain ⟨K0, hK0⟩ : ∃ K0 : M2, ∀ t, 1 < t → J t = K0 * X t := ⟨_, hK⟩
  -- `K0` is skew
  have hdot : ∀ i, 0 < k i → (X 2 *ᵥ c i) ⬝ᵥ (K0 *ᵥ (X 2 *ᵥ c i)) = 0 := by
    intro i hki
    have := dot_zero_of_posTerm hk (hne 2 one_lt_two) (hparts 2 one_lt_two).2 i hki
    rwa [hK0 2 one_lt_two, ← Matrix.mulVec_mulVec] at this
  have hskew : K0ᵀ = -K0 :=
    skew_of_side_vectors K0 (X 2) (c i₁) (c i₂) (hdet 2 one_lt_two) huv (hdot i₁ hk1)
      (hdot i₂ hk2) (by rw [← hc3]; exact hdot i₃ hk3)
  -- `J' = K0 X'`
  have hJdK : ∀ t, 1 < t → Jd t = K0 * Xd t := by
    intro t ht
    ext i j
    have hev : (fun τ => (K0 * X τ) i j) =ᶠ[𝓝 t] fun τ => J τ i j := by
      filter_upwards [Ioi_mem_nhds ht] with τ hτ
      rw [hK0 τ hτ]
    have hprod : HasDerivAt (fun τ => (K0 * X τ) i j) ((K0 * Xd t) i j) t := by
      simp only [Matrix.mul_apply]
      exact HasDerivAt.sum (u := Finset.univ) fun l _ => (hX t ht l j).const_mul (K0 i l)
    exact (hJ t ht i j).unique (hprod.congr_of_eventuallyEq hev.symm)
  -- `K0 B = 0`
  have hKB : K0 * B = 0 := by
    ext i j
    have h1 : Tendsto (fun t => (K0 * Xd t) i j) atTop (𝓝 ((K0 * B) i j)) := by
      simp only [Matrix.mul_apply]
      exact tendsto_finsetSum _ fun l _ => (hXlim l j).const_mul (K0 i l)
    have h2 : Tendsto (fun t => (K0 * Xd t) i j) atTop (𝓝 0) :=
      (hJlim i j).congr' (by
        filter_upwards [eventually_gt_atTop 1] with t ht
        rw [hJdK t ht])
    simpa using tendsto_nhds_unique h1 h2
  have hK00 : K0 = 0 := skew_mul_eq_zero K0 B hskew hKB hB
  intro t ht
  rw [hK0 t ht, hK00, Matrix.zero_mul]

end CollinearScattering.MatrixKernelProof
