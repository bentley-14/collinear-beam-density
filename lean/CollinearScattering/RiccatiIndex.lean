import Mathlib

/-!
# Riccati factorization of the planar three body index form

Abstract algebra and calculus behind the regularity argument for zero angular momentum
ejections that are never collinear.

Conventions. A centred planar configuration is a real `2 × 2` matrix `X`: rows are the two spatial
coordinates, columns are the two mass orthonormal Jacobi vectors. We use
`Matrix (Fin 2) (Fin 2) ℝ` (abbreviated `M2`). It carries the matrix product, transpose, inverse and
trace that the statements are written in, so later files can instantiate them directly. A label
vector `c : Fin 2 → ℝ` gives the pair displacement `X *ᵥ c`.

Time dependent matrices are functions `ℝ → M2`. Their derivatives are stated entrywise
(`HasEntryDeriv`), which needs no normed structure on `M2` and is what one obtains from scalar ODE
estimates. The squared Frobenius norm is `frobSq M = trace (M * Mᵀ)`.

Contents.
1. `riccati_pointwise`, `hasDerivAt_trace_HSHt`, `riccati_integral`: the identity
   `|H' - H S|^2 = |H'|^2 + tr (H A Hᵀ) - d/dt tr (H S Hᵀ)` and its integrated form.
2. `potU`, `accA`, `hessU`; `hasDerivAt_potU_line`, `hasDerivAt_gradLine` (the second derivative of
   `U` along a line is `hessU`), `hasDerivAt_potU_grad` (the gradient is `X * accA X`, so
   `X'' = X * accA X` is Newton's equation); `index_form_eq`, `index_form_nonneg`.
3. `riccati_S_symm`, `riccati_of_newton`.
4. `kernel_const`, `skew_of_quad_zero`, `skew_of_side_vectors`, `skew_mul_eq_zero`.
-/

open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral

namespace CollinearScattering
namespace RiccatiIndex

/-- Real `2 × 2` matrices. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ

/-- Squared Frobenius norm. -/
def frobSq (M : M2) : ℝ := (M * Mᵀ).trace

lemma frobSq_eq (M : M2) : frobSq M = M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 := by
  simp [frobSq, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring

lemma frobSq_nonneg (M : M2) : 0 ≤ frobSq M := by rw [frobSq_eq]; positivity

/-- Entrywise derivative of a matrix valued function at `t`. -/
def HasEntryDeriv (M : ℝ → M2) (M' : M2) (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun τ => M τ i j) (M' i j) t

lemma HasEntryDeriv.mul {M N : ℝ → M2} {M' N' : M2} {t : ℝ}
    (hM : HasEntryDeriv M M' t) (hN : HasEntryDeriv N N' t) :
    HasEntryDeriv (fun τ => M τ * N τ) (M' * N t + M t * N') t := by
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply]
  exact (HasDerivAt.sum (u := Finset.univ) (fun k _ => (hM i k).mul (hN k j))).congr_deriv
    (by simp [Finset.sum_add_distrib])

lemma HasEntryDeriv.transpose {M : ℝ → M2} {M' : M2} {t : ℝ} (hM : HasEntryDeriv M M' t) :
    HasEntryDeriv (fun τ => (M τ)ᵀ) M'ᵀ t := fun i j => hM j i

lemma HasEntryDeriv.trace {M : ℝ → M2} {M' : M2} {t : ℝ} (hM : HasEntryDeriv M M' t) :
    HasDerivAt (fun τ => (M τ).trace) M'.trace t :=
  HasDerivAt.sum (u := Finset.univ) fun i _ => hM i i

/-! ## 1. The pointwise identity and its integrated form -/

/-- Pointwise Riccati identity: if `S` is symmetric and `S' + S S = A`, then
`|H' - H S|^2 = |H'|^2 + tr (H A Hᵀ) - (tr (H' S Hᵀ) + tr (H S' Hᵀ) + tr (H S H'ᵀ))`, the last
bracket being the derivative of `tr (H S Hᵀ)` (`hasDerivAt_trace_HSHt`). -/
theorem riccati_pointwise (H H' S S' A : M2) (hS : Sᵀ = S) (hA : S' + S * S = A) :
    frobSq (H' - H * S) = frobSq H' + (H * A * Hᵀ).trace
      - ((H' * S * Hᵀ).trace + (H * S' * Hᵀ).trace + (H * S * H'ᵀ).trace) := by
  subst hA
  have h10 : S 1 0 = S 0 1 := by
    have := congrFun (congrFun hS 0) 1
    simpa [Matrix.transpose_apply] using this
  simp only [frobSq, Matrix.trace, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
    Matrix.add_apply, Fin.sum_univ_two, Matrix.diag_apply]
  rw [h10]
  ring

lemma hasDerivAt_trace_HSHt {H S : ℝ → M2} {H' S' : M2} {t : ℝ}
    (hH : HasEntryDeriv H H' t) (hS : HasEntryDeriv S S' t) :
    HasDerivAt (fun τ => (H τ * S τ * (H τ)ᵀ).trace)
      ((H' * S t * (H t)ᵀ).trace + (H t * S' * (H t)ᵀ).trace + (H t * S t * H'ᵀ).trace) t := by
  refine ((hH.mul hS).mul hH.transpose).trace.congr_deriv ?_
  simp only [Matrix.add_mul, Matrix.trace_add]

lemma continuous_restrict_of_entries {s : Set ℝ} {M : ℝ → M2}
    (h : ∀ i j, ContinuousOn (fun t => M t i j) s) : Continuous (s.restrict M) :=
  continuous_matrix fun i j => continuousOn_iff_continuous_restrict.1 (h i j)

lemma continuous_restrict_of_deriv {s : Set ℝ} {M : ℝ → M2} {M' : ℝ → M2}
    (h : ∀ t ∈ s, HasEntryDeriv M (M' t) t) : Continuous (s.restrict M) :=
  continuous_restrict_of_entries fun i j t ht => (h t ht i j).continuousAt.continuousWithinAt

lemma continuousOn_frobSq_sub {s : Set ℝ} {H H' S : ℝ → M2} (hH : Continuous (s.restrict H))
    (hH' : Continuous (s.restrict H')) (hS : Continuous (s.restrict S)) :
    ContinuousOn (fun t => frobSq (H' t - H t * S t)) s := by
  refine continuousOn_iff_continuous_restrict.2 ?_
  show Continuous fun x : s => ((s.restrict H' x - s.restrict H x * s.restrict S x) *
    (s.restrict H' x - s.restrict H x * s.restrict S x)ᵀ).trace
  fun_prop

/-- Integrated Riccati identity on `[a, b]` for a variation `H` vanishing at both ends. The
regularity hypotheses are `C^1` on the closed interval, stated entrywise. -/
theorem riccati_integral {a b : ℝ} {H H' S S' A : ℝ → M2}
    (hH : ∀ t ∈ uIcc a b, HasEntryDeriv H (H' t) t)
    (hSd : ∀ t ∈ uIcc a b, HasEntryDeriv S (S' t) t)
    (hH'c : ∀ i j, ContinuousOn (fun t => H' t i j) (uIcc a b))
    (hS'c : ∀ i j, ContinuousOn (fun t => S' t i j) (uIcc a b))
    (hsym : ∀ t ∈ uIcc a b, (S t)ᵀ = S t)
    (hric : ∀ t ∈ uIcc a b, S' t + S t * S t = A t)
    (ha : H a = 0) (hb : H b = 0) :
    ∫ t in a..b, frobSq (H' t - H t * S t)
      = ∫ t in a..b, (frobSq (H' t) + (H t * A t * (H t)ᵀ).trace) := by
  have cH := continuous_restrict_of_deriv hH
  have cS := continuous_restrict_of_deriv hSd
  have cH' := continuous_restrict_of_entries hH'c
  have cS' := continuous_restrict_of_entries hS'c
  have hL := continuousOn_frobSq_sub cH cH' cS
  have hD : ContinuousOn (fun t => (H' t * S t * (H t)ᵀ).trace + (H t * S' t * (H t)ᵀ).trace
      + (H t * S t * (H' t)ᵀ).trace) (uIcc a b) := by
    refine continuousOn_iff_continuous_restrict.2 ?_
    show Continuous fun x : uIcc a b =>
      ((uIcc a b).restrict H' x * (uIcc a b).restrict S x * ((uIcc a b).restrict H x)ᵀ).trace
      + ((uIcc a b).restrict H x * (uIcc a b).restrict S' x * ((uIcc a b).restrict H x)ᵀ).trace
      + ((uIcc a b).restrict H x * (uIcc a b).restrict S x * ((uIcc a b).restrict H' x)ᵀ).trace
    fun_prop
  have hFTC : ∫ t in a..b, ((H' t * S t * (H t)ᵀ).trace + (H t * S' t * (H t)ᵀ).trace
      + (H t * S t * (H' t)ᵀ).trace) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun t => (H t * S t * (H t)ᵀ).trace)
      (fun t ht => hasDerivAt_trace_HSHt (hH t ht) (hSd t ht)) hD.intervalIntegrable]
    simp [ha, hb]
  calc ∫ t in a..b, frobSq (H' t - H t * S t)
      = ∫ t in a..b, (frobSq (H' t - H t * S t) + ((H' t * S t * (H t)ᵀ).trace
          + (H t * S' t * (H t)ᵀ).trace + (H t * S t * (H' t)ᵀ).trace)) := by
        rw [integral_add hL.intervalIntegrable hD.intervalIntegrable, hFTC, add_zero]
    _ = ∫ t in a..b, (frobSq (H' t) + (H t * A t * (H t)ᵀ).trace) := by
        refine integral_congr fun t ht => ?_
        rw [riccati_pointwise _ _ _ _ _ (hsym t ht) (hric t ht)]
        ring

/-! ## 2. The potential, its Hessian, and the index form -/

variable {ι : Type*} [Fintype ι]

/-- Euclidean norm of a planar vector. -/
noncomputable def vnorm (v : Fin 2 → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)

/-- The potential `U(X) = Σ k_c / |X c|` (positive force function). -/
noncomputable def potU (k : ι → ℝ) (c : ι → Fin 2 → ℝ) (X : M2) : ℝ :=
  ∑ i, k i / vnorm (X *ᵥ c i)

/-- `A(X) = - Σ k_c c cᵀ / |X c|^3`. -/
noncomputable def accA (k : ι → ℝ) (c : ι → Fin 2 → ℝ) (X : M2) : M2 :=
  -∑ i, (k i / vnorm (X *ᵥ c i) ^ 3) • vecMulVec (c i) (c i)

/-- The positive part `3 Σ k_c ((X c)·(H c))^2 / |X c|^5` of the Hessian. -/
noncomputable def posTerm (k : ι → ℝ) (c : ι → Fin 2 → ℝ) (X H : M2) : ℝ :=
  3 * ∑ i, k i * ((X *ᵥ c i) ⬝ᵥ (H *ᵥ c i)) ^ 2 / vnorm (X *ᵥ c i) ^ 5

/-- The Hessian quadratic form `tr (H A Hᵀ) + 3 Σ k_c ((X c)·(H c))^2 / |X c|^5`. By
`hasDerivAt_gradLine` it is the second derivative of `U` along `X + s H` at `s = 0` when all
`X c ≠ 0`. -/
noncomputable def hessU (k : ι → ℝ) (c : ι → Fin 2 → ℝ) (X H : M2) : ℝ :=
  (H * accA k c X * Hᵀ).trace + posTerm k c X H

/-- The first derivative of `s ↦ U (X + s H)`, written out. -/
noncomputable def gradLine (k : ι → ℝ) (c : ι → Fin 2 → ℝ) (X H : M2) (s : ℝ) : ℝ :=
  ∑ i, k i * (-(((X *ᵥ c i) ⬝ᵥ (H *ᵥ c i)) + ((H *ᵥ c i) ⬝ᵥ (H *ᵥ c i)) * s) /
    Real.sqrt (((X *ᵥ c i) ⬝ᵥ (X *ᵥ c i)) + 2 * ((X *ᵥ c i) ⬝ᵥ (H *ᵥ c i)) * s
      + ((H *ᵥ c i) ⬝ᵥ (H *ᵥ c i)) * s ^ 2) ^ 3)

/-- Newton's equation in matrix form, `X'' = X A(X)`. It is Newton's law `X'' = ∇U(X)` for the
mass metric (Frobenius pairing) by `hasDerivAt_potU_grad`. -/
def IsNewtonAcc (k : ι → ℝ) (c : ι → Fin 2 → ℝ) (X Xdd : M2) : Prop := Xdd = X * accA k c X

lemma trace_mul_vecMulVec (P Q : M2) (u : Fin 2 → ℝ) :
    (P * vecMulVec u u * Qᵀ).trace = (P *ᵥ u) ⬝ᵥ (Q *ᵥ u) := by
  simp [Matrix.trace, Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Fin.sum_univ_two]
  ring

lemma trace_accA (k : ι → ℝ) (c : ι → Fin 2 → ℝ) (X P Q : M2) :
    (P * accA k c X * Qᵀ).trace
      = -∑ i, k i / vnorm (X *ᵥ c i) ^ 3 * ((P *ᵥ c i) ⬝ᵥ (Q *ᵥ c i)) := by
  simp only [accA, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, Finset.mul_sum,
    Finset.sum_mul, Matrix.trace_sum, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, trace_mul_vecMulVec]

lemma posTerm_nonneg (k : ι → ℝ) (c : ι → Fin 2 → ℝ) (X H : M2) (hk : ∀ i, 0 ≤ k i) :
    0 ≤ posTerm k c X H := by
  unfold posTerm
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => ?_)
  exact div_nonneg (mul_nonneg (hk i) (sq_nonneg _)) (pow_nonneg (Real.sqrt_nonneg _) 5)

lemma line_sq (X H : M2) (u : Fin 2 → ℝ) (s : ℝ) :
    ((X + s • H) *ᵥ u) ⬝ᵥ ((X + s • H) *ᵥ u)
      = (X *ᵥ u) ⬝ᵥ (X *ᵥ u) + 2 * ((X *ᵥ u) ⬝ᵥ (H *ᵥ u)) * s + ((H *ᵥ u) ⬝ᵥ (H *ᵥ u)) * s ^ 2 := by
  rw [add_mulVec, smul_mulVec]
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm (H *ᵥ u) (X *ᵥ u)]
  ring

lemma dot_self_pos {v : Fin 2 → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  have h0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  exact lt_of_le_of_ne h0 (fun h => hv (dotProduct_self_eq_zero.1 h.symm))

lemma hasDerivAt_quad (a b e s : ℝ) :
    HasDerivAt (fun s => a + 2 * b * s + e * s ^ 2) (2 * b + 2 * e * s) s := by
  have h := (((hasDerivAt_id' s).const_mul (2 * b)).const_add a).add
    ((hasDerivAt_pow 2 s).const_mul e)
  exact h.congr_deriv (by norm_num <;> ring)

lemma hasDerivAt_invSqrt (a b e s : ℝ) (hq : 0 < a + 2 * b * s + e * s ^ 2) :
    HasDerivAt (fun s => 1 / Real.sqrt (a + 2 * b * s + e * s ^ 2))
      (-(b + e * s) / Real.sqrt (a + 2 * b * s + e * s ^ 2) ^ 3) s := by
  have hr : 0 < Real.sqrt (a + 2 * b * s + e * s ^ 2) := Real.sqrt_pos.2 hq
  have h := ((hasDerivAt_quad a b e s).sqrt hq.ne').inv hr.ne'
  simp only [one_div]
  refine h.congr_deriv ?_
  field_simp
  try ring

lemma hasDerivAt_gradTerm (a b e : ℝ) (ha : 0 < a) :
    HasDerivAt (fun s => -(b + e * s) / Real.sqrt (a + 2 * b * s + e * s ^ 2) ^ 3)
      (-e / Real.sqrt a ^ 3 + 3 * b ^ 2 / Real.sqrt a ^ 5) 0 := by
  have hq0 : a + 2 * b * 0 + e * 0 ^ 2 = a := by ring
  have hr : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hs := (hasDerivAt_quad a b e 0).sqrt (by rw [hq0]; exact ha.ne')
  have hd := hs.fun_pow 3
  have hn := (((hasDerivAt_id' (0 : ℝ)).const_mul e).const_add b).fun_neg
  have h := hn.fun_div hd (by show Real.sqrt (a + 2 * b * 0 + e * 0 ^ 2) ^ 3 ≠ 0; rw [hq0]; exact (pow_pos hr 3).ne')
  refine h.congr_deriv ?_
  rw [hq0]
  norm_num
  field_simp
  try ring

lemma potU_line (k : ι → ℝ) (c : ι → Fin 2 → ℝ) (X H : M2) (s : ℝ) :
    potU k c (X + s • H) = ∑ i, k i * (1 / Real.sqrt (((X *ᵥ c i) ⬝ᵥ (X *ᵥ c i))
      + 2 * ((X *ᵥ c i) ⬝ᵥ (H *ᵥ c i)) * s + ((H *ᵥ c i) ⬝ᵥ (H *ᵥ c i)) * s ^ 2)) := by
  unfold potU vnorm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [line_sq, div_eq_mul_one_div]

/-- First derivative of `U` along the line `X + s H`, at every `s` where no `(X + s H) c`
vanishes. -/
theorem hasDerivAt_potU_line (k : ι → ℝ) (c : ι → Fin 2 → ℝ) (X H : M2) {s : ℝ}
    (hq : ∀ i, 0 < ((X + s • H) *ᵥ c i) ⬝ᵥ ((X + s • H) *ᵥ c i)) :
    HasDerivAt (fun s => potU k c (X + s • H)) (gradLine k c X H s) s := by
  have : (fun s => potU k c (X + s • H)) = fun s => ∑ i, k i * (1 / Real.sqrt
      (((X *ᵥ c i) ⬝ᵥ (X *ᵥ c i)) + 2 * ((X *ᵥ c i) ⬝ᵥ (H *ᵥ c i)) * s
        + ((H *ᵥ c i) ⬝ᵥ (H *ᵥ c i)) * s ^ 2)) := funext fun s => potU_line k c X H s
  rw [this]
  exact HasDerivAt.fun_sum fun i _ =>
    (hasDerivAt_invSqrt _ _ _ s (by rw [← line_sq]; exact hq i)).const_mul (k i)

/-- The first derivative formula holds on a neighbourhood of `s = 0` when all `X c ≠ 0`. -/
theorem eventually_hasDerivAt_potU_line (k : ι → ℝ) (c : ι → Fin 2 → ℝ) (X H : M2)
    (hX : ∀ i, X *ᵥ c i ≠ 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s => potU k c (X + s • H)) (gradLine k c X H s) s := by
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, 0 < ((X + s • H) *ᵥ c i) ⬝ᵥ ((X + s • H) *ᵥ c i) := by
    rw [Filter.eventually_all]
    intro i
    have hcont : Continuous fun s : ℝ => ((X + s • H) *ᵥ c i) ⬝ᵥ ((X + s • H) *ᵥ c i) := by
      simp only [line_sq]; fun_prop
    exact continuousAt_const.eventually_lt hcont.continuousAt
      (by simpa using dot_self_pos (hX i))
  exact hev.mono fun s hs => hasDerivAt_potU_line k c X H hs

/-- Second derivative: the derivative at `0` of the first derivative is `hessU`. Together with
`eventually_hasDerivAt_potU_line` this says `D²U(X)[H,H] = tr (H A Hᵀ) + 3 Σ ...`. -/
theorem hasDerivAt_gradLine (k : ι → ℝ) (c : ι → Fin 2 → ℝ) (X H : M2)
    (hX : ∀ i, X *ᵥ c i ≠ 0) :
    HasDerivAt (gradLine k c X H) (hessU k c X H) 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hasDerivAt_gradTerm ((X *ᵥ c i) ⬝ᵥ (X *ᵥ c i)) ((X *ᵥ c i) ⬝ᵥ (H *ᵥ c i))
      ((H *ᵥ c i) ⬝ᵥ (H *ᵥ c i)) (dot_self_pos (hX i))).const_mul (k i)
  refine h.congr_deriv ?_
  rw [hessU, posTerm, trace_accA]
  simp only [vnorm]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Gradient: the derivative of `U` at `X` in the direction `H` is `tr ((X A(X)) Hᵀ)`, the
Frobenius pairing of `X * accA X` with `H`. Hence `X'' = X * accA X` is Newton's equation. -/
theorem hasDerivAt_potU_grad (k : ι → ℝ) (c : ι → Fin 2 → ℝ) (X H : M2)
    (hX : ∀ i, X *ᵥ c i ≠ 0) :
    HasDerivAt (fun s : ℝ => potU k c (X + s • H)) ((X * accA k c X * Hᵀ).trace) 0 := by
  have h := hasDerivAt_potU_line k c X H (s := 0) (fun i => by simpa using dot_self_pos (hX i))
  refine h.congr_deriv ?_
  rw [trace_accA, gradLine]
  simp only [vnorm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  norm_num
  ring

/-- The index form equals the integral of a sum of squares: for a zero angular momentum Riccati
matrix `S` (`S` symmetric, `S' + S S = A(X)`) and a variation vanishing at both ends,
`∫ (|H'|^2 + D²U(X)[H,H]) = ∫ (|H' - H S|^2 + 3 Σ k_c ((X c)·(H c))^2/|X c|^5)`. -/
theorem index_form_eq {a b : ℝ} (k : ι → ℝ) (c : ι → Fin 2 → ℝ) {X H H' S S' : ℝ → M2}
    (hH : ∀ t ∈ uIcc a b, HasEntryDeriv H (H' t) t)
    (hSd : ∀ t ∈ uIcc a b, HasEntryDeriv S (S' t) t)
    (hH'c : ∀ i j, ContinuousOn (fun t => H' t i j) (uIcc a b))
    (hS'c : ∀ i j, ContinuousOn (fun t => S' t i j) (uIcc a b))
    (hsym : ∀ t ∈ uIcc a b, (S t)ᵀ = S t)
    (hric : ∀ t ∈ uIcc a b, S' t + S t * S t = accA k c (X t))
    (hP : IntervalIntegrable (fun t => posTerm k c (X t) (H t)) volume a b)
    (ha : H a = 0) (hb : H b = 0) :
    ∫ t in a..b, (frobSq (H' t) + hessU k c (X t) (H t))
      = ∫ t in a..b, (frobSq (H' t - H t * S t) + posTerm k c (X t) (H t)) := by
  have cH := continuous_restrict_of_deriv hH
  have cS := continuous_restrict_of_deriv hSd
  have cH' := continuous_restrict_of_entries hH'c
  have cS' := continuous_restrict_of_entries hS'c
  have hL := continuousOn_frobSq_sub cH cH' cS
  have hF0 : ContinuousOn (fun t => frobSq (H' t) + (H t * (S' t + S t * S t) * (H t)ᵀ).trace)
      (uIcc a b) := by
    refine continuousOn_iff_continuous_restrict.2 ?_
    show Continuous fun x : uIcc a b =>
      ((uIcc a b).restrict H' x * ((uIcc a b).restrict H' x)ᵀ).trace
      + ((uIcc a b).restrict H x * ((uIcc a b).restrict S' x
        + (uIcc a b).restrict S x * (uIcc a b).restrict S x) * ((uIcc a b).restrict H x)ᵀ).trace
    fun_prop
  have hF : ContinuousOn (fun t => frobSq (H' t) + (H t * accA k c (X t) * (H t)ᵀ).trace)
      (uIcc a b) := hF0.congr fun t ht => by simp only [hric t ht]
  calc ∫ t in a..b, (frobSq (H' t) + hessU k c (X t) (H t))
      = ∫ t in a..b, ((frobSq (H' t) + (H t * accA k c (X t) * (H t)ᵀ).trace)
          + posTerm k c (X t) (H t)) := by
        congr 1; funext t; rw [hessU]; ring
    _ = (∫ t in a..b, (frobSq (H' t) + (H t * accA k c (X t) * (H t)ᵀ).trace))
          + ∫ t in a..b, posTerm k c (X t) (H t) := integral_add hF.intervalIntegrable hP
    _ = (∫ t in a..b, frobSq (H' t - H t * S t)) + ∫ t in a..b, posTerm k c (X t) (H t) := by
        rw [riccati_integral (A := fun t => accA k c (X t)) hH hSd hH'c hS'c hsym hric ha hb]
    _ = ∫ t in a..b, (frobSq (H' t - H t * S t) + posTerm k c (X t) (H t)) :=
        (integral_add hL.intervalIntegrable hP).symm

/-- Nonnegativity of the index form (`k_c ≥ 0`, `a ≤ b`). -/
theorem index_form_nonneg {a b : ℝ} (hab : a ≤ b) (k : ι → ℝ) (c : ι → Fin 2 → ℝ)
    (hk : ∀ i, 0 ≤ k i) {X H H' S S' : ℝ → M2}
    (hH : ∀ t ∈ uIcc a b, HasEntryDeriv H (H' t) t)
    (hSd : ∀ t ∈ uIcc a b, HasEntryDeriv S (S' t) t)
    (hH'c : ∀ i j, ContinuousOn (fun t => H' t i j) (uIcc a b))
    (hS'c : ∀ i j, ContinuousOn (fun t => S' t i j) (uIcc a b))
    (hsym : ∀ t ∈ uIcc a b, (S t)ᵀ = S t)
    (hric : ∀ t ∈ uIcc a b, S' t + S t * S t = accA k c (X t))
    (hP : IntervalIntegrable (fun t => posTerm k c (X t) (H t)) volume a b)
    (ha : H a = 0) (hb : H b = 0) :
    0 ≤ ∫ t in a..b, (frobSq (H' t) + hessU k c (X t) (H t)) := by
  rw [index_form_eq k c hH hSd hH'c hS'c hsym hric hP ha hb]
  exact integral_nonneg hab fun t _ => add_nonneg (frobSq_nonneg _) (posTerm_nonneg k c _ _ hk)

/-! ## 3. Symmetry of `S = X⁻¹ X'` and the Riccati equation -/

/-- Zero angular momentum (`X' Xᵀ` symmetric) makes `S = X⁻¹ X'` symmetric. -/
theorem riccati_S_symm {X Xd : M2} (hX : IsUnit X.det) (hJ : (Xd * Xᵀ)ᵀ = Xd * Xᵀ) :
    (X⁻¹ * Xd)ᵀ = X⁻¹ * Xd := by
  have h1 : X * Xdᵀ = Xd * Xᵀ := by simpa [Matrix.transpose_mul] using hJ
  have hXt : IsUnit Xᵀ.det := by rwa [Matrix.det_transpose]
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  calc Xdᵀ * Xᵀ⁻¹ = X⁻¹ * (X * Xdᵀ) * Xᵀ⁻¹ := by
        rw [Matrix.nonsing_inv_mul_cancel_left _ _ hX]
    _ = X⁻¹ * (Xd * Xᵀ) * Xᵀ⁻¹ := by rw [h1]
    _ = X⁻¹ * Xd := by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hXt]

lemma differentiableAt_inv_entry {X : ℝ → M2} {Xd : M2} {t : ℝ} (hX : HasEntryDeriv X Xd t)
    (hdet : (X t).det ≠ 0) (i j : Fin 2) :
    DifferentiableAt ℝ (fun τ => (X τ)⁻¹ i j) t := by
  have hd : ∀ i j, DifferentiableAt ℝ (fun τ => X τ i j) t := fun i j => (hX i j).differentiableAt
  have hdetd : DifferentiableAt ℝ (fun τ => (X τ).det) t := by
    simp only [Matrix.det_fin_two]
    exact ((hd 0 0).mul (hd 1 1)).sub ((hd 0 1).mul (hd 1 0))
  have hD : DifferentiableAt ℝ (fun τ => ((X τ).det)⁻¹) t := hdetd.inv hdet
  have key : (fun τ => (X τ)⁻¹ i j) = fun τ => ((X τ).det)⁻¹ * (X τ).adjugate i j := by
    funext τ
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  rw [key]
  refine hD.mul ?_
  simp only [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp <;> first
    | exact hd _ _
    | exact (hd _ _).neg
    | exact differentiableAt_neg_iff.2 (hd _ _)

lemma continuousAt_det {X : ℝ → M2} {Xd : M2} {t : ℝ} (hX : HasEntryDeriv X Xd t) :
    ContinuousAt (fun τ => (X τ).det) t := by
  simp only [Matrix.det_fin_two]
  exact ((hX 0 0).continuousAt.mul (hX 1 1).continuousAt).sub
    ((hX 0 1).continuousAt.mul (hX 1 0).continuousAt)

/-- If `X'' = X A` and `X` is invertible at `t`, then `S = X⁻¹ X'` is differentiable at `t`
with `S' + S S = A`. -/
theorem riccati_of_newton {X Xd : ℝ → M2} {Xdd A : M2} {t : ℝ}
    (hX : HasEntryDeriv X (Xd t) t) (hXd : HasEntryDeriv Xd Xdd t)
    (hdet : (X t).det ≠ 0) (hN : Xdd = X t * A) :
    ∃ S' : M2, HasEntryDeriv (fun τ => (X τ)⁻¹ * Xd τ) S' t ∧
      S' + ((X t)⁻¹ * Xd t) * ((X t)⁻¹ * Xd t) = A := by
  have hdetU : IsUnit (X t).det := isUnit_iff_ne_zero.2 hdet
  have hSd : ∀ i j, DifferentiableAt ℝ (fun τ => ((X τ)⁻¹ * Xd τ) i j) t := by
    intro i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((differentiableAt_inv_entry hX hdet i 0).mul (hXd 0 j).differentiableAt).add
      ((differentiableAt_inv_entry hX hdet i 1).mul (hXd 1 j).differentiableAt)
  let S' : M2 := Matrix.of fun i j => deriv (fun τ => ((X τ)⁻¹ * Xd τ) i j) t
  have hS : HasEntryDeriv (fun τ => (X τ)⁻¹ * Xd τ) S' t := fun i j => (hSd i j).hasDerivAt
  refine ⟨S', hS, ?_⟩
  have hev : ∀ᶠ τ in 𝓝 t, X τ * ((X τ)⁻¹ * Xd τ) = Xd τ :=
    ((continuousAt_det hX).eventually_ne hdet).mono fun τ hτ =>
      Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 hτ)
  have hprod := hX.mul hS
  have heq : Xd t * ((X t)⁻¹ * Xd t) + X t * S' = Xdd := by
    ext i j
    exact (hprod i j).unique ((hXd i j).congr_of_eventuallyEq (hev.mono fun τ hτ => congrFun (congrFun hτ i) j))
  have hXS : Xd t = X t * ((X t)⁻¹ * Xd t) := (Matrix.mul_nonsing_inv_cancel_left _ _ hdetU).symm
  have h2 : X t * (S' + ((X t)⁻¹ * Xd t) * ((X t)⁻¹ * Xd t)) = X t * A := by
    rw [← hN, ← heq, Matrix.mul_add, ← Matrix.mul_assoc, ← hXS, add_comm]
  calc S' + ((X t)⁻¹ * Xd t) * ((X t)⁻¹ * Xd t)
      = (X t)⁻¹ * (X t * (S' + ((X t)⁻¹ * Xd t) * ((X t)⁻¹ * Xd t))) :=
        (Matrix.nonsing_inv_mul_cancel_left _ _ hdetU).symm
    _ = (X t)⁻¹ * (X t * A) := by rw [h2]
    _ = A := Matrix.nonsing_inv_mul_cancel_left _ _ hdetU

/-! ## 4. Kernel algebra -/

lemma hasEntryDeriv_mul_inv_zero {X J : ℝ → M2} {Xd Jd S : M2} {t : ℝ}
    (hX : HasEntryDeriv X Xd t) (hJ : HasEntryDeriv J Jd t) (hdet : (X t).det ≠ 0)
    (hXS : Xd = X t * S) (hJS : Jd = J t * S) :
    HasEntryDeriv (fun τ => J τ * (X τ)⁻¹) 0 t := by
  have hdetU : IsUnit (X t).det := isUnit_iff_ne_zero.2 hdet
  have hKd : ∀ i j, DifferentiableAt ℝ (fun τ => (J τ * (X τ)⁻¹) i j) t := by
    intro i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hJ i 0).differentiableAt.mul (differentiableAt_inv_entry hX hdet 0 j)).add
      ((hJ i 1).differentiableAt.mul (differentiableAt_inv_entry hX hdet 1 j))
  let K' : M2 := Matrix.of fun i j => deriv (fun τ => (J τ * (X τ)⁻¹) i j) t
  have hK : HasEntryDeriv (fun τ => J τ * (X τ)⁻¹) K' t := fun i j => (hKd i j).hasDerivAt
  have hev : ∀ᶠ τ in 𝓝 t, J τ * (X τ)⁻¹ * X τ = J τ :=
    ((continuousAt_det hX).eventually_ne hdet).mono fun τ hτ =>
      Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.2 hτ)
  have hprod := hK.mul hX
  have heq : K' * X t + J t * (X t)⁻¹ * Xd = Jd := by
    ext i j
    exact (hprod i j).unique ((hJ i j).congr_of_eventuallyEq (hev.mono fun τ hτ => congrFun (congrFun hτ i) j))
  have hJd : J t * (X t)⁻¹ * Xd = Jd := by
    rw [hXS, hJS, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_right _ _ hdetU]
  rw [hJd] at heq
  have hK0 : K' * X t = 0 := by simpa using heq
  have hK'0 : K' = 0 := by
    calc K' = K' * X t * (X t)⁻¹ := (Matrix.mul_nonsing_inv_cancel_right _ _ hdetU).symm
      _ = 0 := by rw [hK0, Matrix.zero_mul]
  rw [hK'0] at hK
  exact hK

/-- If `J' = J S` and `X' = X S` on `[a, b]`, with `X` invertible there, then `J X⁻¹` is constant:
`J = K X` for a constant matrix `K`. -/
theorem kernel_const {a b : ℝ} {X Xd J Jd S : ℝ → M2}
    (hX : ∀ t ∈ Icc a b, HasEntryDeriv X (Xd t) t)
    (hJ : ∀ t ∈ Icc a b, HasEntryDeriv J (Jd t) t)
    (hdet : ∀ t ∈ Icc a b, (X t).det ≠ 0)
    (hXS : ∀ t ∈ Icc a b, Xd t = X t * S t)
    (hJS : ∀ t ∈ Icc a b, Jd t = J t * S t) :
    ∃ K : M2, ∀ t ∈ Icc a b, J t = K * X t := by
  refine ⟨J a * (X a)⁻¹, fun t ht => ?_⟩
  have hconst : J t * (X t)⁻¹ = J a * (X a)⁻¹ := by
    ext i j
    have hderiv : ∀ x ∈ Icc a b, HasDerivAt (fun τ => (J τ * (X τ)⁻¹) i j) 0 x := fun x hx =>
      hasEntryDeriv_mul_inv_zero (hX x hx) (hJ x hx) (hdet x hx) (hXS x hx) (hJS x hx) i j
    exact constant_of_has_deriv_right_zero
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (Ico_subset_Icc_self hx)).hasDerivWithinAt) t ht
  calc J t = J t * (X t)⁻¹ * X t :=
        (Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.2 (hdet t ht))).symm
    _ = J a * (X a)⁻¹ * X t := by rw [hconst]

/-- A real `2 × 2` matrix whose quadratic form vanishes at `p`, `q` and `q - p`, with `p`, `q`
independent, is skew. -/
theorem skew_of_quad_zero (K : M2) (p q : Fin 2 → ℝ) (hpq : p 0 * q 1 - p 1 * q 0 ≠ 0)
    (hp : p ⬝ᵥ (K *ᵥ p) = 0) (hq : q ⬝ᵥ (K *ᵥ q) = 0)
    (hd : (q - p) ⬝ᵥ (K *ᵥ (q - p)) = 0) : Kᵀ = -K := by
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.sub_apply] at hp hq hd
  have hD : (p 0 * q 1 - p 1 * q 0) ^ 2 ≠ 0 := pow_ne_zero 2 hpq
  have h00 : (p 0 * q 1 - p 1 * q 0) ^ 2 * K 0 0 = 0 := by
    linear_combination (q 1 ^ 2 - q 1 * p 1) * hp + (p 1 ^ 2 - q 1 * p 1) * hq + q 1 * p 1 * hd
  have h11 : (p 0 * q 1 - p 1 * q 0) ^ 2 * K 1 1 = 0 := by
    linear_combination (q 0 ^ 2 - p 0 * q 0) * hp + (p 0 ^ 2 - p 0 * q 0) * hq + p 0 * q 0 * hd
  have h01 : (p 0 * q 1 - p 1 * q 0) ^ 2 * (K 0 1 + K 1 0) = 0 := by
    linear_combination (q 1 * p 0 + p 1 * q 0 - 2 * q 1 * q 0) * hp
      + (q 1 * p 0 + p 1 * q 0 - 2 * p 1 * p 0) * hq - (q 1 * p 0 + p 1 * q 0) * hd
  have k00 := (mul_eq_zero.1 h00).resolve_left hD
  have k11 := (mul_eq_zero.1 h11).resolve_left hD
  have k01 := (mul_eq_zero.1 h01).resolve_left hD
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply] <;> linarith

/-- Version with side vectors: if `X` is invertible, `u`, `v` independent, and
`(X c)·(K X c) = 0` for `c = u, v, v - u`, then `K` is skew. -/
theorem skew_of_side_vectors (K X : M2) (u v : Fin 2 → ℝ) (hX : X.det ≠ 0)
    (huv : u 0 * v 1 - u 1 * v 0 ≠ 0)
    (hu : (X *ᵥ u) ⬝ᵥ (K *ᵥ (X *ᵥ u)) = 0) (hv : (X *ᵥ v) ⬝ᵥ (K *ᵥ (X *ᵥ v)) = 0)
    (hvu : (X *ᵥ (v - u)) ⬝ᵥ (K *ᵥ (X *ᵥ (v - u))) = 0) : Kᵀ = -K := by
  refine skew_of_quad_zero K (X *ᵥ u) (X *ᵥ v) ?_ hu hv ?_
  · have : (X *ᵥ u) 0 * (X *ᵥ v) 1 - (X *ᵥ u) 1 * (X *ᵥ v) 0
        = X.det * (u 0 * v 1 - u 1 * v 0) := by
      simp [mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring
    rw [this]; exact mul_ne_zero hX huv
  · rwa [Matrix.mulVec_sub] at hvu

/-- A skew real `2 × 2` matrix `K` with `K B = 0` for a nonzero matrix `B` is zero. -/
theorem skew_mul_eq_zero (K B : M2) (hK : Kᵀ = -K) (hKB : K * B = 0) (hB : B ≠ 0) : K = 0 := by
  have e := fun i j => congrFun (congrFun hK i) j
  have k00 : K 0 0 = 0 := by
    have := e 0 0; simp [Matrix.transpose_apply] at this; linarith
  have k11 : K 1 1 = 0 := by
    have := e 1 1; simp [Matrix.transpose_apply] at this; linarith
  have k10 : K 1 0 = -K 0 1 := by
    have := e 0 1; simp [Matrix.transpose_apply] at this; linarith
  by_contra hne
  have h01 : K 0 1 ≠ 0 := by
    intro h; apply hne; ext i j
    fin_cases i <;> fin_cases j <;> simp [k00, k11, k10, h]
  apply hB
  ext i j
  have r0 := congrFun (congrFun hKB 0) j
  have r1 := congrFun (congrFun hKB 1) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply, k00, k11, k10] at r0 r1
  have hb1 : B 1 j = 0 := by
    have : K 0 1 * B 1 j = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left h01
  have hb0 : B 0 j = 0 := by
    have : K 0 1 * B 0 j = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left h01
  fin_cases i <;> simp [hb0, hb1]

end RiccatiIndex
end CollinearScattering
