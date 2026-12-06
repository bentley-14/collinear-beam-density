/-
The physical kernel statement from the matrix kernel statement.

Mass orthonormal Jacobi columns. With `μ₁ = m₀ m₁ / (m₀ + m₁)`, `μ₂ = (m₀ + m₁) m₂ / M`
(`M = m₀ + m₁ + m₂`), `s₁ = √μ₁`, `s₂ = √μ₂`, the configuration `q` goes to the matrix
`X = Σ_k q_k w_kᵀ` with weight vectors
`w₀ = (-s₁, -s₂ m₀/(m₀+m₁))`, `w₁ = (s₁, -s₂ m₁/(m₀+m₁))`, `w₂ = (0, s₂)`,
so that the columns of `X` are `s₁ (q₁ - q₀)` and `s₂ (q₂ - (m₀ q₀ + m₁ q₁)/(m₀+m₁))`.
Their Gram matrix is `diag m - m mᵀ / M`. The labels are `c_a = w_i/m_i - w_j/m_j` for the
pairs `(i, j) = (0,1), (0,2), (1,2)`, with weights `k_a = G m_i m_j`; then `X c_a = q_i - q_j`,
`c₂ = c₁ - c₀`, Newton's equations become `X'' = X A(X)` and the Jacobi equation becomes
`J'' = jacobiAcc X J`. Time is shifted by `1`.
-/
import CollinearScattering.FullImageSpine
import CollinearScattering.CutoffKernel

open Filter Topology Set Matrix

namespace CollinearScattering.FullImage

open CollinearScattering.RiccatiIndex

noncomputable section

namespace PK

variable {m : Fin 3 → ℝ}

/-- `s₁ = √(m₀ m₁ / (m₀ + m₁))`. -/
def s1 (m : Fin 3 → ℝ) : ℝ := √(m 0 * m 1 / (m 0 + m 1))

/-- `s₂ = √((m₀ + m₁) m₂ / M)`. -/
def s2 (m : Fin 3 → ℝ) : ℝ := √((m 0 + m 1) * m 2 / (m 0 + m 1 + m 2))

/-- Coefficients of `s₁` in the weight vectors. -/
def eps : Fin 3 → ℝ := ![-1, 1, 0]

/-- Coefficients of `s₂` in the weight vectors. -/
def eta (m : Fin 3 → ℝ) : Fin 3 → ℝ := ![-(m 0 / (m 0 + m 1)), -(m 1 / (m 0 + m 1)), 1]

/-- The weight vectors `w_k`. -/
def wv (m : Fin 3 → ℝ) (k : Fin 3) : Fin 2 → ℝ := ![eps k * s1 m, eta m k * s2 m]

/-- The Jacobi matrix `Σ_k v_k w_kᵀ`. -/
def jac (m : Fin 3 → ℝ) (v : Fin 3 → Pt) : M2 := Matrix.of fun r col => ∑ k, v k r * wv m k col

/-- First body of the pair `a`. -/
def pa : Fin 3 → Fin 3 := ![0, 0, 1]

/-- Second body of the pair `a`. -/
def pb : Fin 3 → Fin 3 := ![1, 2, 2]

/-- The label vectors `c_a = w_i / m_i - w_j / m_j`. -/
def lab (m : Fin 3 → ℝ) (a : Fin 3) : Fin 2 → ℝ :=
  (1 / m (pa a)) • wv m (pa a) - (1 / m (pb a)) • wv m (pb a)

/-- The weights `k_a = G m_i m_j`. -/
def kw (G : ℝ) (m : Fin 3 → ℝ) (a : Fin 3) : ℝ := G * m (pa a) * m (pb a)

/-- A bound for the entries of the weight vectors. -/
def wB (m : Fin 3 → ℝ) : ℝ := ∑ k, (|wv m k 0| + |wv m k 1|)

lemma s1_pos (hm : ∀ i, 0 < m i) : 0 < s1 m := by
  have := hm 0; have := hm 1
  exact Real.sqrt_pos.2 (by positivity)

lemma s2_pos (hm : ∀ i, 0 < m i) : 0 < s2 m := by
  have := hm 0; have := hm 1; have := hm 2
  exact Real.sqrt_pos.2 (by positivity)

lemma s1_sq (hm : ∀ i, 0 < m i) : s1 m * s1 m = m 0 * m 1 / (m 0 + m 1) := by
  have := hm 0; have := hm 1
  exact Real.mul_self_sqrt (by positivity)

lemma s2_sq (hm : ∀ i, 0 < m i) :
    s2 m * s2 m = (m 0 + m 1) * m 2 / (m 0 + m 1 + m 2) := by
  have := hm 0; have := hm 1; have := hm 2
  exact Real.mul_self_sqrt (by positivity)

lemma wv_dot (k l : Fin 3) :
    wv m k ⬝ᵥ wv m l = eps k * eps l * (s1 m * s1 m) + eta m k * eta m l * (s2 m * s2 m) := by
  simp [wv, dotProduct, Fin.sum_univ_two] <;> ring

/-- The Gram matrix of the weight vectors is `diag m - m mᵀ / M`. -/
lemma gram (hm : ∀ i, 0 < m i) (k l : Fin 3) :
    wv m k ⬝ᵥ wv m l = (if k = l then m k else 0) - m k * m l / (m 0 + m 1 + m 2) := by
  have h0 := hm 0; have h1 := hm 1; have h2 := hm 2
  have h01 : m 0 + m 1 ≠ 0 := by positivity
  have h012 : m 0 + m 1 + m 2 ≠ 0 := by positivity
  rw [wv_dot, s1_sq hm, s2_sq hm]
  fin_cases k <;> fin_cases l <;> simp [eps, eta] <;> field_simp <;> ring

lemma w_lab (hm : ∀ i, 0 < m i) (k a : Fin 3) :
    wv m k ⬝ᵥ lab m a = (if k = pa a then 1 else 0) - (if k = pb a then 1 else 0) := by
  have h0 := hm 0; have h1 := hm 1; have h2 := hm 2
  have h012 : m 0 + m 1 + m 2 ≠ 0 := by positivity
  simp only [lab, dotProduct_sub, dotProduct_smul, smul_eq_mul, gram hm]
  fin_cases k <;> fin_cases a <;> simp [pa, pb] <;> field_simp <;> ring

lemma jac_mulVec_apply (v : Fin 3 → Pt) (c : Fin 2 → ℝ) (r : Fin 2) :
    (jac m v *ᵥ c) r = ∑ k, (wv m k ⬝ᵥ c) * v k r := by
  simp [jac, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

/-- `X c_a` is the displacement `q_i - q_j` of the pair `a`. -/
lemma jac_mulVec_lab (hm : ∀ i, 0 < m i) (v : Fin 3 → Pt) (a : Fin 3) :
    jac m v *ᵥ lab m a = WithLp.ofLp (v (pa a) - v (pb a)) := by
  ext r
  rw [jac_mulVec_apply]
  simp only [w_lab hm]
  fin_cases a <;> simp [Fin.sum_univ_three, pa, pb] <;> ring

lemma vnorm_ofLp (x : Pt) : vnorm (WithLp.ofLp x) = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, vnorm]
  congr 1
  simp [dotProduct, Fin.sum_univ_two, sq]

lemma lab_two : lab m 2 = lab m 1 - lab m 0 := by
  ext col
  simp [lab, pa, pb]

lemma lab_indep (hm : ∀ i, 0 < m i) : lab m 0 0 * lab m 1 1 - lab m 0 1 * lab m 1 0 ≠ 0 := by
  have h0 := hm 0; have h1 := hm 1; have h2 := hm 2
  have h01 : m 0 + m 1 ≠ 0 := by positivity
  have e : lab m 0 0 * lab m 1 1 - lab m 0 1 * lab m 1 0 =
      s1 m * s2 m * ((1 / m 0 + 1 / m 1) * (1 / (m 0 + m 1) + 1 / m 2)) := by
    simp [lab, pa, pb, wv, eps, eta] <;> field_simp <;> ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero (s1_pos hm).ne' (s2_pos hm).ne') (by positivity)

lemma jac_mul_accA (hm : ∀ i, 0 < m i) (G : ℝ) (v q : Fin 3 → Pt) :
    jac m v * accA (kw G m) (lab m) (jac m q) =
      -∑ a, (kw G m a / ‖q (pa a) - q (pb a)‖ ^ 3) •
        vecMulVec (WithLp.ofLp (v (pa a) - v (pb a))) (lab m a) := by
  simp only [accA, Matrix.mul_neg, Matrix.mul_sum, Matrix.mul_smul, Matrix.mul_vecMulVec,
    jac_mulVec_lab hm, vnorm_ofLp]

/-- Newton's equations in Jacobi columns: `Jac(accel q) = X A(X)`. -/
lemma jac_accel (hm : ∀ i, 0 < m i) (G : ℝ) (q : Fin 3 → Pt) (hq : ∀ i j, i ≠ j → q i ≠ q j) :
    jac m (accel G m q) = jac m q * accA (kw G m) (lab m) (jac m q) := by
  rw [jac_mul_accA hm]
  have h0 := (hm 0).ne'; have h1 := (hm 1).ne'; have h2 := (hm 2).ne'
  have h10 : ‖q 1 - q 0‖ = ‖q 0 - q 1‖ := norm_sub_rev _ _
  have h20 : ‖q 2 - q 0‖ = ‖q 0 - q 2‖ := norm_sub_rev _ _
  have h21 : ‖q 2 - q 1‖ = ‖q 1 - q 2‖ := norm_sub_rev _ _
  have n01 : ‖q 0 - q 1‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hq 0 1 (by decide)))
  have n02 : ‖q 0 - q 2‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hq 0 2 (by decide)))
  have n12 : ‖q 1 - q 2‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hq 1 2 (by decide)))
  ext r col
  simp [jac, accel, vecMulVec, Fin.sum_univ_three, lab, kw, pa, pb, h10, h20, h21]
  field_simp
  ring

/-- The Jacobi equation in Jacobi columns: `Jac(daccel q J) = jacobiAcc X (Jac J)`. -/
lemma jac_daccel (hm : ∀ i, 0 < m i) (G : ℝ) (q Jv : Fin 3 → Pt)
    (hq : ∀ i j, i ≠ j → q i ≠ q j) :
    jac m (daccel G m q Jv) = jacobiAcc (kw G m) (lab m) (jac m q) (jac m Jv) := by
  rw [jacobiAcc, jac_mul_accA hm]
  simp only [jac_mulVec_lab hm, vnorm_ofLp]
  have h0 := (hm 0).ne'; have h1 := (hm 1).ne'; have h2 := (hm 2).ne'
  have h10 : ‖q 1 - q 0‖ = ‖q 0 - q 1‖ := norm_sub_rev _ _
  have h20 : ‖q 2 - q 0‖ = ‖q 0 - q 2‖ := norm_sub_rev _ _
  have h21 : ‖q 2 - q 1‖ = ‖q 1 - q 2‖ := norm_sub_rev _ _
  have n01 : ‖q 0 - q 1‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hq 0 1 (by decide)))
  have n02 : ‖q 0 - q 2‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hq 0 2 (by decide)))
  have n12 : ‖q 1 - q 2‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hq 1 2 (by decide)))
  ext r col
  simp [jac, daccel, vecMulVec, Fin.sum_univ_three, Fin.sum_univ_two, lab, kw, pa, pb, h10, h20,
    h21, dotProduct, PiLp.inner_apply]
  field_simp
  ring

lemma jac_mul_transpose (p q : Fin 3 → Pt) (r s : Fin 2) :
    (jac m p * (jac m q)ᵀ) r s = ∑ k, ∑ l, p k r * q l s * (wv m k ⬝ᵥ wv m l) := by
  simp [jac, Matrix.mul_apply, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

/-- Zero angular momentum of a centred configuration makes `X' Xᵀ` symmetric. -/
lemma jac_sym (hm : ∀ i, 0 < m i) (p q : Fin 3 → Pt) (hc : ∑ i, m i • q i = 0)
    (hL : angMom m q p = 0) :
    (jac m p * (jac m q)ᵀ)ᵀ = jac m p * (jac m q)ᵀ := by
  have hc0 : m 0 * q 0 0 + m 1 * q 1 0 + m 2 * q 2 0 = 0 := by
    have := congrArg (fun v : Pt => v 0) hc
    simpa [Fin.sum_univ_three] using this
  have hc1 : m 0 * q 0 1 + m 1 * q 1 1 + m 2 * q 2 1 = 0 := by
    have := congrArg (fun v : Pt => v 1) hc
    simpa [Fin.sum_univ_three] using this
  have hL' : m 0 * (q 0 0 * p 0 1 - q 0 1 * p 0 0) + m 1 * (q 1 0 * p 1 1 - q 1 1 * p 1 0) +
      m 2 * (q 2 0 * p 2 1 - q 2 1 * p 2 0) = 0 := by
    have e : angMom m q p = m 0 * (q 0 0 * p 0 1 - q 0 1 * p 0 0) +
        m 1 * (q 1 0 * p 1 1 - q 1 1 * p 1 0) + m 2 * (q 2 0 * p 2 1 - q 2 1 * p 2 0) := by
      simp [angMom, cross, perp, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring
    rw [← e]; exact hL
  have key : (jac m p * (jac m q)ᵀ) 1 0 = (jac m p * (jac m q)ᵀ) 0 1 := by
    rw [jac_mul_transpose, jac_mul_transpose]
    simp only [gram hm]
    simp [Fin.sum_univ_three]
    linear_combination hL' - (m 0 * p 0 1 + m 1 * p 1 1 + m 2 * p 2 1) / (m 0 + m 1 + m 2) * hc0
      + (m 0 * p 0 0 + m 1 * p 1 0 + m 2 * p 2 0) / (m 0 + m 1 + m 2) * hc1
  refine Matrix.ext fun r s => ?_
  revert r s
  simp only [Fin.forall_fin_two, transpose_apply]
  exact ⟨⟨trivial, key⟩, key.symm, trivial⟩

/-- `det X = s₁ s₂ (q₁ - q₀) × (q₂ - q₀)`. -/
lemma det_jac (hm : ∀ i, 0 < m i) (q : Fin 3 → Pt) :
    (jac m q).det = s1 m * s2 m * inner ℝ (perp (q 1 - q 0)) (q 2 - q 0) := by
  have h0 := hm 0; have h1 := hm 1
  have h01 : m 0 + m 1 ≠ 0 := by positivity
  simp [Matrix.det_fin_two, jac, wv, eps, eta, Fin.sum_univ_three, perp, PiLp.inner_apply,
    Fin.sum_univ_two]
  field_simp
  ring

/-- `Jac` is injective on centred configurations. -/
lemma jac_eq_zero (hm : ∀ i, 0 < m i) (v : Fin 3 → Pt) (hc : ∑ i, m i • v i = 0)
    (h : jac m v = 0) : v = 0 := by
  have h0 := jac_mulVec_lab hm v 0
  have h1 := jac_mulVec_lab hm v 1
  rw [h, zero_mulVec] at h0 h1
  have e1 : v 0 = v 1 := by
    have := h0.symm
    rw [WithLp.ofLp_eq_zero, sub_eq_zero] at this
    simpa [pa, pb] using this
  have e2 : v 0 = v 2 := by
    have := h1.symm
    rw [WithLp.ofLp_eq_zero, sub_eq_zero] at this
    simpa [pa, pb] using this
  rw [Fin.sum_univ_three, ← e1, ← e2, ← add_smul, ← add_smul] at hc
  have hM : m 0 + m 1 + m 2 ≠ 0 := by have := hm 0; have := hm 1; have := hm 2; positivity
  have hv0 : v 0 = 0 := (smul_eq_zero.1 hc).resolve_left hM
  funext i
  fin_cases i
  · exact hv0
  · show v 1 = 0
    rw [← e1]; exact hv0
  · show v 2 = 0
    rw [← e2]; exact hv0

/-- Entrywise derivative of `Jac` along a curve shifted by one. -/
lemma hasEntryDeriv_jac (f : ℝ → Fin 3 → Pt) (F : Fin 3 → Pt) (t : ℝ)
    (h : ∀ k, HasDerivAt (fun s => f s k) (F k) (t - 1)) :
    HasEntryDeriv (fun τ => jac m (f (τ - 1))) (jac m F) t := by
  intro r col
  have hk : ∀ k, HasDerivAt (fun τ => f (τ - 1) k r * wv m k col) (F k r * wv m k col) t := by
    intro k
    have h1 := ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) r : Pt →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      (t - 1) (h k))
    have h2 : HasDerivAt (fun s => f s k r) (F k r) (t - 1) := h1
    exact (h2.comp_sub_const t 1).mul_const _
  have := ((hk 0).add (hk 1)).add (hk 2)
  simp only [jac, of_apply, Fin.sum_univ_three]
  exact this

lemma tendsto_jac {f : ℝ → Fin 3 → Pt} {v : Fin 3 → Pt}
    (h : ∀ k, Tendsto (fun t => f t k) atTop (𝓝 (v k))) (r col : Fin 2) :
    Tendsto (fun t => jac m (f t) r col) atTop (𝓝 (jac m v r col)) := by
  have hc : ∀ k, Tendsto (fun t => f t k r) atTop (𝓝 (v k r)) := fun k =>
    ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) r : Pt →L[ℝ] ℝ).continuous.tendsto (v k)).comp (h k)
  simp only [jac, of_apply]
  exact tendsto_finsetSum _ fun k _ => (hc k).mul_const _

lemma frobSq_jac_le (v : Fin 3 → Pt) (N : ℝ) (h : ∀ k, ‖v k‖ ≤ N) :
    frobSq (jac m v) ≤ 4 * (wB m * N) ^ 2 := by
  have he : ∀ r col, (jac m v r col) ^ 2 ≤ (wB m * N) ^ 2 := by
    intro r col
    have hk : ∀ k, |v k r| ≤ N := fun k => by
      have := PiLp.norm_apply_le (v k) r
      rw [Real.norm_eq_abs] at this
      exact this.trans (h k)
    have hw : ∀ k, |wv m k col| ≤ |wv m k 0| + |wv m k 1| := by
      intro k; fin_cases col <;> simp [abs_nonneg]
    have hb : ∀ k, |v k r * wv m k col| ≤ N * (|wv m k 0| + |wv m k 1|) := fun k => by
      rw [abs_mul]; exact mul_le_mul (hk k) (hw k) (abs_nonneg _) ((abs_nonneg _).trans (hk k))
    have habs : |jac m v r col| ≤ wB m * N := by
      calc |jac m v r col|
          = |v 0 r * wv m 0 col + v 1 r * wv m 1 col + v 2 r * wv m 2 col| := by
            simp [jac, Fin.sum_univ_three]
        _ ≤ |v 0 r * wv m 0 col| + |v 1 r * wv m 1 col| + |v 2 r * wv m 2 col| :=
            abs_add_three _ _ _
        _ ≤ N * (|wv m 0 0| + |wv m 0 1|) + N * (|wv m 1 0| + |wv m 1 1|) +
              N * (|wv m 2 0| + |wv m 2 1|) := add_le_add (add_le_add (hb 0) (hb 1)) (hb 2)
        _ = wB m * N := by simp only [wB, Fin.sum_univ_three]; ring
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [frobSq_eq]
  linarith [he 0 0, he 0 1, he 1 0, he 1 1]

/-- If `g' → v` then `g t / t → v`. -/
theorem smul_inv_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g g' : ℝ → E}
    {v : E} {t0 : ℝ} (hg : ∀ t, t0 ≤ t → HasDerivAt g (g' t) t)
    (hv : Tendsto g' atTop (𝓝 v)) : Tendsto (fun t => t⁻¹ • g t) atTop (𝓝 v) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T1, hT1⟩ := Metric.tendsto_atTop.1 hv (ε / 2) (by positivity)
  set T := max (max T1 t0) 1 with hTdef
  have hT1' : T1 ≤ T := le_trans (le_max_left _ _) (le_max_left _ _)
  have ht0 : t0 ≤ T := le_trans (le_max_right _ _) (le_max_left _ _)
  have hT0 : 1 ≤ T := le_max_right _ _
  set h : ℝ → E := fun s => g s - s • v with hh
  have hder : ∀ s, T ≤ s → HasDerivAt h (g' s - v) s := by
    intro s hs
    have := (hg s (ht0.trans hs)).sub ((hasDerivAt_id s).smul_const v)
    rw [one_smul] at this
    exact this
  set K := ‖h T‖ with hKdef
  have hK : 0 ≤ K := norm_nonneg _
  refine ⟨max (T + 1) (4 * K / ε + 1), fun t ht => ?_⟩
  have htT : T + 1 ≤ t := le_trans (le_max_left _ _) ht
  have htK : 4 * K / ε + 1 ≤ t := le_trans (le_max_right _ _) ht
  have htpos : 0 < t := by linarith
  have hseg : ‖h t - h T‖ ≤ ε / 2 * (t - T) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment' (f := h) (f' := fun s => g' s - v)
      (C := ε / 2) (a := T) (b := t) (fun x hx => (hder x hx.1).hasDerivWithinAt)
      (fun x hx => ?_) t ⟨by linarith, le_rfl⟩
    rw [← dist_eq_norm]
    exact (hT1 x (hT1'.trans hx.1)).le
  have heq : t⁻¹ • g t - v = t⁻¹ • h t := by
    simp only [hh, smul_sub, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]
  rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 htpos)]
  have hnorm : ‖h t‖ ≤ K + ε / 2 * (t - T) := by
    linarith [norm_sub_norm_le (h t) (h T)]
  have h4 : ε * (4 * K / ε) = 4 * K := by field_simp
  have hεt : 4 * K + ε ≤ ε * t := by nlinarith
  have hlt : ‖h t‖ < ε * t := by nlinarith
  rw [inv_mul_lt_iff₀ htpos]
  linarith

lemma term_bound {x y : Pt} {mj R δt : ℝ} (hm : 0 ≤ mj) (hy : δt ≤ ‖y‖) (hδ : 0 < δt)
    (hx : ‖x‖ ≤ R) :
    ‖(mj / ‖y‖ ^ 3) • x - (3 * mj * inner ℝ y x / ‖y‖ ^ 5) • y‖ ≤ 4 * mj * R / δt ^ 3 := by
  have hr : 0 < ‖y‖ := lt_of_lt_of_le hδ hy
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  have hin : |inner ℝ y x| ≤ ‖y‖ * ‖x‖ := abs_real_inner_le_norm y x
  have e1 : ‖(mj / ‖y‖ ^ 3) • x‖ = mj / ‖y‖ ^ 3 * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have e2 : ‖(3 * mj * inner ℝ y x / ‖y‖ ^ 5) • y‖ ≤ 3 * mj * ‖x‖ / ‖y‖ ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * mj),
      abs_of_pos (by positivity : (0 : ℝ) < ‖y‖ ^ 5)]
    calc 3 * mj * |inner ℝ y x| / ‖y‖ ^ 5 * ‖y‖
        ≤ 3 * mj * (‖y‖ * ‖x‖) / ‖y‖ ^ 5 * ‖y‖ := by gcongr
      _ = 3 * mj * ‖x‖ / ‖y‖ ^ 3 := by
        rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]; ring
  have e3 : 4 * mj * ‖x‖ / ‖y‖ ^ 3 ≤ 4 * mj * R / δt ^ 3 := by gcongr
  calc _ ≤ ‖(mj / ‖y‖ ^ 3) • x‖ + ‖(3 * mj * inner ℝ y x / ‖y‖ ^ 5) • y‖ := norm_sub_le _ _
    _ ≤ mj / ‖y‖ ^ 3 * ‖x‖ + 3 * mj * ‖x‖ / ‖y‖ ^ 3 := by rw [e1]; linarith
    _ = 4 * mj * ‖x‖ / ‖y‖ ^ 3 := by ring
    _ ≤ _ := e3

/-- Near infinity a kernel field grows at most like `log t`. -/
theorem kernel_log_bound {G : ℝ} {q p : ℝ → Fin 3 → Pt} {L b : Fin 3 → Pt}
    {J Jd : ℝ → Fin 3 → Pt} (hG : 0 < G) (hm : ∀ i, 0 < m i)
    (hgood : IsGoodEjection G m q p L b) (hb : ∀ i j, i ≠ j → b i ≠ b j)
    (hK : IsKernelField G m q J Jd) :
    ∃ C T : ℝ, ∀ t, T ≤ t → ∀ k, ‖J t k‖ ≤ C * (1 + Real.log t) := by
  have hE := hgood.ejection
  -- a uniform lower bound for the outgoing relative speeds
  have hpos : ∀ i j, i ≠ j → 0 < ‖b j - b i‖ := fun i j h =>
    norm_pos_iff.2 (sub_ne_zero.2 (hb j i (Ne.symm h)))
  set d := min (min ‖b 1 - b 0‖ ‖b 2 - b 0‖) ‖b 2 - b 1‖ with hd
  have hd0 : 0 < d :=
    lt_min (lt_min (hpos 0 1 (by decide)) (hpos 0 2 (by decide))) (hpos 1 2 (by decide))
  have hdle : ∀ i j, i ≠ j → d ≤ ‖b j - b i‖ := by
    have e1 : d ≤ ‖b 1 - b 0‖ := (min_le_left _ _).trans (min_le_left _ _)
    have e2 : d ≤ ‖b 2 - b 0‖ := (min_le_left _ _).trans (min_le_right _ _)
    have e3 : d ≤ ‖b 2 - b 1‖ := min_le_right _ _
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact e1 | exact e2 | exact e3
      | (rw [norm_sub_rev]; first | exact e1 | exact e2 | exact e3)
  -- separation of the bodies
  have hsep : ∀ i j, i ≠ j → ∀ᶠ t in atTop, d / 2 * t ≤ ‖q t j - q t i‖ := by
    intro i j hij
    have hlim := smul_inv_tendsto (g := fun t => q t j - q t i) (g' := fun t => p t j - p t i)
      (t0 := 1) (fun t ht => (hE.velocity t (by linarith) j).sub (hE.velocity t (by linarith) i))
      ((hE.outgoing j).sub (hE.outgoing i))
    have h2 : ∀ᶠ t in atTop, d / 2 < ‖t⁻¹ • (q t j - q t i)‖ :=
      hlim.norm.eventually (lt_mem_nhds (by linarith [hdle i j hij]))
    filter_upwards [h2, eventually_gt_atTop 0] with t ht htpos
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 htpos)] at ht
    have h3 := mul_lt_mul_of_pos_left ht htpos
    rw [mul_inv_cancel_left₀ htpos.ne'] at h3
    linarith
  have hall : ∀ᶠ t in atTop, ∀ i j, i ≠ j → d / 2 * t ≤ ‖q t j - q t i‖ := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun t h => absurd hij h
    · exact (hsep i j hij).mono fun t ht _ => ht
  -- `J t / t → 0`
  have hJder : ∀ t, 1 ≤ t → HasDerivAt J (Jd t) t := fun t ht =>
    hasDerivAt_pi.2 (fun i => hK.deriv t (by linarith) i)
  have hlim : Tendsto Jd atTop (𝓝 0) := tendsto_pi_nhds.2 hK.outgoing
  have hJt : Tendsto (fun t => t⁻¹ • J t) atTop (𝓝 0) := smul_inv_tendsto hJder hlim
  -- the linearized force is `O(|J| / t³)`
  set K := G * ∑ j, 4 * m j * 2 / (d / 2) ^ 3 with hKdef
  have hAb : ∀ᶠ t in atTop, ∀ i, t ^ 2 * ‖daccel G m (q t) (J t) i‖ ≤ K * ‖t⁻¹ • J t‖ := by
    filter_upwards [hall, eventually_gt_atTop 0] with t hsep' htpos
    intro i
    have hJn : ∀ i j, ‖J t j - J t i‖ ≤ 2 * ‖J t‖ := by
      intro i j
      have hj : ‖J t j‖ ≤ ‖J t‖ := norm_le_pi_norm (J t) j
      have hi : ‖J t i‖ ≤ ‖J t‖ := norm_le_pi_norm (J t) i
      linarith [norm_sub_le (J t j) (J t i)]
    have hdt : 0 < d / 2 * t := by positivity
    have hterm : ∀ j, ‖(if j = i then (0 : Pt) else
        (m j / ‖q t j - q t i‖ ^ 3) • (J t j - J t i) -
          (3 * m j * inner ℝ (q t j - q t i) (J t j - J t i) / ‖q t j - q t i‖ ^ 5) •
            (q t j - q t i))‖ ≤ 4 * m j * (2 * ‖J t‖) / (d / 2 * t) ^ 3 := by
      intro j
      split_ifs with h
      · rw [norm_zero]; have := (hm j).le; positivity
      · exact term_bound (hm j).le (hsep' i j (Ne.symm h)) hdt (hJn i j)
    have hAi : ‖daccel G m (q t) (J t) i‖ ≤
        G * ∑ j, 4 * m j * (2 * ‖J t‖) / (d / 2 * t) ^ 3 := by
      rw [daccel, norm_smul, Real.norm_eq_abs, abs_of_pos hG]
      gcongr
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm j)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 htpos)]
    have htne := htpos.ne'
    have hdne := hd0.ne'
    calc t ^ 2 * ‖daccel G m (q t) (J t) i‖
        ≤ t ^ 2 * (G * ∑ j, 4 * m j * (2 * ‖J t‖) / (d / 2 * t) ^ 3) := by gcongr
      _ = K * (t⁻¹ * ‖J t‖) := by
          simp only [hKdef, Fin.sum_univ_three]
          field_simp
  have hAt : ∀ i, Tendsto (fun t => t ^ 2 * ‖daccel G m (q t) (J t) i‖) atTop (𝓝 0) := by
    intro i
    have hup : Tendsto (fun t => K * ‖t⁻¹ • J t‖) atTop (𝓝 0) := by
      simpa using hJt.norm.const_mul K
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Filter.Eventually.of_forall fun t => by positivity) (hAb.mono fun t ht => ht i)
  -- the cutoff argument, body by body
  have hcut : ∀ k, ∃ C T : ℝ, ∀ t, T ≤ t → ‖J t k‖ ≤ C * (1 + Real.log t) := by
    intro k
    obtain ⟨-, C, T, hCT⟩ := CutoffKernel.littleO_deriv_and_log_bound
      (J := fun t => J t k) (J1 := fun t => Jd t k)
      (A := fun t => daccel G m (q t) (J t) k) (t1 := 1)
      (fun t ht => hK.deriv t (by linarith) k) (fun t ht => hK.jacobi t (by linarith) k)
      (hK.outgoing k) (hAt k)
    exact ⟨C, T, hCT⟩
  choose C T hCT using hcut
  refine ⟨∑ j, |C j|, ∑ j, |T j| + 1, fun t ht k => ?_⟩
  have hTs : 0 ≤ ∑ j, |T j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hTk : |T k| ≤ ∑ j, |T j| :=
    Finset.single_le_sum (f := fun j => |T j|) (fun j _ => abs_nonneg _) (Finset.mem_univ k)
  have hCk : |C k| ≤ ∑ j, |C j| :=
    Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ k)
  have hT : T k ≤ t := by linarith [le_abs_self (T k)]
  have hl : 0 ≤ 1 + Real.log t := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ t by linarith); linarith
  calc ‖J t k‖ ≤ C k * (1 + Real.log t) := hCT k t hT
    _ ≤ (∑ j, |C j|) * (1 + Real.log t) :=
        mul_le_mul_of_nonneg_right ((le_abs_self (C k)).trans hCk) hl

end PK

open PK in
/-- **Statement K** from **Statement M** (both stated in `FullImageSpine.lean`): a kernel field
along a good ejection with pairwise distinct outgoing velocities vanishes. -/
theorem physicalKernel (hM : CollinearScattering.FullImage.MatrixKernelStatement) :
    CollinearScattering.FullImage.PhysicalKernelStatement := by
  intro G m q p L b J Jd hG hm hgood hb hK t ht i
  have hE := hgood.ejection
  have hsh : ∀ t : ℝ, 1 < t → 0 < t - 1 := fun t ht => by linarith
  have h1 : ∀ a, 0 ≤ kw G m a := fun a => (mul_pos (mul_pos hG (hm _)) (hm _)).le
  have h2 : 0 < kw G m 0 := mul_pos (mul_pos hG (hm _)) (hm _)
  have h3 : 0 < kw G m 1 := mul_pos (mul_pos hG (hm _)) (hm _)
  have h4 : 0 < kw G m 2 := mul_pos (mul_pos hG (hm _)) (hm _)
  have h7 : ∀ t, 1 < t →
      HasEntryDeriv (fun τ => jac m (q (τ - 1))) (jac m (p (t - 1))) t := fun t ht =>
    hasEntryDeriv_jac q (p (t - 1)) t (fun k => hE.velocity (t - 1) (hsh t ht) k)
  have h8 : ∀ t, 1 < t → HasEntryDeriv (fun τ => jac m (p (τ - 1)))
      (jac m (q (t - 1)) * accA (kw G m) (lab m) (jac m (q (t - 1)))) t := by
    intro t ht
    have := hasEntryDeriv_jac (m := m) p (accel G m (q (t - 1))) t
      (fun k => hE.newton (t - 1) (hsh t ht) k)
    rwa [jac_accel hm G (q (t - 1)) (hE.collisionFree (t - 1) (hsh t ht))] at this
  have h9 : ∀ t, 1 < t → (jac m (q (t - 1))).det ≠ 0 := by
    intro t ht
    rw [det_jac hm]
    exact mul_ne_zero (mul_ne_zero (s1_pos hm).ne' (s2_pos hm).ne') (hgood.triangle (t - 1) (hsh t ht))
  have h10 : ∀ t, 1 < t → ∀ a, jac m (q (t - 1)) *ᵥ lab m a ≠ 0 := by
    intro t ht a
    rw [jac_mulVec_lab hm, Ne, WithLp.ofLp_eq_zero, sub_eq_zero]
    have hab : pa a ≠ pb a := by fin_cases a <;> decide
    exact hE.collisionFree (t - 1) (hsh t ht) _ _ hab
  have h11 : ∀ t, 1 < t → (jac m (p (t - 1)) * (jac m (q (t - 1)))ᵀ)ᵀ =
      jac m (p (t - 1)) * (jac m (q (t - 1)))ᵀ := fun t ht =>
    jac_sym hm _ _ (hgood.centred (t - 1) (hsh t ht)) (hgood.angMom (t - 1) (hsh t ht))
  have h12 : ∀ t, 1 < t →
      HasEntryDeriv (fun τ => jac m (J (τ - 1))) (jac m (Jd (t - 1))) t := fun t ht =>
    hasEntryDeriv_jac J (Jd (t - 1)) t (fun k => hK.deriv (t - 1) (hsh t ht) k)
  have h13 : ∀ t, 1 < t → HasEntryDeriv (fun τ => jac m (Jd (τ - 1)))
      (jacobiAcc (kw G m) (lab m) (jac m (q (t - 1))) (jac m (J (t - 1)))) t := by
    intro t ht
    have := hasEntryDeriv_jac (m := m) Jd (daccel G m (q (t - 1)) (J (t - 1))) t
      (fun k => hK.jacobi (t - 1) (hsh t ht) k)
    rwa [jac_daccel hm G _ _ (hE.collisionFree (t - 1) (hsh t ht))] at this
  have h14 : ∃ C r : ℝ, 1 < r ∧ ∀ t ∈ Ioo 1 r,
      frobSq (jac m (J (t - 1))) ≤ C * (t - 1) ^ ((4 : ℝ) / 3) := by
    obtain ⟨C, r, hr, hCr⟩ := hK.collision
    refine ⟨4 * (wB m * C) ^ 2, 1 + r, by linarith, fun t ht => ?_⟩
    have hs : t - 1 ∈ Ioo 0 r := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hle := frobSq_jac_le (m := m) (J (t - 1)) (C * (t - 1) ^ ((2 : ℝ) / 3)) (hCr (t - 1) hs)
    have hpow : ((t - 1) ^ ((2 : ℝ) / 3)) ^ 2 = (t - 1) ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_mul_natCast hs.1.le]; norm_num
    calc _ ≤ _ := hle
      _ = 4 * (wB m * C) ^ 2 * (t - 1) ^ ((4 : ℝ) / 3) := by rw [← hpow]; ring
  have h15 : ∃ C T : ℝ, ∀ t, T ≤ t →
      frobSq (jac m (J (t - 1))) ≤ C * (1 + Real.log t) ^ 2 := by
    obtain ⟨C, T, hCT⟩ := kernel_log_bound hG hm hgood hb hK
    refine ⟨4 * (wB m * |C|) ^ 2, max T 1 + 1, fun t ht => ?_⟩
    have hT : T ≤ t - 1 := by linarith [le_max_left T 1]
    have h1' : 1 ≤ t - 1 := by linarith [le_max_right T 1]
    have hl0 : 0 ≤ 1 + Real.log (t - 1) := by have := Real.log_nonneg h1'; linarith
    have hl1 : Real.log (t - 1) ≤ Real.log t := Real.log_le_log (by linarith) (by linarith)
    have hN : ∀ k, ‖J (t - 1) k‖ ≤ |C| * (1 + Real.log t) := by
      intro k
      calc ‖J (t - 1) k‖ ≤ C * (1 + Real.log (t - 1)) := hCT (t - 1) hT k
        _ ≤ |C| * (1 + Real.log (t - 1)) := mul_le_mul_of_nonneg_right (le_abs_self C) hl0
        _ ≤ |C| * (1 + Real.log t) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
    calc _ ≤ _ := frobSq_jac_le (m := m) _ _ hN
      _ = 4 * (wB m * |C|) ^ 2 * (1 + Real.log t) ^ 2 := by ring
  have hshift : Tendsto (fun t : ℝ => t - 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun c => ⟨c + 1, fun a ha => by linarith⟩
  have h16 : ∀ r col, Tendsto (fun t => jac m (Jd (t - 1)) r col) atTop (𝓝 0) := by
    intro r col
    have := tendsto_jac (m := m) (f := fun t => Jd (t - 1)) (v := 0)
      (fun k => (hK.outgoing k).comp hshift) r col
    simpa [jac] using this
  have h17 : ∀ r col, Tendsto (fun t => jac m (p (t - 1)) r col) atTop (𝓝 (jac m b r col)) :=
    tendsto_jac (fun k => (hE.outgoing k).comp hshift)
  have h18 : jac m b ≠ 0 := by
    intro h
    have e := jac_mulVec_lab hm b 0
    rw [h, zero_mulVec] at e
    have e' := e.symm
    rw [WithLp.ofLp_eq_zero, sub_eq_zero] at e'
    exact hb 0 1 (by decide) (by simpa [pa, pb] using e')
  have hz := hM (kw G m) (lab m) 0 1 2 (fun τ => jac m (q (τ - 1))) (fun τ => jac m (p (τ - 1)))
    (fun τ => jac m (J (τ - 1))) (fun τ => jac m (Jd (τ - 1))) (jac m b) h1 h2 h3 h4 lab_two
    (lab_indep hm) h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 (t + 1) (by linarith)
  have hz' : jac m (J t) = 0 := by simpa using hz
  exact congrFun (jac_eq_zero hm (J t) (hK.centred t ht) hz') i

end


end CollinearScattering.FullImage
