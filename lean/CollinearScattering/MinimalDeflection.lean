/-
The minimal-deflection law, machine-checked
under an explicit linear-separation hypothesis.

For a collision-free solution `(q, p)` of the planar n-body problem with
    κ (R + |t|) ≤ ‖q_j(t) - q_i(t)‖  for all t, i ≠ j,
incoming velocities `a` (pairwise distinct) and outgoing velocities `b`, and with
`4 δ ≤ κ` where `δ = 2 G (∑ m) / (κ² R)`:

    | ∑ᵢ mᵢ ⟪qᵢ(0), bᵢ - aᵢ⟫ + Λ(a) |  ≤  64 G (∑ᵢ mᵢ ‖qᵢ(0)‖) (∑ m) δ / (κ³ R),

where `Λ(a) = G ∑_{i ≠ j} mᵢ mⱼ / ‖aⱼ - aᵢ‖`. In particular `b ≠ a` once the right side is
smaller than `Λ(a)`.

No integrals: the proof differentiates
    Ξ(t) = ∑ᵢ mᵢ ⟪qᵢ(0), pᵢ(t)⟫ + (G/2) ∑_{i≠j} mᵢ mⱼ · t / ‖q⁰ᵢⱼ(t)‖ ,
`q⁰` the free line through `q(0)` with velocities `a`, bounds `Ξ'` by an explicit function with
an explicit antiderivative, and passes to the limits `t → ±∞`.
-/
import CollinearScattering.Deflection
import CollinearScattering.Kernel

open Filter Topology Set

namespace CollinearScattering

section KernelFacts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem pairKernel_neg (x : E) : pairKernel (-x) = -pairKernel x := by
  unfold pairKernel
  rw [norm_neg, smul_neg]

theorem inner_pairKernel_self {x : E} (hx : x ≠ 0) : (inner ℝ (pairKernel x) (x) : ℝ) = ‖x‖⁻¹ := by
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  unfold pairKernel
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp

/-- `d/dt [ t / ‖d + t v‖ ] = ⟪d, g(d + t v)⟫`. -/
theorem hasDerivAt_time_div_norm {d v : E} {t : ℝ} (h0 : d + t • v ≠ 0) :
    HasDerivAt (fun s : ℝ => s * ‖d + s • v‖⁻¹) (inner ℝ (d) (pairKernel (d + t • v)) : ℝ) t := by
  have hr : HasDerivAt (fun s : ℝ => d + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add d
  have h1 := hasDerivAt_inv_norm hr h0
  have h2 := (hasDerivAt_id t).mul h1
  have hself := inner_pairKernel_self h0
  rw [inner_add_right, real_inner_smul_right] at hself
  convert h2 using 1
  all_goals try rfl
  try simp only [id_eq, id]
  rw [real_inner_comm]
  linarith

theorem tendsto_time_div_norm_atTop {d v : E} (hv : v ≠ 0) :
    Tendsto (fun s : ℝ => s * ‖d + s • v‖⁻¹) atTop (𝓝 ‖v‖⁻¹) := by
  have h1 : Tendsto (fun s : ℝ => s⁻¹ • d + v) atTop (𝓝 ((0 : ℝ) • d + v)) :=
    (tendsto_inv_atTop_zero.smul_const d).add_const v
  rw [zero_smul, zero_add] at h1
  have hg : Tendsto (fun s : ℝ => ‖s⁻¹ • d + v‖⁻¹) atTop (𝓝 ‖v‖⁻¹) :=
    (h1.norm).inv₀ (norm_ne_zero_iff.mpr hv)
  refine hg.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  have e : d + s • v = s • (s⁻¹ • d + v) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  rw [e, norm_smul, Real.norm_of_nonneg hs.le, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs.ne',
    one_mul]

theorem tendsto_time_div_norm_atBot {d v : E} (hv : v ≠ 0) :
    Tendsto (fun s : ℝ => s * ‖d + s • v‖⁻¹) atBot (𝓝 (-‖v‖⁻¹)) := by
  have hinv : Tendsto (fun s : ℝ => s⁻¹) atBot (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ => (-s)⁻¹) atBot (𝓝 0) :=
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_neg_atBot_atTop
    have h := h0.neg
    simp only [inv_neg, neg_neg, neg_zero] at h
    exact h
  have h1 : Tendsto (fun s : ℝ => s⁻¹ • d + v) atBot (𝓝 ((0 : ℝ) • d + v)) :=
    (hinv.smul_const d).add_const v
  rw [zero_smul, zero_add] at h1
  have hg : Tendsto (fun s : ℝ => -‖s⁻¹ • d + v‖⁻¹) atBot (𝓝 (-‖v‖⁻¹)) :=
    ((h1.norm).inv₀ (norm_ne_zero_iff.mpr hv)).neg
  refine hg.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with s hs
  have e : d + s • v = s • (s⁻¹ • d + v) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hs.ne, one_smul]
  rw [e, norm_smul, Real.norm_of_nonpos hs.le, mul_inv, ← mul_assoc]
  have : s * (-s)⁻¹ = -1 := by
    have hs' : s ≠ 0 := hs.ne
    field_simp
  rw [this]; ring

end KernelFacts

section Sums

variable {ι : Type*} [Fintype ι]

/-- A double sum of an antisymmetric array vanishes. -/
theorem sum_sum_antisymm {A : ι → ι → ℝ} (h : ∀ i j, A j i = -A i j) :
    ∑ i, ∑ j, A i j = 0 := by
  have h1 : ∑ i, ∑ j, A i j = ∑ i, ∑ j, A j i := Finset.sum_comm
  have h2 : ∑ i, ∑ j, A j i = ∑ i, ∑ j, -A i j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j
  simp only [Finset.sum_neg_distrib] at h2
  linarith

end Sums

section Antiderivative

/-- `d/dx [-(R+x)⁻¹ + (R/2)((R+x)²)⁻¹] = x ((R+x)³)⁻¹`. -/
theorem hasDerivAt_cubic_forward {R x : ℝ} (h : R + x ≠ 0) :
    HasDerivAt (fun y : ℝ => -(R + y)⁻¹ + R / 2 * ((R + y) ^ 2)⁻¹) (x * ((R + x) ^ 3)⁻¹) x := by
  have h1 : HasDerivAt (fun y : ℝ => R + y) 1 x := by
    simpa using (hasDerivAt_id x).const_add R
  have h2 := (h1.inv h).neg
  have h3 := ((h1.pow 2).inv (pow_ne_zero 2 h)).const_mul (R / 2)
  convert h2.add h3 using 1
  all_goals first | rfl | (simp only [Pi.pow_apply, Pi.inv_apply, Pi.neg_apply]; field_simp; ring)

/-- `d/dx [(R-x)⁻¹ - (R/2)((R-x)²)⁻¹] = (-x) ((R-x)³)⁻¹`. -/
theorem hasDerivAt_cubic_backward {R x : ℝ} (h : R - x ≠ 0) :
    HasDerivAt (fun y : ℝ => (R - y)⁻¹ - R / 2 * ((R - y) ^ 2)⁻¹) (-x * ((R - x) ^ 3)⁻¹) x := by
  have h1 : HasDerivAt (fun y : ℝ => R - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub R
  have h2 := h1.inv h
  have h3 := ((h1.pow 2).inv (pow_ne_zero 2 h)).const_mul (R / 2)
  convert h2.sub h3 using 1
  all_goals first | rfl | (simp only [Pi.pow_apply, Pi.inv_apply, Pi.neg_apply]; field_simp; ring)

end Antiderivative

section Main

variable {n : ℕ} {G κ R : ℝ} {m : Fin n → ℝ} {q p : ℝ → Fin n → Pt}

theorem inner_accel (c : Pt) (q : Fin n → Pt) (i : Fin n) :
    (inner ℝ c (accel G m q i) : ℝ)
      = G * ∑ j, if j = i then 0 else m j * (inner ℝ c (pairKernel (q j - q i)) : ℝ) := by
  rw [accel_eq, real_inner_smul_right, inner_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split_ifs
  · simp
  · rw [real_inner_smul_right]

/-- The free pair separation through `q(0)` with velocities `a`. -/
noncomputable def freeSep (b a : Fin n → Pt) (i j : Fin n) (t : ℝ) : Pt :=
  (b j - b i) + t • (a j - a i)

theorem freeSep_swap (b a : Fin n → Pt) (i j : Fin n) (t : ℝ) :
    freeSep b a j i t = -freeSep b a i j t := by
  unfold freeSep
  rw [neg_add, ← smul_neg, neg_sub, neg_sub]

/-- Distance from the free line: `‖q_i(t) - (q_i(0) + t a_i)‖ ≤ δ |t|`, `δ = 2C/R`. -/
theorem norm_position_sub_free_le (hsol : IsSolution G m q p) (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    (hκ : 0 < κ) (hR : 0 < R)
    (hsep : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    {a : Fin n → Pt} (hpast : ∀ i, Tendsto (fun t => p t i) atBot (𝓝 (a i)))
    (i : Fin n) (t : ℝ) :
    ‖q t i - (q 0 i + t • a i)‖ ≤ 2 * forceConst G κ m / R * |t| := by
  set δ := 2 * forceConst G κ m / R with hδ
  have hder : ∀ x : ℝ, HasDerivAt (fun y : ℝ => q y i - y • a i) (p x i - a i) x := by
    intro x
    have h := (hsol.velocity x i).sub ((hasDerivAt_id x).smul_const (a i))
    convert h using 1 <;> first | rfl | simp
  have hbound : ∀ x : ℝ, ‖p x i - a i‖ ≤ δ := fun x =>
    norm_velocity_sub_le hsol hG hm hκ hR hsep hpast i x
  have hB : ∀ x : ℝ, HasDerivAt (fun y : ℝ => δ * y) δ x := by
    intro x
    simpa using (hasDerivAt_id x).const_mul δ
  rcases le_total 0 t with ht | ht
  · have key := norm_sub_le_of_norm_deriv_le (f := fun y : ℝ => q y i - y • a i)
      (f' := fun x => p x i - a i) (B := fun y => δ * y) (B' := fun _ => δ) ht
      (fun x _ => hder x) (fun x _ => hB x) (fun x _ => hbound x)
    have e : (q t i - t • a i) - (q 0 i - (0 : ℝ) • a i) = q t i - (q 0 i + t • a i) := by
      rw [zero_smul, sub_zero]; abel
    rw [e] at key
    simp only [mul_zero, sub_zero] at key
    rw [abs_of_nonneg ht]
    exact key
  · have key := norm_sub_le_of_norm_deriv_le (f := fun y : ℝ => q y i - y • a i)
      (f' := fun x => p x i - a i) (B := fun y => δ * y) (B' := fun _ => δ) ht
      (fun x _ => hder x) (fun x _ => hB x) (fun x _ => hbound x)
    have e : (q 0 i - (0 : ℝ) • a i) - (q t i - t • a i) = -(q t i - (q 0 i + t • a i)) := by
      rw [zero_smul, sub_zero]; abel
    rw [e, norm_neg] at key
    simp only [mul_zero, zero_sub] at key
    rw [abs_of_nonpos ht]
    linarith

/-- Pair version: `‖(q_j - q_i)(t) - freeSep‖ ≤ 2 δ |t|`. -/
theorem norm_sep_sub_freeSep_le (hsol : IsSolution G m q p) (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    (hκ : 0 < κ) (hR : 0 < R)
    (hsep : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    {a : Fin n → Pt} (hpast : ∀ i, Tendsto (fun t => p t i) atBot (𝓝 (a i)))
    (i j : Fin n) (t : ℝ) :
    ‖(q t j - q t i) - freeSep (q 0) a i j t‖ ≤ 2 * (2 * forceConst G κ m / R) * |t| := by
  have hi := norm_position_sub_free_le hsol hG hm hκ hR hsep hpast i t
  have hj := norm_position_sub_free_le hsol hG hm hκ hR hsep hpast j t
  have e : (q t j - q t i) - freeSep (q 0) a i j t
      = (q t j - (q 0 j + t • a j)) - (q t i - (q 0 i + t • a i)) := by
    unfold freeSep
    rw [smul_sub]; abel
  rw [e]
  calc ‖(q t j - (q 0 j + t • a j)) - (q t i - (q 0 i + t • a i))‖
      ≤ ‖q t j - (q 0 j + t • a j)‖ + ‖q t i - (q 0 i + t • a i)‖ := norm_sub_le _ _
    _ ≤ 2 * (2 * forceConst G κ m / R) * |t| := by linarith

/-- The free line is separated by `(κ/2)(R + |t|)` once `4 δ ≤ κ`. -/
theorem freeSep_ge (hsol : IsSolution G m q p) (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    (hκ : 0 < κ) (hR : 0 < R)
    (hsep : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    {a : Fin n → Pt} (hpast : ∀ i, Tendsto (fun t => p t i) atBot (𝓝 (a i)))
    (hsmall : 4 * (2 * forceConst G κ m / R) ≤ κ)
    {i j : Fin n} (hij : i ≠ j) (t : ℝ) :
    κ / 2 * (R + |t|) ≤ ‖freeSep (q 0) a i j t‖ := by
  have h1 := norm_sep_sub_freeSep_le hsol hG hm hκ hR hsep hpast i j t
  have h2 := hsep t i j hij
  have h3 : ‖q t j - q t i‖ - ‖freeSep (q 0) a i j t‖
      ≤ ‖(q t j - q t i) - freeSep (q 0) a i j t‖ := norm_sub_norm_le _ _
  have habs : 0 ≤ |t| := abs_nonneg t
  nlinarith

/-- The pair part of `Ξ`. -/
noncomputable def pairTerm (m : Fin n → ℝ) (b a : Fin n → Pt) (i j : Fin n) (t : ℝ) : ℝ :=
  if i = j then 0 else m i * m j * (t * ‖freeSep b a i j t‖⁻¹)

/-- Its derivative. -/
noncomputable def pairTerm' (m : Fin n → ℝ) (b a : Fin n → Pt) (i j : Fin n) (t : ℝ) : ℝ :=
  if i = j then 0 else m i * m j * (inner ℝ (b j - b i) (pairKernel (freeSep b a i j t)) : ℝ)

theorem hasDerivAt_pairTerm (b a : Fin n → Pt) (i j : Fin n) (t : ℝ)
    (h0 : i ≠ j → freeSep b a i j t ≠ 0) :
    HasDerivAt (pairTerm m b a i j) (pairTerm' m b a i j t) t := by
  unfold pairTerm pairTerm'
  by_cases h : i = j
  · simp only [if_pos h]
    exact hasDerivAt_const t (0 : ℝ)
  · simp only [if_neg h]
    exact (hasDerivAt_time_div_norm (d := b j - b i) (v := a j - a i) (h0 h)).const_mul _

/-- `Ξ(t) = ∑ᵢ mᵢ ⟪bᵢ, pᵢ(t)⟫ + (G/2) ∑ᵢ ∑ⱼ pairTerm`. -/
noncomputable def Xi (G : ℝ) (m : Fin n → ℝ) (b a : Fin n → Pt) (p : ℝ → Fin n → Pt)
    (t : ℝ) : ℝ :=
  ∑ i, m i * (inner ℝ (b i) (p t i) : ℝ) + G / 2 * ∑ i, ∑ j, pairTerm m b a i j t

/-- The integrand after cancellation. -/
noncomputable def diffTerm (m : Fin n → ℝ) (b a : Fin n → Pt) (q : ℝ → Fin n → Pt)
    (i j : Fin n) (t : ℝ) : ℝ :=
  if i = j then 0 else
    m i * m j * (inner ℝ (b i) (pairKernel (q t j - q t i) - pairKernel (freeSep b a i j t)) : ℝ)

theorem hasDerivAt_Xi (hsol : IsSolution G m q p) (b a : Fin n → Pt) (t : ℝ)
    (h0 : ∀ i j, i ≠ j → freeSep b a i j t ≠ 0) :
    HasDerivAt (Xi G m b a p) (G * ∑ i, ∑ j, diffTerm m b a q i j t) t := by
  have h1 : HasDerivAt (fun s => ∑ i, m i * (inner ℝ (b i) (p s i) : ℝ))
      (∑ i, m i * (inner ℝ (b i) (accel G m (q t) i) : ℝ)) t := by
    apply HasDerivAt.fun_sum
    intro i _
    have h := ((hasDerivAt_const t (b i)).inner ℝ (hsol.newton t i)).const_mul (m i)
    simpa using h
  have h2 : HasDerivAt (fun s => G / 2 * ∑ i, ∑ j, pairTerm m b a i j s)
      (G / 2 * ∑ i, ∑ j, pairTerm' m b a i j t) t := by
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    exact hasDerivAt_pairTerm b a i j t (h0 i j)
  have h3 := h1.add h2
  have hval : (∑ i, m i * (inner ℝ (b i) (accel G m (q t) i) : ℝ))
      + G / 2 * ∑ i, ∑ j, pairTerm' m b a i j t = G * ∑ i, ∑ j, diffTerm m b a q i j t := by
    -- antisymmetric remainder
    set A : Fin n → Fin n → ℝ := fun i j =>
      if i = j then 0 else
        m i * m j * (inner ℝ (b j + b i) (pairKernel (freeSep b a i j t)) : ℝ) with hA
    have hanti : ∀ i j, A j i = -A i j := by
      intro i j
      simp only [hA]
      by_cases h : i = j
      · subst h; simp
      · rw [if_neg h, if_neg (Ne.symm h), freeSep_swap, pairKernel_neg, inner_neg_right,
          add_comm (b i) (b j)]
        ring
    have hzero : ∑ i, ∑ j, A i j = 0 := sum_sum_antisymm hanti
    have hterm : ∀ i j, m i * (G * (if j = i then 0
          else m j * (inner ℝ (b i) (pairKernel (q t j - q t i)) : ℝ)))
        + G / 2 * pairTerm' m b a i j t = G * diffTerm m b a q i j t + G / 2 * A i j := by
      intro i j
      simp only [pairTerm', diffTerm, hA]
      by_cases h : i = j
      · subst h; simp
      · rw [if_neg h, if_neg h, if_neg h, if_neg (Ne.symm h), inner_sub_right, inner_sub_left,
          inner_add_left]
        ring
    calc (∑ i, m i * (inner ℝ (b i) (accel G m (q t) i) : ℝ))
          + G / 2 * ∑ i, ∑ j, pairTerm' m b a i j t
        = ∑ i, ∑ j, (m i * (G * (if j = i then 0
            else m j * (inner ℝ (b i) (pairKernel (q t j - q t i)) : ℝ)))
            + G / 2 * pairTerm' m b a i j t) := by
          simp only [inner_accel, Finset.mul_sum, Finset.sum_add_distrib]
      _ = ∑ i, ∑ j, (G * diffTerm m b a q i j t + G / 2 * A i j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
      _ = G * ∑ i, ∑ j, diffTerm m b a q i j t + G / 2 * ∑ i, ∑ j, A i j := by
          simp only [Finset.mul_sum, Finset.sum_add_distrib]
      _ = G * ∑ i, ∑ j, diffTerm m b a q i j t := by rw [hzero]; ring
  rw [hval] at h3
  exact h3

/-- Bound for one term of the derivative of `Ξ`. -/
theorem abs_diffTerm_le (hsol : IsSolution G m q p) (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    (hκ : 0 < κ) (hR : 0 < R)
    (hsep : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    {a : Fin n → Pt} (hpast : ∀ i, Tendsto (fun t => p t i) atBot (𝓝 (a i)))
    (hsmall : 4 * (2 * forceConst G κ m / R) ≤ κ) (i j : Fin n) (t : ℝ) :
    |diffTerm m (q 0) a q i j t|
      ≤ m i * ‖q 0 i‖ * (m j * (64 * (2 * forceConst G κ m / R) / κ ^ 3
          * (|t| * ((R + |t|) ^ 3)⁻¹))) := by
  set δ := 2 * forceConst G κ m / R with hδ
  have hδ0 : 0 ≤ δ := by
    have := forceConst_nonneg (m := m) hG hm hκ
    positivity
  have hpos : 0 < R + |t| := by positivity
  have hrhs : 0 ≤ m i * ‖q 0 i‖ * (m j * (64 * δ / κ ^ 3 * (|t| * ((R + |t|) ^ 3)⁻¹))) := by
    have := hm i; have := hm j; positivity
  unfold diffTerm
  by_cases h : i = j
  · rw [if_pos h, abs_zero]; exact hrhs
  · rw [if_neg h]
    have hr : 0 < κ / 2 * (R + |t|) := by positivity
    have h1 : κ / 2 * (R + |t|) ≤ ‖q t j - q t i‖ := by
      have := hsep t i j h
      nlinarith
    have h2 := freeSep_ge hsol hG hm hκ hR hsep hpast hsmall h t
    have hK := pairKernel_sub_le hr h1 h2
    have hd := norm_sep_sub_freeSep_le hsol hG hm hκ hR hsep hpast i j t
    have hK2 : ‖pairKernel (q t j - q t i) - pairKernel (freeSep (q 0) a i j t)‖
        ≤ 64 * δ / κ ^ 3 * (|t| * ((R + |t|) ^ 3)⁻¹) := by
      have hr3 : 0 < (κ / 2 * (R + |t|)) ^ 3 := by positivity
      calc ‖pairKernel (q t j - q t i) - pairKernel (freeSep (q 0) a i j t)‖
          ≤ 4 * ‖(q t j - q t i) - freeSep (q 0) a i j t‖ / (κ / 2 * (R + |t|)) ^ 3 := hK
        _ ≤ 4 * (2 * δ * |t|) / (κ / 2 * (R + |t|)) ^ 3 := by
            apply div_le_div_of_nonneg_right _ hr3.le
            exact mul_le_mul_of_nonneg_left hd (by norm_num)
        _ = 64 * δ / κ ^ 3 * (|t| * ((R + |t|) ^ 3)⁻¹) := by
            have hk : κ ≠ 0 := hκ.ne'
            have hp : R + |t| ≠ 0 := hpos.ne'
            field_simp
            ring
    have hin := abs_real_inner_le_norm (q 0 i)
      (pairKernel (q t j - q t i) - pairKernel (freeSep (q 0) a i j t))
    have hmm : 0 ≤ m i * m j := mul_nonneg (hm i) (hm j)
    rw [abs_mul, abs_of_nonneg hmm]
    calc m i * m j * |(inner ℝ (q 0 i)
            (pairKernel (q t j - q t i) - pairKernel (freeSep (q 0) a i j t)) : ℝ)|
        ≤ m i * m j * (‖q 0 i‖ * (64 * δ / κ ^ 3 * (|t| * ((R + |t|) ^ 3)⁻¹))) := by
          apply mul_le_mul_of_nonneg_left _ hmm
          exact hin.trans (mul_le_mul_of_nonneg_left hK2 (norm_nonneg _))
      _ = m i * ‖q 0 i‖ * (m j * (64 * δ / κ ^ 3 * (|t| * ((R + |t|) ^ 3)⁻¹))) := by ring

/-- The constant in the final bound. -/
noncomputable def xiConst (G κ R : ℝ) (m : Fin n → ℝ) (b : Fin n → Pt) : ℝ :=
  G * ((∑ i, m i * ‖b i‖) * (∑ j, m j)) * (64 * (2 * forceConst G κ m / R) / κ ^ 3)

theorem abs_deriv_Xi_le (hsol : IsSolution G m q p) (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    (hκ : 0 < κ) (hR : 0 < R)
    (hsep : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    {a : Fin n → Pt} (hpast : ∀ i, Tendsto (fun t => p t i) atBot (𝓝 (a i)))
    (hsmall : 4 * (2 * forceConst G κ m / R) ≤ κ) (t : ℝ) :
    ‖G * ∑ i, ∑ j, diffTerm m (q 0) a q i j t‖
      ≤ xiConst G κ R m (q 0) * (|t| * ((R + |t|) ^ 3)⁻¹) := by
  set ε := 64 * (2 * forceConst G κ m / R) / κ ^ 3 * (|t| * ((R + |t|) ^ 3)⁻¹) with hε
  have hsum : |∑ i, ∑ j, diffTerm m (q 0) a q i j t|
      ≤ ∑ i, ∑ j, m i * ‖q 0 i‖ * (m j * ε) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact abs_diffTerm_le hsol hG hm hκ hR hsep hpast hsmall i j t
  have hprod : ∑ i, ∑ j, m i * ‖q 0 i‖ * (m j * ε)
      = (∑ i, m i * ‖q 0 i‖) * (∑ j, m j) * ε := by
    rw [← Finset.sum_mul_sum, ← Finset.sum_mul, mul_assoc]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hG]
  calc G * |∑ i, ∑ j, diffTerm m (q 0) a q i j t|
      ≤ G * ((∑ i, m i * ‖q 0 i‖) * (∑ j, m j) * ε) := by
        apply mul_le_mul_of_nonneg_left _ hG
        rw [← hprod]; exact hsum
    _ = xiConst G κ R m (q 0) * (|t| * ((R + |t|) ^ 3)⁻¹) := by
        unfold xiConst; rw [hε]; ring

/-- `|Ξ(t) - Ξ(0)| ≤ c / (2R)` for all `t`. -/
theorem abs_Xi_sub_le (hsol : IsSolution G m q p) (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    (hκ : 0 < κ) (hR : 0 < R)
    (hsep : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    {a : Fin n → Pt} (hpast : ∀ i, Tendsto (fun t => p t i) atBot (𝓝 (a i)))
    (hsmall : 4 * (2 * forceConst G κ m / R) ≤ κ) (t : ℝ) :
    |Xi G m (q 0) a p t - Xi G m (q 0) a p 0| ≤ xiConst G κ R m (q 0) / (2 * R) := by
  set c := xiConst G κ R m (q 0) with hc
  have hc0 : 0 ≤ c := by
    have hC := forceConst_nonneg (m := m) hG hm hκ
    have h1 : 0 ≤ ∑ i, m i * ‖q 0 i‖ := Finset.sum_nonneg fun i _ => mul_nonneg (hm i) (norm_nonneg _)
    have h2 : 0 ≤ ∑ j, m j := Finset.sum_nonneg fun j _ => hm j
    rw [hc]; unfold xiConst; positivity
  have hne : ∀ s i j, i ≠ j → freeSep (q 0) a i j s ≠ 0 := by
    intro s i j hij h
    have h2 := freeSep_ge hsol hG hm hκ hR hsep hpast hsmall hij s
    rw [h, norm_zero] at h2
    have : 0 < κ / 2 * (R + |s|) := by positivity
    linarith
  have hder : ∀ s, HasDerivAt (Xi G m (q 0) a p)
      (G * ∑ i, ∑ j, diffTerm m (q 0) a q i j s) s := fun s =>
    hasDerivAt_Xi hsol (q 0) a s (hne s)
  have hR2 : R ≠ 0 := hR.ne'
  rcases le_total 0 t with ht | ht
  · have key := norm_sub_le_of_norm_deriv_le (f := Xi G m (q 0) a p)
      (f' := fun s => G * ∑ i, ∑ j, diffTerm m (q 0) a q i j s)
      (B := fun y => c * (-(R + y)⁻¹ + R / 2 * ((R + y) ^ 2)⁻¹))
      (B' := fun x => c * (x * ((R + x) ^ 3)⁻¹)) ht
      (fun x _ => hder x)
      (fun x hx => (hasDerivAt_cubic_forward (by linarith [hx.1] : R + x ≠ 0)).const_mul c)
      (fun x hx => by
        have := abs_deriv_Xi_le hsol hG hm hκ hR hsep hpast hsmall x
        rwa [abs_of_nonneg hx.1] at this)
    rw [Real.norm_eq_abs] at key
    have hpos : 0 < R + t := by linarith
    have hB : (-(R + t)⁻¹ + R / 2 * ((R + t) ^ 2)⁻¹) - (-(R + 0)⁻¹ + R / 2 * ((R + 0) ^ 2)⁻¹)
        ≤ 1 / (2 * R) := by
      have e1 : -(R + t)⁻¹ + R / 2 * ((R + t) ^ 2)⁻¹ = -((R / 2 + t) * ((R + t) ^ 2)⁻¹) := by
        have : R + t ≠ 0 := hpos.ne'
        field_simp; ring
      have e2 : -(R + 0)⁻¹ + R / 2 * ((R + 0) ^ 2)⁻¹ = -(1 / (2 * R)) := by
        field_simp; ring
      rw [e1, e2]
      have : 0 ≤ (R / 2 + t) * ((R + t) ^ 2)⁻¹ := by positivity
      linarith
    calc |Xi G m (q 0) a p t - Xi G m (q 0) a p 0|
        ≤ c * (-(R + t)⁻¹ + R / 2 * ((R + t) ^ 2)⁻¹)
          - c * (-(R + 0)⁻¹ + R / 2 * ((R + 0) ^ 2)⁻¹) := key
      _ = c * ((-(R + t)⁻¹ + R / 2 * ((R + t) ^ 2)⁻¹)
          - (-(R + 0)⁻¹ + R / 2 * ((R + 0) ^ 2)⁻¹)) := by ring
      _ ≤ c * (1 / (2 * R)) := mul_le_mul_of_nonneg_left hB hc0
      _ = c / (2 * R) := by ring
  · have key := norm_sub_le_of_norm_deriv_le (f := Xi G m (q 0) a p)
      (f' := fun s => G * ∑ i, ∑ j, diffTerm m (q 0) a q i j s)
      (B := fun y => c * ((R - y)⁻¹ - R / 2 * ((R - y) ^ 2)⁻¹))
      (B' := fun x => c * (-x * ((R - x) ^ 3)⁻¹)) ht
      (fun x _ => hder x)
      (fun x hx => (hasDerivAt_cubic_backward (by linarith [hx.2] : R - x ≠ 0)).const_mul c)
      (fun x hx => by
        have := abs_deriv_Xi_le hsol hG hm hκ hR hsep hpast hsmall x
        rwa [abs_of_nonpos hx.2, ← sub_eq_add_neg] at this)
    rw [Real.norm_eq_abs] at key
    have hpos : 0 < R - t := by linarith
    have hB : ((R - 0)⁻¹ - R / 2 * ((R - 0) ^ 2)⁻¹) - ((R - t)⁻¹ - R / 2 * ((R - t) ^ 2)⁻¹)
        ≤ 1 / (2 * R) := by
      have e1 : (R - t)⁻¹ - R / 2 * ((R - t) ^ 2)⁻¹ = (R / 2 - t) * ((R - t) ^ 2)⁻¹ := by
        have : R - t ≠ 0 := hpos.ne'
        field_simp; ring
      have e2 : (R - 0)⁻¹ - R / 2 * ((R - 0) ^ 2)⁻¹ = 1 / (2 * R) := by
        field_simp; ring
      rw [e1, e2]
      have : 0 ≤ (R / 2 - t) * ((R - t) ^ 2)⁻¹ := by
        have : 0 ≤ R / 2 - t := by linarith
        positivity
      linarith
    rw [abs_sub_comm]
    calc |Xi G m (q 0) a p 0 - Xi G m (q 0) a p t|
        ≤ c * ((R - 0)⁻¹ - R / 2 * ((R - 0) ^ 2)⁻¹)
          - c * ((R - t)⁻¹ - R / 2 * ((R - t) ^ 2)⁻¹) := key
      _ = c * (((R - 0)⁻¹ - R / 2 * ((R - 0) ^ 2)⁻¹)
          - ((R - t)⁻¹ - R / 2 * ((R - t) ^ 2)⁻¹)) := by ring
      _ ≤ c * (1 / (2 * R)) := mul_le_mul_of_nonneg_left hB hc0
      _ = c / (2 * R) := by ring

/-- The sum of the reciprocal asymptotic relative speeds, over ordered pairs. -/
noncomputable def pairSum (m : Fin n → ℝ) (a : Fin n → Pt) : ℝ :=
  ∑ i, ∑ j, (if i = j then 0 else m i * m j * ‖a j - a i‖⁻¹)

theorem tendsto_Xi_atTop (b a : Fin n → Pt) {c : Fin n → Pt}
    (hdist : ∀ i j, i ≠ j → a i ≠ a j)
    (hfut : ∀ i, Tendsto (fun t => p t i) atTop (𝓝 (c i))) :
    Tendsto (Xi G m b a p) atTop
      (𝓝 (∑ i, m i * (inner ℝ (b i) (c i) : ℝ) + G / 2 * pairSum m a)) := by
  unfold Xi pairSum
  refine Tendsto.add (tendsto_finset_sum _ fun i _ => ?_)
    ((tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => ?_).const_mul (G / 2))
  · have h : Tendsto (fun t => (inner ℝ (b i) (p t i) : ℝ)) atTop (𝓝 (inner ℝ (b i) (c i))) :=
      tendsto_const_nhds.inner (hfut i)
    exact h.const_mul (m i)
  · unfold pairTerm
    by_cases h : i = j
    · simp only [if_pos h]; exact tendsto_const_nhds
    · simp only [if_neg h]
      exact (tendsto_time_div_norm_atTop (d := b j - b i)
        (sub_ne_zero.mpr (hdist i j h).symm)).const_mul _

theorem tendsto_Xi_atBot (b a : Fin n → Pt)
    (hdist : ∀ i j, i ≠ j → a i ≠ a j)
    (hpast : ∀ i, Tendsto (fun t => p t i) atBot (𝓝 (a i))) :
    Tendsto (Xi G m b a p) atBot
      (𝓝 (∑ i, m i * (inner ℝ (b i) (a i) : ℝ) - G / 2 * pairSum m a)) := by
  have hrw : ∑ i, m i * (inner ℝ (b i) (a i) : ℝ) - G / 2 * pairSum m a
      = ∑ i, m i * (inner ℝ (b i) (a i) : ℝ)
        + G / 2 * ∑ i, ∑ j, (if i = j then 0 else m i * m j * (-‖a j - a i‖⁻¹)) := by
    have : ∑ i, ∑ j, (if i = j then 0 else m i * m j * (-‖a j - a i‖⁻¹)) = -pairSum m a := by
      unfold pairSum
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [this]; ring
  rw [hrw]
  unfold Xi
  refine Tendsto.add (tendsto_finset_sum _ fun i _ => ?_)
    ((tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => ?_).const_mul (G / 2))
  · have h : Tendsto (fun t => (inner ℝ (b i) (p t i) : ℝ)) atBot (𝓝 (inner ℝ (b i) (a i))) :=
      tendsto_const_nhds.inner (hpast i)
    exact h.const_mul (m i)
  · unfold pairTerm
    by_cases h : i = j
    · simp only [if_pos h]; exact tendsto_const_nhds
    · simp only [if_neg h]
      exact (tendsto_time_div_norm_atBot (d := b j - b i)
        (sub_ne_zero.mpr (hdist i j h).symm)).const_mul _

/-- **Minimal-deflection law.** For a solution whose pair separations grow at least linearly,
`‖q_j - q_i‖ ≥ κ (R + |t|)`, with past velocities `a` (pairwise distinct) and future velocities
`c`, and `R` large enough that `4 * (2 * forceConst / R) ≤ κ`:

  `| Σ m_i ⟪q_i(0), c_i - a_i⟫ + G Σ_{i ≠ j} m_i m_j / ‖a_j - a_i‖ | ≤ xiConst / R`.

The second sum runs over ordered pairs, so it equals `Λ(a) = Σ_{i<j} 2 G m_i m_j / ‖a_i - a_j‖`.
Since `xiConst` is itself `O(‖q(0)‖ / R)`, the right side is `O(‖q(0)‖ / R²)`. -/
theorem minimal_deflection (hsol : IsSolution G m q p) (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    (hκ : 0 < κ) (hR : 0 < R)
    (hsep : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    {a c : Fin n → Pt} (hdist : ∀ i j, i ≠ j → a i ≠ a j)
    (hpast : ∀ i, Tendsto (fun t => p t i) atBot (𝓝 (a i)))
    (hfut : ∀ i, Tendsto (fun t => p t i) atTop (𝓝 (c i)))
    (hsmall : 4 * (2 * forceConst G κ m / R) ≤ κ) :
    |∑ i, m i * (inner ℝ (q 0 i) (c i - a i) : ℝ) + G * pairSum m a|
      ≤ xiConst G κ R m (q 0) / R := by
  set X0 := Xi G m (q 0) a p 0
  set Lp := ∑ i, m i * (inner ℝ (q 0 i) (c i) : ℝ) + G / 2 * pairSum m a with hLp
  set Lm := ∑ i, m i * (inner ℝ (q 0 i) (a i) : ℝ) - G / 2 * pairSum m a with hLm
  have hb := abs_Xi_sub_le hsol hG hm hκ hR hsep hpast hsmall
  have h1 : |Lp - X0| ≤ xiConst G κ R m (q 0) / (2 * R) :=
    le_of_tendsto' ((tendsto_Xi_atTop (G := G) (m := m) (q 0) a hdist hfut).sub_const X0).abs hb
  have h2 : |Lm - X0| ≤ xiConst G κ R m (q 0) / (2 * R) :=
    le_of_tendsto' ((tendsto_Xi_atBot (G := G) (m := m) (q 0) a hdist hpast).sub_const X0).abs hb
  have heq : ∑ i, m i * (inner ℝ (q 0 i) (c i - a i) : ℝ) + G * pairSum m a = Lp - Lm := by
    rw [hLp, hLm]
    simp only [inner_sub_right, mul_sub, Finset.sum_sub_distrib]
    ring
  have hsplit : xiConst G κ R m (q 0) / R
      = xiConst G κ R m (q 0) / (2 * R) + xiConst G κ R m (q 0) / (2 * R) := by
    have : R ≠ 0 := hR.ne'
    field_simp; ring
  rw [heq, hsplit]
  calc |Lp - Lm| = |(Lp - X0) - (Lm - X0)| := by ring_nf
    _ ≤ |Lp - X0| + |Lm - X0| := abs_sub _ _
    _ ≤ _ := add_le_add h1 h2

/-- Lower bound for the deflection: the weighted sum of the deflections is at least
`G * pairSum - xiConst / R`. -/
theorem deflection_lower_bound (hsol : IsSolution G m q p) (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    (hκ : 0 < κ) (hR : 0 < R)
    (hsep : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    {a c : Fin n → Pt} (hdist : ∀ i j, i ≠ j → a i ≠ a j)
    (hpast : ∀ i, Tendsto (fun t => p t i) atBot (𝓝 (a i)))
    (hfut : ∀ i, Tendsto (fun t => p t i) atTop (𝓝 (c i)))
    (hsmall : 4 * (2 * forceConst G κ m / R) ≤ κ) :
    G * pairSum m a - xiConst G κ R m (q 0) / R ≤ ∑ i, m i * (‖q 0 i‖ * ‖c i - a i‖) := by
  have h := minimal_deflection hsol hG hm hκ hR hsep hdist hpast hfut hsmall
  have h1 := (abs_le.1 h).2
  have h2 : -(∑ i, m i * (inner ℝ (q 0 i) (c i - a i) : ℝ)) ≤ ∑ i, m i * (‖q 0 i‖ * ‖c i - a i‖) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := abs_real_inner_le_norm (q 0 i) (c i - a i)
    have h3 := (abs_le.1 this).1
    nlinarith [hm i]
  linarith

/-- No transparent encounter: once `xiConst / R < G * pairSum`, the outgoing velocities differ
from the incoming ones. -/
theorem outgoing_ne_incoming (hsol : IsSolution G m q p) (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    (hκ : 0 < κ) (hR : 0 < R)
    (hsep : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    {a c : Fin n → Pt} (hdist : ∀ i j, i ≠ j → a i ≠ a j)
    (hpast : ∀ i, Tendsto (fun t => p t i) atBot (𝓝 (a i)))
    (hfut : ∀ i, Tendsto (fun t => p t i) atTop (𝓝 (c i)))
    (hsmall : 4 * (2 * forceConst G κ m / R) ≤ κ)
    (hbig : xiConst G κ R m (q 0) / R < G * pairSum m a) : c ≠ a := by
  intro hca
  have h := deflection_lower_bound hsol hG hm hκ hR hsep hdist hpast hfut hsmall
  have h0 : ∑ i, m i * (‖q 0 i‖ * ‖c i - a i‖) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hca, sub_self, norm_zero, mul_zero, mul_zero]
  linarith

end Main

end CollinearScattering
