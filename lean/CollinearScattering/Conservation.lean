/-
Conservation of momentum and energy along solutions, and the resulting relations between
incoming and outgoing asymptotic velocities.
-/
import CollinearScattering.MinimalDeflection

open Filter Topology Set

namespace CollinearScattering

variable {n : ℕ} {G κ R : ℝ} {m : Fin n → ℝ} {q p : ℝ → Fin n → Pt}

theorem sum_inner_accel_eq_zero (c : Pt) (x : Fin n → Pt) :
    ∑ i, m i * (inner ℝ c (accel G m x i) : ℝ) = 0 := by
  have h : ∑ i, m i * (inner ℝ c (accel G m x i) : ℝ)
      = G * ∑ i, ∑ j, (if j = i then 0 else m i * m j * (inner ℝ c (pairKernel (x j - x i)) : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_accel, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [h, sum_sum_antisymm, mul_zero]
  intro i j
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij, if_neg (Ne.symm hij), ← neg_sub (x j) (x i), pairKernel_neg, inner_neg_right]
    ring

/-- Momentum: the outgoing and incoming asymptotic velocities have the same mass-weighted sum. -/
theorem momentum_conserved (hsol : IsSolution G m q p) {a b : Fin n → Pt}
    (hpast : ∀ i, Tendsto (fun t => p t i) atBot (𝓝 (a i)))
    (hfut : ∀ i, Tendsto (fun t => p t i) atTop (𝓝 (b i))) :
    ∑ i, m i • b i = ∑ i, m i • a i := by
  refine ext_inner_left ℝ fun c => ?_
  set f : ℝ → ℝ := fun t => ∑ i, m i * (inner ℝ c (p t i) : ℝ) with hf
  have hd : ∀ t, HasDerivAt f 0 t := by
    intro t
    have h := HasDerivAt.fun_sum (u := Finset.univ) (A := fun i s => m i * (inner ℝ c (p s i) : ℝ))
      (A' := fun i => m i * (inner ℝ c (accel G m (q t) i) : ℝ))
      (fun i _ => ((hasDerivAt_const t c).inner ℝ (hsol.newton t i)).const_mul (m i) |> fun h => by
        simpa using h)
    rw [sum_inner_accel_eq_zero] at h
    exact h
  have hconst : ∀ t, f t = f 0 := fun t =>
    is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  have hfc : f = fun _ => f 0 := funext hconst
  have h1 : Tendsto f atTop (𝓝 (∑ i, m i * (inner ℝ c (b i) : ℝ))) :=
    tendsto_finsetSum _ fun i _ => (tendsto_const_nhds.inner (hfut i)).const_mul (m i)
  have h2 : Tendsto f atBot (𝓝 (∑ i, m i * (inner ℝ c (a i) : ℝ))) :=
    tendsto_finsetSum _ fun i _ => (tendsto_const_nhds.inner (hpast i)).const_mul (m i)
  rw [hfc] at h1 h2
  have e1 := tendsto_nhds_unique h1 tendsto_const_nhds
  have e2 := tendsto_nhds_unique h2 tendsto_const_nhds
  simp only [inner_sum, inner_smul_right]
  rw [e1, e2]

/-- Twice the potential, as a sum over ordered pairs. -/
noncomputable def pot2 (m : Fin n → ℝ) (x : Fin n → Pt) : ℝ :=
  ∑ i, ∑ j, (if j = i then 0 else m i * m j * ‖x j - x i‖⁻¹)

/-- Twice the energy. -/
noncomputable def energy2 (G : ℝ) (m : Fin n → ℝ) (x y : Fin n → Pt) : ℝ :=
  ∑ i, m i * ‖y i‖ ^ 2 - G * pot2 m x

theorem hasDerivAt_energy2 (hsol : IsSolution G m q p) (t : ℝ) :
    HasDerivAt (fun s => energy2 G m (q s) (p s)) 0 t := by
  have hK : HasDerivAt (fun s => ∑ i, m i * ‖p s i‖ ^ 2)
      (∑ i, m i * (2 * (inner ℝ (p t i) (accel G m (q t) i) : ℝ))) t :=
    HasDerivAt.fun_sum fun i _ => ((hsol.newton t i).norm_sq).const_mul (m i)
  have hU : HasDerivAt (fun s => pot2 m (q s))
      (∑ i, ∑ j, (if j = i then 0 else m i * m j *
        (-(inner ℝ (pairKernel (q t j - q t i)) (p t j - p t i) : ℝ)))) t := by
    unfold pot2
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    by_cases h : j = i
    · simp only [if_pos h]; exact hasDerivAt_const t 0
    · simp only [if_neg h]
      have hr : HasDerivAt (fun s => q s j - q s i) (p t j - p t i) t :=
        (hsol.velocity t j).sub (hsol.velocity t i)
      exact (hasDerivAt_inv_norm hr
        (sub_ne_zero.mpr (hsol.collisionFree t j i h))).const_mul (m i * m j)
  have hE := hK.sub (hU.const_mul G)
  have hzero : ∑ i, m i * (2 * (inner ℝ (p t i) (accel G m (q t) i) : ℝ))
      - G * ∑ i, ∑ j, (if j = i then 0 else m i * m j *
        (-(inner ℝ (pairKernel (q t j - q t i)) (p t j - p t i) : ℝ))) = 0 := by
    have h1 : ∑ i, m i * (2 * (inner ℝ (p t i) (accel G m (q t) i) : ℝ))
        - G * ∑ i, ∑ j, (if j = i then 0 else m i * m j *
          (-(inner ℝ (pairKernel (q t j - q t i)) (p t j - p t i) : ℝ)))
        = G * ∑ i, ∑ j, (if j = i then 0 else m i * m j *
          ((inner ℝ (p t i) (pairKernel (q t j - q t i)) : ℝ)
            + (inner ℝ (p t j) (pairKernel (q t j - q t i)) : ℝ))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_accel, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · ring
      · rw [inner_sub_right, real_inner_comm (p t j), real_inner_comm (p t i)]
        ring
    rw [h1, sum_sum_antisymm, mul_zero]
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij, if_neg (Ne.symm hij), ← neg_sub (q t j) (q t i), pairKernel_neg,
        inner_neg_right, inner_neg_right]
      ring
  rw [hzero] at hE
  exact hE

theorem tendsto_pot2_zero {l : Filter ℝ} (hl : Tendsto (fun t : ℝ => |t|) l atTop)
    (hκ : 0 < κ) (hR : 0 < R)
    (hsep : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖) :
    Tendsto (fun t => pot2 m (q t)) l (𝓝 0) := by
  have hadd : Tendsto (fun t : ℝ => R + |t|) l atTop := tendsto_atTop_add_const_left l R hl
  have hmul : Tendsto (fun t : ℝ => κ * (R + |t|)) l atTop := hadd.const_mul_atTop hκ
  have hinv : Tendsto (fun t : ℝ => (κ * (R + |t|))⁻¹) l (𝓝 0) :=
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hmul
  unfold pot2
  suffices key : Tendsto (fun t => ∑ i, ∑ j, (if j = i then 0 else m i * m j * ‖q t j - q t i‖⁻¹))
      l (𝓝 (∑ _i : Fin n, ∑ _j : Fin n, (0 : ℝ))) by simpa using key
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  by_cases h : j = i
  · simp only [if_pos h]; exact tendsto_const_nhds
  · simp only [if_neg h]
    have hz : Tendsto (fun t => ‖q t j - q t i‖⁻¹) l (𝓝 0) := by
      refine squeeze_zero (fun t => by positivity) (fun t => ?_) hinv
      have hpos : 0 < κ * (R + |t|) := by positivity
      exact inv_anti₀ hpos (hsep t i j (Ne.symm h))
    simpa using hz.const_mul (m i * m j)

/-- Energy: along a linearly separating solution the outgoing and incoming asymptotic velocities
have the same kinetic energy. -/
theorem energy_conserved (hsol : IsSolution G m q p) (hκ : 0 < κ) (hR : 0 < R)
    (hsep : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖) {a b : Fin n → Pt}
    (hpast : ∀ i, Tendsto (fun t => p t i) atBot (𝓝 (a i)))
    (hfut : ∀ i, Tendsto (fun t => p t i) atTop (𝓝 (b i))) :
    ∑ i, m i * ‖b i‖ ^ 2 = ∑ i, m i * ‖a i‖ ^ 2 := by
  set f : ℝ → ℝ := fun s => energy2 G m (q s) (p s) with hf
  have hd := hasDerivAt_energy2 hsol
  have hconst : ∀ t, f t = f 0 := fun t =>
    is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  have hfc : f = fun _ => f 0 := funext hconst
  have h1 : Tendsto f atTop (𝓝 (∑ i, m i * ‖b i‖ ^ 2 - G * 0)) :=
    (tendsto_finsetSum _ fun i _ => (((hfut i).norm).pow 2).const_mul (m i)).sub
      ((tendsto_pot2_zero tendsto_abs_atTop_atTop hκ hR hsep).const_mul G)
  have h2 : Tendsto f atBot (𝓝 (∑ i, m i * ‖a i‖ ^ 2 - G * 0)) :=
    (tendsto_finsetSum _ fun i _ => (((hpast i).norm).pow 2).const_mul (m i)).sub
      ((tendsto_pot2_zero tendsto_abs_atBot_atTop hκ hR hsep).const_mul G)
  rw [hfc] at h1 h2
  have e1 := tendsto_nhds_unique h1 tendsto_const_nhds
  have e2 := tendsto_nhds_unique h2 tendsto_const_nhds
  linarith

end CollinearScattering
