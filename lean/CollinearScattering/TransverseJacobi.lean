import CollinearScattering.Statement

/-!
# The transverse Jacobi field of a rectilinear orbit

Entry of the beam: a nondegeneracy fact in the
variables of Newton's equations.

Along a motion on a line, with scalar positions `x i`, a displacement `y i` of the bodies in the
perpendicular direction satisfies, to first order, `y'' = -A(t) y`, where
`(A z) i = G ∑_{j ≠ i} m j (z i - z j) / |x i - x j|³` is the pair Laplacian of the
configuration. The motion itself satisfies `x'' = -A x`.

* `pairLap`, `accel_line`: the operator, and Newton's acceleration on a line in terms of it.
* `pairLap_symm`: `A` is self-adjoint for the mass inner product.
* `hasDerivAt_wronskian`, `wronskian_const`: the Wronskian
  `∑ m i (x i y' i - x' i y i)` of the motion and a transverse field is constant. It is the
  first variation of the angular momentum.
* `wronskian_eq_of_tendsto`: if the velocities of the motion tend to `b`, the field tends to
  `δ` and `x y'` tends to zero, the constant is `-∑ m i b i δ i`. So the field with limit `δ`
  has zero first variation of angular momentum exactly when `δ` is orthogonal to `b` for the mass
  inner product.
* `eq_zero_of_initial`: forward uniqueness for the transverse equation.
* `not_rotation`: **a transverse field with a nonzero limit at infinity is at no time an
  infinitesimal rotation of the motion**: there are no time `t` and number `α` with
  `y t = α x t` and `y' t = α x' t`. The rotation fields `α x` are exactly the transverse fields
  that the reduced variables (shape and scaled velocities) do not see, so this is the statement
  that a transverse offset of the beam at fixed incoming velocities produces a nonzero bending
  coordinate at every later time.

The differentiability of the beam in its offsets, with Jacobi fields as derivatives, is proved in
`BeamDerivative.lean`; the scalar transverse equation is related to those Jacobi fields in
`CollinearLinearization.lean`; and the derivatives of the bending coordinates in the reduced
variables are computed in `BendingDerivative.lean` (`hasDerivAt_bending_variation`).
-/

namespace CollinearScattering.TransverseJacobi

open Set Filter Topology

variable {n : ℕ}

/-- The pair Laplacian of a configuration `x` on a line, applied to `z`. -/
noncomputable def pairLap (G : ℝ) (m x z : Fin n → ℝ) (i : Fin n) : ℝ :=
  G * ∑ j, if j = i then 0 else m j * (z i - z j) / |x i - x j| ^ 3

/-- A bound for the coefficients of the pair Laplacian. -/
noncomputable def cLap (G : ℝ) (m x : Fin n → ℝ) : ℝ :=
  |G| * ∑ i, ∑ j, if j = i then 0 else |m j| * 2 / |x i - x j| ^ 3

lemma pairLap_sub (G : ℝ) (m x z w : Fin n → ℝ) (i : Fin n) :
    pairLap G m x (z - w) i = pairLap G m x z i - pairLap G m x w i := by
  unfold pairLap
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp
  · simp only [Pi.sub_apply]; ring

lemma pairLap_smul (G : ℝ) (m x z : Fin n → ℝ) (α : ℝ) (i : Fin n) :
    pairLap G m x (α • z) i = α * pairLap G m x z i := by
  unfold pairLap
  have h : ∀ j, (if j = i then 0 else m j * ((α • z) i - (α • z) j) / |x i - x j| ^ 3)
      = α * (if j = i then 0 else m j * (z i - z j) / |x i - x j| ^ 3) := by
    intro j
    split_ifs
    · simp
    · simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [Finset.sum_congr rfl fun j _ => h j, ← Finset.mul_sum]
  ring

lemma pairLap_zero (G : ℝ) (m x : Fin n → ℝ) (i : Fin n) :
    pairLap G m x (0 : Fin n → ℝ) i = 0 := by
  unfold pairLap
  simp

/-- Newton's acceleration for a configuration on the line spanned by a unit vector `e`. -/
theorem accel_line (G : ℝ) (m x : Fin n → ℝ) {e : Pt} (he : ‖e‖ = 1) (i : Fin n) :
    accel G m (fun k => x k • e) i = (-pairLap G m x x i) • e := by
  unfold accel pairLap
  rw [← mul_neg, mul_smul, ← Finset.sum_neg_distrib, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  beta_reduce
  split_ifs with h
  · simp
  · have hn : ‖x j • e - x i • e‖ = |x i - x j| := by
      rw [← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs, abs_sub_comm]
    rw [hn, ← sub_smul, smul_smul]
    congr 1
    ring

/-- The pair Laplacian is self-adjoint for the mass inner product. -/
theorem pairLap_symm (G : ℝ) (m x u z : Fin n → ℝ) :
    ∑ i, m i * (u i * pairLap G m x z i) = ∑ i, m i * (z i * pairLap G m x u i) := by
  have hanti : ∀ i j : Fin n,
      (if i = j then (0 : ℝ) else m j * m i * (z j * u i - u j * z i) / |x j - x i| ^ 3)
        = -(if j = i then (0 : ℝ) else m i * m j * (z i * u j - u i * z j) / |x i - x j| ^ 3) := by
    intro i j
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg (fun e => h e.symm), abs_sub_comm (x j) (x i)]
      ring
  have hS : ∑ i, ∑ j, (if j = i then (0 : ℝ)
      else m i * m j * (z i * u j - u i * z j) / |x i - x j| ^ 3) = 0 := by
    have h1 : ∑ i, ∑ j, (if j = i then (0 : ℝ)
        else m i * m j * (z i * u j - u i * z j) / |x i - x j| ^ 3)
        = -∑ i, ∑ j, (if j = i then (0 : ℝ)
        else m i * m j * (z i * u j - u i * z j) / |x i - x j| ^ 3) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => hanti i j
    linarith
  have key : ∑ i, m i * (u i * pairLap G m x z i) - ∑ i, m i * (z i * pairLap G m x u i)
      = G * ∑ i, ∑ j, (if j = i then (0 : ℝ)
        else m i * m j * (z i * u j - u i * z j) / |x i - x j| ^ 3) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold pairLap
    have e : m i * (u i * (G * ∑ j, if j = i then 0 else m j * (z i - z j) / |x i - x j| ^ 3))
        - m i * (z i * (G * ∑ j, if j = i then 0 else m j * (u i - u j) / |x i - x j| ^ 3))
        = G * ∑ j, (m i * u i * (if j = i then 0 else m j * (z i - z j) / |x i - x j| ^ 3)
          - m i * z i * (if j = i then 0 else m j * (u i - u j) / |x i - x j| ^ 3)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [e]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp
    · ring
  rw [hS, mul_zero] at key
  linarith

/-- The Wronskian of the motion and a transverse field: the first variation of the angular
momentum. -/
def wronskian (m x x' y y' : Fin n → ℝ) : ℝ := ∑ i, m i * (x i * y' i - x' i * y i)

/-- The Wronskian has zero derivative. -/
theorem hasDerivAt_wronskian {G : ℝ} {m : Fin n → ℝ} {x x' y y' : ℝ → Fin n → ℝ} {t : ℝ}
    (hx : HasDerivAt x (x' t) t)
    (hx' : HasDerivAt x' (fun i => -pairLap G m (x t) (x t) i) t)
    (hy : HasDerivAt y (y' t) t)
    (hy' : HasDerivAt y' (fun i => -pairLap G m (x t) (y t) i) t) :
    HasDerivAt (fun t => wronskian m (x t) (x' t) (y t) (y' t)) 0 t := by
  have hxi := hasDerivAt_pi.mp hx
  have hx'i := hasDerivAt_pi.mp hx'
  have hyi := hasDerivAt_pi.mp hy
  have hy'i := hasDerivAt_pi.mp hy'
  have h : HasDerivAt (fun t => ∑ i, m i * (x t i * y' t i - x' t i * y t i))
      (∑ i, m i * ((x' t i * y' t i + x t i * (-pairLap G m (x t) (y t) i))
        - ((-pairLap G m (x t) (x t) i) * y t i + x' t i * y' t i))) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    exact (((hxi i).mul (hy'i i)).sub ((hx'i i).mul (hyi i))).const_mul (m i)
  have hz : ∑ i, m i * ((x' t i * y' t i + x t i * (-pairLap G m (x t) (y t) i))
      - ((-pairLap G m (x t) (x t) i) * y t i + x' t i * y' t i)) = 0 := by
    have h1 := pairLap_symm G m (x t) (x t) (y t)
    have h2 : ∑ i, m i * ((x' t i * y' t i + x t i * (-pairLap G m (x t) (y t) i))
        - ((-pairLap G m (x t) (x t) i) * y t i + x' t i * y' t i))
        = ∑ i, m i * (y t i * pairLap G m (x t) (x t) i)
          - ∑ i, m i * (x t i * pairLap G m (x t) (y t) i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2, h1, sub_self]
  rw [hz] at h
  exact h

/-- The Wronskian is constant. -/
theorem wronskian_const {G : ℝ} {m : Fin n → ℝ} {x x' y y' : ℝ → Fin n → ℝ} {T : ℝ}
    (hx : ∀ t ≥ T, HasDerivAt x (x' t) t)
    (hx' : ∀ t ≥ T, HasDerivAt x' (fun i => -pairLap G m (x t) (x t) i) t)
    (hy : ∀ t ≥ T, HasDerivAt y (y' t) t)
    (hy' : ∀ t ≥ T, HasDerivAt y' (fun i => -pairLap G m (x t) (y t) i) t) :
    ∀ t ≥ T, wronskian m (x t) (x' t) (y t) (y' t) = wronskian m (x T) (x' T) (y T) (y' T) := by
  intro t ht
  have hd : ∀ s ∈ Icc T t, HasDerivAt (fun t => wronskian m (x t) (x' t) (y t) (y' t)) 0 s :=
    fun s hs => hasDerivAt_wronskian (hx s hs.1) (hx' s hs.1) (hy s hs.1) (hy' s hs.1)
  exact constant_of_has_deriv_right_zero
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) t (right_mem_Icc.mpr ht)

/-- **The value of the Wronskian.** If the velocities of the motion tend to `b`, the transverse
field tends to `δ`, and `∑ m i x i y' i` tends to zero, then the Wronskian is `-∑ m i b i δ i`
at every time. -/
theorem wronskian_eq_of_tendsto {G : ℝ} {m : Fin n → ℝ} {x x' y y' : ℝ → Fin n → ℝ} {T : ℝ}
    (hx : ∀ t ≥ T, HasDerivAt x (x' t) t)
    (hx' : ∀ t ≥ T, HasDerivAt x' (fun i => -pairLap G m (x t) (x t) i) t)
    (hy : ∀ t ≥ T, HasDerivAt y (y' t) t)
    (hy' : ∀ t ≥ T, HasDerivAt y' (fun i => -pairLap G m (x t) (y t) i) t)
    {b δ : Fin n → ℝ} (hb : Tendsto x' atTop (𝓝 b)) (hδ : Tendsto y atTop (𝓝 δ))
    (hxy : Tendsto (fun t => ∑ i, m i * (x t i * y' t i)) atTop (𝓝 0)) :
    ∀ t ≥ T, wronskian m (x t) (x' t) (y t) (y' t) = -∑ i, m i * (b i * δ i) := by
  have hconst := wronskian_const hx hx' hy hy'
  have h2 : Tendsto (fun t => ∑ i, m i * (x' t i * y t i)) atTop (𝓝 (∑ i, m i * (b i * δ i))) :=
    tendsto_finsetSum _ fun i _ =>
      (((tendsto_pi_nhds.mp hb i).mul (tendsto_pi_nhds.mp hδ i)).const_mul (m i))
  have h3 : Tendsto (fun t => wronskian m (x t) (x' t) (y t) (y' t)) atTop
      (𝓝 (0 - ∑ i, m i * (b i * δ i))) := by
    refine (hxy.sub h2).congr fun t => ?_
    unfold wronskian
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h4 : Tendsto (fun t => wronskian m (x t) (x' t) (y t) (y' t)) atTop
      (𝓝 (wronskian m (x T) (x' T) (y T) (y' T))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop T] with t ht
    exact (hconst t ht).symm
  intro t ht
  rw [hconst t ht, tendsto_nhds_unique h4 h3, zero_sub]

/-! ## Uniqueness, and the fields that are not rotations -/

lemma abs_pairLap_le (G : ℝ) (m x z : Fin n → ℝ) (i : Fin n) :
    |pairLap G m x z i| ≤ cLap G m x * ‖z‖ := by
  unfold pairLap cLap
  rw [abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg G)
  have hterm : ∀ j, |if j = i then 0 else m j * (z i - z j) / |x i - x j| ^ 3|
      ≤ (if j = i then 0 else |m j| * 2 / |x i - x j| ^ 3) * ‖z‖ := by
    intro j
    split_ifs with h
    · simp
    · rw [abs_div, abs_mul, abs_pow, abs_abs]
      have h1 : |z i - z j| ≤ 2 * ‖z‖ := by
        have ha := norm_le_pi_norm z i
        have hb := norm_le_pi_norm z j
        rw [Real.norm_eq_abs] at ha hb
        have hc := abs_sub (z i) (z j)
        linarith
      have h2 : 0 ≤ |x i - x j| ^ 3 := by positivity
      calc |m j| * |z i - z j| / |x i - x j| ^ 3
          ≤ |m j| * (2 * ‖z‖) / |x i - x j| ^ 3 := by gcongr
        _ = |m j| * 2 / |x i - x j| ^ 3 * ‖z‖ := by ring
  have hnn : ∀ i' j : Fin n,
      0 ≤ (if j = i' then (0 : ℝ) else |m j| * 2 / |x i' - x j| ^ 3) := by
    intro i' j
    split_ifs
    · exact le_rfl
    · positivity
  calc |∑ j, if j = i then 0 else m j * (z i - z j) / |x i - x j| ^ 3|
      ≤ ∑ j, |if j = i then 0 else m j * (z i - z j) / |x i - x j| ^ 3| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (if j = i then 0 else |m j| * 2 / |x i - x j| ^ 3) * ‖z‖ :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = (∑ j, if j = i then 0 else |m j| * 2 / |x i - x j| ^ 3) * ‖z‖ := by
        rw [Finset.sum_mul]
    _ ≤ (∑ i', ∑ j, if j = i' then 0 else |m j| * 2 / |x i' - x j| ^ 3) * ‖z‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact Finset.single_le_sum
          (f := fun i' => ∑ j, if j = i' then 0 else |m j| * 2 / |x i' - x j| ^ 3)
          (fun i' _ => Finset.sum_nonneg fun j _ => hnn i' j) (Finset.mem_univ i)

lemma continuousOn_cLap {G : ℝ} {m : Fin n → ℝ} {x : ℝ → Fin n → ℝ} {s : Set ℝ}
    (hx : ContinuousOn x s) (hd : ∀ t ∈ s, ∀ i j, i ≠ j → x t i ≠ x t j) :
    ContinuousOn (fun t => cLap G m (x t)) s := by
  unfold cLap
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => ?_)
  by_cases h : j = i
  · simp only [if_pos h]
    exact continuousOn_const
  · simp only [if_neg h]
    have hxi : ContinuousOn (fun t => x t i) s := (continuous_apply i).comp_continuousOn hx
    have hxj : ContinuousOn (fun t => x t j) s := (continuous_apply j).comp_continuousOn hx
    refine continuousOn_const.div (((hxi.sub hxj).abs).pow 3) fun t ht => ?_
    exact pow_ne_zero 3 (abs_ne_zero.mpr (sub_ne_zero.mpr (hd t ht i j (Ne.symm h))))

/-- **Forward uniqueness for the transverse equation, on an interval.** A transverse field that
vanishes with its derivative at the left end of an interval vanishes on the interval. -/
theorem eq_zero_on_Icc {G : ℝ} {m : Fin n → ℝ} {x z z' : ℝ → Fin n → ℝ} {t₀ T : ℝ}
    (hxc : ContinuousOn x (Icc t₀ T)) (hd : ∀ t ∈ Icc t₀ T, ∀ i j, i ≠ j → x t i ≠ x t j)
    (hz : ∀ t ∈ Icc t₀ T, HasDerivAt z (z' t) t)
    (hz' : ∀ t ∈ Icc t₀ T, HasDerivAt z' (fun i => -pairLap G m (x t) (z t) i) t)
    (h0 : z t₀ = 0) (h0' : z' t₀ = 0) : ∀ t ∈ Icc t₀ T, z t = 0 ∧ z' t = 0 := by
  intro t ht
  have hsub : ∀ s, s ∈ Icc t₀ t → s ∈ Icc t₀ T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have hcont : ContinuousOn (fun s => cLap G m (x s)) (Icc t₀ t) :=
    continuousOn_cLap (hxc.mono hsub) (fun s hs => hd s (hsub s hs))
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hcont
  have hK0 : (0 : ℝ) ≤ max 1 C := le_trans zero_le_one (le_max_left _ _)
  have hKc : ∀ s ∈ Icc t₀ t, cLap G m (x s) ≤ (Real.toNNReal (max 1 C) : ℝ) := fun s hs => by
    rw [Real.coe_toNNReal _ hK0]
    exact le_trans (hC ⟨s, hs, rfl⟩) (le_max_right _ _)
  have hK1 : (1 : ℝ) ≤ (Real.toNNReal (max 1 C) : ℝ) := by
    rw [Real.coe_toNNReal _ hK0]
    exact le_max_left _ _
  have hv : ∀ s ∈ Ico t₀ t, LipschitzOnWith (Real.toNNReal (max 1 C))
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (p.2, fun i => -pairLap G m (x s) p.1 i)) univ := by
    intro s hs
    refine LipschitzOnWith.of_dist_le_mul fun p _ p' _ => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have e : ((p.2, fun i => -pairLap G m (x s) p.1 i) :
          (Fin n → ℝ) × (Fin n → ℝ)) - (p'.2, fun i => -pairLap G m (x s) p'.1 i)
        = (p.2 - p'.2, fun i => -pairLap G m (x s) (p.1 - p'.1) i) := by
      refine Prod.ext rfl ?_
      funext i
      show -pairLap G m (x s) p.1 i - -pairLap G m (x s) p'.1 i
        = -pairLap G m (x s) (p.1 - p'.1) i
      rw [pairLap_sub]
      ring
    rw [e, Prod.norm_def]
    refine max_le ?_ ?_
    · calc ‖p.2 - p'.2‖ ≤ ‖p - p'‖ := norm_snd_le (p - p')
        _ ≤ (Real.toNNReal (max 1 C) : ℝ) * ‖p - p'‖ :=
          le_mul_of_one_le_left (norm_nonneg _) hK1
    · rw [pi_norm_le_iff_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))]
      intro i
      rw [Real.norm_eq_abs, abs_neg]
      calc |pairLap G m (x s) (p.1 - p'.1) i| ≤ cLap G m (x s) * ‖p.1 - p'.1‖ :=
            abs_pairLap_le _ _ _ _ _
        _ ≤ (Real.toNNReal (max 1 C) : ℝ) * ‖p - p'‖ :=
          mul_le_mul (hKc s ⟨hs.1, hs.2.le⟩) (norm_fst_le (p - p')) (norm_nonneg _)
            (NNReal.coe_nonneg _)
  have hf : ∀ s ∈ Icc t₀ t, HasDerivAt (fun s => (z s, z' s))
      ((fun p : (Fin n → ℝ) × (Fin n → ℝ) => (p.2, fun i => -pairLap G m (x s) p.1 i))
        (z s, z' s)) s := fun s hs => (hz s (hsub s hs)).prodMk (hz' s (hsub s hs))
  have key := ODE_solution_unique_of_mem_Icc_right
    (v := fun (s : ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) => (p.2, fun i => -pairLap G m (x s) p.1 i))
    (s := fun _ => univ) (K := Real.toNNReal (max 1 C))
    (f := fun s => (z s, z' s)) (g := fun _ => (0 : (Fin n → ℝ) × (Fin n → ℝ)))
    (a := t₀) (b := t) hv
    (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hf s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
    (fun _ _ => trivial) continuousOn_const
    (fun s _ => by
      have e : ((fun p : (Fin n → ℝ) × (Fin n → ℝ) => (p.2, fun i => -pairLap G m (x s) p.1 i))
          (0 : (Fin n → ℝ) × (Fin n → ℝ))) = 0 := by
        refine Prod.ext rfl ?_
        funext i
        show -pairLap G m (x s) 0 i = 0
        rw [pairLap_zero, neg_zero]
      show HasDerivWithinAt (fun _ : ℝ => (0 : (Fin n → ℝ) × (Fin n → ℝ)))
        ((fun p : (Fin n → ℝ) × (Fin n → ℝ) => (p.2, fun i => -pairLap G m (x s) p.1 i)) 0)
        (Ici s) s
      rw [e]
      exact (hasDerivAt_const s (0 : (Fin n → ℝ) × (Fin n → ℝ))).hasDerivWithinAt)
    (fun _ _ => trivial)
    (by show (z t₀, z' t₀) = 0; rw [h0, h0']; rfl)
  have h : (z t, z' t) = (0 : (Fin n → ℝ) × (Fin n → ℝ)) := key (right_mem_Icc.mpr ht.1)
  exact Prod.mk_eq_zero.mp h

/-- **Forward uniqueness for the transverse equation.** A transverse field that vanishes with
its derivative at one time vanishes at all later times. -/
theorem eq_zero_of_initial {G : ℝ} {m : Fin n → ℝ} {x z z' : ℝ → Fin n → ℝ} {t₀ : ℝ}
    (hxc : ContinuousOn x (Ici t₀)) (hd : ∀ t ≥ t₀, ∀ i j, i ≠ j → x t i ≠ x t j)
    (hz : ∀ t ≥ t₀, HasDerivAt z (z' t) t)
    (hz' : ∀ t ≥ t₀, HasDerivAt z' (fun i => -pairLap G m (x t) (z t) i) t)
    (h0 : z t₀ = 0) (h0' : z' t₀ = 0) : ∀ t ≥ t₀, z t = 0 ∧ z' t = 0 := fun t ht =>
  eq_zero_on_Icc (T := t) (hxc.mono fun s hs => hs.1) (fun s hs => hd s hs.1)
    (fun s hs => hz s hs.1) (fun s hs => hz' s hs.1) h0 h0' t ⟨ht, le_rfl⟩

/-- **Backward uniqueness.** A transverse field that vanishes with its derivative at one time
vanishes at all earlier times. -/
theorem eq_zero_of_final {G : ℝ} {m : Fin n → ℝ} {x z z' : ℝ → Fin n → ℝ} {t₀ : ℝ}
    (hxc : ContinuousOn x (Iic t₀)) (hd : ∀ t ≤ t₀, ∀ i j, i ≠ j → x t i ≠ x t j)
    (hz : ∀ t ≤ t₀, HasDerivAt z (z' t) t)
    (hz' : ∀ t ≤ t₀, HasDerivAt z' (fun i => -pairLap G m (x t) (z t) i) t)
    (h0 : z t₀ = 0) (h0' : z' t₀ = 0) : ∀ t ≤ t₀, z t = 0 ∧ z' t = 0 := by
  have hneg : ContinuousOn (fun s : ℝ => -s) (Ici (-t₀)) := continuous_neg.continuousOn
  have key := eq_zero_of_initial (G := G) (m := m) (x := fun s => x (-s))
    (z := fun s => z (-s)) (z' := fun s => -z' (-s)) (t₀ := -t₀)
    (hxc.comp hneg fun s hs => by
      have h1 : -t₀ ≤ s := hs
      show -s ≤ t₀
      linarith)
    (fun s hs => hd (-s) (by linarith))
    (fun s hs => by
      have h1 := (hz (-s) (by linarith)).scomp s (hasDerivAt_neg s)
      have h2 : HasDerivAt (fun s => z (-s)) (-z' (-s)) s := by
        convert h1 using 1
        all_goals first | rfl | simp
      exact h2)
    (fun s hs => by
      have h1 := ((hz' (-s) (by linarith)).scomp s (hasDerivAt_neg s)).neg
      have h2 : HasDerivAt (fun s => -z' (-s))
          (fun i => -pairLap G m (x (-s)) (z (-s)) i) s := by
        convert h1 using 1
        all_goals try rfl
        funext i
        simp
      exact h2)
    (by show z (- -t₀) = 0; rw [neg_neg]; exact h0)
    (by show -z' (- -t₀) = 0; rw [neg_neg, h0', neg_zero])
  intro t ht
  have h := key (-t) (by linarith)
  simp only [neg_neg, neg_eq_zero] at h
  exact h

/-- **A transverse field with a nonzero limit is never a rotation.** Let `x` be a motion on a
line without collisions for `t ≥ T` whose size tends to infinity, and `y` a transverse field
along it that tends to a nonzero limit. Then at no time `t ≥ T` is `(y, y')` a multiple of
`(x, x')`. -/
theorem not_rotation {G : ℝ} {m : Fin n → ℝ} {x x' y y' : ℝ → Fin n → ℝ} {T : ℝ}
    (hx : ∀ t ≥ T, HasDerivAt x (x' t) t)
    (hx' : ∀ t ≥ T, HasDerivAt x' (fun i => -pairLap G m (x t) (x t) i) t)
    (hy : ∀ t ≥ T, HasDerivAt y (y' t) t)
    (hy' : ∀ t ≥ T, HasDerivAt y' (fun i => -pairLap G m (x t) (y t) i) t)
    (hd : ∀ t ≥ T, ∀ i j, i ≠ j → x t i ≠ x t j)
    (hxu : Tendsto (fun t => ‖x t‖) atTop atTop)
    {δ : Fin n → ℝ} (hδ : δ ≠ 0) (hyl : Tendsto y atTop (𝓝 δ)) :
    ∀ t ≥ T, ∀ α : ℝ, ¬(y t = α • x t ∧ y' t = α • x' t) := by
  rintro t₀ ht₀ α ⟨h1, h2⟩
  have hxc : ContinuousOn x (Ici t₀) := fun s hs =>
    (hx s (le_trans ht₀ hs)).continuousAt.continuousWithinAt
  have hz := eq_zero_of_initial (G := G) (m := m) (x := x)
    (z := fun t => y t - α • x t) (z' := fun t => y' t - α • x' t) hxc
    (fun s hs => hd s (le_trans ht₀ hs))
    (fun s hs => (hy s (le_trans ht₀ hs)).sub ((hx s (le_trans ht₀ hs)).const_smul α))
    (fun s hs => by
      have h3 := (hy' s (le_trans ht₀ hs)).sub ((hx' s (le_trans ht₀ hs)).const_smul α)
      convert h3 using 1
      all_goals try rfl
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pairLap_sub, pairLap_smul]
      ring)
    (by show y t₀ - α • x t₀ = 0; rw [h1, sub_self])
    (by show y' t₀ - α • x' t₀ = 0; rw [h2, sub_self])
  have hyx : ∀ t ≥ t₀, y t = α • x t := fun t ht => sub_eq_zero.mp (hz t ht).1
  by_cases hα : α = 0
  · have h0 : Tendsto y atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop t₀] with t ht
      rw [hyx t ht, hα, zero_smul]
    exact hδ (tendsto_nhds_unique hyl h0)
  · have h3 : Tendsto (fun t => ‖x t‖) atTop (𝓝 (|α|⁻¹ * ‖δ‖)) := by
      have h4 : Tendsto (fun t => |α|⁻¹ * ‖y t‖) atTop (𝓝 (|α|⁻¹ * ‖δ‖)) :=
        (hyl.norm).const_mul _
      refine h4.congr' ?_
      filter_upwards [eventually_ge_atTop t₀] with t ht
      rw [hyx t ht, norm_smul, Real.norm_eq_abs, ← mul_assoc,
        inv_mul_cancel₀ (abs_ne_zero.mpr hα), one_mul]
    exact not_tendsto_nhds_of_tendsto_atTop hxu _ h3

/-- **The same on the past half-line, from the velocity condition.** Let `x` be a motion on a
line without collisions for `t ≤ 0` whose velocities tend to a nonzero limit in the past, and
`y` a transverse field along it, not identically zero, whose velocity tends to zero in the
past (a variation of the motion at fixed incoming velocities). Then at no time `t ≤ 0` is
`(y, y')` a multiple of `(x, x')`. -/
theorem not_rotation_past {G : ℝ} {m : Fin n → ℝ} {x x' y y' : ℝ → Fin n → ℝ}
    (hx : ∀ t ≤ 0, HasDerivAt x (x' t) t)
    (hx' : ∀ t ≤ 0, HasDerivAt x' (fun i => -pairLap G m (x t) (x t) i) t)
    (hy : ∀ t ≤ 0, HasDerivAt y (y' t) t)
    (hy' : ∀ t ≤ 0, HasDerivAt y' (fun i => -pairLap G m (x t) (y t) i) t)
    (hd : ∀ t ≤ 0, ∀ i j, i ≠ j → x t i ≠ x t j)
    {a : Fin n → ℝ} (ha : a ≠ 0) (hxa : Tendsto x' atBot (𝓝 a))
    (hyl : Tendsto y' atBot (𝓝 0)) (hne : y 0 ≠ 0 ∨ y' 0 ≠ 0) :
    ∀ t ≤ 0, ∀ α : ℝ, ¬(y t = α • x t ∧ y' t = α • x' t) := by
  rintro t₀ ht₀ α ⟨h1, h2⟩
  have hxc : ContinuousOn x (Iic 0) := fun s hs => (hx s hs).continuousAt.continuousWithinAt
  -- the difference `y - α x` vanishes before `t₀`
  have hz := eq_zero_of_final (G := G) (m := m) (x := x)
    (z := fun t => y t - α • x t) (z' := fun t => y' t - α • x' t)
    (hxc.mono fun s hs => le_trans hs ht₀) (fun s hs => hd s (le_trans hs ht₀))
    (fun s hs => (hy s (le_trans hs ht₀)).sub ((hx s (le_trans hs ht₀)).const_smul α))
    (fun s hs => by
      have h3 := (hy' s (le_trans hs ht₀)).sub ((hx' s (le_trans hs ht₀)).const_smul α)
      convert h3 using 1
      all_goals try rfl
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pairLap_sub, pairLap_smul]
      ring)
    (by show y t₀ - α • x t₀ = 0; rw [h1, sub_self])
    (by show y' t₀ - α • x' t₀ = 0; rw [h2, sub_self])
  -- hence `α a = 0`
  have hlim1 : Tendsto y' atBot (𝓝 (α • a)) := by
    refine (hxa.const_smul α).congr' ?_
    filter_upwards [eventually_le_atBot t₀] with t ht
    exact (sub_eq_zero.mp (hz t ht).2).symm
  have hαa : α • a = 0 := tendsto_nhds_unique hlim1 hyl
  have hα : α = 0 := by
    rcases smul_eq_zero.mp hαa with h | h
    · exact h
    · exact absurd h ha
  -- so `y` vanishes with its derivative at `t₀`, hence up to time `0`
  have hy0 : y t₀ = 0 := by rw [h1, hα, zero_smul]
  have hy0' : y' t₀ = 0 := by rw [h2, hα, zero_smul]
  have hfw := eq_zero_on_Icc (G := G) (m := m) (x := x) (z := y) (z' := y') (t₀ := t₀) (T := 0)
    (hxc.mono fun s hs => hs.2) (fun s hs => hd s hs.2) (fun s hs => hy s hs.2)
    (fun s hs => hy' s hs.2) hy0 hy0' 0 ⟨ht₀, le_rfl⟩
  rcases hne with h | h
  · exact h hfw.1
  · exact h hfw.2

end CollinearScattering.TransverseJacobi
