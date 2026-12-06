/-
Lipschitz dependence of scattering solutions on the offsets `q 0`, at fixed incoming velocity.
A-priori form: the statement is about any two solutions with the same incoming velocities and
linear separation; no reference to how they were constructed.
-/
import CollinearScattering.Primitives

open Filter Topology Set
open scoped BoundedContinuousFunction

namespace CollinearScattering

variable {n : ℕ} {G κ R : ℝ} {m : Fin n → ℝ}

theorem norm_accel_pi_le {r : ℝ} {x : Fin n → Pt} (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hr : 0 < r)
    (hsep : ∀ i j, i ≠ j → r ≤ ‖x j - x i‖) : ‖accel G m x‖ ≤ G * (∑ j, m j) / r ^ 2 := by
  have hM : 0 ≤ ∑ j, m j := Finset.sum_nonneg fun j _ => hm j
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  exact norm_accel_le hG hm hr fun j hj => hsep i j hj.symm

theorem norm_accel_pi_sub_le {r : ℝ} {x x' : Fin n → Pt} (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    (hr : 0 < r) (hsep : ∀ i j, i ≠ j → r ≤ ‖x j - x i‖)
    (hsep' : ∀ i j, i ≠ j → r ≤ ‖x' j - x' i‖) :
    ‖accel G m x - accel G m x'‖ ≤ G * (∑ j, m j) * (8 * ‖x - x'‖ / r ^ 3) := by
  have hM : 0 ≤ ∑ j, m j := Finset.sum_nonneg fun j _ => hm j
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  exact norm_accel_sub_le hG hm hr (fun j hj => hsep i j hj.symm) (fun j hj => hsep' i j hj.symm)

/-- The constant `8 G (∑ m) / κ³`. -/
noncomputable def lipK (G κ : ℝ) (m : Fin n → ℝ) : ℝ := 8 * G * (∑ j, m j) / κ ^ 3

theorem lipK_nonneg (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) : 0 ≤ lipK G κ m := by
  have : 0 ≤ ∑ j, m j := Finset.sum_nonneg fun j _ => hm j
  unfold lipK; positivity

variable {q p q' p' : ℝ → Fin n → Pt}

theorem IsSolution.hasDerivAt_q (hsol : IsSolution G m q p) (t : ℝ) : HasDerivAt q (p t) t :=
  hasDerivAt_pi.2 (hsol.velocity t)

theorem IsSolution.hasDerivAt_p (hsol : IsSolution G m q p) (t : ℝ) :
    HasDerivAt p (accel G m (q t)) t :=
  hasDerivAt_pi.2 (hsol.newton t)

/-- Force bound along a separated solution, in the sup norm over bodies. -/
theorem norm_accel_sol_le (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 0 < R)
    (hsep : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖) (t : ℝ) :
    ‖accel G m (q t)‖ ≤ forceConst G κ m * ((R + |t|) ^ 2)⁻¹ := by
  have hC := forceConst_nonneg (m := m) hG hm hκ
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  exact norm_accel_le_of_sep hG hm hκ hR hsep t i

/-- Force difference between two separated configurations at time `t`. -/
theorem norm_accel_sol_sub_le (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 0 < R)
    {x x' : Fin n → Pt} {t : ℝ}
    (hsep : ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖x j - x i‖)
    (hsep' : ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖x' j - x' i‖) :
    ‖accel G m x - accel G m x'‖ ≤ lipK G κ m * ‖x - x'‖ * ((R + |t|) ^ 3)⁻¹ := by
  have hpos : 0 < R + |t| := by positivity
  have h := norm_accel_pi_sub_le (G := G) (m := m) hG hm (by positivity : 0 < κ * (R + |t|))
    hsep hsep'
  have e : G * (∑ j, m j) * (8 * ‖x - x'‖ / (κ * (R + |t|)) ^ 3)
      = lipK G κ m * ‖x - x'‖ * ((R + |t|) ^ 3)⁻¹ := by
    unfold lipK
    have h1 : κ ≠ 0 := hκ.ne'
    have h2 : R + |t| ≠ 0 := hpos.ne'
    field_simp
  rw [e] at h
  exact h

/-- **Lipschitz dependence on the offsets.** Two separated solutions with the same incoming
velocities: the velocity difference is at most `4 lipK β / R` and the position difference
moves away from its value at time 0 at most at that rate, where `β = ‖q 0 - q' 0‖`. -/
theorem solutions_diff (hsol : IsSolution G m q p) (hsol' : IsSolution G m q' p')
    (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 1 ≤ R)
    (hsep : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hsep' : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖q' t j - q' t i‖)
    {a : Fin n → Pt} (hpast : ∀ i, Tendsto (fun t => p t i) atBot (𝓝 (a i)))
    (hpast' : ∀ i, Tendsto (fun t => p' t i) atBot (𝓝 (a i)))
    (hL : 4 * lipK G κ m ≤ R) (t : ℝ) :
    ‖p t - p' t‖ ≤ 4 * lipK G κ m * ‖q 0 - q' 0‖ / R ∧
    ‖(q t - q' t) - (q 0 - q' 0)‖ ≤ 4 * lipK G κ m * ‖q 0 - q' 0‖ / R * |t| ∧
    ‖q t - q' t‖ ≤ 2 * ‖q 0 - q' 0‖ * (1 + |t|) := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hC := forceConst_nonneg (m := m) hG hm hκ
  have hLk := lipK_nonneg (m := m) hG hm hκ
  set β := ‖q 0 - q' 0‖ with hβ
  have hβ0 : 0 ≤ β := norm_nonneg _
  have hWd : ∀ s, HasDerivAt (fun s => p s - p' s) (accel G m (q s) - accel G m (q' s)) s :=
    fun s => (hsol.hasDerivAt_p s).sub (hsol'.hasDerivAt_p s)
  have hzd : ∀ s, HasDerivAt (fun s => (q s - q' s) - (q 0 - q' 0)) (p s - p' s) s :=
    fun s => ((hsol.hasDerivAt_q s).sub (hsol'.hasDerivAt_q s)).sub_const _
  have hWlim : Tendsto (fun s => p s - p' s) atBot (𝓝 0) := by
    have h1 : Tendsto p atBot (𝓝 a) := tendsto_pi_nhds.2 hpast
    have h2 : Tendsto p' atBot (𝓝 a) := tendsto_pi_nhds.2 hpast'
    simpa using h1.sub h2
  -- crude bound, to know the weighted difference is bounded
  have hW0 : ∀ s, ‖p s - p' s‖ ≤ 2 * (2 * forceConst G κ m) / R :=
    norm_le_of_deriv_decay (by positivity) hR0 hWd (fun s => by
      have h1 := norm_accel_sol_le hG hm hκ hR0 hsep s
      have h2 := norm_accel_sol_le hG hm hκ hR0 hsep' s
      calc ‖accel G m (q s) - accel G m (q' s)‖ ≤ ‖accel G m (q s)‖ + ‖accel G m (q' s)‖ :=
            norm_sub_le _ _
        _ ≤ 2 * forceConst G κ m * ((R + |s|) ^ 2)⁻¹ := by linarith) hWlim
  have hz0 := norm_le_mul_abs_of_deriv_le hzd hW0 (by simp)
  set B0 := 2 * (2 * forceConst G κ m) / R with hB0
  have hB0n : 0 ≤ B0 := by positivity
  have hzc : Continuous fun s => q s - q' s :=
    continuous_iff_continuousAt.2 fun s =>
      ((hsol.hasDerivAt_q s).sub (hsol'.hasDerivAt_q s)).continuousAt
  have hnz : ∀ s, ‖q s - q' s‖ ≤ β + ‖(q s - q' s) - (q 0 - q' 0)‖ := by
    intro s
    calc ‖q s - q' s‖ = ‖(q 0 - q' 0) + ((q s - q' s) - (q 0 - q' 0))‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have hcont : Continuous fun s : ℝ => (1 + |s|)⁻¹ • (q s - q' s) :=
    ((continuous_const.add continuous_abs).inv₀ fun s : ℝ => (by positivity : (1 + |s| : ℝ) ≠ 0)).smul hzc
  have hbound : ∀ s : ℝ, ‖(1 + |s|)⁻¹ • (q s - q' s)‖ ≤ β + B0 := by
    intro s
    have hs : 0 ≤ |s| := abs_nonneg s
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    have h1 := hnz s
    have h2 := hz0 s
    nlinarith
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ →ᵇ (Fin n → Pt), ∀ s, ζ s = (1 + |s|)⁻¹ • (q s - q' s) :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hcont (β + B0) hbound, fun _ => rfl⟩
  set M := ‖ζ‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg _
  have hzM : ∀ s, ‖q s - q' s‖ ≤ (1 + |s|) * M := by
    intro s
    have hs : 0 ≤ |s| := abs_nonneg s
    have h1 : ‖ζ s‖ ≤ M := ζ.norm_coe_le_norm s
    rwa [hζ, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)] at h1
  have hW : ∀ s, ‖p s - p' s‖ ≤ 2 * (lipK G κ m * M) / R :=
    norm_le_of_deriv_decay (by positivity) hR0 hWd (fun s => by
      have hs : 0 ≤ |s| := abs_nonneg s
      have hpos : 0 < R + |s| := by positivity
      have h1 := norm_accel_sol_sub_le (G := G) (m := m) hG hm hκ hR0 (hsep s) (hsep' s)
      have h2 : ‖q s - q' s‖ ≤ (R + |s|) * M := (hzM s).trans (by nlinarith)
      calc ‖accel G m (q s) - accel G m (q' s)‖
          ≤ lipK G κ m * ‖q s - q' s‖ * ((R + |s|) ^ 3)⁻¹ := h1
        _ ≤ lipK G κ m * ((R + |s|) * M) * ((R + |s|) ^ 3)⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left h2 hLk
        _ = lipK G κ m * M * ((R + |s|) ^ 2)⁻¹ := by
            have : R + |s| ≠ 0 := hpos.ne'
            field_simp) hWlim
  have hz := norm_le_mul_abs_of_deriv_le hzd hW (by simp)
  have hK : 2 * (lipK G κ m * M) / R ≤ M / 2 := by
    rw [div_le_iff₀ hR0]; nlinarith
  have hK0 : 0 ≤ 2 * (lipK G κ m * M) / R := by positivity
  have hMle : M ≤ β + M / 2 := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun s => ?_
    have hs : 0 ≤ |s| := abs_nonneg s
    rw [hζ, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    have h1 := hnz s
    have h2 := hz s
    nlinarith
  have hM2 : M ≤ 2 * β := by linarith
  have hfin : 2 * (lipK G κ m * M) / R ≤ 4 * lipK G κ m * β / R := by
    apply div_le_div_of_nonneg_right _ hR0.le
    nlinarith
  refine ⟨(hW t).trans hfin, ?_, ?_⟩
  · have h2 := hz t
    exact h2.trans (mul_le_mul_of_nonneg_right hfin (abs_nonneg t))
  · have := hzM t
    have ht : 0 ≤ |t| := abs_nonneg t
    nlinarith

end CollinearScattering
