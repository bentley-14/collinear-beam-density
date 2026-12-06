/-
Global existence for an autonomous equation `x' = v x` with a globally Lipschitz field on a
Banach space, on the whole real line. The proof is a contraction in the weighted space with
weight `exp (-2 K |t|)` (Bielecki's norm), so no patching of local solutions is needed.
-/
import CollinearScattering.Deflection

open Filter Topology Set
open scoped NNReal BoundedContinuousFunction

namespace CollinearScattering

section Global

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The weight `exp (2 K |t|)`. -/
noncomputable def bw (K t : ℝ) : ℝ := Real.exp (2 * K * |t|)

theorem bw_pos (K t : ℝ) : 0 < bw K t := Real.exp_pos _

theorem continuous_bw (K : ℝ) : Continuous (bw K) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_abs)

theorem one_le_bw {K : ℝ} (hK : 0 ≤ K) (t : ℝ) : 1 ≤ bw K t := by
  unfold bw
  have : 0 ≤ 2 * K * |t| := by positivity
  simpa using Real.exp_le_exp.mpr this

theorem abs_le_bw {K : ℝ} (hK : 0 < K) (t : ℝ) : |t| ≤ bw K t / (2 * K) := by
  unfold bw
  rw [le_div_iff₀ (by positivity)]
  have := Real.add_one_le_exp (2 * K * |t|)
  nlinarith [abs_nonneg t]

/-- Bound for a primitive whose derivative is at most `c * K * exp (2 K |s|)`. -/
theorem norm_primitive_le_bw {I u : ℝ → E} {K c : ℝ} (hK : 0 < K) (hc : 0 ≤ c)
    (hI : ∀ t, HasDerivAt I (u t) t) (h0 : I 0 = 0) (hu : ∀ s, ‖u s‖ ≤ c * K * bw K s) (t : ℝ) :
    ‖I t‖ ≤ c * bw K t / 2 := by
  have hexp : ∀ (a x : ℝ), HasDerivAt (fun y : ℝ => Real.exp (a * y)) (a * Real.exp (a * x)) x :=
    fun a x => by
      refine (((hasDerivAt_id' x).const_mul a).exp).congr_deriv ?_
      ring
  rcases le_total 0 t with ht | ht
  · have key := norm_sub_le_of_norm_deriv_le (f := I) (f' := u)
      (B := fun y => c / 2 * Real.exp (2 * K * y))
      (B' := fun x => c / 2 * (2 * K * Real.exp (2 * K * x))) ht (fun x _ => hI x)
      (fun x _ => (hexp (2 * K) x).const_mul (c / 2))
      (fun x hx => by
        have := hu x
        unfold bw at this
        rw [abs_of_nonneg hx.1] at this
        linarith)
    rw [h0, sub_zero] at key
    unfold bw
    rw [abs_of_nonneg ht]
    have : 0 ≤ c / 2 * Real.exp (2 * K * 0) := by positivity
    linarith
  · have key := norm_sub_le_of_norm_deriv_le (f := I) (f' := u)
      (B := fun y => -(c / 2) * Real.exp (-(2 * K) * y))
      (B' := fun x => -(c / 2) * (-(2 * K) * Real.exp (-(2 * K) * x))) ht (fun x _ => hI x)
      (fun x _ => (hexp (-(2 * K)) x).const_mul (-(c / 2)))
      (fun x hx => by
        have := hu x
        unfold bw at this
        rw [abs_of_nonpos hx.2] at this
        have e : 2 * K * -x = -(2 * K) * x := by ring
        rw [e] at this
        linarith)
    rw [h0, zero_sub, norm_neg] at key
    unfold bw
    rw [abs_of_nonpos ht]
    have e : 2 * K * -t = -(2 * K) * t := by ring
    rw [e]
    have : 0 ≤ c / 2 * Real.exp (-(2 * K) * 0) := by positivity
    linarith

/-- **Global existence** for `x' = v x`, `x 0 = x₀`, with `v` globally Lipschitz. -/
theorem exists_global_solution {v : E → E} {K : ℝ} (hK : 0 < K)
    (hv : ∀ x y, ‖v x - v y‖ ≤ K * ‖x - y‖) (x₀ : E) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t, HasDerivAt x (v (x t)) t := by
  have hvc : Continuous v := by
    have : LipschitzWith ⟨K, hK.le⟩ v := LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm]; exact hv x y
    exact this.continuous
  have hucont : ∀ y : ℝ →ᵇ E, Continuous fun s => v (bw K s • y s) := fun y =>
    hvc.comp ((continuous_bw K).smul y.continuous)
  -- the primitive
  have hI : ∀ y : ℝ →ᵇ E, ∀ t, HasDerivAt (fun t => ∫ s in (0:ℝ)..t, v (bw K s • y s))
      (v (bw K t • y t)) t := fun y t => ((hucont y).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hdiff : ∀ (y y' : ℝ →ᵇ E) (t : ℝ),
      ‖(∫ s in (0:ℝ)..t, v (bw K s • y s)) - ∫ s in (0:ℝ)..t, v (bw K s • y' s)‖
        ≤ dist y y' * bw K t / 2 := by
    intro y y' t
    refine norm_primitive_le_bw (I := fun t => (∫ s in (0:ℝ)..t, v (bw K s • y s))
      - ∫ s in (0:ℝ)..t, v (bw K s • y' s)) hK dist_nonneg
      (fun t => (hI y t).sub (hI y' t)) (by simp) (fun s => ?_) t
    refine (hv _ _).trans ?_
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (bw_pos K s).le]
    have h1 : ‖y s - y' s‖ ≤ dist y y' := by
      rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist s
    have := mul_le_mul_of_nonneg_left h1 (bw_pos K s).le
    nlinarith [bw_pos K s]
  have hzero : ∀ t : ℝ, (∫ s in (0:ℝ)..t, v (bw K s • (0 : ℝ →ᵇ E) s)) = t • v 0 := by
    intro t
    simp
  -- the operator
  have hop : ∀ y : ℝ →ᵇ E, ∃ y' : ℝ →ᵇ E,
      ∀ t, y' t = (bw K t)⁻¹ • (x₀ + ∫ s in (0:ℝ)..t, v (bw K s • y s)) := by
    intro y
    have hcont : Continuous fun t => (bw K t)⁻¹ • (x₀ + ∫ s in (0:ℝ)..t, v (bw K s • y s)) :=
      ((continuous_bw K).inv₀ fun t => (bw_pos K t).ne').smul
        (continuous_const.add (continuous_iff_continuousAt.2 fun t => (hI y t).continuousAt))
    have hbound : ∀ t, ‖(bw K t)⁻¹ • (x₀ + ∫ s in (0:ℝ)..t, v (bw K s • y s))‖
        ≤ ‖x₀‖ + ‖v 0‖ / (2 * K) + ‖y‖ / 2 := by
      intro t
      have hw := bw_pos K t
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hw).le, inv_mul_le_iff₀ hw]
      have h1 := hdiff y 0 t
      rw [hzero t, dist_zero_right] at h1
      have h2 : ‖∫ s in (0:ℝ)..t, v (bw K s • y s)‖ ≤ ‖y‖ * bw K t / 2 + |t| * ‖v 0‖ := by
        calc ‖∫ s in (0:ℝ)..t, v (bw K s • y s)‖
            = ‖((∫ s in (0:ℝ)..t, v (bw K s • y s)) - t • v 0) + t • v 0‖ := by
              congr 1; abel
          _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs]; linarith)
      have h3 := abs_le_bw hK t
      have h4 := one_le_bw hK.le t
      have h5 : |t| * ‖v 0‖ ≤ bw K t / (2 * K) * ‖v 0‖ :=
        mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      have h6 : ‖x₀‖ ≤ bw K t * ‖x₀‖ := by nlinarith [norm_nonneg x₀]
      calc ‖x₀ + ∫ s in (0:ℝ)..t, v (bw K s • y s)‖
          ≤ ‖x₀‖ + (‖y‖ * bw K t / 2 + |t| * ‖v 0‖) := (norm_add_le _ _).trans (by linarith)
        _ ≤ bw K t * (‖x₀‖ + ‖v 0‖ / (2 * K) + ‖y‖ / 2) := by
            have e : bw K t / (2 * K) * ‖v 0‖ = bw K t * (‖v 0‖ / (2 * K)) := by ring
            nlinarith
    exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hcont _ hbound, fun _ => rfl⟩
  choose Φ hΦ using hop
  have hcontr : ContractingWith (2⁻¹ : ℝ≥0) Φ := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; push_cast; norm_num,
      LipschitzWith.of_dist_le_mul fun y y' => ?_⟩
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_
    rw [hΦ, hΦ, dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr (bw_pos K t)).le, inv_mul_le_iff₀ (bw_pos K t)]
    have := hdiff y y' t
    push_cast
    linarith
  obtain ⟨y, hy⟩ : ∃ y, Φ y = y := ⟨_, hcontr.fixedPoint_isFixedPt⟩
  have hx : ∀ t, bw K t • y t = x₀ + ∫ s in (0:ℝ)..t, v (bw K s • y s) := by
    intro t
    have := hΦ y t
    rw [hy] at this
    rw [this, smul_smul, mul_inv_cancel₀ (bw_pos K t).ne', one_smul]
  have hfun : (fun t => bw K t • y t) = fun t => x₀ + ∫ s in (0:ℝ)..t, v (bw K s • y s) :=
    funext hx
  refine ⟨fun t => bw K t • y t, ?_, fun t => ?_⟩
  · show bw K 0 • y 0 = x₀
    rw [hx 0]; simp
  · show HasDerivAt (fun t => bw K t • y t) (v (bw K t • y t)) t
    rw [hfun]
    exact (hI y t).const_add x₀

end Global

end CollinearScattering
