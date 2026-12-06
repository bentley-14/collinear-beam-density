import Mathlib

/-!
# No differentiable retraction of the ball onto the sphere

The matching step of the special-paths argument solves a system of equations by a degree
argument. Mathlib has no Brouwer degree and no Brouwer fixed point theorem, so the tool is built
here, by the analytic proof of Milnor and Rogers:

if `r` were a continuously differentiable retraction of the closed unit ball onto the unit
sphere, the maps `f_t = id + t (r - id)` would be, for small `t`, diffeomorphisms of the open
ball onto itself, so `∫ det (D f_t)` would equal the volume of the ball for small `t`. This
integral is a polynomial in `t`, hence it would equal the volume at `t = 1` as well. But
`f_1 = r` has values in the sphere, so `det (D r) = 0`.

This file: the two algebraic facts (`exists_det_polynomial`, `exists_interpolation_weights`) and
the theorem `not_exists_retraction`.
-/

namespace CollinearScattering.Brouwer

open MeasureTheory Set Metric Polynomial Filter Topology
open scoped NNReal

section detpoly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- `t ↦ det (1 + t A)` is a polynomial of degree at most the dimension. -/
theorem exists_det_polynomial (A : E →L[ℝ] E) :
    ∃ p : ℝ[X], p.natDegree ≤ Module.finrank ℝ E ∧ ∀ t : ℝ, p.eval t = (1 + t • A).det := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E, b = Module.finBasis ℝ E :=
    ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ,
      M = LinearMap.toMatrix b b (A : E →ₗ[ℝ] E) := ⟨_, rfl⟩
  refine ⟨Matrix.det ((X : ℝ[X]) • M.map C
    + (1 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ).map C), ?_,
    fun t => ?_⟩
  · have h := Polynomial.natDegree_det_X_add_C_le M
      (1 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)
    rwa [Fintype.card_fin] at h
  · have h1 : (Matrix.det ((X : ℝ[X]) • M.map C
        + (1 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ).map C)).eval t
        = Matrix.det (t • M + 1) := by
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_smul,
        Polynomial.eval_C, Polynomial.eval_X, smul_eq_mul, Polynomial.eval_mul]
    rw [h1]
    have h2 : LinearMap.toMatrix b b (((1 + t • A : E →L[ℝ] E)) : E →ₗ[ℝ] E) = t • M + 1 := by
      have h3 : ((1 + t • A : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1 + t • (A : E →ₗ[ℝ] E) := rfl
      rw [hM, h3, map_add, _root_.map_smul, LinearMap.toMatrix_one, add_comm]
    rw [← h2, LinearMap.det_toMatrix]

end detpoly

/-- Evaluation at `1` of polynomials of degree at most `n` is a fixed combination, with weights
of sum `1`, of the evaluations at `n + 1` nodes in `(0, t₀]`. -/
theorem exists_interpolation_weights (n : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ v w : Fin (n + 1) → ℝ, (∀ i, 0 < v i ∧ v i ≤ t₀) ∧ ∑ i, w i = 1 ∧
      ∀ p : ℝ[X], p.natDegree ≤ n → p.eval 1 = ∑ i, w i * p.eval (v i) := by
  classical
  let v : Fin (n + 1) → ℝ := fun i => t₀ / (((i : ℕ) : ℝ) + 1)
  have hpos : ∀ i : Fin (n + 1), (0 : ℝ) < ((i : ℕ) : ℝ) + 1 := fun i => by positivity
  have hv : Function.Injective v := by
    intro i j h
    have h1 : t₀ / (((i : ℕ) : ℝ) + 1) = t₀ / (((j : ℕ) : ℝ) + 1) := h
    rw [div_eq_div_iff (hpos i).ne' (hpos j).ne'] at h1
    have h2 := mul_left_cancel₀ ht₀.ne' h1
    have h3 : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast h3)
  refine ⟨v, fun i => (Lagrange.basis Finset.univ v i).eval 1, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact div_pos ht₀ (hpos i)
  · exact div_le_self ht₀.le (by have := Nat.cast_nonneg (α := ℝ) (i : ℕ); linarith)
  · have h := Lagrange.sum_basis (s := Finset.univ) (v := v) hv.injOn Finset.univ_nonempty
    have h2 := congrArg (Polynomial.eval 1) h
    rw [Polynomial.eval_finset_sum, Polynomial.eval_one] at h2
    exact h2
  · intro p hp
    have hdeg : p.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree
        (by exact_mod_cast Nat.lt_succ_of_le hp)
    have h := Lagrange.eq_interpolate_of_eval_eq (s := Finset.univ) (v := v)
      (r := fun i => p.eval (v i)) hv.injOn hdeg (fun i _ => rfl)
    have h2 := congrArg (Polynomial.eval 1) h
    rw [Lagrange.interpolate_apply, Polynomial.eval_finset_sum] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]

section retraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The derivative of a map with values in the unit sphere has determinant zero. -/
theorem det_fderiv_eq_zero_of_norm_eq_one {r : E → E} {x : E} {V : Set E} (hV : V ∈ 𝓝 x)
    (hr : DifferentiableAt ℝ r x) (hnorm : ∀ y ∈ V, ‖r y‖ = 1) :
    (fderiv ℝ r x).det = 0 := by
  by_contra hdet
  have h1 : HasFDerivAt (fun y => ‖r y‖ ^ 2)
      (2 • (innerSL ℝ (r x)).comp (fderiv ℝ r x)) x := hr.hasFDerivAt.norm_sq
  have h2 : HasFDerivAt (fun y => ‖r y‖ ^ 2) (0 : E →L[ℝ] ℝ) x := by
    refine (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq ?_
    filter_upwards [hV] with y hy
    rw [hnorm y hy]
    norm_num
  have h3 := h1.unique h2
  -- the derivative is onto
  obtain ⟨h, hh⟩ : ∃ h : E, fderiv ℝ r x h = r x := by
    have hsurj := (LinearMap.equivOfDetNeZero ((fderiv ℝ r x : E →L[ℝ] E) : E →ₗ[ℝ] E)
      hdet).surjective (r x)
    obtain ⟨h, hh⟩ := hsurj
    exact ⟨h, hh⟩
  have h4 := congrArg (fun L : E →L[ℝ] ℝ => L h) h3
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.zero_apply, hh, real_inner_self_eq_norm_sq,
    hnorm x (mem_of_mem_nhds hV)] at h4
  norm_num at h4

/-- **There is no continuously differentiable retraction of the closed unit ball onto the unit
sphere.** -/
theorem not_exists_retraction {U : Set E} (hU : IsOpen U) (hBU : closedBall (0 : E) 1 ⊆ U)
    {r : E → E} (hr : ContDiffOn ℝ 1 r U) (hsph : ∀ x ∈ closedBall (0 : E) 1, ‖r x‖ = 1)
    (hfix : ∀ x : E, ‖x‖ = 1 → r x = x) : False := by
  classical
  have hstrict : ∀ x ∈ U, HasStrictFDerivAt r (fderiv ℝ r x) x := fun x hx =>
    (hr.contDiffAt (hU.mem_nhds hx)).hasStrictFDerivAt one_ne_zero
  have hAcont : ContinuousOn (fun x => fderiv ℝ r x - 1) U :=
    (hr.continuousOn_fderiv_of_isOpen hU le_rfl).sub continuousOn_const
  have hgstrict : ∀ x ∈ U, HasStrictFDerivAt (fun x => r x - x) (fderiv ℝ r x - 1) x :=
    fun x hx => (hstrict x hx).sub (hasStrictFDerivAt_id x)
  obtain ⟨c0, hc0⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    (hAcont.mono hBU)
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, c = Real.toNNReal c0 := ⟨_, rfl⟩
  have hcb : ∀ x ∈ closedBall (0 : E) 1, ‖fderiv ℝ r x - 1‖₊ ≤ c := by
    intro x hx
    rw [← NNReal.coe_le_coe, coe_nnnorm, hc, Real.coe_toNNReal']
    exact le_trans (hc0 x hx) (le_max_left _ _)
  have hcr : ∀ x ∈ closedBall (0 : E) 1, ‖fderiv ℝ r x - 1‖ ≤ c := fun x hx => by
    exact_mod_cast hcb x hx
  have hLip : LipschitzOnWith c (fun x => r x - x) (closedBall (0 : E) 1) :=
    (convex_closedBall (0 : E) 1).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun x hx => (hgstrict x (hBU hx)).hasFDerivAt.hasFDerivWithinAt) hcb
  have hc_nn : (0 : ℝ) ≤ c := c.coe_nonneg
  obtain ⟨t₀, ht₀, ht₀1, ht₀c⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧ t₀ * c ≤ 1 / 2 := by
    refine ⟨1 / (2 * (c + 1)), by positivity, ?_, ?_⟩
    · rw [div_lt_one (by positivity)]
      linarith
    · have h1 : 1 / (2 * ((c : ℝ) + 1)) * c = c / (2 * (c + 1)) := by ring
      rw [h1, div_le_iff₀ (by positivity)]
      linarith
  -- the main computation, for small `t`
  have key : ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∫ x in ball (0 : E) 1, (1 + t • (fderiv ℝ r x - 1)).det
        = (volume (ball (0 : E) 1)).toReal := by
    intro t ht htt
    have ht1 : t < 1 := lt_of_le_of_lt htt ht₀1
    have htc : t * c ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_right htt hc_nn) ht₀c
    obtain ⟨f, hf⟩ : ∃ f : E → E, f = fun x => x + t • (r x - x) := ⟨_, rfl⟩
    have hfx : ∀ x, f x = x + t • (r x - x) := fun x => by rw [hf]
    have hfstrict : ∀ x ∈ U, HasStrictFDerivAt f (1 + t • (fderiv ℝ r x - 1)) x := by
      intro x hx
      rw [hf]
      exact (hasStrictFDerivAt_id x).add ((hgstrict x hx).const_smul t)
    have hinj : InjOn f (closedBall (0 : E) 1) := by
      intro x hx y hy hxy
      rw [hfx, hfx] at hxy
      have h2 : (x - y) + t • ((r x - x) - (r y - y)) = 0 := by
        have h7 : (x - y) + t • ((r x - x) - (r y - y))
            = (x + t • (r x - x)) - (y + t • (r y - y)) := by module
        rw [h7, hxy, sub_self]
      have h1 : x - y = -(t • ((r x - x) - (r y - y))) := eq_neg_of_add_eq_zero_left h2
      have h3 : ‖(r x - x) - (r y - y)‖ ≤ c * ‖x - y‖ := by
        have h8 := hLip.dist_le_mul x hx y hy
        rwa [dist_eq_norm, dist_eq_norm] at h8
      have h4 : ‖x - y‖ ≤ t * (c * ‖x - y‖) := by
        calc ‖x - y‖ = ‖t • ((r x - x) - (r y - y))‖ := by rw [h1, norm_neg]
          _ = t * ‖(r x - x) - (r y - y)‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
          _ ≤ t * (c * ‖x - y‖) := mul_le_mul_of_nonneg_left h3 ht.le
      have h5 : t * (c * ‖x - y‖) ≤ 1 / 2 * ‖x - y‖ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right htc (norm_nonneg _)
      have h6 : ‖x - y‖ = 0 := by linarith [norm_nonneg (x - y)]
      exact sub_eq_zero.mp (norm_eq_zero.mp h6)
    have hfeq : ∀ x, f x = (1 - t) • x + t • r x := fun x => by rw [hfx]; module
    have hfsphere : ∀ x : E, ‖x‖ = 1 → f x = x := fun x hx => by
      rw [hfx, hfix x hx, sub_self, smul_zero, add_zero]
    have hfball : ∀ x ∈ ball (0 : E) 1, f x ∈ ball (0 : E) 1 := by
      intro x hx
      rw [mem_ball_zero_iff] at hx ⊢
      have hrx := hsph x (mem_closedBall_zero_iff.mpr hx.le)
      have h9 := mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hx)
      calc ‖f x‖ = ‖(1 - t) • x + t • r x‖ := by rw [hfeq]
        _ ≤ ‖(1 - t) • x‖ + ‖t • r x‖ := norm_add_le _ _
        _ = (1 - t) * ‖x‖ + t * 1 := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
              Real.norm_of_nonneg ht.le, hrx]
        _ < 1 := by nlinarith
    have hopen : IsOpen (f '' ball (0 : E) 1) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨x, hx, rfl⟩
      have hxU : x ∈ U := hBU (ball_subset_closedBall hx)
      have hAn := hcr x (ball_subset_closedBall hx)
      have hnorm : ‖-(t • (fderiv ℝ r x - 1))‖ < 1 := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg ht.le]
        have h10 := mul_le_mul_of_nonneg_left hAn ht.le
        linarith
      obtain ⟨u, hu⟩ : ∃ u : (E →L[ℝ] E)ˣ,
          (u : E →L[ℝ] E) = 1 + t • (fderiv ℝ r x - 1) := by
        refine ⟨Units.oneSub (-(t • (fderiv ℝ r x - 1))) hnorm, ?_⟩
        show (1 : E →L[ℝ] E) - -(t • (fderiv ℝ r x - 1)) = _
        rw [sub_neg_eq_add]
      have hval : ((ContinuousLinearEquiv.ofUnit u : E ≃L[ℝ] E) : E →L[ℝ] E)
          = 1 + t • (fderiv ℝ r x - 1) := by
        rw [← hu]
        rfl
      have hs := hfstrict x hxU
      rw [← hval] at hs
      rw [← hs.map_nhds_eq_of_equiv]
      exact image_mem_map (isOpen_ball.mem_nhds hx)
    have himage : f '' ball (0 : E) 1 = ball (0 : E) 1 := by
      apply Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        exact hfball x hx
      · have hcomp : IsCompact (f '' closedBall (0 : E) 1) :=
          (isCompact_closedBall (0 : E) 1).image_of_continuousOn fun x hx =>
            (hfstrict x (hBU hx)).hasFDerivAt.continuousAt.continuousWithinAt
        have hsub : ball (0 : E) 1 ⊆ f '' ball (0 : E) 1 ∪ (f '' closedBall (0 : E) 1)ᶜ := by
          intro y hy
          by_cases h : y ∈ f '' closedBall (0 : E) 1
          · left
            obtain ⟨x, hx, rfl⟩ := h
            refine ⟨x, ?_, rfl⟩
            rw [mem_ball_zero_iff]
            rcases (mem_closedBall_zero_iff.mp hx).lt_or_eq with h1 | h1
            · exact h1
            · exfalso
              rw [hfsphere x h1, mem_ball_zero_iff, h1] at hy
              exact lt_irrefl _ hy
          · right
            exact h
        have hdisj : Disjoint (f '' ball (0 : E) 1) (f '' closedBall (0 : E) 1)ᶜ :=
          disjoint_compl_right_iff_subset.mpr (Set.image_mono ball_subset_closedBall)
        have hne : (ball (0 : E) 1 ∩ f '' ball (0 : E) 1).Nonempty :=
          ⟨f 0, hfball 0 (mem_ball_self one_pos), ⟨0, mem_ball_self one_pos, rfl⟩⟩
        exact IsPreconnected.subset_left_of_subset_union hopen hcomp.isClosed.isOpen_compl hdisj
          hsub hne (convex_ball (0 : E) 1).isPreconnected
    have hdetpos : ∀ x ∈ ball (0 : E) 1, 0 < (1 + t • (fderiv ℝ r x - 1)).det := by
      intro x hx
      obtain ⟨A, hA⟩ : ∃ A : E →L[ℝ] E, A = fderiv ℝ r x - 1 := ⟨_, rfl⟩
      rw [← hA]
      have hAn : ‖A‖ ≤ c := by rw [hA]; exact hcr x (ball_subset_closedBall hx)
      have hunit : ∀ s ∈ Icc (0 : ℝ) t, (1 + s • A).det ≠ 0 := by
        intro s hs
        have hn : ‖-(s • A)‖ < 1 := by
          rw [norm_neg]
          have h10 : ‖s • A‖ ≤ ‖s‖ * ‖A‖ := norm_smul_le s A
          rw [Real.norm_of_nonneg hs.1] at h10
          have h11 := mul_le_mul_of_nonneg_left hAn hs.1
          have h12 := mul_le_mul_of_nonneg_right hs.2 hc_nn
          linarith
        have hu : IsUnit ((1 : E →L[ℝ] E) - -(s • A)) := isUnit_one_sub_of_norm_lt_one hn
        rw [sub_neg_eq_add] at hu
        have hu' := hu.map (ContinuousLinearMap.toLinearMapRingHom (R₁ := ℝ) (M₁ := E))
        exact (LinearMap.isUnit_det _ hu').ne_zero
      by_contra hneg
      push_neg at hneg
      have hcont : ContinuousOn (fun s : ℝ => (1 + s • A).det) (Icc 0 t) :=
        (ContinuousLinearMap.continuous_det.comp
          (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
      have h0 : (1 + (0 : ℝ) • A).det = 1 := by
        rw [zero_smul, add_zero]
        exact LinearMap.det_id
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht.le hcont
        (show (0 : ℝ) ∈ Icc ((1 + t • A).det) ((1 + (0 : ℝ) • A).det) from
          ⟨hneg, by rw [h0]; norm_num⟩)
      exact hunit s hs hs0
    have hcv := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure E)
      (measurableSet_ball (x := (0 : E)) (ε := 1))
      (fun x hx => (hfstrict x (hBU (ball_subset_closedBall hx))).hasFDerivAt.hasFDerivWithinAt)
      (hinj.mono ball_subset_closedBall) (fun _ => (1 : ℝ))
    rw [himage] at hcv
    have h13 : ∫ x in ball (0 : E) 1, (1 : ℝ) = (volume (ball (0 : E) 1)).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
      rfl
    rw [← h13, hcv]
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    simp only [smul_eq_mul, mul_one]
    exact (abs_of_pos (hdetpos x hx)).symm
  -- the polynomial argument
  obtain ⟨v, w, hv, hw, hinterp⟩ := exists_interpolation_weights (Module.finrank ℝ E) ht₀
  have hint : ∀ s : ℝ, IntegrableOn (fun x => (1 + s • (fderiv ℝ r x - 1)).det)
      (ball (0 : E) 1) := by
    intro s
    have hcont : ContinuousOn (fun x => (1 + s • (fderiv ℝ r x - 1)).det)
        (closedBall (0 : E) 1) :=
      ContinuousLinearMap.continuous_det.comp_continuousOn
        (continuousOn_const.add ((hAcont.mono hBU).const_smul s))
    exact (hcont.integrableOn_compact (isCompact_closedBall (0 : E) 1)).mono_set
      ball_subset_closedBall
  have hpoint : ∀ x : E, (1 + (1 : ℝ) • (fderiv ℝ r x - 1)).det
      = ∑ i, w i * (1 + v i • (fderiv ℝ r x - 1)).det := by
    intro x
    obtain ⟨p, hp, hpe⟩ := exists_det_polynomial (fderiv ℝ r x - 1)
    rw [← hpe 1, hinterp p hp]
    exact Finset.sum_congr rfl fun i _ => by rw [hpe]
  have hone : ∫ x in ball (0 : E) 1, (1 + (1 : ℝ) • (fderiv ℝ r x - 1)).det
      = (volume (ball (0 : E) 1)).toReal := by
    calc ∫ x in ball (0 : E) 1, (1 + (1 : ℝ) • (fderiv ℝ r x - 1)).det
        = ∫ x in ball (0 : E) 1, ∑ i, w i * (1 + v i • (fderiv ℝ r x - 1)).det := by
          refine setIntegral_congr_fun measurableSet_ball fun x _ => hpoint x
      _ = ∑ i, ∫ x in ball (0 : E) 1, w i * (1 + v i • (fderiv ℝ r x - 1)).det :=
          integral_finset_sum _ fun i _ => (hint (v i)).const_mul (w i)
      _ = ∑ i, w i * (volume (ball (0 : E) 1)).toReal := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul, key (v i) (hv i).1 (hv i).2]
      _ = (volume (ball (0 : E) 1)).toReal := by rw [← Finset.sum_mul, hw, one_mul]
  -- but the determinant of the derivative of `r` vanishes on the open ball
  have hzero : ∫ x in ball (0 : E) 1, (1 + (1 : ℝ) • (fderiv ℝ r x - 1)).det = 0 := by
    have h14 : ∀ x ∈ ball (0 : E) 1, (1 + (1 : ℝ) • (fderiv ℝ r x - 1)).det = 0 := by
      intro x hx
      have e : (1 + (1 : ℝ) • (fderiv ℝ r x - 1) : E →L[ℝ] E) = fderiv ℝ r x := by
        rw [one_smul]
        abel
      rw [e]
      exact det_fderiv_eq_zero_of_norm_eq_one (isOpen_ball.mem_nhds hx)
        (hstrict x (hBU (ball_subset_closedBall hx))).hasFDerivAt.differentiableAt
        (fun y hy => hsph y (ball_subset_closedBall hy))
    rw [setIntegral_congr_fun measurableSet_ball h14]
    simp
  rw [hzero] at hone
  have hpos : 0 < volume (ball (0 : E) 1) := Metric.measure_ball_pos volume 0 one_pos
  have hfin : volume (ball (0 : E) 1) < ⊤ := measure_ball_lt_top
  have := ENNReal.toReal_pos hpos.ne' hfin.ne
  linarith

end retraction

end CollinearScattering.Brouwer
