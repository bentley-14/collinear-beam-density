import CollinearScattering.PassageBVP
import CollinearScattering.GlobalODE

/-!
# The local unstable manifold is differentiable

The manifold theorems (`Perron.exists_unstable_manifold_of_fderiv`) give the local unstable
manifold of a hyperbolic rest point as a Lipschitz graph `s = Φ u`. Here it is proved that `Φ` is
differentiable at every point of the open base, and that its derivative is read off from the
bounded backward solutions of the linearized equation along the backward orbit through that point.

Setting: `RestData gu gs A D Du Ds a b ℓ ρ` on finite-dimensional spaces `X`, `Y`, with `Du`, `Ds`
continuous on the closed ball. A *variation* along a backward orbit `(u₀, s₀)` is a solution
`(wu, ws)` of `w' = DF(u₀(t), s₀(t)) w` for `t ≤ 0` (`BackwardVariation`); it is *bounded in the
past* if `|wu|`, `|ws|` are bounded on `(-∞, 0]` (`BoundedPast`).

* `variation_in_cone`, `variation_decay`, `variation_unique_zero` (F1): a variation bounded in the
  past satisfies `|ws| ≤ L |wu|` and `|wu(t)| ≤ |wu(0)| exp((a - ℓ - ℓ L) t)` for `t ≤ 0`; so it
  is determined by `wu 0`.
* `backward_orbits_diff_restData` (F2): two backward orbits in the ball differ by a vector of the cone, and
  the difference decays backward.
* `exists_variation_of_quotients` (F3): if `κ n → u₀ 0` and the unit vectors
  `(κ n - u₀ 0) / |κ n - u₀ 0|` and the quotients `(Φ (κ n) - Φ (u₀ 0)) / |κ n - u₀ 0|` converge to
  `d` and `σ`, then there is a variation bounded in the past with value `(d, σ)` at time `0`.
* `unstable_manifold_hasFDerivAt` (F4): `Φ` has a Fréchet derivative `A₀` at `u₀ 0`, of norm at
  most `L`; every variation bounded in the past has `ws 0 = A₀ (wu 0)`; and over every `d` there
  is one with `wu 0 = d`.
* `stable_manifold_hasFDerivAt` (F5): the same for the stable manifold `u = Ψ s`, forward orbits
  and variations bounded in the future, by reversal of time.

Two tools are proved on the way: global existence for a linear equation with bounded continuous
coefficients (`exists_global_linear_solution`, by the contraction in a weighted norm of
`GlobalODE.lean`), and a comparison of an approximate solution of a linear equation with an exact
one backward in time (`linear_compare_backward`, Grönwall).
-/

namespace CollinearScattering

open Set Filter Topology
open scoped RealInnerProductSpace NNReal BoundedContinuousFunction

/-! ### A linear equation with bounded continuous coefficients -/

section LinearODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Global existence** for the linear equation `x' = M t (x t)`, `x 0 = x₀`, with continuous
coefficients bounded in norm by `K`. -/
theorem exists_global_linear_solution [CompleteSpace E] {M : ℝ → E →L[ℝ] E} (hM : Continuous M)
    {K : ℝ} (hK : 0 < K) (hMK : ∀ t, ‖M t‖ ≤ K) (x₀ : E) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t, HasDerivAt x (M t (x t)) t := by
  have hv : ∀ (t : ℝ) (x y : E), ‖M t x - M t y‖ ≤ K * ‖x - y‖ := fun t x y => by
    rw [← map_sub]
    exact le_trans ((M t).le_opNorm _) (mul_le_mul_of_nonneg_right (hMK t) (norm_nonneg _))
  have hucont : ∀ y : ℝ →ᵇ E, Continuous fun s => M s (bw K s • y s) := fun y =>
    hM.clm_apply ((continuous_bw K).smul y.continuous)
  -- the primitive
  have hI : ∀ y : ℝ →ᵇ E, ∀ t, HasDerivAt (fun t => ∫ s in (0:ℝ)..t, M s (bw K s • y s))
      (M t (bw K t • y t)) t := fun y t => ((hucont y).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hdiff : ∀ (y y' : ℝ →ᵇ E) (t : ℝ),
      ‖(∫ s in (0:ℝ)..t, M s (bw K s • y s)) - ∫ s in (0:ℝ)..t, M s (bw K s • y' s)‖
        ≤ dist y y' * bw K t / 2 := by
    intro y y' t
    refine norm_primitive_le_bw (I := fun t => (∫ s in (0:ℝ)..t, M s (bw K s • y s))
      - ∫ s in (0:ℝ)..t, M s (bw K s • y' s)) hK dist_nonneg
      (fun t => (hI y t).sub (hI y' t)) (by simp) (fun s => ?_) t
    refine (hv s _ _).trans ?_
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (bw_pos K s).le]
    have h1 : ‖y s - y' s‖ ≤ dist y y' := by
      rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist s
    have := mul_le_mul_of_nonneg_left h1 (bw_pos K s).le
    nlinarith [bw_pos K s]
  have hzero : ∀ t : ℝ, (∫ s in (0:ℝ)..t, M s (bw K s • (0 : ℝ →ᵇ E) s)) = 0 := by
    intro t
    simp
  -- the operator
  have hop : ∀ y : ℝ →ᵇ E, ∃ y' : ℝ →ᵇ E,
      ∀ t, y' t = (bw K t)⁻¹ • (x₀ + ∫ s in (0:ℝ)..t, M s (bw K s • y s)) := by
    intro y
    have hcont : Continuous fun t => (bw K t)⁻¹ • (x₀ + ∫ s in (0:ℝ)..t, M s (bw K s • y s)) :=
      ((continuous_bw K).inv₀ fun t => (bw_pos K t).ne').smul
        (continuous_const.add (continuous_iff_continuousAt.2 fun t => (hI y t).continuousAt))
    have hbound : ∀ t, ‖(bw K t)⁻¹ • (x₀ + ∫ s in (0:ℝ)..t, M s (bw K s • y s))‖
        ≤ ‖x₀‖ + ‖y‖ / 2 := by
      intro t
      have hw := bw_pos K t
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hw).le, inv_mul_le_iff₀ hw]
      have h1 := hdiff y 0 t
      rw [hzero t, sub_zero, dist_zero_right] at h1
      have h4 := one_le_bw hK.le t
      have h6 : ‖x₀‖ ≤ bw K t * ‖x₀‖ := by nlinarith [norm_nonneg x₀]
      calc ‖x₀ + ∫ s in (0:ℝ)..t, M s (bw K s • y s)‖
          ≤ ‖x₀‖ + ‖y‖ * bw K t / 2 := (norm_add_le _ _).trans (by linarith)
        _ ≤ bw K t * (‖x₀‖ + ‖y‖ / 2) := by nlinarith
    exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hcont _ hbound, fun _ => rfl⟩
  choose Ψ hΨ using hop
  have hcontr : ContractingWith (2⁻¹ : ℝ≥0) Ψ := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; push_cast; norm_num,
      LipschitzWith.of_dist_le_mul fun y y' => ?_⟩
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_
    rw [hΨ, hΨ, dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr (bw_pos K t)).le, inv_mul_le_iff₀ (bw_pos K t)]
    have := hdiff y y' t
    push_cast
    linarith
  obtain ⟨y, hy⟩ : ∃ y, Ψ y = y := ⟨_, hcontr.fixedPoint_isFixedPt⟩
  have hx : ∀ t, bw K t • y t = x₀ + ∫ s in (0:ℝ)..t, M s (bw K s • y s) := by
    intro t
    have := hΨ y t
    rw [hy] at this
    rw [this, smul_smul, mul_inv_cancel₀ (bw_pos K t).ne', one_smul]
  have hfun : (fun t => bw K t • y t) = fun t => x₀ + ∫ s in (0:ℝ)..t, M s (bw K s • y s) :=
    funext hx
  refine ⟨fun t => bw K t • y t, ?_, fun t => ?_⟩
  · show bw K 0 • y 0 = x₀
    rw [hx 0]; simp
  · show HasDerivAt (fun t => bw K t • y t) (M t (bw K t • y t)) t
    rw [hfun]
    exact (hI y t).const_add x₀

/-- **Comparison backward in time.** On `[t₁, 0]` let `w` solve `w' = M w` and `v` solve
`v' = M v + r` with `|r| ≤ η`, `|M| ≤ K`, and `|v 0 - w 0| ≤ η`. Then
`|v - w| ≤ η exp(K |t₁|) (1 + 1 / K)` on `[t₁, 0]`. -/
lemma linear_compare_backward {M : ℝ → E →L[ℝ] E} {K η t₁ : ℝ} (hK : 0 < K) (hη : 0 ≤ η)
    (hMK : ∀ t ∈ Icc t₁ 0, ‖M t‖ ≤ K) {v w r : ℝ → E}
    (hw : ∀ t ∈ Icc t₁ 0, HasDerivAt w (M t (w t)) t)
    (hv : ∀ t ∈ Icc t₁ 0, HasDerivAt v (M t (v t) + r t) t)
    (hr : ∀ t ∈ Icc t₁ 0, ‖r t‖ ≤ η) (h0 : ‖v 0 - w 0‖ ≤ η) :
    ∀ t ∈ Icc t₁ 0, ‖v t - w t‖ ≤ η * (Real.exp (K * (-t₁)) * (1 + 1 / K)) := by
  have hneg : ∀ τ ∈ Icc (0 : ℝ) (-t₁), -τ ∈ Icc t₁ 0 := fun τ hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hder : ∀ τ ∈ Icc (0 : ℝ) (-t₁), HasDerivAt (fun τ => v (-τ) - w (-τ))
      (-(M (-τ) (v (-τ)) + r (-τ) - M (-τ) (w (-τ)))) τ := fun τ hτ =>
    Cone.hasDerivAt_comp_neg (f := fun t => v t - w t)
      ((hv (-τ) (hneg τ hτ)).sub (hw (-τ) (hneg τ hτ)))
  have hbound : ∀ τ ∈ Ico (0 : ℝ) (-t₁), ‖-(M (-τ) (v (-τ)) + r (-τ) - M (-τ) (w (-τ)))‖
      ≤ K * ‖v (-τ) - w (-τ)‖ + η := by
    intro τ hτ
    have hτ' : τ ∈ Icc (0 : ℝ) (-t₁) := ⟨hτ.1, hτ.2.le⟩
    have e : M (-τ) (v (-τ)) + r (-τ) - M (-τ) (w (-τ))
        = M (-τ) (v (-τ) - w (-τ)) + r (-τ) := by
      rw [map_sub]; abel
    rw [norm_neg, e]
    have h1 : ‖M (-τ) (v (-τ) - w (-τ))‖ ≤ K * ‖v (-τ) - w (-τ)‖ :=
      le_trans ((M (-τ)).le_opNorm _)
        (mul_le_mul_of_nonneg_right (hMK _ (hneg τ hτ')) (norm_nonneg _))
    have h2 := hr _ (hneg τ hτ')
    exact le_trans (norm_add_le _ _) (by linarith)
  have hcont : ContinuousOn (fun τ => v (-τ) - w (-τ)) (Icc 0 (-t₁)) := fun τ hτ =>
    (hder τ hτ).continuousAt.continuousWithinAt
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun τ => v (-τ) - w (-τ))
    (f' := fun τ => -(M (-τ) (v (-τ)) + r (-τ) - M (-τ) (w (-τ)))) (δ := η) (K := K) (ε := η)
    (a := 0) (b := -t₁) hcont
    (fun τ hτ => (hder τ ⟨hτ.1, hτ.2.le⟩).hasDerivWithinAt) (by simpa using h0) hbound
  intro t ht
  have h := hgr (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simp only [neg_neg, sub_zero] at h
  rw [gronwallBound_of_K_ne_0 hK.ne'] at h
  have hexp : Real.exp (K * -t) ≤ Real.exp (K * -t₁) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hK.le)
  have h1 : 0 ≤ η / K := div_nonneg hη hK.le
  have hA := mul_le_mul_of_nonneg_left hexp hη
  have hB : η / K * (Real.exp (K * -t) - 1) ≤ η / K * Real.exp (K * -t₁) :=
    mul_le_mul_of_nonneg_left (by linarith) h1
  calc ‖v t - w t‖ ≤ η * Real.exp (K * -t) + η / K * (Real.exp (K * -t) - 1) := h
    _ ≤ η * Real.exp (K * -t₁) + η / K * Real.exp (K * -t₁) := by linarith
    _ = η * (Real.exp (K * (-t₁)) * (1 + 1 / K)) := by ring

end LinearODE

/-! ### Variations along a backward orbit -/

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {gu : X × Y → X} {gs : X × Y → Y} {A : X →L[ℝ] X} {D : Y →L[ℝ] Y}
  {Du : X × Y → (X × Y →L[ℝ] X)} {Ds : X × Y → (X × Y →L[ℝ] Y)} {a b ℓ ρ L : ℝ}
  {u₀ : ℝ → X} {s₀ : ℝ → Y} {wu wu₁ wu₂ : ℝ → X} {ws ws₁ ws₂ : ℝ → Y}

/-- A solution `(wu, ws)` of the linearized equation along the curve `(u₀, s₀)` for `t ≤ 0`. -/
structure BackwardVariation (Du : X × Y → (X × Y →L[ℝ] X)) (Ds : X × Y → (X × Y →L[ℝ] Y))
    (u₀ : ℝ → X) (s₀ : ℝ → Y) (wu : ℝ → X) (ws : ℝ → Y) : Prop where
  du : ∀ t ≤ 0, HasDerivAt wu (Du (u₀ t, s₀ t) (wu t, ws t)) t
  ds : ∀ t ≤ 0, HasDerivAt ws (Ds (u₀ t, s₀ t) (wu t, ws t)) t

/-- The pair `(wu, ws)` is bounded on `(-∞, 0]`. -/
def BoundedPast (wu : ℝ → X) (ws : ℝ → Y) : Prop :=
  ∃ R : ℝ, ∀ t ≤ 0, ‖wu t‖ ≤ R ∧ ‖ws t‖ ≤ R

lemma BackwardVariation.zero :
    BackwardVariation Du Ds u₀ s₀ (fun _ => (0 : X)) (fun _ => (0 : Y)) := by
  refine ⟨fun t _ => ?_, fun t _ => ?_⟩
  · have e : Du (u₀ t, s₀ t) ((0 : X), (0 : Y)) = 0 := map_zero _
    show HasDerivAt (fun _ : ℝ => (0 : X)) (Du (u₀ t, s₀ t) ((0 : X), (0 : Y))) t
    rw [e]; exact hasDerivAt_const t 0
  · have e : Ds (u₀ t, s₀ t) ((0 : X), (0 : Y)) = 0 := map_zero _
    show HasDerivAt (fun _ : ℝ => (0 : Y)) (Ds (u₀ t, s₀ t) ((0 : X), (0 : Y))) t
    rw [e]; exact hasDerivAt_const t 0

lemma BackwardVariation.add (h₁ : BackwardVariation Du Ds u₀ s₀ wu₁ ws₁)
    (h₂ : BackwardVariation Du Ds u₀ s₀ wu₂ ws₂) :
    BackwardVariation Du Ds u₀ s₀ (fun t => wu₁ t + wu₂ t) (fun t => ws₁ t + ws₂ t) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have e : Du (u₀ t, s₀ t) (wu₁ t + wu₂ t, ws₁ t + ws₂ t)
        = Du (u₀ t, s₀ t) (wu₁ t, ws₁ t) + Du (u₀ t, s₀ t) (wu₂ t, ws₂ t) := by
      rw [← map_add, Prod.mk_add_mk]
    show HasDerivAt (fun t => wu₁ t + wu₂ t)
      (Du (u₀ t, s₀ t) (wu₁ t + wu₂ t, ws₁ t + ws₂ t)) t
    rw [e]; exact (h₁.du t ht).add (h₂.du t ht)
  · have e : Ds (u₀ t, s₀ t) (wu₁ t + wu₂ t, ws₁ t + ws₂ t)
        = Ds (u₀ t, s₀ t) (wu₁ t, ws₁ t) + Ds (u₀ t, s₀ t) (wu₂ t, ws₂ t) := by
      rw [← map_add, Prod.mk_add_mk]
    show HasDerivAt (fun t => ws₁ t + ws₂ t)
      (Ds (u₀ t, s₀ t) (wu₁ t + wu₂ t, ws₁ t + ws₂ t)) t
    rw [e]; exact (h₁.ds t ht).add (h₂.ds t ht)

lemma BackwardVariation.sub (h₁ : BackwardVariation Du Ds u₀ s₀ wu₁ ws₁)
    (h₂ : BackwardVariation Du Ds u₀ s₀ wu₂ ws₂) :
    BackwardVariation Du Ds u₀ s₀ (fun t => wu₁ t - wu₂ t) (fun t => ws₁ t - ws₂ t) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have e : Du (u₀ t, s₀ t) (wu₁ t - wu₂ t, ws₁ t - ws₂ t)
        = Du (u₀ t, s₀ t) (wu₁ t, ws₁ t) - Du (u₀ t, s₀ t) (wu₂ t, ws₂ t) := by
      rw [← map_sub, Prod.mk_sub_mk]
    show HasDerivAt (fun t => wu₁ t - wu₂ t)
      (Du (u₀ t, s₀ t) (wu₁ t - wu₂ t, ws₁ t - ws₂ t)) t
    rw [e]; exact (h₁.du t ht).sub (h₂.du t ht)
  · have e : Ds (u₀ t, s₀ t) (wu₁ t - wu₂ t, ws₁ t - ws₂ t)
        = Ds (u₀ t, s₀ t) (wu₁ t, ws₁ t) - Ds (u₀ t, s₀ t) (wu₂ t, ws₂ t) := by
      rw [← map_sub, Prod.mk_sub_mk]
    show HasDerivAt (fun t => ws₁ t - ws₂ t)
      (Ds (u₀ t, s₀ t) (wu₁ t - wu₂ t, ws₁ t - ws₂ t)) t
    rw [e]; exact (h₁.ds t ht).sub (h₂.ds t ht)

lemma BackwardVariation.smul (h : BackwardVariation Du Ds u₀ s₀ wu ws) (c : ℝ) :
    BackwardVariation Du Ds u₀ s₀ (fun t => c • wu t) (fun t => c • ws t) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have e : Du (u₀ t, s₀ t) (c • wu t, c • ws t) = c • Du (u₀ t, s₀ t) (wu t, ws t) := by
      rw [← map_smul, Prod.smul_mk]
    show HasDerivAt (fun t => c • wu t) (Du (u₀ t, s₀ t) (c • wu t, c • ws t)) t
    rw [e]; exact (h.du t ht).const_smul c
  · have e : Ds (u₀ t, s₀ t) (c • wu t, c • ws t) = c • Ds (u₀ t, s₀ t) (wu t, ws t) := by
      rw [← map_smul, Prod.smul_mk]
    show HasDerivAt (fun t => c • ws t) (Ds (u₀ t, s₀ t) (c • wu t, c • ws t)) t
    rw [e]; exact (h.ds t ht).const_smul c

omit [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y] in
lemma BoundedPast.zero : BoundedPast (fun _ : ℝ => (0 : X)) (fun _ : ℝ => (0 : Y)) :=
  ⟨0, fun _ _ => ⟨by simp, by simp⟩⟩

omit [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y] in
lemma BoundedPast.add (h₁ : BoundedPast wu₁ ws₁) (h₂ : BoundedPast wu₂ ws₂) :
    BoundedPast (fun t => wu₁ t + wu₂ t) (fun t => ws₁ t + ws₂ t) := by
  obtain ⟨R₁, hR₁⟩ := h₁
  obtain ⟨R₂, hR₂⟩ := h₂
  exact ⟨R₁ + R₂, fun t ht =>
    ⟨le_trans (norm_add_le _ _) (add_le_add (hR₁ t ht).1 (hR₂ t ht).1),
      le_trans (norm_add_le _ _) (add_le_add (hR₁ t ht).2 (hR₂ t ht).2)⟩⟩

omit [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y] in
lemma BoundedPast.sub (h₁ : BoundedPast wu₁ ws₁) (h₂ : BoundedPast wu₂ ws₂) :
    BoundedPast (fun t => wu₁ t - wu₂ t) (fun t => ws₁ t - ws₂ t) := by
  obtain ⟨R₁, hR₁⟩ := h₁
  obtain ⟨R₂, hR₂⟩ := h₂
  exact ⟨R₁ + R₂, fun t ht =>
    ⟨le_trans (norm_sub_le _ _) (add_le_add (hR₁ t ht).1 (hR₂ t ht).1),
      le_trans (norm_sub_le _ _) (add_le_add (hR₁ t ht).2 (hR₂ t ht).2)⟩⟩

lemma BoundedPast.smul (h : BoundedPast wu ws) (c : ℝ) :
    BoundedPast (fun t => c • wu t) (fun t => c • ws t) := by
  obtain ⟨R, hR⟩ := h
  refine ⟨|c| * R, fun t ht => ⟨?_, ?_⟩⟩
  · show ‖c • wu t‖ ≤ |c| * R
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hR t ht).1 (abs_nonneg c)
  · show ‖c • ws t‖ ≤ |c| * R
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hR t ht).2 (abs_nonneg c)

/-- A variation along a curve in the ball satisfies the cone inequalities. -/
lemma BackwardVariation.curveCone (hv : BackwardVariation Du Ds u₀ s₀ wu ws)
    (hd : RestData gu gs A D Du Ds a b ℓ ρ)
    (hmem : ∀ t ≤ 0, (u₀ t, s₀ t) ∈ Metric.closedBall (0 : X × Y) ρ) :
    Cone.CurveCone wu ws (fun t => Du (u₀ t, s₀ t) (wu t, ws t))
      (fun t => Ds (u₀ t, s₀ t) (wu t, ws t)) (Iic 0) (a - ℓ) (b - ℓ) ℓ ℓ :=
  ⟨fun t ht => hv.du t ht, fun t ht => hv.ds t ht,
    fun t ht => hd.ineq_u (hmem t ht) (wu t, ws t),
    fun t ht => hd.ineq_s (hmem t ht) (wu t, ws t)⟩

/-- **(F1) A variation bounded in the past lies in the unstable cone.** -/
theorem variation_in_cone (hd : RestData gu gs A D Du Ds a b ℓ ρ) (hL : 0 < L)
    (hL1 : ℓ < (b - ℓ) * L) (hL2 : ℓ * L < a - ℓ)
    (hmem : ∀ t ≤ 0, (u₀ t, s₀ t) ∈ Metric.closedBall (0 : X × Y) ρ)
    (hv : BackwardVariation Du Ds u₀ s₀ wu ws) (hb : BoundedPast wu ws) :
    ∀ t ≤ 0, ‖ws t‖ ≤ L * ‖wu t‖ := by
  obtain ⟨R, hR⟩ := hb
  have hcc := hv.curveCone hd hmem
  intro t ht
  exact (hcc.mono (Iic_subset_Iic.mpr ht)).cone_of_bounded hL hd.hℓ hd.hℓ hL1 hL2
    (fun τ hτ => (hR τ (le_trans hτ ht)).2)

/-- **(F1) A variation bounded in the past decays backward** at the rate `a - ℓ - ℓ L`. -/
theorem variation_decay (hd : RestData gu gs A D Du Ds a b ℓ ρ) (hL : 0 < L)
    (hL1 : ℓ < (b - ℓ) * L) (hL2 : ℓ * L < a - ℓ)
    (hmem : ∀ t ≤ 0, (u₀ t, s₀ t) ∈ Metric.closedBall (0 : X × Y) ρ)
    (hv : BackwardVariation Du Ds u₀ s₀ wu ws) (hb : BoundedPast wu ws) :
    ∀ t ≤ 0, ‖wu t‖ ≤ ‖wu 0‖ * Real.exp ((a - ℓ - ℓ * L) * t) := by
  have hcone := variation_in_cone hd hL hL1 hL2 hmem hv hb
  have hcc := hv.curveCone hd hmem
  intro t ht
  have h1 := hcc.u_growth (convex_Iic 0) hd.hℓ (fun τ hτ => hcone τ hτ) (mem_Iic.mpr ht)
    (mem_Iic.mpr le_rfl) ht
  have h2 := Cone.le_mul_exp_neg_of_mul_exp_le h1
  have e : -((a - ℓ - ℓ * L) * (0 - t)) = (a - ℓ - ℓ * L) * t := by ring
  rw [e] at h2
  exact h2

/-- **(F1) Uniqueness.** A variation bounded in the past with `wu 0 = 0` has `ws 0 = 0`. -/
theorem variation_unique_zero (hd : RestData gu gs A D Du Ds a b ℓ ρ) (hL : 0 < L)
    (hL1 : ℓ < (b - ℓ) * L) (hL2 : ℓ * L < a - ℓ)
    (hmem : ∀ t ≤ 0, (u₀ t, s₀ t) ∈ Metric.closedBall (0 : X × Y) ρ)
    (hv : BackwardVariation Du Ds u₀ s₀ wu ws) (hb : BoundedPast wu ws) (h0 : wu 0 = 0) :
    ws 0 = 0 := by
  have h := variation_in_cone hd hL hL1 hL2 hmem hv hb 0 le_rfl
  rw [h0, norm_zero, mul_zero] at h
  exact norm_le_zero_iff.mp h

/-- **(F1) Uniqueness on the whole past.** A variation bounded in the past with `wu 0 = 0`
vanishes for all `t ≤ 0`. -/
theorem variation_eq_zero (hd : RestData gu gs A D Du Ds a b ℓ ρ) (hL : 0 < L)
    (hL1 : ℓ < (b - ℓ) * L) (hL2 : ℓ * L < a - ℓ)
    (hmem : ∀ t ≤ 0, (u₀ t, s₀ t) ∈ Metric.closedBall (0 : X × Y) ρ)
    (hv : BackwardVariation Du Ds u₀ s₀ wu ws) (hb : BoundedPast wu ws) (h0 : wu 0 = 0) :
    ∀ t ≤ 0, wu t = 0 ∧ ws t = 0 := by
  intro t ht
  have h1 := variation_decay hd hL hL1 hL2 hmem hv hb t ht
  rw [h0, norm_zero, zero_mul] at h1
  have h2 := variation_in_cone hd hL hL1 hL2 hmem hv hb t ht
  have h3 : wu t = 0 := norm_le_zero_iff.mp h1
  rw [h3, norm_zero, mul_zero] at h2
  exact ⟨h3, norm_le_zero_iff.mp h2⟩

/-! ### Differences of backward orbits -/

/-- The cone condition for the field, from the derivative bounds. -/
lemma RestData.coneField (hd : RestData gu gs A D Du Ds a b ℓ ρ) :
    Cone.ConeField gu gs (Metric.closedBall (0 : X × Y) ρ) (a - ℓ) (b - ℓ) ℓ ℓ :=
  Cone.coneField_of_fderiv (convex_closedBall _ _) hd.hgu hd.hgs
    (fun _ hz ω => hd.ineq_u hz ω) (fun _ hz ω => hd.ineq_s hz ω)

/-- **(F2) Two backward orbits in the ball** differ by a vector of the unstable cone, and their
difference decays backward at the rate `a - ℓ - ℓ L`. -/
theorem backward_orbits_diff_restData (hd : RestData gu gs A D Du Ds a b ℓ ρ) (hL : 0 < L)
    (hL1 : ℓ < (b - ℓ) * L) (hL2 : ℓ * L < a - ℓ) {u₁ : ℝ → X} {s₁ : ℝ → Y}
    (o₁ : Cone.BackwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u₁ s₁ 0)
    (o₀ : Cone.BackwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u₀ s₀ 0) :
    ∀ t ≤ 0, ‖s₁ t - s₀ t‖ ≤ L * ‖u₁ t - u₀ t‖ ∧
      ‖u₁ t - u₀ t‖ ≤ ‖u₁ 0 - u₀ 0‖ * Real.exp ((a - ℓ - ℓ * L) * t) := by
  have hcf := hd.coneField
  have hcone : ∀ t ≤ 0, ‖s₁ t - s₀ t‖ ≤ L * ‖u₁ t - u₀ t‖ := fun t ht =>
    Cone.cone_of_backward_orbits hcf hL hd.hℓ hd.hℓ hL1 hL2 (R := ρ)
      (fun z hz => le_trans (norm_snd_le z) (mem_closedBall_zero_iff.mp hz))
      (o₁.mono ht) (o₀.mono ht)
  have hcc : Cone.CurveCone (fun t => u₁ t - u₀ t) (fun t => s₁ t - s₀ t)
      (fun t => gu (u₁ t, s₁ t) - gu (u₀ t, s₀ t)) (fun t => gs (u₁ t, s₁ t) - gs (u₀ t, s₀ t))
      (Iic 0) (a - ℓ) (b - ℓ) ℓ ℓ :=
    ⟨fun t ht => (o₁.du t ht).sub (o₀.du t ht), fun t ht => (o₁.ds t ht).sub (o₀.ds t ht),
      fun t ht => hcf.hu _ (o₁.mem t ht) _ (o₀.mem t ht),
      fun t ht => hcf.hs _ (o₁.mem t ht) _ (o₀.mem t ht)⟩
  intro t ht
  refine ⟨hcone t ht, ?_⟩
  have h1 := hcc.u_growth (convex_Iic 0) hd.hℓ (fun τ hτ => hcone τ hτ) (mem_Iic.mpr ht)
    (mem_Iic.mpr le_rfl) ht
  have h2 := Cone.le_mul_exp_neg_of_mul_exp_le h1
  have e : -((a - ℓ - ℓ * L) * (0 - t)) = (a - ℓ - ℓ * L) * t := by ring
  rw [e] at h2
  exact h2

/-! ### The linearized equation as an equation on `X × Y` -/

/-- The coefficient of the linearized equation at the point `z`. -/
noncomputable def linCoeff (Du : X × Y → (X × Y →L[ℝ] X)) (Ds : X × Y → (X × Y →L[ℝ] Y))
    (z : X × Y) : X × Y →L[ℝ] X × Y :=
  (ContinuousLinearMap.inl ℝ X Y).comp (Du z) + (ContinuousLinearMap.inr ℝ X Y).comp (Ds z)

lemma linCoeff_apply (Du : X × Y → (X × Y →L[ℝ] X)) (Ds : X × Y → (X × Y →L[ℝ] Y))
    (z ω : X × Y) : linCoeff Du Ds z ω = (Du z ω, Ds z ω) := by
  simp [linCoeff]

lemma continuousOn_linCoeff {S : Set (X × Y)} (hDu : ContinuousOn Du S)
    (hDs : ContinuousOn Ds S) : ContinuousOn (linCoeff Du Ds) S := by
  show ContinuousOn (fun z => (ContinuousLinearMap.inl ℝ X Y).comp (Du z)
    + (ContinuousLinearMap.inr ℝ X Y).comp (Ds z)) S
  exact (continuousOn_const.clm_comp hDu).add (continuousOn_const.clm_comp hDs)

lemma RestData.norm_Du_apply_le (hd : RestData gu gs A D Du Ds a b ℓ ρ) {z : X × Y}
    (hz : z ∈ Metric.closedBall (0 : X × Y) ρ) (ω : X × Y) : ‖Du z ω‖ ≤ (‖A‖ + ℓ) * ‖ω‖ := by
  have h2 : Du z ω = A ω.1 + (Du z - A.comp (ContinuousLinearMap.fst ℝ X Y)) ω := by simp
  have h3 : ‖(Du z - A.comp (ContinuousLinearMap.fst ℝ X Y)) ω‖ ≤ ℓ * ‖ω‖ :=
    le_trans (ContinuousLinearMap.le_opNorm _ _)
      (mul_le_mul_of_nonneg_right (hd.hbu z hz) (norm_nonneg _))
  have h4 : ‖A ω.1‖ ≤ ‖A‖ * ‖ω‖ :=
    le_trans (A.le_opNorm _) (mul_le_mul_of_nonneg_left (norm_fst_le ω) (by positivity))
  rw [h2, add_mul]
  exact le_trans (norm_add_le _ _) (add_le_add h4 h3)

lemma RestData.norm_Ds_apply_le (hd : RestData gu gs A D Du Ds a b ℓ ρ) {z : X × Y}
    (hz : z ∈ Metric.closedBall (0 : X × Y) ρ) (ω : X × Y) : ‖Ds z ω‖ ≤ (‖D‖ + ℓ) * ‖ω‖ := by
  have h2 : Ds z ω = D ω.2 + (Ds z - D.comp (ContinuousLinearMap.snd ℝ X Y)) ω := by simp
  have h3 : ‖(Ds z - D.comp (ContinuousLinearMap.snd ℝ X Y)) ω‖ ≤ ℓ * ‖ω‖ :=
    le_trans (ContinuousLinearMap.le_opNorm _ _)
      (mul_le_mul_of_nonneg_right (hd.hbs z hz) (norm_nonneg _))
  have h4 : ‖D ω.2‖ ≤ ‖D‖ * ‖ω‖ :=
    le_trans (D.le_opNorm _) (mul_le_mul_of_nonneg_left (norm_snd_le ω) (by positivity))
  rw [h2, add_mul]
  exact le_trans (norm_add_le _ _) (add_le_add h4 h3)

lemma RestData.norm_linCoeff_le (hd : RestData gu gs A D Du Ds a b ℓ ρ) {z : X × Y}
    (hz : z ∈ Metric.closedBall (0 : X × Y) ρ) : ‖linCoeff Du Ds z‖ ≤ ‖A‖ + ‖D‖ + ℓ + 1 := by
  have hA0 : (0 : ℝ) ≤ ‖A‖ := by positivity
  have hD0 : (0 : ℝ) ≤ ‖D‖ := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [hd.hℓ]) (fun ω => ?_)
  have h1 := hd.norm_Du_apply_le hz ω
  have h2 := hd.norm_Ds_apply_le hz ω
  have h3 : (‖A‖ + ℓ) * ‖ω‖ ≤ (‖A‖ + ‖D‖ + ℓ + 1) * ‖ω‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have h4 : (‖D‖ + ℓ) * ‖ω‖ ≤ (‖A‖ + ‖D‖ + ℓ + 1) * ‖ω‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  rw [linCoeff_apply, Prod.norm_def]
  exact max_le (h1.trans h3) (h2.trans h4)

/-- The defect of linearity of the field between the points `z` and `z'`. -/
def defect (gu : X × Y → X) (gs : X × Y → Y) (Du : X × Y → (X × Y →L[ℝ] X))
    (Ds : X × Y → (X × Y →L[ℝ] Y)) (z z' : X × Y) : X × Y :=
  (gu z' - gu z - Du z (z' - z), gs z' - gs z - Ds z (z' - z))

/-- The scaled difference of two orbits solves the linearized equation along the second one, up
to the scaled defect. -/
lemma hasDerivAt_scaled_diff {u₁ : ℝ → X} {s₁ : ℝ → Y} {τ : ℝ} (c : ℝ)
    (hu₁ : HasDerivAt u₁ (gu (u₁ τ, s₁ τ)) τ) (hs₁ : HasDerivAt s₁ (gs (u₁ τ, s₁ τ)) τ)
    (hu₀ : HasDerivAt u₀ (gu (u₀ τ, s₀ τ)) τ) (hs₀ : HasDerivAt s₀ (gs (u₀ τ, s₀ τ)) τ) :
    HasDerivAt (fun τ => c • (((u₁ τ, s₁ τ) : X × Y) - (u₀ τ, s₀ τ)))
      (linCoeff Du Ds (u₀ τ, s₀ τ) (c • (((u₁ τ, s₁ τ) : X × Y) - (u₀ τ, s₀ τ)))
        + c • defect gu gs Du Ds (u₀ τ, s₀ τ) (u₁ τ, s₁ τ)) τ := by
  have h1 : HasDerivAt (fun τ => ((u₁ τ, s₁ τ) : X × Y)) (gu (u₁ τ, s₁ τ), gs (u₁ τ, s₁ τ)) τ :=
    hu₁.prodMk hs₁
  have h2 : HasDerivAt (fun τ => ((u₀ τ, s₀ τ) : X × Y)) (gu (u₀ τ, s₀ τ), gs (u₀ τ, s₀ τ)) τ :=
    hu₀.prodMk hs₀
  have h3 := (h1.sub h2).const_smul c
  have e : linCoeff Du Ds (u₀ τ, s₀ τ) (c • (((u₁ τ, s₁ τ) : X × Y) - (u₀ τ, s₀ τ)))
      + c • defect gu gs Du Ds (u₀ τ, s₀ τ) (u₁ τ, s₁ τ)
      = c • (((gu (u₁ τ, s₁ τ), gs (u₁ τ, s₁ τ)) : X × Y)
        - (gu (u₀ τ, s₀ τ), gs (u₀ τ, s₀ τ))) := by
    rw [map_smul, linCoeff_apply, ← smul_add]
    congr 1
    refine Prod.ext ?_ ?_
    · show Du (u₀ τ, s₀ τ) _ + (gu (u₁ τ, s₁ τ) - gu (u₀ τ, s₀ τ) - Du (u₀ τ, s₀ τ) _)
        = gu (u₁ τ, s₁ τ) - gu (u₀ τ, s₀ τ)
      abel
    · show Ds (u₀ τ, s₀ τ) _ + (gs (u₁ τ, s₁ τ) - gs (u₀ τ, s₀ τ) - Ds (u₀ τ, s₀ τ) _)
        = gs (u₁ τ, s₁ τ) - gs (u₀ τ, s₀ τ)
      abel
  rw [e]
  exact h3

/-- **Uniform differentiability on the ball.** A function whose derivative is continuous on the
closed ball is uniformly approximated there by its linear part. -/
lemma exists_uniform_defect [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : X × Y → G} {Dg : X × Y → (X × Y →L[ℝ] G)}
    (hg : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, HasFDerivAt g (Dg z) z)
    (hDg : ContinuousOn Dg (Metric.closedBall (0 : X × Y) ρ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, ∀ z' ∈ Metric.closedBall (0 : X × Y) ρ,
      ‖z' - z‖ ≤ δ → ‖g z' - g z - Dg z (z' - z)‖ ≤ ε * ‖z' - z‖ := by
  have huc : UniformContinuousOn Dg (Metric.closedBall (0 : X × Y) ρ) :=
    (isCompact_closedBall (0 : X × Y) ρ).uniformContinuousOn_of_continuous hDg
  obtain ⟨δ, hδ, hδε⟩ := (Metric.uniformContinuousOn_iff_le (f := Dg)
    (s := Metric.closedBall (0 : X × Y) ρ)).mp huc ε hε
  refine ⟨δ, hδ, fun z hz z' hz' hzz' => ?_⟩
  have hSc : Convex ℝ (Metric.closedBall (0 : X × Y) ρ ∩ Metric.closedBall z δ) :=
    (convex_closedBall _ _).inter (convex_closedBall _ _)
  have hder : ∀ ξ ∈ Metric.closedBall (0 : X × Y) ρ ∩ Metric.closedBall z δ,
      HasFDerivWithinAt (fun ξ => g ξ - Dg z ξ) (Dg ξ - Dg z)
        (Metric.closedBall (0 : X × Y) ρ ∩ Metric.closedBall z δ) ξ := fun ξ hξ =>
    ((hg ξ hξ.1).sub (Dg z).hasFDerivAt).hasFDerivWithinAt
  have hbd : ∀ ξ ∈ Metric.closedBall (0 : X × Y) ρ ∩ Metric.closedBall z δ,
      ‖Dg ξ - Dg z‖ ≤ ε := fun ξ hξ => by
    have h1 := hδε ξ hξ.1 z hz (Metric.mem_closedBall.mp hξ.2)
    exact le_trans (le_of_eq (dist_eq_norm (Dg ξ) (Dg z)).symm) h1
  have hzS : z ∈ Metric.closedBall (0 : X × Y) ρ ∩ Metric.closedBall z δ :=
    ⟨hz, Metric.mem_closedBall_self hδ.le⟩
  have hz'S : z' ∈ Metric.closedBall (0 : X × Y) ρ ∩ Metric.closedBall z δ :=
    ⟨hz', by rw [Metric.mem_closedBall, dist_eq_norm]; exact hzz'⟩
  have h : ‖(g z' - Dg z z') - (g z - Dg z z)‖ ≤ ε * ‖z' - z‖ :=
    hSc.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbd hzS hz'S
  have e : g z' - Dg z z' - (g z - Dg z z) = g z' - g z - Dg z (z' - z) := by
    rw [map_sub]; abel
  rw [e] at h
  exact h

/-! ### Limits of difference quotients are bounded variations -/

/-- The properties of the unstable manifold `s = Φ u` that are used: over every admissible point
there is a backward orbit in the ball ending on the graph, every such orbit ends on the graph,
and `Φ` has Lipschitz constant `L`. They are part of the conclusion of
`Perron.exists_unstable_manifold_of_fderiv`. -/
structure GraphData (gu : X × Y → X) (gs : X × Y → Y) (a ℓ ρ L : ℝ) (Φ : X → Y) : Prop where
  ex : ∀ x : X, ‖x‖ + ℓ * ρ / a ≤ ρ → ∃ (u : ℝ → X) (s : ℝ → Y),
    Cone.BackwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u s 0 ∧ u 0 = x ∧ s 0 = Φ x
  graph : ∀ (u : ℝ → X) (s : ℝ → Y),
    Cone.BackwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u s 0 →
    ‖u 0‖ + ℓ * ρ / a ≤ ρ → s 0 = Φ (u 0)
  lip : ∀ x x' : X, ‖x‖ + ℓ * ρ / a ≤ ρ → ‖x'‖ + ℓ * ρ / a ≤ ρ →
    ‖Φ x - Φ x'‖ ≤ L * ‖x - x'‖

variable {Φ : X → Y}

/-- (F3), in terms of `GraphData`. -/
theorem GraphData.exists_variation_of_quotients [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (hΦ : GraphData gu gs a ℓ ρ L Φ) (hd : RestData gu gs A D Du Ds a b ℓ ρ)
    (hDu : ContinuousOn Du (Metric.closedBall (0 : X × Y) ρ))
    (hDs : ContinuousOn Ds (Metric.closedBall (0 : X × Y) ρ))
    (hL : 0 < L) (hL1 : ℓ < (b - ℓ) * L) (hL2 : ℓ * L < a - ℓ)
    (o₀ : Cone.BackwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u₀ s₀ 0)
    (hu₀ : ‖u₀ 0‖ + ℓ * ρ / a < ρ)
    {κ : ℕ → X} (hκ : Tendsto κ atTop (𝓝 (u₀ 0))) (hκne : ∀ n, κ n ≠ u₀ 0) {d : X} {σ : Y}
    (hdir : Tendsto (fun n => ‖κ n - u₀ 0‖⁻¹ • (κ n - u₀ 0)) atTop (𝓝 d))
    (hquo : Tendsto (fun n => ‖κ n - u₀ 0‖⁻¹ • (Φ (κ n) - Φ (u₀ 0))) atTop (𝓝 σ)) :
    ∃ (wu : ℝ → X) (ws : ℝ → Y), BackwardVariation Du Ds u₀ s₀ wu ws ∧ BoundedPast wu ws ∧
      wu 0 = d ∧ ws 0 = σ := by
  have hΦ0 : s₀ 0 = Φ (u₀ 0) := hΦ.graph u₀ s₀ o₀ hu₀.le
  have hpos : ∀ n, 0 < ‖κ n - u₀ 0‖ := fun n => norm_pos_iff.mpr (sub_ne_zero.mpr (hκne n))
  have hstep : Tendsto (fun n => ‖κ n - u₀ 0‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hκ
  have hadm : ∀ᶠ n in atTop, ‖κ n‖ + ℓ * ρ / a ≤ ρ := by
    have h1 : Tendsto (fun n => ‖κ n‖ + ℓ * ρ / a) atTop (𝓝 (‖u₀ 0‖ + ℓ * ρ / a)) :=
      hκ.norm.add_const _
    exact (h1.eventually (gt_mem_nhds hu₀)).mono fun n hn => le_of_lt hn
  have hinit : Tendsto (fun n => ((‖κ n - u₀ 0‖⁻¹ • (κ n - u₀ 0),
      ‖κ n - u₀ 0‖⁻¹ • (Φ (κ n) - Φ (u₀ 0))) : X × Y)) atTop (𝓝 (d, σ)) :=
    hdir.prodMk_nhds hquo
  -- the coefficient of the linear equation, extended to all times, and its solution
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = ‖A‖ + ‖D‖ + ℓ + 1 := ⟨_, rfl⟩
  have hK : 0 < K := by
    have hA0 : (0 : ℝ) ≤ ‖A‖ := by positivity
    have hD0 : (0 : ℝ) ≤ ‖D‖ := by positivity
    rw [hKdef]; linarith [hd.hℓ]
  have hzc : Continuous fun t : ℝ => ((u₀ (min t 0), s₀ (min t 0)) : X × Y) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hm : min t 0 ≤ 0 := min_le_right _ _
    have hmin : ContinuousAt (fun t : ℝ => min t 0) t :=
      (continuous_id.min continuous_const).continuousAt
    have hu : ContinuousAt u₀ (min t 0) := (o₀.du _ hm).continuousAt
    have hs : ContinuousAt s₀ (min t 0) := (o₀.ds _ hm).continuousAt
    exact (ContinuousAt.comp (g := u₀) (f := fun t : ℝ => min t 0) hu hmin).prodMk
      (ContinuousAt.comp (g := s₀) (f := fun t : ℝ => min t 0) hs hmin)
  have hzm : ∀ t : ℝ, ((u₀ (min t 0), s₀ (min t 0)) : X × Y)
      ∈ Metric.closedBall (0 : X × Y) ρ := fun t => o₀.mem _ (min_le_right _ _)
  have hMc : Continuous fun t : ℝ => linCoeff Du Ds (u₀ (min t 0), s₀ (min t 0)) :=
    (continuousOn_linCoeff hDu hDs).comp_continuous hzc hzm
  have hMK : ∀ t : ℝ, ‖linCoeff Du Ds (u₀ (min t 0), s₀ (min t 0))‖ ≤ K := fun t => by
    rw [hKdef]; exact hd.norm_linCoeff_le (hzm t)
  obtain ⟨w, hw0, hw⟩ := exists_global_linear_solution hMc hK hMK ((d, σ) : X × Y)
  have hw' : ∀ t ≤ 0, HasDerivAt w (linCoeff Du Ds (u₀ t, s₀ t) (w t)) t := fun t ht => by
    have h := hw t
    simp only [min_eq_left ht] at h
    exact h
  -- the solution is bounded in the past
  have hbound : ∀ t ≤ 0, ‖w t‖ ≤ (1 + L) + 1 := by
    intro t ht
    obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = Real.exp (K * (-t)) * (1 + 1 / K) := ⟨_, rfl⟩
    have hC : 0 < C := by rw [hCdef]; positivity
    obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = 1 / C := ⟨_, rfl⟩
    have hη : 0 < η := by rw [hηdef]; positivity
    have hηC : η * C = 1 := by rw [hηdef]; field_simp
    have hL1' : 0 < 1 + L := by linarith
    obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = η / (1 + L) := ⟨_, rfl⟩
    have hε : 0 < ε := by rw [hεdef]; positivity
    have hεη : ε * (1 + L) = η := by rw [hεdef]; field_simp
    obtain ⟨δu, hδu, hdefu⟩ := exists_uniform_defect hd.hgu hDu hε
    obtain ⟨δs, hδs, hdefs⟩ := exists_uniform_defect hd.hgs hDs hε
    -- an index far enough in the sequence
    have hsmall : ∀ᶠ n in atTop, (1 + L) * ‖κ n - u₀ 0‖ ≤ min δu δs := by
      have hpos' : 0 < min δu δs / (1 + L) := div_pos (lt_min hδu hδs) hL1'
      refine (hstep.eventually (gt_mem_nhds hpos')).mono fun n hn => ?_
      have := (lt_div_iff₀ hL1').mp hn
      linarith
    have hclose : ∀ᶠ n in atTop, dist ((‖κ n - u₀ 0‖⁻¹ • (κ n - u₀ 0),
        ‖κ n - u₀ 0‖⁻¹ • (Φ (κ n) - Φ (u₀ 0))) : X × Y) (d, σ) < η :=
      Metric.tendsto_nhds.mp hinit η hη
    obtain ⟨n, hn_adm, hn_small, hn_close⟩ := (hadm.and (hsmall.and hclose)).exists
    obtain ⟨un, sn, orb, hun0, hsn0⟩ := hΦ.ex (κ n) hn_adm
    have hdiff := backward_orbits_diff_restData hd hL hL1 hL2 orb o₀
    obtain ⟨h, hhdef⟩ : ∃ h : ℝ, h = ‖κ n - u₀ 0‖ := ⟨_, rfl⟩
    have hh : 0 < h := by rw [hhdef]; exact hpos n
    rw [← hhdef] at hn_small hn_close
    have hΔ : ∀ τ ≤ 0, ‖((un τ, sn τ) : X × Y) - (u₀ τ, s₀ τ)‖ ≤ (1 + L) * h := by
      intro τ hτ
      obtain ⟨h1, h2⟩ := hdiff τ hτ
      have hexp : Real.exp ((a - ℓ - ℓ * L) * τ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith) hτ)
      have h3 : ‖un τ - u₀ τ‖ ≤ h := by
        rw [hun0, ← hhdef] at h2
        calc ‖un τ - u₀ τ‖ ≤ h * Real.exp ((a - ℓ - ℓ * L) * τ) := h2
          _ ≤ h * 1 := mul_le_mul_of_nonneg_left hexp hh.le
          _ = h := mul_one h
      have h4 : ‖sn τ - s₀ τ‖ ≤ L * h := le_trans h1 (mul_le_mul_of_nonneg_left h3 hL.le)
      have hLh : 0 ≤ L * h := (mul_pos hL hh).le
      rw [Prod.mk_sub_mk, Prod.norm_def]
      show max ‖un τ - u₀ τ‖ ‖sn τ - s₀ τ‖ ≤ (1 + L) * h
      exact max_le (by linarith) (by linarith)
    have hMt : ∀ τ ∈ Icc t 0, ‖linCoeff Du Ds (u₀ τ, s₀ τ)‖ ≤ K := fun τ hτ => by
      rw [hKdef]; exact hd.norm_linCoeff_le (o₀.mem τ hτ.2)
    have hr : ∀ τ ∈ Icc t 0,
        ‖h⁻¹ • defect gu gs Du Ds (u₀ τ, s₀ τ) (un τ, sn τ)‖ ≤ η := by
      intro τ hτ
      have hΔτ := hΔ τ hτ.2
      have hle : ‖((un τ, sn τ) : X × Y) - (u₀ τ, s₀ τ)‖ ≤ min δu δs := le_trans hΔτ hn_small
      have hdf : ‖defect gu gs Du Ds (u₀ τ, s₀ τ) (un τ, sn τ)‖
          ≤ ε * ‖((un τ, sn τ) : X × Y) - (u₀ τ, s₀ τ)‖ := by
        rw [defect, Prod.norm_def]
        exact max_le
          (hdefu _ (o₀.mem τ hτ.2) _ (orb.mem τ hτ.2) (le_trans hle (min_le_left _ _)))
          (hdefs _ (o₀.mem τ hτ.2) _ (orb.mem τ hτ.2) (le_trans hle (min_le_right _ _)))
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hh.le]
      calc h⁻¹ * ‖defect gu gs Du Ds (u₀ τ, s₀ τ) (un τ, sn τ)‖
          ≤ h⁻¹ * (ε * ((1 + L) * h)) :=
            mul_le_mul_of_nonneg_left
              (le_trans hdf (mul_le_mul_of_nonneg_left hΔτ hε.le)) (inv_nonneg.mpr hh.le)
        _ = ε * (1 + L) := by
            rw [show h⁻¹ * (ε * ((1 + L) * h)) = ε * (1 + L) * (h⁻¹ * h) by ring,
              inv_mul_cancel₀ hh.ne', mul_one]
        _ = η := hεη
    have h0 : ‖h⁻¹ • (((un 0, sn 0) : X × Y) - (u₀ 0, s₀ 0)) - w 0‖ ≤ η := by
      have e : h⁻¹ • (((un 0, sn 0) : X × Y) - (u₀ 0, s₀ 0))
          = (h⁻¹ • (κ n - u₀ 0), h⁻¹ • (Φ (κ n) - Φ (u₀ 0))) := by
        rw [hun0, hsn0, hΦ0, Prod.mk_sub_mk, Prod.smul_mk]
      rw [e, hw0, ← dist_eq_norm]
      exact hn_close.le
    have hcmp := linear_compare_backward (M := fun τ => linCoeff Du Ds (u₀ τ, s₀ τ))
      (v := fun τ => h⁻¹ • (((un τ, sn τ) : X × Y) - (u₀ τ, s₀ τ))) (w := w)
      (r := fun τ => h⁻¹ • defect gu gs Du Ds (u₀ τ, s₀ τ) (un τ, sn τ))
      hK hη.le hMt (fun τ hτ => hw' τ hτ.2)
      (fun τ hτ => hasDerivAt_scaled_diff h⁻¹ (orb.du τ hτ.2) (orb.ds τ hτ.2) (o₀.du τ hτ.2)
        (o₀.ds τ hτ.2))
      hr h0 t ⟨le_rfl, ht⟩
    have hcmp' : ‖h⁻¹ • (((un t, sn t) : X × Y) - (u₀ t, s₀ t)) - w t‖ ≤ 1 := by
      have h5 : ‖h⁻¹ • (((un t, sn t) : X × Y) - (u₀ t, s₀ t)) - w t‖
          ≤ η * (Real.exp (K * (-t)) * (1 + 1 / K)) := hcmp
      rw [← hCdef, hηC] at h5
      exact h5
    have hvt : ‖h⁻¹ • (((un t, sn t) : X × Y) - (u₀ t, s₀ t))‖ ≤ 1 + L := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hh.le]
      calc h⁻¹ * ‖((un t, sn t) : X × Y) - (u₀ t, s₀ t)‖
          ≤ h⁻¹ * ((1 + L) * h) :=
            mul_le_mul_of_nonneg_left (hΔ t ht) (inv_nonneg.mpr hh.le)
        _ = 1 + L := by
            rw [show h⁻¹ * ((1 + L) * h) = (1 + L) * (h⁻¹ * h) by ring,
              inv_mul_cancel₀ hh.ne', mul_one]
    calc ‖w t‖ = ‖h⁻¹ • (((un t, sn t) : X × Y) - (u₀ t, s₀ t))
          - (h⁻¹ • (((un t, sn t) : X × Y) - (u₀ t, s₀ t)) - w t)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖h⁻¹ • (((un t, sn t) : X × Y) - (u₀ t, s₀ t))‖
          + ‖h⁻¹ • (((un t, sn t) : X × Y) - (u₀ t, s₀ t)) - w t‖ := norm_sub_le _ _
      _ ≤ (1 + L) + 1 := add_le_add hvt hcmp'
  -- the two components of the solution
  refine ⟨fun t => (w t).1, fun t => (w t).2, ⟨fun t ht => ?_, fun t ht => ?_⟩,
    ⟨(1 + L) + 1, fun t ht => ⟨le_trans (norm_fst_le _) (hbound t ht),
      le_trans (norm_snd_le _) (hbound t ht)⟩⟩, ?_, ?_⟩
  · have h1 := (ContinuousLinearMap.fst ℝ X Y).hasFDerivAt.comp_hasDerivAt t (hw' t ht)
    rw [linCoeff_apply] at h1
    exact h1
  · have h1 := (ContinuousLinearMap.snd ℝ X Y).hasFDerivAt.comp_hasDerivAt t (hw' t ht)
    rw [linCoeff_apply] at h1
    exact h1
  · show (w 0).1 = d
    rw [hw0]
  · show (w 0).2 = σ
    rw [hw0]

/-- Every sequence of admissible points tending to `u₀ 0` has a subsequence along which the unit
directions and the difference quotients of `Φ` converge; the limits are the value at time `0` of
a variation bounded in the past. -/
lemma GraphData.exists_variation_of_seq [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (hΦ : GraphData gu gs a ℓ ρ L Φ) (hd : RestData gu gs A D Du Ds a b ℓ ρ)
    (hDu : ContinuousOn Du (Metric.closedBall (0 : X × Y) ρ))
    (hDs : ContinuousOn Ds (Metric.closedBall (0 : X × Y) ρ))
    (hL : 0 < L) (hL1 : ℓ < (b - ℓ) * L) (hL2 : ℓ * L < a - ℓ)
    (o₀ : Cone.BackwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u₀ s₀ 0)
    (hu₀ : ‖u₀ 0‖ + ℓ * ρ / a < ρ)
    {κ : ℕ → X} (hκ : Tendsto κ atTop (𝓝 (u₀ 0))) (hκne : ∀ n, κ n ≠ u₀ 0)
    (hκadm : ∀ n, ‖κ n‖ + ℓ * ρ / a ≤ ρ) :
    ∃ (φ : ℕ → ℕ) (d : X) (σ : Y), StrictMono φ ∧
      Tendsto (fun n => ‖κ (φ n) - u₀ 0‖⁻¹ • (κ (φ n) - u₀ 0)) atTop (𝓝 d) ∧
      Tendsto (fun n => ‖κ (φ n) - u₀ 0‖⁻¹ • (Φ (κ (φ n)) - Φ (u₀ 0))) atTop (𝓝 σ) ∧
      ∃ (wu : ℝ → X) (ws : ℝ → Y), BackwardVariation Du Ds u₀ s₀ wu ws ∧ BoundedPast wu ws ∧
        wu 0 = d ∧ ws 0 = σ := by
  have hpos : ∀ n, 0 < ‖κ n - u₀ 0‖ := fun n => norm_pos_iff.mpr (sub_ne_zero.mpr (hκne n))
  have hmem : ∀ n, ((‖κ n - u₀ 0‖⁻¹ • (κ n - u₀ 0),
      ‖κ n - u₀ 0‖⁻¹ • (Φ (κ n) - Φ (u₀ 0))) : X × Y)
      ∈ Metric.closedBall (0 : X) 1 ×ˢ Metric.closedBall (0 : Y) L := by
    intro n
    refine ⟨?_, ?_⟩
    · show ‖κ n - u₀ 0‖⁻¹ • (κ n - u₀ 0) ∈ Metric.closedBall (0 : X) 1
      have h1 : ‖‖κ n - u₀ 0‖⁻¹ • (κ n - u₀ 0)‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos n).ne']
      exact mem_closedBall_zero_iff.mpr h1.le
    · show ‖κ n - u₀ 0‖⁻¹ • (Φ (κ n) - Φ (u₀ 0)) ∈ Metric.closedBall (0 : Y) L
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ (hpos n)]
      have h1 := hΦ.lip (κ n) (u₀ 0) (hκadm n) hu₀.le
      linarith
  obtain ⟨p, -, φ, hφ, hlim⟩ := ((isCompact_closedBall (0 : X) 1).prod
    (isCompact_closedBall (0 : Y) L)).tendsto_subseq hmem
  have h1 : Tendsto (fun n => ‖κ (φ n) - u₀ 0‖⁻¹ • (κ (φ n) - u₀ 0)) atTop (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp hlim
  have h2 : Tendsto (fun n => ‖κ (φ n) - u₀ 0‖⁻¹ • (Φ (κ (φ n)) - Φ (u₀ 0))) atTop (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp hlim
  obtain ⟨wu, ws, hv, hb, h0u, h0s⟩ := hΦ.exists_variation_of_quotients hd hDu hDs hL hL1 hL2
    o₀ hu₀ (κ := fun n => κ (φ n)) (hκ.comp hφ.tendsto_atTop) (fun n => hκne (φ n)) h1 h2
  exact ⟨φ, p.1, p.2, hφ, h1, h2, wu, ws, hv, hb, h0u, h0s⟩

/-- Over every `d` there is a variation bounded in the past with `wu 0 = d`. -/
lemma GraphData.exists_bounded_variation [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (hΦ : GraphData gu gs a ℓ ρ L Φ) (hd : RestData gu gs A D Du Ds a b ℓ ρ)
    (hDu : ContinuousOn Du (Metric.closedBall (0 : X × Y) ρ))
    (hDs : ContinuousOn Ds (Metric.closedBall (0 : X × Y) ρ))
    (hL : 0 < L) (hL1 : ℓ < (b - ℓ) * L) (hL2 : ℓ * L < a - ℓ)
    (o₀ : Cone.BackwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u₀ s₀ 0)
    (hu₀ : ‖u₀ 0‖ + ℓ * ρ / a < ρ) (d : X) :
    ∃ (wu : ℝ → X) (ws : ℝ → Y), BackwardVariation Du Ds u₀ s₀ wu ws ∧ BoundedPast wu ws ∧
      wu 0 = d := by
  by_cases hd0 : d = 0
  · exact ⟨fun _ => 0, fun _ => 0, BackwardVariation.zero, BoundedPast.zero, hd0.symm⟩
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd0
  obtain ⟨e, hedef⟩ : ∃ e : X, e = ‖d‖⁻¹ • d := ⟨_, rfl⟩
  have he : ‖e‖ = 1 := by
    rw [hedef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hdn.ne']
  obtain ⟨h₀, hh₀def⟩ : ∃ h₀ : ℝ, h₀ = ρ - ℓ * ρ / a - ‖u₀ 0‖ := ⟨_, rfl⟩
  have hh₀ : 0 < h₀ := by rw [hh₀def]; linarith
  have hstep : Tendsto (fun n : ℕ => h₀ * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul h₀
    simpa using this
  have hsp : ∀ n : ℕ, 0 < h₀ * (1 / ((n : ℝ) + 1)) := fun n => by positivity
  have hsle : ∀ n : ℕ, h₀ * (1 / ((n : ℝ) + 1)) ≤ h₀ := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith
  have hsub : ∀ n : ℕ, u₀ 0 + (h₀ * (1 / ((n : ℝ) + 1))) • e - u₀ 0
      = (h₀ * (1 / ((n : ℝ) + 1))) • e := fun n => add_sub_cancel_left _ _
  have hnorm : ∀ n : ℕ, ‖(h₀ * (1 / ((n : ℝ) + 1))) • e‖ = h₀ * (1 / ((n : ℝ) + 1)) :=
    fun n => by rw [norm_smul, he, mul_one, Real.norm_of_nonneg (hsp n).le]
  have hκ : Tendsto (fun n : ℕ => u₀ 0 + (h₀ * (1 / ((n : ℝ) + 1))) • e) atTop
      (𝓝 (u₀ 0)) := by
    have := (tendsto_const_nhds (x := u₀ 0)).add (hstep.smul_const e)
    simpa using this
  have hκne : ∀ n : ℕ, u₀ 0 + (h₀ * (1 / ((n : ℝ) + 1))) • e ≠ u₀ 0 := by
    intro n hn
    have h1 := hnorm n
    have h2 : (h₀ * (1 / ((n : ℝ) + 1))) • e = 0 := by
      have h3 := hsub n
      rw [hn, sub_self] at h3
      exact h3.symm
    rw [h2, norm_zero] at h1
    linarith [hsp n]
  have hκadm : ∀ n : ℕ, ‖u₀ 0 + (h₀ * (1 / ((n : ℝ) + 1))) • e‖ + ℓ * ρ / a ≤ ρ := by
    intro n
    have h1 := norm_add_le (u₀ 0) ((h₀ * (1 / ((n : ℝ) + 1))) • e)
    rw [hnorm n] at h1
    linarith [hsle n, hh₀def]
  obtain ⟨φ, d', σ, hφ, hdir, hquo, wu, ws, hv, hb, h0u, h0s⟩ :=
    hΦ.exists_variation_of_seq hd hDu hDs hL hL1 hL2 o₀ hu₀ hκ hκne hκadm
  have hdir' : Tendsto (fun _ : ℕ => e) atTop (𝓝 d') := hdir.congr fun n => by
    simp only [hsub (φ n), hnorm (φ n), inv_smul_smul₀ (hsp (φ n)).ne']
  have hd' : d' = e := tendsto_nhds_unique hdir' tendsto_const_nhds
  refine ⟨fun t => ‖d‖ • wu t, fun t => ‖d‖ • ws t, hv.smul ‖d‖, hb.smul ‖d‖, ?_⟩
  show ‖d‖ • wu 0 = d
  rw [h0u, hd', hedef, smul_inv_smul₀ hdn.ne']

/-- (F4), in terms of `GraphData`. -/
theorem GraphData.hasFDerivAt [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (hΦ : GraphData gu gs a ℓ ρ L Φ) (hd : RestData gu gs A D Du Ds a b ℓ ρ)
    (hDu : ContinuousOn Du (Metric.closedBall (0 : X × Y) ρ))
    (hDs : ContinuousOn Ds (Metric.closedBall (0 : X × Y) ρ))
    (hL : 0 < L) (hL1 : ℓ < (b - ℓ) * L) (hL2 : ℓ * L < a - ℓ)
    (o₀ : Cone.BackwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u₀ s₀ 0)
    (hu₀ : ‖u₀ 0‖ + ℓ * ρ / a < ρ) :
    ∃ A₀ : X →L[ℝ] Y, HasFDerivAt Φ A₀ (u₀ 0) ∧ ‖A₀‖ ≤ L ∧
      (∀ (wu : ℝ → X) (ws : ℝ → Y), BackwardVariation Du Ds u₀ s₀ wu ws → BoundedPast wu ws →
        ws 0 = A₀ (wu 0)) ∧
      ∀ d : X, ∃ (wu : ℝ → X) (ws : ℝ → Y), BackwardVariation Du Ds u₀ s₀ wu ws ∧
        BoundedPast wu ws ∧ wu 0 = d ∧ ws 0 = A₀ d := by
  classical
  choose WU WS hWv hWb hW0 using fun d : X =>
    hΦ.exists_bounded_variation hd hDu hDs hL hL1 hL2 o₀ hu₀ d
  -- the value at time `0` of a bounded variation is determined by its unstable part
  have key : ∀ (wu : ℝ → X) (ws : ℝ → Y), BackwardVariation Du Ds u₀ s₀ wu ws →
      BoundedPast wu ws → ws 0 = WS (wu 0) 0 := by
    intro wu ws hv hb
    have h := variation_unique_zero hd hL hL1 hL2 o₀.mem (hv.sub (hWv (wu 0)))
      (hb.sub (hWb (wu 0))) (show wu 0 - WU (wu 0) 0 = 0 by rw [hW0, sub_self])
    exact sub_eq_zero.mp h
  have hbnd : ∀ d : X, ‖WS d 0‖ ≤ L * ‖d‖ := fun d => by
    have h := variation_in_cone hd hL hL1 hL2 o₀.mem (hWv d) (hWb d) 0 le_rfl
    rwa [hW0] at h
  -- the linear map
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : X →L[ℝ] Y, ∀ d, A₀ d = WS d 0 := by
    refine ⟨LinearMap.mkContinuous
      { toFun := fun d => WS d 0
        map_add' := fun d₁ d₂ => by
          have h := key _ _ ((hWv d₁).add (hWv d₂)) ((hWb d₁).add (hWb d₂))
          simp only [hW0] at h
          exact h.symm
        map_smul' := fun c d => by
          have h := key _ _ ((hWv d).smul c) ((hWb d).smul c)
          simp only [hW0] at h
          exact h.symm } L hbnd, fun d => rfl⟩
  have hnormA : ‖A₀‖ ≤ L :=
    ContinuousLinearMap.opNorm_le_bound _ hL.le (fun d => by rw [hA₀]; exact hbnd d)
  have huniq' : ∀ (wu : ℝ → X) (ws : ℝ → Y), BackwardVariation Du Ds u₀ s₀ wu ws →
      BoundedPast wu ws → ws 0 = A₀ (wu 0) := fun wu ws hv hb => by
    rw [hA₀]; exact key wu ws hv hb
  -- Fréchet differentiability
  have hFD : HasFDerivAt Φ A₀ (u₀ 0) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    obtain ⟨h₀, hh₀def⟩ : ∃ h₀ : ℝ, h₀ = ρ - ℓ * ρ / a - ‖u₀ 0‖ := ⟨_, rfl⟩
    have hh₀ : 0 < h₀ := by rw [hh₀def]; linarith
    have hstep : Tendsto (fun n : ℕ => h₀ * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul h₀
      simpa using this
    have hsp : ∀ n : ℕ, 0 < h₀ * (1 / ((n : ℝ) + 1)) := fun n => by positivity
    have hsle : ∀ n : ℕ, h₀ * (1 / ((n : ℝ) + 1)) ≤ h₀ := fun n => by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      nlinarith
    have hseq : ∀ n : ℕ, ∃ k ∈ Metric.ball (0 : X) (h₀ * (1 / ((n : ℝ) + 1))),
        ¬ ‖Φ (u₀ 0 + k) - Φ (u₀ 0) - A₀ k‖ ≤ c * ‖k‖ := fun n =>
      (Metric.nhds_basis_ball.frequently_iff.mp hcon) _ (hsp n)
    choose k hk hbad using hseq
    have hkn : ∀ n, ‖k n‖ < h₀ * (1 / ((n : ℝ) + 1)) := fun n => mem_ball_zero_iff.mp (hk n)
    have hkne : ∀ n, k n ≠ 0 := by
      intro n h0
      apply hbad n
      rw [h0]
      simp
    have hkpos : ∀ n, 0 < ‖k n‖ := fun n => norm_pos_iff.mpr (hkne n)
    have hk0 : Tendsto k atTop (𝓝 0) := squeeze_zero_norm (fun n => (hkn n).le) hstep
    have hκ : Tendsto (fun n => u₀ 0 + k n) atTop (𝓝 (u₀ 0)) := by
      have := (tendsto_const_nhds (x := u₀ 0)).add hk0
      simpa using this
    have hκne : ∀ n, u₀ 0 + k n ≠ u₀ 0 := fun n hn => hkne n (by simpa using hn)
    have hκadm : ∀ n, ‖u₀ 0 + k n‖ + ℓ * ρ / a ≤ ρ := fun n => by
      have h1 := norm_add_le (u₀ 0) (k n)
      linarith [hkn n, hsle n, hh₀def]
    obtain ⟨φ, d, σ, hφ, hdir, hquo, wu, ws, hv, hb, h0u, h0s⟩ :=
      hΦ.exists_variation_of_seq hd hDu hDs hL hL1 hL2 o₀ hu₀ hκ hκne hκadm
    have hσ : σ = A₀ d := by
      rw [← h0s, ← h0u]; exact huniq' wu ws hv hb
    have hdir' : Tendsto (fun n => ‖k (φ n)‖⁻¹ • k (φ n)) atTop (𝓝 d) :=
      hdir.congr fun n => by simp only [add_sub_cancel_left]
    have hquo' : Tendsto (fun n => ‖k (φ n)‖⁻¹ • (Φ (u₀ 0 + k (φ n)) - Φ (u₀ 0))) atTop
        (𝓝 σ) := hquo.congr fun n => by simp only [add_sub_cancel_left]
    have hlim : Tendsto (fun n => ‖k (φ n)‖⁻¹ • (Φ (u₀ 0 + k (φ n)) - Φ (u₀ 0))
        - A₀ (‖k (φ n)‖⁻¹ • k (φ n))) atTop (𝓝 (σ - A₀ d)) :=
      hquo'.sub ((A₀.continuous.tendsto d).comp hdir')
    rw [hσ, sub_self] at hlim
    have hlim' := hlim.norm
    rw [norm_zero] at hlim'
    have hge : ∀ n, c ≤ ‖‖k (φ n)‖⁻¹ • (Φ (u₀ 0 + k (φ n)) - Φ (u₀ 0))
        - A₀ (‖k (φ n)‖⁻¹ • k (φ n))‖ := by
      intro n
      have e : ‖k (φ n)‖⁻¹ • (Φ (u₀ 0 + k (φ n)) - Φ (u₀ 0)) - A₀ (‖k (φ n)‖⁻¹ • k (φ n))
          = ‖k (φ n)‖⁻¹ • (Φ (u₀ 0 + k (φ n)) - Φ (u₀ 0) - A₀ (k (φ n))) := by
        rw [map_smul, smul_sub (‖k (φ n)‖⁻¹) (Φ (u₀ 0 + k (φ n)) - Φ (u₀ 0)) (A₀ (k (φ n)))]
      rw [e, norm_smul, norm_inv, norm_norm, le_inv_mul_iff₀ (hkpos (φ n))]
      have h1 := not_le.mp (hbad (φ n))
      linarith
    have := ge_of_tendsto' hlim' hge
    linarith
  exact ⟨A₀, hFD, hnormA, huniq', fun d => ⟨WU d, WS d, hWv d, hWb d, hW0 d, (hA₀ d).symm⟩⟩

/-! ### Statements with the conclusion of the manifold theorem as hypotheses -/

/-- **(F3) Limits of difference quotients of `Φ` are bounded variations.** `Φ` is a function with
the properties that `Perron.exists_unstable_manifold_of_fderiv` provides, `(u₀, s₀)` a backward
orbit in the ball over a point of the open base, and `κ n → u₀ 0`. If the unit directions and the
difference quotients of `Φ` along `κ` converge to `d` and `σ`, then `(d, σ)` is the value at
time `0` of a solution of the linearized equation along `(u₀, s₀)` that is bounded in the past. -/
theorem exists_variation_of_quotients [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (hd : RestData gu gs A D Du Ds a b ℓ ρ)
    (hDu : ContinuousOn Du (Metric.closedBall (0 : X × Y) ρ))
    (hDs : ContinuousOn Ds (Metric.closedBall (0 : X × Y) ρ))
    (hL : 0 < L) (hL1 : ℓ < (b - ℓ) * L) (hL2 : ℓ * L < a - ℓ)
    (hex : ∀ x : X, ‖x‖ + ℓ * ρ / a ≤ ρ → ∃ (u : ℝ → X) (s : ℝ → Y),
      Cone.BackwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u s 0 ∧ u 0 = x ∧ s 0 = Φ x)
    (huniq : ∀ (u : ℝ → X) (s : ℝ → Y),
      Cone.BackwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u s 0 →
      ‖u 0‖ + ℓ * ρ / a ≤ ρ →
      s 0 = Φ (u 0) ∧ (∀ t ≤ 0, ‖s t‖ ≤ L * ‖u t‖) ∧
        ∀ t ≤ 0, ‖u t‖ ≤ ‖u 0‖ * Real.exp ((a - ℓ - ℓ * L) * (t - 0)))
    (hlip : ∀ x x' : X, ‖x‖ + ℓ * ρ / a ≤ ρ → ‖x'‖ + ℓ * ρ / a ≤ ρ →
      ‖Φ x - Φ x'‖ ≤ L * ‖x - x'‖)
    (o₀ : Cone.BackwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u₀ s₀ 0)
    (hu₀ : ‖u₀ 0‖ + ℓ * ρ / a < ρ)
    {κ : ℕ → X} (hκ : Tendsto κ atTop (𝓝 (u₀ 0))) (hκne : ∀ n, κ n ≠ u₀ 0) {d : X} {σ : Y}
    (hdir : Tendsto (fun n => ‖κ n - u₀ 0‖⁻¹ • (κ n - u₀ 0)) atTop (𝓝 d))
    (hquo : Tendsto (fun n => ‖κ n - u₀ 0‖⁻¹ • (Φ (κ n) - Φ (u₀ 0))) atTop (𝓝 σ)) :
    ∃ (wu : ℝ → X) (ws : ℝ → Y), BackwardVariation Du Ds u₀ s₀ wu ws ∧ BoundedPast wu ws ∧
      wu 0 = d ∧ ws 0 = σ :=
  GraphData.exists_variation_of_quotients ⟨hex, fun u s o hu => (huniq u s o hu).1, hlip⟩
    hd hDu hDs hL hL1 hL2 o₀ hu₀ hκ hκne hdir hquo

/-- **(F4) The local unstable manifold is differentiable.** `Φ` is a function with the properties
that `Perron.exists_unstable_manifold_of_fderiv` provides and `(u₀, s₀)` a backward orbit in the
ball over a point of the open base. Then `Φ` has a Fréchet derivative `A₀` at `u₀ 0`, of norm at
most `L`; every solution `(wu, ws)` of the linearized equation along `(u₀, s₀)` that is bounded in
the past satisfies `ws 0 = A₀ (wu 0)`; and over every `d` there is such a solution with
`wu 0 = d`. -/
theorem unstable_manifold_hasFDerivAt [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (hd : RestData gu gs A D Du Ds a b ℓ ρ)
    (hDu : ContinuousOn Du (Metric.closedBall (0 : X × Y) ρ))
    (hDs : ContinuousOn Ds (Metric.closedBall (0 : X × Y) ρ))
    (hL : 0 < L) (hL1 : ℓ < (b - ℓ) * L) (hL2 : ℓ * L < a - ℓ)
    (hex : ∀ x : X, ‖x‖ + ℓ * ρ / a ≤ ρ → ∃ (u : ℝ → X) (s : ℝ → Y),
      Cone.BackwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u s 0 ∧ u 0 = x ∧ s 0 = Φ x)
    (huniq : ∀ (u : ℝ → X) (s : ℝ → Y),
      Cone.BackwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u s 0 →
      ‖u 0‖ + ℓ * ρ / a ≤ ρ →
      s 0 = Φ (u 0) ∧ (∀ t ≤ 0, ‖s t‖ ≤ L * ‖u t‖) ∧
        ∀ t ≤ 0, ‖u t‖ ≤ ‖u 0‖ * Real.exp ((a - ℓ - ℓ * L) * (t - 0)))
    (hlip : ∀ x x' : X, ‖x‖ + ℓ * ρ / a ≤ ρ → ‖x'‖ + ℓ * ρ / a ≤ ρ →
      ‖Φ x - Φ x'‖ ≤ L * ‖x - x'‖)
    (o₀ : Cone.BackwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u₀ s₀ 0)
    (hu₀ : ‖u₀ 0‖ + ℓ * ρ / a < ρ) :
    ∃ A₀ : X →L[ℝ] Y, HasFDerivAt Φ A₀ (u₀ 0) ∧ ‖A₀‖ ≤ L ∧
      (∀ (wu : ℝ → X) (ws : ℝ → Y), BackwardVariation Du Ds u₀ s₀ wu ws → BoundedPast wu ws →
        ws 0 = A₀ (wu 0)) ∧
      ∀ d : X, ∃ (wu : ℝ → X) (ws : ℝ → Y), BackwardVariation Du Ds u₀ s₀ wu ws ∧
        BoundedPast wu ws ∧ wu 0 = d ∧ ws 0 = A₀ d :=
  GraphData.hasFDerivAt ⟨hex, fun u s o hu => (huniq u s o hu).1, hlip⟩
    hd hDu hDs hL hL1 hL2 o₀ hu₀

/-! ### The stable manifold, by reversal of time -/

/-- A solution `(wu, ws)` of the linearized equation along the curve `(u₀, s₀)` for `t ≥ 0`. -/
structure ForwardVariation (Du : X × Y → (X × Y →L[ℝ] X)) (Ds : X × Y → (X × Y →L[ℝ] Y))
    (u₀ : ℝ → X) (s₀ : ℝ → Y) (wu : ℝ → X) (ws : ℝ → Y) : Prop where
  du : ∀ t ≥ 0, HasDerivAt wu (Du (u₀ t, s₀ t) (wu t, ws t)) t
  ds : ∀ t ≥ 0, HasDerivAt ws (Ds (u₀ t, s₀ t) (wu t, ws t)) t

/-- The pair `(wu, ws)` is bounded on `[0, ∞)`. -/
def BoundedFuture (wu : ℝ → X) (ws : ℝ → Y) : Prop :=
  ∃ R : ℝ, ∀ t ≥ 0, ‖wu t‖ ≤ R ∧ ‖ws t‖ ≤ R

omit [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y] in
lemma BoundedFuture.reverse (h : BoundedFuture wu ws) :
    BoundedPast (fun t => ws (-t)) (fun t => wu (-t)) := by
  obtain ⟨R, hR⟩ := h
  exact ⟨R, fun t ht => ⟨(hR (-t) (by linarith)).2, (hR (-t) (by linarith)).1⟩⟩

omit [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y] in
lemma BoundedPast.reverse {p : ℝ → Y} {q : ℝ → X} (h : BoundedPast p q) :
    BoundedFuture (fun t => q (-t)) (fun t => p (-t)) := by
  obtain ⟨R, hR⟩ := h
  exact ⟨R, fun t ht => ⟨(hR (-t) (by linarith)).2, (hR (-t) (by linarith)).1⟩⟩

/-- The derivative of a component of the reversed field `z ↦ -g (z.2, z.1)` on `Y × X`. -/
noncomputable def revD {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (Dg : X × Y → (X × Y →L[ℝ] Z)) (z : Y × X) : Y × X →L[ℝ] Z :=
  -((Dg (z.2, z.1)).comp ((ContinuousLinearMap.snd ℝ Y X).prod (ContinuousLinearMap.fst ℝ Y X)))

lemma continuousOn_revD {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {Dg : X × Y → (X × Y →L[ℝ] Z)} (h : ContinuousOn Dg (Metric.closedBall (0 : X × Y) ρ)) :
    ContinuousOn (revD Dg) (Metric.closedBall (0 : Y × X) ρ) := by
  have hsw : ContinuousOn (fun z : Y × X => ((z.2, z.1) : X × Y))
      (Metric.closedBall (0 : Y × X) ρ) := (continuous_snd.prodMk continuous_fst).continuousOn
  have h1 : ContinuousOn (fun z : Y × X => Dg (z.2, z.1)) (Metric.closedBall (0 : Y × X) ρ) :=
    h.comp hsw (fun z hz => Perron.swap_mem_closedBall.mpr hz)
  show ContinuousOn (fun z : Y × X => -((Dg (z.2, z.1)).comp
    ((ContinuousLinearMap.snd ℝ Y X).prod (ContinuousLinearMap.fst ℝ Y X))))
    (Metric.closedBall (0 : Y × X) ρ)
  exact (h1.clm_comp continuousOn_const).neg

/-- **The hypotheses for the reversed field** `(-gs (s, u), -gu (s, u))` on `Y × X`. -/
theorem RestData.reverse (hd : RestData gu gs A D Du Ds a b ℓ ρ) :
    RestData (fun z : Y × X => -gs (z.2, z.1)) (fun z : Y × X => -gu (z.2, z.1)) (-D) (-A)
      (revD Ds) (revD Du) b a ℓ ρ where
  ha := hd.hb
  hb := hd.ha
  hρ := hd.hρ
  hℓ := hd.hℓ
  hℓa := hd.hℓb
  hℓb := hd.hℓa
  hA := fun y => by
    have := hd.hD y
    simp only [ContinuousLinearMap.neg_apply, inner_neg_right]
    linarith
  hD := fun x => by
    have := hd.hA x
    simp only [ContinuousLinearMap.neg_apply, inner_neg_right]
    linarith
  hgu := fun z hz => by
    have h1 := hd.hgs (z.2, z.1) (Perron.swap_mem_closedBall.mpr hz)
    have hsw : HasFDerivAt (fun z : Y × X => ((z.2, z.1) : X × Y))
        ((ContinuousLinearMap.snd ℝ Y X).prod (ContinuousLinearMap.fst ℝ Y X)) z :=
      ((ContinuousLinearMap.snd ℝ Y X).prod (ContinuousLinearMap.fst ℝ Y X)).hasFDerivAt
    exact (h1.comp z hsw).neg
  hgs := fun z hz => by
    have h1 := hd.hgu (z.2, z.1) (Perron.swap_mem_closedBall.mpr hz)
    have hsw : HasFDerivAt (fun z : Y × X => ((z.2, z.1) : X × Y))
        ((ContinuousLinearMap.snd ℝ Y X).prod (ContinuousLinearMap.fst ℝ Y X)) z :=
      ((ContinuousLinearMap.snd ℝ Y X).prod (ContinuousLinearMap.fst ℝ Y X)).hasFDerivAt
    exact (h1.comp z hsw).neg
  hbu := fun z hz => by
    refine ContinuousLinearMap.opNorm_le_bound _ hd.hℓ (fun ω => ?_)
    have h1 : (revD Ds z - (-D).comp (ContinuousLinearMap.fst ℝ Y X)) ω
        = -((Ds (z.2, z.1) - D.comp (ContinuousLinearMap.snd ℝ X Y)) (ω.2, ω.1)) := by
      show -(Ds (z.2, z.1) (ω.2, ω.1)) - -(D ω.1) = -(Ds (z.2, z.1) (ω.2, ω.1) - D ω.1)
      abel
    have h2 := (Ds (z.2, z.1) - D.comp (ContinuousLinearMap.snd ℝ X Y)).le_opNorm (ω.2, ω.1)
    have h3 : ‖((ω.2, ω.1) : X × Y)‖ = ‖ω‖ := by
      rw [Prod.norm_def, Prod.norm_def, max_comm]
    rw [h3] at h2
    rw [h1, norm_neg]
    exact le_trans h2 (mul_le_mul_of_nonneg_right
      (hd.hbs _ (Perron.swap_mem_closedBall.mpr hz)) (norm_nonneg _))
  hbs := fun z hz => by
    refine ContinuousLinearMap.opNorm_le_bound _ hd.hℓ (fun ω => ?_)
    have h1 : (revD Du z - (-A).comp (ContinuousLinearMap.snd ℝ Y X)) ω
        = -((Du (z.2, z.1) - A.comp (ContinuousLinearMap.fst ℝ X Y)) (ω.2, ω.1)) := by
      show -(Du (z.2, z.1) (ω.2, ω.1)) - -(A ω.2) = -(Du (z.2, z.1) (ω.2, ω.1) - A ω.2)
      abel
    have h2 := (Du (z.2, z.1) - A.comp (ContinuousLinearMap.fst ℝ X Y)).le_opNorm (ω.2, ω.1)
    have h3 : ‖((ω.2, ω.1) : X × Y)‖ = ‖ω‖ := by
      rw [Prod.norm_def, Prod.norm_def, max_comm]
    rw [h3] at h2
    rw [h1, norm_neg]
    exact le_trans h2 (mul_le_mul_of_nonneg_right
      (hd.hbu _ (Perron.swap_mem_closedBall.mpr hz)) (norm_nonneg _))
  h0u := by
    show -gs ((0 : X), (0 : Y)) = 0
    rw [neg_eq_zero]; exact hd.h0s
  h0s := by
    show -gu ((0 : X), (0 : Y)) = 0
    rw [neg_eq_zero]; exact hd.h0u

/-- A forward orbit in the ball, read backward, is a backward orbit of the reversed field. -/
lemma forwardOrbit_reverse {u : ℝ → X} {s : ℝ → Y}
    (o : Cone.ForwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u s 0) :
    Cone.BackwardOrbit (fun z : Y × X => -gs (z.2, z.1)) (fun z : Y × X => -gu (z.2, z.1))
      (Metric.closedBall (0 : Y × X) ρ) (fun t => s (-t)) (fun t => u (-t)) 0 :=
  ⟨fun t ht => Cone.hasDerivAt_comp_neg (o.ds (-t) (by linarith)),
    fun t ht => Cone.hasDerivAt_comp_neg (o.du (-t) (by linarith)),
    fun t ht => Perron.swap_mem_closedBall.mp (o.mem (-t) (by linarith))⟩

/-- The converse. -/
lemma backwardOrbit_reverse {p : ℝ → Y} {q : ℝ → X}
    (o : Cone.BackwardOrbit (fun z : Y × X => -gs (z.2, z.1)) (fun z : Y × X => -gu (z.2, z.1))
      (Metric.closedBall (0 : Y × X) ρ) p q 0) :
    Cone.ForwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) (fun t => q (-t))
      (fun t => p (-t)) 0 := by
  refine ⟨fun t ht => ?_, fun t ht => ?_,
    fun t ht => Perron.swap_mem_closedBall.mpr (o.mem (-t) (by linarith))⟩
  · have h := Cone.hasDerivAt_comp_neg (o.ds (-t) (by linarith))
    simpa using h
  · have h := Cone.hasDerivAt_comp_neg (o.du (-t) (by linarith))
    simpa using h

/-- A forward variation, read backward, is a backward variation for the reversed field. -/
lemma ForwardVariation.reverse (h : ForwardVariation Du Ds u₀ s₀ wu ws) :
    BackwardVariation (revD Ds) (revD Du) (fun t => s₀ (-t)) (fun t => u₀ (-t))
      (fun t => ws (-t)) (fun t => wu (-t)) :=
  ⟨fun t ht => Cone.hasDerivAt_comp_neg (h.ds (-t) (by linarith)),
    fun t ht => Cone.hasDerivAt_comp_neg (h.du (-t) (by linarith))⟩

/-- The converse. -/
lemma BackwardVariation.reverse {p₀ : ℝ → Y} {q₀ : ℝ → X} {p : ℝ → Y} {q : ℝ → X}
    (h : BackwardVariation (revD Ds) (revD Du) p₀ q₀ p q) :
    ForwardVariation Du Ds (fun t => q₀ (-t)) (fun t => p₀ (-t)) (fun t => q (-t))
      (fun t => p (-t)) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have h1 := Cone.hasDerivAt_comp_neg (h.ds (-t) (by linarith))
    have e : -(revD Du (p₀ (-t), q₀ (-t)) (p (-t), q (-t)))
        = Du (q₀ (-t), p₀ (-t)) (q (-t), p (-t)) := by
      show -(-(Du (q₀ (-t), p₀ (-t)) (q (-t), p (-t)))) = Du (q₀ (-t), p₀ (-t)) (q (-t), p (-t))
      rw [neg_neg]
    rw [e] at h1
    exact h1
  · have h1 := Cone.hasDerivAt_comp_neg (h.du (-t) (by linarith))
    have e : -(revD Ds (p₀ (-t), q₀ (-t)) (p (-t), q (-t)))
        = Ds (q₀ (-t), p₀ (-t)) (q (-t), p (-t)) := by
      show -(-(Ds (q₀ (-t), p₀ (-t)) (q (-t), p (-t)))) = Ds (q₀ (-t), p₀ (-t)) (q (-t), p (-t))
      rw [neg_neg]
    rw [e] at h1
    exact h1

/-- **A variation bounded in the future lies in the stable cone.** -/
theorem forward_variation_in_cone (hd : RestData gu gs A D Du Ds a b ℓ ρ) (hL : 0 < L)
    (hL1 : ℓ < (a - ℓ) * L) (hL2 : ℓ * L < b - ℓ)
    (hmem : ∀ t ≥ 0, (u₀ t, s₀ t) ∈ Metric.closedBall (0 : X × Y) ρ)
    (hv : ForwardVariation Du Ds u₀ s₀ wu ws) (hb : BoundedFuture wu ws) :
    ∀ t ≥ 0, ‖wu t‖ ≤ L * ‖ws t‖ := by
  intro t ht
  have h := variation_in_cone hd.reverse hL hL1 hL2 (u₀ := fun t => s₀ (-t))
    (s₀ := fun t => u₀ (-t))
    (fun τ hτ => Perron.swap_mem_closedBall.mp (hmem (-τ) (by linarith))) hv.reverse hb.reverse
    (-t) (by linarith)
  simp only [neg_neg] at h
  exact h

variable {Ψ : Y → X}

/-- The stable manifold `u = Ψ s` is the unstable manifold of the reversed field. -/
lemma graphData_reverse
    (hex : ∀ y : Y, ‖y‖ + ℓ * ρ / b ≤ ρ → ∃ (u : ℝ → X) (s : ℝ → Y),
      Cone.ForwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u s 0 ∧ s 0 = y ∧ u 0 = Ψ y)
    (huniq : ∀ (u : ℝ → X) (s : ℝ → Y),
      Cone.ForwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u s 0 →
      ‖s 0‖ + ℓ * ρ / b ≤ ρ →
      u 0 = Ψ (s 0) ∧ (∀ t ≥ 0, ‖u t‖ ≤ L * ‖s t‖) ∧
        ∀ t ≥ 0, ‖s t‖ ≤ ‖s 0‖ * Real.exp (-(b - ℓ - ℓ * L) * t))
    (hlip : ∀ y y' : Y, ‖y‖ + ℓ * ρ / b ≤ ρ → ‖y'‖ + ℓ * ρ / b ≤ ρ →
      ‖Ψ y - Ψ y'‖ ≤ L * ‖y - y'‖) :
    GraphData (fun z : Y × X => -gs (z.2, z.1)) (fun z : Y × X => -gu (z.2, z.1)) b ℓ ρ L Ψ := by
  refine ⟨fun y hy => ?_, fun p q o hp => ?_, hlip⟩
  · obtain ⟨u, s, o, hs, hu⟩ := hex y hy
    refine ⟨fun t => s (-t), fun t => u (-t), forwardOrbit_reverse o, ?_, ?_⟩
    · show s (-0) = y
      rw [neg_zero]; exact hs
    · show u (-0) = Ψ y
      rw [neg_zero]; exact hu
  · have hp' : ‖(fun t => p (-t)) 0‖ + ℓ * ρ / b ≤ ρ := by
      show ‖p (-0)‖ + ℓ * ρ / b ≤ ρ
      rw [neg_zero]; exact hp
    have h : q (-0) = Ψ (p (-0)) :=
      (huniq (fun t => q (-t)) (fun t => p (-t)) (backwardOrbit_reverse o) hp').1
    rwa [neg_zero] at h

/-- **Limits of difference quotients of `Ψ` are variations bounded in the future.** The
analogue of `exists_variation_of_quotients` for the stable manifold `u = Ψ s`, with the
conclusion of `Perron.exists_stable_manifold_of_fderiv` as hypotheses. -/
theorem exists_forward_variation_of_quotients [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (hd : RestData gu gs A D Du Ds a b ℓ ρ)
    (hDu : ContinuousOn Du (Metric.closedBall (0 : X × Y) ρ))
    (hDs : ContinuousOn Ds (Metric.closedBall (0 : X × Y) ρ))
    (hL : 0 < L) (hL1 : ℓ < (a - ℓ) * L) (hL2 : ℓ * L < b - ℓ)
    (hex : ∀ y : Y, ‖y‖ + ℓ * ρ / b ≤ ρ → ∃ (u : ℝ → X) (s : ℝ → Y),
      Cone.ForwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u s 0 ∧ s 0 = y ∧ u 0 = Ψ y)
    (huniq : ∀ (u : ℝ → X) (s : ℝ → Y),
      Cone.ForwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u s 0 →
      ‖s 0‖ + ℓ * ρ / b ≤ ρ →
      u 0 = Ψ (s 0) ∧ (∀ t ≥ 0, ‖u t‖ ≤ L * ‖s t‖) ∧
        ∀ t ≥ 0, ‖s t‖ ≤ ‖s 0‖ * Real.exp (-(b - ℓ - ℓ * L) * t))
    (hlip : ∀ y y' : Y, ‖y‖ + ℓ * ρ / b ≤ ρ → ‖y'‖ + ℓ * ρ / b ≤ ρ →
      ‖Ψ y - Ψ y'‖ ≤ L * ‖y - y'‖)
    (o₀ : Cone.ForwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u₀ s₀ 0)
    (hs₀ : ‖s₀ 0‖ + ℓ * ρ / b < ρ)
    {κ : ℕ → Y} (hκ : Tendsto κ atTop (𝓝 (s₀ 0))) (hκne : ∀ n, κ n ≠ s₀ 0) {d : Y} {σ : X}
    (hdir : Tendsto (fun n => ‖κ n - s₀ 0‖⁻¹ • (κ n - s₀ 0)) atTop (𝓝 d))
    (hquo : Tendsto (fun n => ‖κ n - s₀ 0‖⁻¹ • (Ψ (κ n) - Ψ (s₀ 0))) atTop (𝓝 σ)) :
    ∃ (wu : ℝ → X) (ws : ℝ → Y), ForwardVariation Du Ds u₀ s₀ wu ws ∧ BoundedFuture wu ws ∧
      ws 0 = d ∧ wu 0 = σ := by
  have hΨ := graphData_reverse hex huniq hlip
  have hs₀' : ‖(fun t => s₀ (-t)) 0‖ + ℓ * ρ / b < ρ := by
    show ‖s₀ (-0)‖ + ℓ * ρ / b < ρ
    rw [neg_zero]; exact hs₀
  obtain ⟨p, q, hv, hb, hp0, hq0⟩ := hΨ.exists_variation_of_quotients hd.reverse
    (continuousOn_revD hDs) (continuousOn_revD hDu) hL hL1 hL2 (forwardOrbit_reverse o₀) hs₀'
    (κ := κ) (d := d) (σ := σ) (by simpa only [neg_zero] using hκ)
    (fun n => by simpa only [neg_zero] using hκne n) (by simpa only [neg_zero] using hdir)
    (by simpa only [neg_zero] using hquo)
  have hv' := hv.reverse
  simp only [neg_neg] at hv'
  refine ⟨fun t => q (-t), fun t => p (-t), hv', hb.reverse, ?_, ?_⟩
  · show p (-0) = d
    rw [neg_zero]; exact hp0
  · show q (-0) = σ
    rw [neg_zero]; exact hq0

/-- **(F5) The local stable manifold is differentiable.** `Ψ` is a function with the properties
that `Perron.exists_stable_manifold_of_fderiv` provides and `(u₀, s₀)` a forward orbit in the ball
over a point of the open base. Then `Ψ` has a Fréchet derivative `A₀` at `s₀ 0`, of norm at most
`L`; every solution `(wu, ws)` of the linearized equation along `(u₀, s₀)` that is bounded in the
future satisfies `wu 0 = A₀ (ws 0)`; and over every `d` there is such a solution with
`ws 0 = d`. -/
theorem stable_manifold_hasFDerivAt [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (hd : RestData gu gs A D Du Ds a b ℓ ρ)
    (hDu : ContinuousOn Du (Metric.closedBall (0 : X × Y) ρ))
    (hDs : ContinuousOn Ds (Metric.closedBall (0 : X × Y) ρ))
    (hL : 0 < L) (hL1 : ℓ < (a - ℓ) * L) (hL2 : ℓ * L < b - ℓ)
    (hex : ∀ y : Y, ‖y‖ + ℓ * ρ / b ≤ ρ → ∃ (u : ℝ → X) (s : ℝ → Y),
      Cone.ForwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u s 0 ∧ s 0 = y ∧ u 0 = Ψ y)
    (huniq : ∀ (u : ℝ → X) (s : ℝ → Y),
      Cone.ForwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u s 0 →
      ‖s 0‖ + ℓ * ρ / b ≤ ρ →
      u 0 = Ψ (s 0) ∧ (∀ t ≥ 0, ‖u t‖ ≤ L * ‖s t‖) ∧
        ∀ t ≥ 0, ‖s t‖ ≤ ‖s 0‖ * Real.exp (-(b - ℓ - ℓ * L) * t))
    (hlip : ∀ y y' : Y, ‖y‖ + ℓ * ρ / b ≤ ρ → ‖y'‖ + ℓ * ρ / b ≤ ρ →
      ‖Ψ y - Ψ y'‖ ≤ L * ‖y - y'‖)
    (o₀ : Cone.ForwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u₀ s₀ 0)
    (hs₀ : ‖s₀ 0‖ + ℓ * ρ / b < ρ) :
    ∃ A₀ : Y →L[ℝ] X, HasFDerivAt Ψ A₀ (s₀ 0) ∧ ‖A₀‖ ≤ L ∧
      (∀ (wu : ℝ → X) (ws : ℝ → Y), ForwardVariation Du Ds u₀ s₀ wu ws → BoundedFuture wu ws →
        wu 0 = A₀ (ws 0)) ∧
      ∀ d : Y, ∃ (wu : ℝ → X) (ws : ℝ → Y), ForwardVariation Du Ds u₀ s₀ wu ws ∧
        BoundedFuture wu ws ∧ ws 0 = d ∧ wu 0 = A₀ d := by
  have hΨ := graphData_reverse hex huniq hlip
  have hs₀' : ‖(fun t => s₀ (-t)) 0‖ + ℓ * ρ / b < ρ := by
    show ‖s₀ (-0)‖ + ℓ * ρ / b < ρ
    rw [neg_zero]; exact hs₀
  obtain ⟨A₀, hFD, hnorm, huq, hexv⟩ := hΨ.hasFDerivAt hd.reverse (continuousOn_revD hDs)
    (continuousOn_revD hDu) hL hL1 hL2 (forwardOrbit_reverse o₀) hs₀'
  have hFD' : HasFDerivAt Ψ A₀ (s₀ (-0)) := hFD
  rw [neg_zero] at hFD'
  refine ⟨A₀, hFD', hnorm, fun wu ws hv hb => ?_, fun d => ?_⟩
  · have h : wu (-0) = A₀ (ws (-0)) := huq _ _ hv.reverse hb.reverse
    rwa [neg_zero] at h
  · obtain ⟨p, q, hv, hb, hp0, hq0⟩ := hexv d
    have hv' := hv.reverse
    simp only [neg_neg] at hv'
    refine ⟨fun t => q (-t), fun t => p (-t), hv', hb.reverse, ?_, ?_⟩
    · show p (-0) = d
      rw [neg_zero]; exact hp0
    · show q (-0) = A₀ d
      rw [neg_zero]; exact hq0

end CollinearScattering
