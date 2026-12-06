import CollinearScattering.ConnectingData

/-!
# The local stable and unstable manifolds are `C¹` graphs

`ManifoldDerivative.lean` proves that the graph `s = Φ u` of the local unstable manifold is
differentiable at every point of the open base (`GraphData.hasFDerivAt`, F4), with the derivative
read off from the variations bounded in the past. Here the derivative is shown to be strict at
every such point, and hence continuous: the graph is `C¹` on the open base. The stable graph
follows by reversal of time, and both are stated for the boxes of `ConnectingData`.

The argument is the two-point version of (F3): if `κ₁ n`, `κ₂ n` both tend to `u₀ 0`, and the
unit directions `(κ₂ n - κ₁ n) / |κ₂ n - κ₁ n|` and the difference quotients of `Φ` along them
converge to `d` and `σ`, then `(d, σ)` is the value at time `0` of a variation bounded in the
past along the orbit through `u₀ 0`. The scaled difference of the two backward orbits solves the
linearized equation along the first orbit up to the defect of linearity; replacing the
coefficient along the first orbit by the coefficient along the base orbit costs a term bounded by
the modulus of continuity of the coefficient, since the first orbit stays uniformly close to the
base orbit in the past. Strictness follows by compactness and the uniqueness part of (F4), and
continuity of the derivative from strictness at every point of an open set.

* `approx_opNorm_le`: an approximation by `B` with error `(c + κ ‖y - x‖) ‖y - x‖` near `x`
  gives `‖f' x - B‖ ≤ c`.
* `exists_variation_of_two_quotients`: the two-point (F3).
* `graph_hasStrictFDerivAt`: the derivative of (F4) is strict.
* `graph_contDiffOn`: on the open base, `Φ` is strictly differentiable with derivative of norm at
  most `L`, the derivative is continuous, and `Φ` is `C¹`.
* `stable_graph_contDiffOn`: the same for the stable graph `u = Ψ s`.
* `box_unstable_contDiffOn`, `box_stable_contDiffOn`: the two graphs of a `ConnectingData.Box`.
-/

open Set Filter Topology Metric Asymptotics

namespace CollinearScattering.GraphC1

open CollinearScattering

section Approx

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- If `f` has derivative `A` at `x` and `B` approximates the increments of `f` near `x` with
error at most `(c + κ ‖y - x‖) ‖y - x‖`, then `‖A - B‖ ≤ c`. -/
theorem approx_opNorm_le {f : E → E'} {A B : E →L[ℝ] E'} {x : E} {c κ η : ℝ}
    (hc : 0 ≤ c) (hη : 0 < η) (hf : HasFDerivAt f A x)
    (hB : ∀ y ∈ ball x η, ‖f y - f x - B (y - x)‖ ≤ (c + κ * ‖y - x‖) * ‖y - x‖) :
    ‖A - B‖ ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf).def (half_pos hε)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp h1
  have hr0 : 0 < min δ (min η (ε / 2 / (|κ| + 1))) := lt_min hδ (lt_min hη (by positivity))
  refine ContinuousLinearMap.opNorm_le_of_ball hr0 (by positivity) fun h hh => ?_
  rw [mem_ball_zero_iff] at hh
  have hA : ‖f (x + h) - f x - A h‖ ≤ ε / 2 * ‖h‖ :=
    @hδ' h (by rw [dist_zero_right]; exact hh.trans_le (min_le_left _ _))
  have hy : x + h ∈ ball x η := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hh.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hB' := hB _ hy
  rw [add_sub_cancel_left] at hB'
  have h3 : ‖h‖ ≤ ε / 2 / (|κ| + 1) := hh.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h4 : |κ| * ‖h‖ ≤ ε / 2 := by
    calc |κ| * ‖h‖ ≤ (|κ| + 1) * ‖h‖ := by nlinarith [norm_nonneg h]
      _ ≤ (|κ| + 1) * (ε / 2 / (|κ| + 1)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ε / 2 := by field_simp
  have hκ : κ * ‖h‖ ≤ ε / 2 := by nlinarith [le_abs_self κ, norm_nonneg h]
  calc ‖(A - B) h‖ = ‖(f (x + h) - f x - B h) - (f (x + h) - f x - A h)‖ := by
        rw [ContinuousLinearMap.sub_apply]; congr 1; abel
    _ ≤ ‖f (x + h) - f x - B h‖ + ‖f (x + h) - f x - A h‖ := norm_sub_le _ _
    _ ≤ (c + κ * ‖h‖) * ‖h‖ + ε / 2 * ‖h‖ := add_le_add hB' hA
    _ ≤ (c + ε) * ‖h‖ := by nlinarith [norm_nonneg h]

end Approx

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {gu : X × Y → X} {gs : X × Y → Y} {A : X →L[ℝ] X} {D : Y →L[ℝ] Y}
  {Du : X × Y → (X × Y →L[ℝ] X)} {Ds : X × Y → (X × Y →L[ℝ] Y)} {a b ℓ ρ L : ℝ}
  {u₀ : ℝ → X} {s₀ : ℝ → Y} {Φ : X → Y}

/-- **Two-point (F3).** If `κ₁ n` and `κ₂ n` are admissible, tend to `u₀ 0`, and the unit
directions of `κ₂ n - κ₁ n` and the difference quotients of `Φ` along them converge to `d` and
`σ`, then `(d, σ)` is the value at time `0` of a variation along `(u₀, s₀)` bounded in the
past. -/
theorem exists_variation_of_two_quotients [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (hΦ : GraphData gu gs a ℓ ρ L Φ) (hd : RestData gu gs A D Du Ds a b ℓ ρ)
    (hDu : ContinuousOn Du (closedBall (0 : X × Y) ρ))
    (hDs : ContinuousOn Ds (closedBall (0 : X × Y) ρ))
    (hL : 0 < L) (hL1 : ℓ < (b - ℓ) * L) (hL2 : ℓ * L < a - ℓ)
    (o₀ : Cone.BackwardOrbit gu gs (closedBall (0 : X × Y) ρ) u₀ s₀ 0)
    {κ₁ κ₂ : ℕ → X} (hκ₁ : Tendsto κ₁ atTop (𝓝 (u₀ 0))) (hκ₂ : Tendsto κ₂ atTop (𝓝 (u₀ 0)))
    (hadm₁ : ∀ n, ‖κ₁ n‖ + ℓ * ρ / a ≤ ρ) (hadm₂ : ∀ n, ‖κ₂ n‖ + ℓ * ρ / a ≤ ρ)
    (hne : ∀ n, κ₂ n ≠ κ₁ n) {d : X} {σ : Y}
    (hdir : Tendsto (fun n => ‖κ₂ n - κ₁ n‖⁻¹ • (κ₂ n - κ₁ n)) atTop (𝓝 d))
    (hquo : Tendsto (fun n => ‖κ₂ n - κ₁ n‖⁻¹ • (Φ (κ₂ n) - Φ (κ₁ n))) atTop (𝓝 σ)) :
    ∃ (wu : ℝ → X) (ws : ℝ → Y), BackwardVariation Du Ds u₀ s₀ wu ws ∧ BoundedPast wu ws ∧
      wu 0 = d ∧ ws 0 = σ := by
  have hpos : ∀ n, 0 < ‖κ₂ n - κ₁ n‖ := fun n => norm_pos_iff.mpr (sub_ne_zero.mpr (hne n))
  have hstep₁ : Tendsto (fun n => ‖κ₁ n - u₀ 0‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hκ₁
  have hstep : Tendsto (fun n => ‖κ₂ n - κ₁ n‖) atTop (𝓝 0) := by
    have h := (hκ₂.sub hκ₁).norm
    simpa using h
  have hinit : Tendsto (fun n => ((‖κ₂ n - κ₁ n‖⁻¹ • (κ₂ n - κ₁ n),
      ‖κ₂ n - κ₁ n‖⁻¹ • (Φ (κ₂ n) - Φ (κ₁ n))) : X × Y)) atTop (𝓝 (d, σ)) :=
    hdir.prodMk_nhds hquo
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
      ∈ closedBall (0 : X × Y) ρ := fun t => o₀.mem _ (min_le_right _ _)
  have hMc : Continuous fun t : ℝ => linCoeff Du Ds (u₀ (min t 0), s₀ (min t 0)) :=
    (continuousOn_linCoeff hDu hDs).comp_continuous hzc hzm
  have hMK : ∀ t : ℝ, ‖linCoeff Du Ds (u₀ (min t 0), s₀ (min t 0))‖ ≤ K := fun t => by
    rw [hKdef]; exact hd.norm_linCoeff_le (hzm t)
  obtain ⟨w, hw0, hw⟩ := exists_global_linear_solution hMc hK hMK ((d, σ) : X × Y)
  have hw' : ∀ t ≤ 0, HasDerivAt w (linCoeff Du Ds (u₀ t, s₀ t) (w t)) t := fun t ht => by
    have h := hw t
    simp only [min_eq_left ht] at h
    exact h
  have huc : UniformContinuousOn (linCoeff Du Ds) (closedBall (0 : X × Y) ρ) :=
    (isCompact_closedBall (0 : X × Y) ρ).uniformContinuousOn_of_continuous
      (continuousOn_linCoeff hDu hDs)
  -- the solution is bounded in the past
  have hbound : ∀ t ≤ 0, ‖w t‖ ≤ (1 + L) + 1 := by
    intro t ht
    obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = Real.exp (K * (-t)) * (1 + 1 / K) := ⟨_, rfl⟩
    have hC : 0 < C := by rw [hCdef]; positivity
    obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = 1 / C := ⟨_, rfl⟩
    have hη : 0 < η := by rw [hηdef]; positivity
    have hηC : η * C = 1 := by rw [hηdef]; field_simp
    have hL1' : 0 < 1 + L := by linarith
    obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = η / (2 * (1 + L)) := ⟨_, rfl⟩
    have hε : 0 < ε := by rw [hεdef]; positivity
    have hεη : ε * (1 + L) + ε * (1 + L) = η := by rw [hεdef]; field_simp; ring
    obtain ⟨δu, hδu, hdefu⟩ := exists_uniform_defect hd.hgu hDu hε
    obtain ⟨δs, hδs, hdefs⟩ := exists_uniform_defect hd.hgs hDs hε
    obtain ⟨δc, hδc, hδcε⟩ := (Metric.uniformContinuousOn_iff_le (f := linCoeff Du Ds)
      (s := closedBall (0 : X × Y) ρ)).mp huc ε hε
    have hsmall : ∀ᶠ n in atTop, (1 + L) * ‖κ₂ n - κ₁ n‖ ≤ min δu δs := by
      have hpos' : 0 < min δu δs / (1 + L) := div_pos (lt_min hδu hδs) hL1'
      refine (hstep.eventually (gt_mem_nhds hpos')).mono fun n hn => ?_
      have := (lt_div_iff₀ hL1').mp hn
      linarith
    have hsmall₁ : ∀ᶠ n in atTop, (1 + L) * ‖κ₁ n - u₀ 0‖ ≤ δc := by
      have hpos' : 0 < δc / (1 + L) := div_pos hδc hL1'
      refine (hstep₁.eventually (gt_mem_nhds hpos')).mono fun n hn => ?_
      have := (lt_div_iff₀ hL1').mp hn
      linarith
    have hclose : ∀ᶠ n in atTop, dist ((‖κ₂ n - κ₁ n‖⁻¹ • (κ₂ n - κ₁ n),
        ‖κ₂ n - κ₁ n‖⁻¹ • (Φ (κ₂ n) - Φ (κ₁ n))) : X × Y) (d, σ) < η :=
      Metric.tendsto_nhds.mp hinit η hη
    obtain ⟨n, hn_small, hn_small₁, hn_close⟩ := (hsmall.and (hsmall₁.and hclose)).exists
    obtain ⟨u1, s1, orb1, hu10, hs10⟩ := hΦ.ex (κ₁ n) (hadm₁ n)
    obtain ⟨u2, s2, orb2, hu20, hs20⟩ := hΦ.ex (κ₂ n) (hadm₂ n)
    have hdiff := backward_orbits_diff_restData hd hL hL1 hL2 orb2 orb1
    have hdiff₁ := backward_orbits_diff_restData hd hL hL1 hL2 orb1 o₀
    obtain ⟨h, hhdef⟩ : ∃ h : ℝ, h = ‖κ₂ n - κ₁ n‖ := ⟨_, rfl⟩
    have hh : 0 < h := by rw [hhdef]; exact hpos n
    rw [← hhdef] at hn_small hn_close
    have hΔ : ∀ τ ≤ 0, ‖((u2 τ, s2 τ) : X × Y) - (u1 τ, s1 τ)‖ ≤ (1 + L) * h := by
      intro τ hτ
      obtain ⟨h1, h2⟩ := hdiff τ hτ
      have hexp : Real.exp ((a - ℓ - ℓ * L) * τ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith) hτ)
      have h3 : ‖u2 τ - u1 τ‖ ≤ h := by
        rw [hu20, hu10, ← hhdef] at h2
        calc ‖u2 τ - u1 τ‖ ≤ h * Real.exp ((a - ℓ - ℓ * L) * τ) := h2
          _ ≤ h * 1 := mul_le_mul_of_nonneg_left hexp hh.le
          _ = h := mul_one h
      have h4 : ‖s2 τ - s1 τ‖ ≤ L * h := le_trans h1 (mul_le_mul_of_nonneg_left h3 hL.le)
      have hLh : 0 ≤ L * h := (mul_pos hL hh).le
      rw [Prod.mk_sub_mk, Prod.norm_def]
      show max ‖u2 τ - u1 τ‖ ‖s2 τ - s1 τ‖ ≤ (1 + L) * h
      exact max_le (by linarith) (by linarith)
    have hΔ₁ : ∀ τ ≤ 0, ‖((u1 τ, s1 τ) : X × Y) - (u₀ τ, s₀ τ)‖ ≤ (1 + L) * ‖κ₁ n - u₀ 0‖ := by
      intro τ hτ
      obtain ⟨h1, h2⟩ := hdiff₁ τ hτ
      have hexp : Real.exp ((a - ℓ - ℓ * L) * τ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith) hτ)
      have hk0 : 0 ≤ ‖κ₁ n - u₀ 0‖ := norm_nonneg _
      have h3 : ‖u1 τ - u₀ τ‖ ≤ ‖κ₁ n - u₀ 0‖ := by
        rw [hu10] at h2
        calc ‖u1 τ - u₀ τ‖ ≤ ‖κ₁ n - u₀ 0‖ * Real.exp ((a - ℓ - ℓ * L) * τ) := h2
          _ ≤ ‖κ₁ n - u₀ 0‖ * 1 := mul_le_mul_of_nonneg_left hexp hk0
          _ = ‖κ₁ n - u₀ 0‖ := mul_one _
      have h4 : ‖s1 τ - s₀ τ‖ ≤ L * ‖κ₁ n - u₀ 0‖ :=
        le_trans h1 (mul_le_mul_of_nonneg_left h3 hL.le)
      have hLh : 0 ≤ L * ‖κ₁ n - u₀ 0‖ := mul_nonneg hL.le hk0
      rw [Prod.mk_sub_mk, Prod.norm_def]
      show max ‖u1 τ - u₀ τ‖ ‖s1 τ - s₀ τ‖ ≤ (1 + L) * ‖κ₁ n - u₀ 0‖
      exact max_le (by linarith) (by linarith)
    have hMt : ∀ τ ∈ Icc t 0, ‖linCoeff Du Ds (u₀ τ, s₀ τ)‖ ≤ K := fun τ hτ => by
      rw [hKdef]; exact hd.norm_linCoeff_le (o₀.mem τ hτ.2)
    have hvb : ∀ τ ≤ 0, ‖h⁻¹ • (((u2 τ, s2 τ) : X × Y) - (u1 τ, s1 τ))‖ ≤ 1 + L := by
      intro τ hτ
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hh.le]
      calc h⁻¹ * ‖((u2 τ, s2 τ) : X × Y) - (u1 τ, s1 τ)‖
          ≤ h⁻¹ * ((1 + L) * h) :=
            mul_le_mul_of_nonneg_left (hΔ τ hτ) (inv_nonneg.mpr hh.le)
        _ = 1 + L := by
            rw [show h⁻¹ * ((1 + L) * h) = (1 + L) * (h⁻¹ * h) by ring,
              inv_mul_cancel₀ hh.ne', mul_one]
    have hr : ∀ τ ∈ Icc t 0,
        ‖h⁻¹ • defect gu gs Du Ds (u1 τ, s1 τ) (u2 τ, s2 τ)
          + (linCoeff Du Ds (u1 τ, s1 τ) - linCoeff Du Ds (u₀ τ, s₀ τ))
            (h⁻¹ • (((u2 τ, s2 τ) : X × Y) - (u1 τ, s1 τ)))‖ ≤ η := by
      intro τ hτ
      have hΔτ := hΔ τ hτ.2
      have hle : ‖((u2 τ, s2 τ) : X × Y) - (u1 τ, s1 τ)‖ ≤ min δu δs := le_trans hΔτ hn_small
      have hdf : ‖defect gu gs Du Ds (u1 τ, s1 τ) (u2 τ, s2 τ)‖
          ≤ ε * ‖((u2 τ, s2 τ) : X × Y) - (u1 τ, s1 τ)‖ := by
        rw [defect, Prod.norm_def]
        exact max_le
          (hdefu _ (orb1.mem τ hτ.2) _ (orb2.mem τ hτ.2) (le_trans hle (min_le_left _ _)))
          (hdefs _ (orb1.mem τ hτ.2) _ (orb2.mem τ hτ.2) (le_trans hle (min_le_right _ _)))
      have h1 : ‖h⁻¹ • defect gu gs Du Ds (u1 τ, s1 τ) (u2 τ, s2 τ)‖ ≤ ε * (1 + L) := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hh.le]
        calc h⁻¹ * ‖defect gu gs Du Ds (u1 τ, s1 τ) (u2 τ, s2 τ)‖
            ≤ h⁻¹ * (ε * ((1 + L) * h)) :=
              mul_le_mul_of_nonneg_left
                (le_trans hdf (mul_le_mul_of_nonneg_left hΔτ hε.le)) (inv_nonneg.mpr hh.le)
          _ = ε * (1 + L) := by
              rw [show h⁻¹ * (ε * ((1 + L) * h)) = ε * (1 + L) * (h⁻¹ * h) by ring,
                inv_mul_cancel₀ hh.ne', mul_one]
      have hc : ‖linCoeff Du Ds (u1 τ, s1 τ) - linCoeff Du Ds (u₀ τ, s₀ τ)‖ ≤ ε := by
        have := hδcε _ (orb1.mem τ hτ.2) _ (o₀.mem τ hτ.2)
          (by rw [dist_eq_norm]; exact (hΔ₁ τ hτ.2).trans hn_small₁)
        exact le_trans (le_of_eq (dist_eq_norm (linCoeff Du Ds (u1 τ, s1 τ))
          (linCoeff Du Ds (u₀ τ, s₀ τ))).symm) this
      have h2 : ‖(linCoeff Du Ds (u1 τ, s1 τ) - linCoeff Du Ds (u₀ τ, s₀ τ))
          (h⁻¹ • (((u2 τ, s2 τ) : X × Y) - (u1 τ, s1 τ)))‖ ≤ ε * (1 + L) :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hc (hvb τ hτ.2) (norm_nonneg _) hε.le)
      calc _ ≤ _ + _ := norm_add_le _ _
        _ ≤ ε * (1 + L) + ε * (1 + L) := add_le_add h1 h2
        _ = η := hεη
    have h0 : ‖h⁻¹ • (((u2 0, s2 0) : X × Y) - (u1 0, s1 0)) - w 0‖ ≤ η := by
      have e : h⁻¹ • (((u2 0, s2 0) : X × Y) - (u1 0, s1 0))
          = (h⁻¹ • (κ₂ n - κ₁ n), h⁻¹ • (Φ (κ₂ n) - Φ (κ₁ n))) := by
        rw [hu20, hs20, hu10, hs10, Prod.mk_sub_mk, Prod.smul_mk]
      rw [e, hw0, ← dist_eq_norm]
      exact hn_close.le
    have hcmp := linear_compare_backward (M := fun τ => linCoeff Du Ds (u₀ τ, s₀ τ))
      (v := fun τ => h⁻¹ • (((u2 τ, s2 τ) : X × Y) - (u1 τ, s1 τ))) (w := w)
      (r := fun τ => h⁻¹ • defect gu gs Du Ds (u1 τ, s1 τ) (u2 τ, s2 τ)
        + (linCoeff Du Ds (u1 τ, s1 τ) - linCoeff Du Ds (u₀ τ, s₀ τ))
          (h⁻¹ • (((u2 τ, s2 τ) : X × Y) - (u1 τ, s1 τ))))
      hK hη.le hMt (fun τ hτ => hw' τ hτ.2)
      (fun τ hτ => (hasDerivAt_scaled_diff (Du := Du) (Ds := Ds) (u₀ := u1) (s₀ := s1) h⁻¹
        (orb2.du τ hτ.2) (orb2.ds τ hτ.2) (orb1.du τ hτ.2) (orb1.ds τ hτ.2)).congr_deriv
        (by simp only [ContinuousLinearMap.sub_apply]; abel))
      hr h0 t ⟨le_rfl, ht⟩
    have hcmp' : ‖h⁻¹ • (((u2 t, s2 t) : X × Y) - (u1 t, s1 t)) - w t‖ ≤ 1 := by
      have h5 : ‖h⁻¹ • (((u2 t, s2 t) : X × Y) - (u1 t, s1 t)) - w t‖
          ≤ η * (Real.exp (K * (-t)) * (1 + 1 / K)) := hcmp
      rw [← hCdef, hηC] at h5
      exact h5
    calc ‖w t‖ = ‖h⁻¹ • (((u2 t, s2 t) : X × Y) - (u1 t, s1 t))
          - (h⁻¹ • (((u2 t, s2 t) : X × Y) - (u1 t, s1 t)) - w t)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖h⁻¹ • (((u2 t, s2 t) : X × Y) - (u1 t, s1 t))‖
          + ‖h⁻¹ • (((u2 t, s2 t) : X × Y) - (u1 t, s1 t)) - w t‖ := norm_sub_le _ _
      _ ≤ (1 + L) + 1 := add_le_add (hvb t ht) hcmp'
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

/-- **The derivative of the unstable graph is strict** at every point of the open base. -/
theorem graph_hasStrictFDerivAt [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (hΦ : GraphData gu gs a ℓ ρ L Φ) (hd : RestData gu gs A D Du Ds a b ℓ ρ)
    (hDu : ContinuousOn Du (closedBall (0 : X × Y) ρ))
    (hDs : ContinuousOn Ds (closedBall (0 : X × Y) ρ))
    (hL : 0 < L) (hL1 : ℓ < (b - ℓ) * L) (hL2 : ℓ * L < a - ℓ)
    (o₀ : Cone.BackwardOrbit gu gs (closedBall (0 : X × Y) ρ) u₀ s₀ 0)
    (hu₀ : ‖u₀ 0‖ + ℓ * ρ / a < ρ) :
    ∃ A₀ : X →L[ℝ] Y, HasStrictFDerivAt Φ A₀ (u₀ 0) ∧ ‖A₀‖ ≤ L ∧
      ∀ (wu : ℝ → X) (ws : ℝ → Y), BackwardVariation Du Ds u₀ s₀ wu ws → BoundedPast wu ws →
        ws 0 = A₀ (wu 0) := by
  obtain ⟨A₀, -, hnorm, hchar, -⟩ := hΦ.hasFDerivAt hd hDu hDs hL hL1 hL2 o₀ hu₀
  refine ⟨A₀, ?_, hnorm, hchar⟩
  refine HasStrictFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.mpr fun ε hε => ?_)
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨r0, hr0def⟩ : ∃ r0 : ℝ, r0 = ρ - ℓ * ρ / a - ‖u₀ 0‖ := ⟨_, rfl⟩
  have hr0 : 0 < r0 := by rw [hr0def]; linarith
  have hseq : ∀ n : ℕ, ∃ p : X × X, dist p (u₀ 0, u₀ 0) < min r0 (1 / ((n : ℝ) + 1)) ∧
      ¬ ‖Φ p.1 - Φ p.2 - A₀ (p.1 - p.2)‖ ≤ ε * ‖p.1 - p.2‖ := fun n =>
    (hcon.and_eventually (ball_mem_nhds (u₀ 0, u₀ 0) (lt_min hr0 (by positivity)))).exists.imp
      fun p hp => ⟨hp.2, hp.1⟩
  choose P hPd hPn using hseq
  have hadm : ∀ y : X, dist y (u₀ 0) < r0 → ‖y‖ + ℓ * ρ / a ≤ ρ := fun y hy => by
    have := norm_le_insert' y (u₀ 0)
    rw [dist_eq_norm] at hy
    linarith
  have hd1 : ∀ n, dist (P n).1 (u₀ 0) < min r0 (1 / ((n : ℝ) + 1)) := fun n =>
    lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_left _ _) (hPd n)
  have hd2 : ∀ n, dist (P n).2 (u₀ 0) < min r0 (1 / ((n : ℝ) + 1)) := fun n =>
    lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_right _ _) (hPd n)
  have hadm1 : ∀ n, ‖(P n).1‖ + ℓ * ρ / a ≤ ρ := fun n =>
    hadm _ ((hd1 n).trans_le (min_le_left _ _))
  have hadm2 : ∀ n, ‖(P n).2‖ + ℓ * ρ / a ≤ ρ := fun n =>
    hadm _ ((hd2 n).trans_le (min_le_left _ _))
  have hT1 : Tendsto (fun n => (P n).1) atTop (𝓝 (u₀ 0)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun n => dist_nonneg)
      (fun n => ((hd1 n).trans_le (min_le_right _ _)).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hT2 : Tendsto (fun n => (P n).2) atTop (𝓝 (u₀ 0)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun n => dist_nonneg)
      (fun n => ((hd2 n).trans_le (min_le_right _ _)).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hne : ∀ n, (P n).1 ≠ (P n).2 := fun n heq => hPn n (by rw [heq]; simp)
  have hpos : ∀ n, 0 < ‖(P n).1 - (P n).2‖ := fun n => norm_pos_iff.mpr (sub_ne_zero.mpr (hne n))
  have hmem : ∀ n, ((‖(P n).1 - (P n).2‖⁻¹ • ((P n).1 - (P n).2),
      ‖(P n).1 - (P n).2‖⁻¹ • (Φ (P n).1 - Φ (P n).2)) : X × Y)
      ∈ closedBall (0 : X) 1 ×ˢ closedBall (0 : Y) L := by
    intro n
    refine ⟨?_, ?_⟩
    · show ‖(P n).1 - (P n).2‖⁻¹ • ((P n).1 - (P n).2) ∈ closedBall (0 : X) 1
      have h1 : ‖‖(P n).1 - (P n).2‖⁻¹ • ((P n).1 - (P n).2)‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos n).ne']
      exact mem_closedBall_zero_iff.mpr h1.le
    · show ‖(P n).1 - (P n).2‖⁻¹ • (Φ (P n).1 - Φ (P n).2) ∈ closedBall (0 : Y) L
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ (hpos n)]
      have h1 := hΦ.lip (P n).1 (P n).2 (hadm1 n) (hadm2 n)
      linarith
  obtain ⟨p, -, φ, hφ, hlim⟩ := ((isCompact_closedBall (0 : X) 1).prod
    (isCompact_closedBall (0 : Y) L)).tendsto_subseq hmem
  have h1 : Tendsto (fun n => ‖(P (φ n)).1 - (P (φ n)).2‖⁻¹ • ((P (φ n)).1 - (P (φ n)).2))
      atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have h2 : Tendsto (fun n => ‖(P (φ n)).1 - (P (φ n)).2‖⁻¹ • (Φ (P (φ n)).1 - Φ (P (φ n)).2))
      atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  obtain ⟨wu, ws, hv, hb, h0u, h0s⟩ := exists_variation_of_two_quotients hΦ hd hDu hDs hL hL1
    hL2 o₀ (κ₁ := fun n => (P (φ n)).2) (κ₂ := fun n => (P (φ n)).1)
    (hT2.comp hφ.tendsto_atTop) (hT1.comp hφ.tendsto_atTop) (fun n => hadm2 _)
    (fun n => hadm1 _) (fun n => hne (φ n)) h1 h2
  have hσ : p.2 = A₀ p.1 := by
    rw [← h0s, ← h0u]; exact hchar wu ws hv hb
  have hge : ∀ n, ε ≤ ‖‖(P (φ n)).1 - (P (φ n)).2‖⁻¹ • (Φ (P (φ n)).1 - Φ (P (φ n)).2)
      - A₀ (‖(P (φ n)).1 - (P (φ n)).2‖⁻¹ • ((P (φ n)).1 - (P (φ n)).2))‖ := fun n => by
    have hn := hPn (φ n)
    push_neg at hn
    have hp := hpos (φ n)
    have hp' := hp.ne'
    rw [map_smul, ← smul_sub, norm_smul, norm_inv, norm_norm]
    calc ε = ‖(P (φ n)).1 - (P (φ n)).2‖⁻¹ * (ε * ‖(P (φ n)).1 - (P (φ n)).2‖) := by
          field_simp
      _ ≤ ‖(P (φ n)).1 - (P (φ n)).2‖⁻¹ *
          ‖Φ (P (φ n)).1 - Φ (P (φ n)).2 - A₀ ((P (φ n)).1 - (P (φ n)).2)‖ :=
          mul_le_mul_of_nonneg_left hn.le (inv_nonneg.mpr hp.le)
  have hlim' := (h2.sub ((A₀.continuous.tendsto p.1).comp h1)).norm
  have hfin := ge_of_tendsto' hlim' fun n => hge n
  rw [← hσ, sub_self, norm_zero] at hfin
  linarith

/-- **The unstable graph is `C¹` on the open base.** At every point of the open base `Φ` is
strictly differentiable, with derivative of norm at most `L`; the derivative is continuous, and
`Φ` is `C¹` there. -/
theorem graph_contDiffOn [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (hΦ : GraphData gu gs a ℓ ρ L Φ) (hd : RestData gu gs A D Du Ds a b ℓ ρ)
    (hDu : ContinuousOn Du (closedBall (0 : X × Y) ρ))
    (hDs : ContinuousOn Ds (closedBall (0 : X × Y) ρ))
    (hL : 0 < L) (hL1 : ℓ < (b - ℓ) * L) (hL2 : ℓ * L < a - ℓ) :
    (∀ x : X, ‖x‖ + ℓ * ρ / a < ρ →
      HasStrictFDerivAt Φ (fderiv ℝ Φ x) x ∧ ‖fderiv ℝ Φ x‖ ≤ L) ∧
    ContinuousOn (fderiv ℝ Φ) {x : X | ‖x‖ + ℓ * ρ / a < ρ} ∧
    ContDiffOn ℝ 1 Φ {x : X | ‖x‖ + ℓ * ρ / a < ρ} := by
  have hstrict : ∀ x : X, ‖x‖ + ℓ * ρ / a < ρ →
      HasStrictFDerivAt Φ (fderiv ℝ Φ x) x ∧ ‖fderiv ℝ Φ x‖ ≤ L := by
    intro x hx
    obtain ⟨u, s, o, hu0, -⟩ := hΦ.ex x hx.le
    have hu0' : ‖u 0‖ + ℓ * ρ / a < ρ := by rw [hu0]; exact hx
    obtain ⟨A₀, hA, hn, -⟩ := graph_hasStrictFDerivAt hΦ hd hDu hDs hL hL1 hL2 o hu0'
    rw [hu0] at hA
    rw [hA.hasFDerivAt.fderiv]
    exact ⟨hA, hn⟩
  have hopen : IsOpen {x : X | ‖x‖ + ℓ * ρ / a < ρ} :=
    isOpen_lt (continuous_norm.add continuous_const) continuous_const
  have hcont : ContinuousOn (fderiv ℝ Φ) {x : X | ‖x‖ + ℓ * ρ / a < ρ} := by
    intro x hx
    refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε => ?_)
    have hs := (hstrict x hx).1
    have hev := (Asymptotics.isLittleO_iff.mp hs.isLittleO) (half_pos hε)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hev
    obtain ⟨δo, hδo, hδo'⟩ := Metric.isOpen_iff.mp hopen x hx
    refine ⟨min (δ / 2) δo, lt_min (half_pos hδ) hδo, fun y hy => ?_⟩
    have hyδ : dist y x < δ / 2 := hy.trans_le (min_le_left _ _)
    have hyU : y ∈ {x : X | ‖x‖ + ℓ * ρ / a < ρ} := hδo' (hy.trans_le (min_le_right _ _))
    have hfy := (hstrict y hyU).1.hasFDerivAt
    have hle : ‖fderiv ℝ Φ y - fderiv ℝ Φ x‖ ≤ ε / 2 := by
      refine approx_opNorm_le (κ := 0) (half_pos hε).le (half_pos hδ) hfy fun z hz => ?_
      have hzx : dist z x < δ := by
        calc dist z x ≤ dist z y + dist y x := dist_triangle _ _ _
          _ < δ / 2 + δ / 2 := add_lt_add hz hyδ
          _ = δ := add_halves δ
      have hp : dist ((z, y) : X × X) (x, x) < δ := by
        rw [Prod.dist_eq]; exact max_lt hzx (hyδ.trans (half_lt_self hδ))
      have := @hδ' (z, y) hp
      simpa using this
    rw [dist_eq_norm]
    exact hle.trans_lt (half_lt_self hε)
  refine ⟨hstrict, hcont, ?_⟩
  have key := (contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (n := 0) (f := Φ) hopen).mpr
    ⟨fun x hx => (hstrict x hx).1.differentiableAt.differentiableWithinAt,
      fun h => by simp at h, contDiffOn_zero.mpr hcont⟩
  simpa using key

/-- **The stable graph is `C¹` on the open base**, by reversal of time. The hypotheses are the
conclusion of `Perron.exists_stable_manifold_of_fderiv`, as in `stable_manifold_hasFDerivAt`. -/
theorem stable_graph_contDiffOn [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {Ψ : Y → X}
    (hd : RestData gu gs A D Du Ds a b ℓ ρ)
    (hDu : ContinuousOn Du (closedBall (0 : X × Y) ρ))
    (hDs : ContinuousOn Ds (closedBall (0 : X × Y) ρ))
    (hL : 0 < L) (hL1 : ℓ < (a - ℓ) * L) (hL2 : ℓ * L < b - ℓ)
    (hex : ∀ y : Y, ‖y‖ + ℓ * ρ / b ≤ ρ → ∃ (u : ℝ → X) (s : ℝ → Y),
      Cone.ForwardOrbit gu gs (closedBall (0 : X × Y) ρ) u s 0 ∧ s 0 = y ∧ u 0 = Ψ y)
    (huniq : ∀ (u : ℝ → X) (s : ℝ → Y),
      Cone.ForwardOrbit gu gs (closedBall (0 : X × Y) ρ) u s 0 →
      ‖s 0‖ + ℓ * ρ / b ≤ ρ →
      u 0 = Ψ (s 0) ∧ (∀ t ≥ 0, ‖u t‖ ≤ L * ‖s t‖) ∧
        ∀ t ≥ 0, ‖s t‖ ≤ ‖s 0‖ * Real.exp (-(b - ℓ - ℓ * L) * t))
    (hlip : ∀ y y' : Y, ‖y‖ + ℓ * ρ / b ≤ ρ → ‖y'‖ + ℓ * ρ / b ≤ ρ →
      ‖Ψ y - Ψ y'‖ ≤ L * ‖y - y'‖) :
    (∀ y : Y, ‖y‖ + ℓ * ρ / b < ρ →
      HasStrictFDerivAt Ψ (fderiv ℝ Ψ y) y ∧ ‖fderiv ℝ Ψ y‖ ≤ L) ∧
    ContinuousOn (fderiv ℝ Ψ) {y : Y | ‖y‖ + ℓ * ρ / b < ρ} ∧
    ContDiffOn ℝ 1 Ψ {y : Y | ‖y‖ + ℓ * ρ / b < ρ} :=
  graph_contDiffOn (graphData_reverse hex huniq hlip) hd.reverse (continuousOn_revD hDs)
    (continuousOn_revD hDu) hL hL1 hL2

section Box

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E} {p : E}
  {W : E ≃L[ℝ] X × Y} {Ψ : Y → X}

/-- **The unstable graph of a box is `C¹`** on its open base. -/
theorem box_unstable_contDiffOn [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (h : ConnectingData.Box F p W A D a b ℓ L ρ Φ Ψ) :
    (∀ x : X, ‖x‖ + ℓ * ρ / a < ρ →
      HasStrictFDerivAt Φ (fderiv ℝ Φ x) x ∧ ‖fderiv ℝ Φ x‖ ≤ L) ∧
    ContinuousOn (fderiv ℝ Φ) {x : X | ‖x‖ + ℓ * ρ / a < ρ} ∧
    ContDiffOn ℝ 1 Φ {x : X | ‖x‖ + ℓ * ρ / a < ρ} :=
  graph_contDiffOn ⟨h.Φex, fun u s o hu => (h.Φuniq u s o hu).1, h.Φlip⟩ h.rest h.hDu h.hDs
    h.hL h.hLu1 h.hLu2

/-- **The stable graph of a box is `C¹`** on its open base. -/
theorem box_stable_contDiffOn [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (h : ConnectingData.Box F p W A D a b ℓ L ρ Φ Ψ) :
    (∀ y : Y, ‖y‖ + ℓ * ρ / b < ρ →
      HasStrictFDerivAt Ψ (fderiv ℝ Ψ y) y ∧ ‖fderiv ℝ Ψ y‖ ≤ L) ∧
    ContinuousOn (fderiv ℝ Ψ) {y : Y | ‖y‖ + ℓ * ρ / b < ρ} ∧
    ContDiffOn ℝ 1 Ψ {y : Y | ‖y‖ + ℓ * ρ / b < ρ} :=
  stable_graph_contDiffOn h.rest h.hDu h.hDs h.hL h.hLs1 h.hLs2 h.Ψex h.Ψuniq h.Ψlip

end Box

end CollinearScattering.GraphC1
