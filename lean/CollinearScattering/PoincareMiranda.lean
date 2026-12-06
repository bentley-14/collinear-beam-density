import CollinearScattering.Brouwer

/-!
# The Poincaré-Miranda theorem

The tool for the matching step: a system of `n` equations in `n` unknowns on a box has a
solution as soon as each equation has opposite signs on the two opposite faces of the box
belonging to its own unknown. Only continuity is needed.

* `brouwer_cube`: the Brouwer fixed point theorem for the cube `[-1, 1]ⁿ` (from the theorem for
  the ball, by clamping the coordinates).
* `poincare_miranda`: on the cube; `poincare_miranda_box`: on a box `[a, b]`;
  `poincare_miranda_signed`: with a sign for each equation.
* `exists_zero_of_near_id`: a continuous map on the box `[-δ, δ]ⁿ` whose `i`-th component
  differs from the `i`-th coordinate by at most `δ` on the two faces `|y i| = δ` has a zero.
* `exists_zero_of_linear_approx_box`: the same for a map that is compared with an invertible
  linear map. This is the form "a map close to a linear isomorphism on the boundary of a box has
  a zero", with a continuity hypothesis only (the differentiable version is
  `exists_unique_zero_of_perturbation` in `IntervalNewton.lean`).
-/

namespace CollinearScattering.Brouwer

open Set Metric

/-- The clamp of a real number to `[-1, 1]`. -/
noncomputable def clamp1 (s : ℝ) : ℝ := max (-1) (min 1 s)

lemma clamp1_mem (s : ℝ) : clamp1 s ∈ Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma clamp1_of_mem {s : ℝ} (h : s ∈ Icc (-1 : ℝ) 1) : clamp1 s = s := by
  unfold clamp1
  rw [min_eq_right h.2, max_eq_right h.1]

lemma continuous_clamp1 : Continuous clamp1 :=
  continuous_const.max (continuous_const.min continuous_id)

/-- The cube `[-1, 1]ⁿ`. -/
abbrev cube (n : ℕ) : Set (Fin n → ℝ) := Icc (fun _ => -1) (fun _ => 1)

lemma mem_cube {n : ℕ} {x : Fin n → ℝ} : x ∈ cube n ↔ ∀ i, x i ∈ Icc (-1 : ℝ) 1 := by
  simp only [cube, mem_Icc, Pi.le_def]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

/-- **Brouwer's fixed point theorem for the cube.** -/
theorem brouwer_cube {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : ContinuousOn f (cube n))
    (hmaps : ∀ x ∈ cube n, f x ∈ cube n) : ∃ x ∈ cube n, f x = x := by
  obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ),
      ∀ (y : Fin n → ℝ) (i : Fin n), (e.symm y) i = y i :=
    ⟨EuclideanSpace.equiv (Fin n) ℝ, fun _ _ => rfl⟩
  obtain ⟨cl, hcldef⟩ : ∃ cl : (Fin n → ℝ) → (Fin n → ℝ), cl = fun x i => clamp1 (x i) :=
    ⟨_, rfl⟩
  have hcl : Continuous cl := by
    rw [hcldef]
    exact continuous_pi fun i => continuous_clamp1.comp (continuous_apply i)
  have hclm : ∀ x, cl x ∈ cube n := fun x => by
    rw [hcldef]
    exact mem_cube.mpr fun i => clamp1_mem _
  have hclid : ∀ x ∈ cube n, cl x = x := fun x hx => by
    rw [hcldef]
    exact funext fun i => clamp1_of_mem (mem_cube.mp hx i)
  have hFc : Continuous fun x : EuclideanSpace ℝ (Fin n) => e.symm (f (cl (e x))) :=
    e.symm.continuous.comp (hf.comp_continuous (hcl.comp e.continuous) fun x => hclm _)
  have hR : (0 : ℝ) < √n + 1 := by positivity
  have hbound : ∀ y ∈ cube n, ‖e.symm y‖ ≤ √n + 1 := by
    intro y hy
    rw [EuclideanSpace.norm_eq]
    have h1 : ∑ i, ‖(e.symm y) i‖ ^ 2 ≤ n := by
      calc ∑ i, ‖(e.symm y) i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => by
              have h2 := mem_cube.mp hy i
              rw [he y i, Real.norm_eq_abs, sq_abs]
              nlinarith [h2.1, h2.2]
        _ = n := by simp
    calc √(∑ i, ‖(e.symm y) i‖ ^ 2) ≤ √n := Real.sqrt_le_sqrt h1
      _ ≤ √n + 1 := by linarith
  obtain ⟨x, -, hfx⟩ := brouwer_closedBall_radius hR hFc.continuousOn
    (fun x _ => mem_closedBall_zero_iff.mpr (hbound _ (hmaps _ (hclm _))))
  have h1 : f (cl (e x)) = e x := by
    have h3 := congrArg e hfx
    simpa using h3
  have h2 : e x ∈ cube n := by
    rw [← h1]
    exact hmaps _ (hclm _)
  rw [hclid _ h2] at h1
  exact ⟨e x, h2, h1⟩

/-- **The Poincaré-Miranda theorem on the cube.** -/
theorem poincare_miranda {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF : ContinuousOn F (cube n))
    (hlo : ∀ x ∈ cube n, ∀ i, x i = -1 → F x i ≤ 0)
    (hhi : ∀ x ∈ cube n, ∀ i, x i = 1 → 0 ≤ F x i) : ∃ x ∈ cube n, F x = 0 := by
  obtain ⟨x, hx, hfx⟩ := brouwer_cube (f := fun x i => clamp1 (x i - F x i))
    (continuousOn_pi.mpr fun i => continuous_clamp1.comp_continuousOn
      (((continuous_apply i).continuousOn).sub ((continuous_apply i).comp_continuousOn hF)))
    (fun x _ => mem_cube.mpr fun i => clamp1_mem _)
  refine ⟨x, hx, funext fun i => ?_⟩
  have hi : clamp1 (x i - F x i) = x i := congrFun hfx i
  unfold clamp1 at hi
  show F x i = 0
  rcases le_or_gt (x i - F x i) 1 with h1 | h1
  · rw [min_eq_right h1] at hi
    rcases le_or_gt (-1) (x i - F x i) with h2 | h2
    · rw [max_eq_right h2] at hi
      linarith
    · rw [max_eq_left h2.le] at hi
      have h3 := hlo x hx i hi.symm
      exfalso
      linarith
  · rw [min_eq_left h1.le, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)] at hi
    have h3 := hhi x hx i hi.symm
    exfalso
    linarith

/-- The Poincaré-Miranda theorem on a box. -/
theorem poincare_miranda_box {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF : ContinuousOn F (Icc a b))
    (hlo : ∀ x ∈ Icc a b, ∀ i, x i = a i → F x i ≤ 0)
    (hhi : ∀ x ∈ Icc a b, ∀ i, x i = b i → 0 ≤ F x i) : ∃ x ∈ Icc a b, F x = 0 := by
  obtain ⟨φ, hφdef⟩ : ∃ φ : (Fin n → ℝ) → (Fin n → ℝ),
      φ = fun u i => (a i + b i) / 2 + u i * ((b i - a i) / 2) := ⟨_, rfl⟩
  have hφi : ∀ u i, φ u i = (a i + b i) / 2 + u i * ((b i - a i) / 2) := fun u i => by
    rw [hφdef]
  have hφc : Continuous φ := by
    rw [hφdef]
    exact continuous_pi fun i => continuous_const.add ((continuous_apply i).mul continuous_const)
  have hφm : ∀ u ∈ cube n, φ u ∈ Icc a b := by
    intro u hu
    rw [mem_Icc, Pi.le_def, Pi.le_def]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h1 := (mem_cube.mp hu i).1
      have h3 := hab i
      rw [hφi]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ u i + 1) (by linarith : (0 : ℝ) ≤ b i - a i)]
    · have h2 := (mem_cube.mp hu i).2
      have h3 := hab i
      rw [hφi]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - u i) (by linarith : (0 : ℝ) ≤ b i - a i)]
  obtain ⟨u, hu, hFu⟩ := poincare_miranda (F := fun u => F (φ u))
    (hF.comp hφc.continuousOn hφm)
    (fun u hu i hi => hlo _ (hφm u hu) i (by rw [hφi, hi]; ring))
    (fun u hu i hi => hhi _ (hφm u hu) i (by rw [hφi, hi]; ring))
  exact ⟨φ u, hφm u hu, hFu⟩

/-- The Poincaré-Miranda theorem with a sign for each equation. -/
theorem poincare_miranda_signed {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    {σ : Fin n → ℝ} (hσ : ∀ i, σ i ≠ 0) {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : ContinuousOn F (Icc a b))
    (hlo : ∀ x ∈ Icc a b, ∀ i, x i = a i → σ i * F x i ≤ 0)
    (hhi : ∀ x ∈ Icc a b, ∀ i, x i = b i → 0 ≤ σ i * F x i) : ∃ x ∈ Icc a b, F x = 0 := by
  obtain ⟨x, hx, hFx⟩ := poincare_miranda_box hab (F := fun x i => σ i * F x i)
    (continuousOn_pi.mpr fun i => continuousOn_const.mul
      ((continuous_apply i).comp_continuousOn hF)) hlo hhi
  refine ⟨x, hx, funext fun i => ?_⟩
  have h1 : σ i * F x i = 0 := congrFun hFx i
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd h (hσ i)
  · exact h

/-- **A continuous map close to the identity on the faces of a box has a zero.** -/
theorem exists_zero_of_near_id {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : ContinuousOn g (Icc (fun _ : Fin n => -δ) (fun _ => δ)))
    (hnear : ∀ y ∈ Icc (fun _ : Fin n => -δ) (fun _ => δ), ∀ i, |y i| = δ →
      |g y i - y i| ≤ δ) :
    ∃ y ∈ Icc (fun _ : Fin n => -δ) (fun _ => δ), g y = 0 := by
  refine poincare_miranda_box (fun _ => by linarith) hg (fun y hy i hi => ?_)
    (fun y hy i hi => ?_)
  · have h := hnear y hy i (by rw [hi, abs_neg, abs_of_pos hδ])
    have h2 := (abs_le.mp h).2
    linarith
  · have h := hnear y hy i (by rw [hi, abs_of_pos hδ])
    have h2 := (abs_le.mp h).1
    linarith

/-- **A continuous map close to a linear isomorphism on the boundary of a box has a zero.** -/
theorem exists_zero_of_linear_approx_box {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : ContinuousOn f (L ⁻¹' Icc (fun _ : Fin n => -δ) (fun _ => δ)))
    (hnear : ∀ x, L x ∈ Icc (fun _ : Fin n => -δ) (fun _ => δ) → ∀ i, |L x i| = δ →
      |f x i - L x i| ≤ δ) :
    ∃ x, L x ∈ Icc (fun _ : Fin n => -δ) (fun _ => δ) ∧ f x = 0 := by
  obtain ⟨y, hy, hgy⟩ := exists_zero_of_near_id hδ (g := fun y => f (L.symm y))
    (hf.comp L.symm.continuous.continuousOn fun y hy => by
      rw [mem_preimage, L.apply_symm_apply]
      exact hy)
    (fun y hy i hi => by
      have h := hnear (L.symm y) (by rw [L.apply_symm_apply]; exact hy) i
        (by rw [L.apply_symm_apply]; exact hi)
      rwa [L.apply_symm_apply] at h)
  exact ⟨L.symm y, by rw [L.apply_symm_apply]; exact hy, hgy⟩

end CollinearScattering.Brouwer
