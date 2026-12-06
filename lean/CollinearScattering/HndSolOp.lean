import CollinearScattering.FlowTaylor

/-!
# The transition operator of a linear equation on a compact interval

For `A : ℝ → E →L[ℝ] E` continuous on `Icc 0 T` (and `0 ≤ T`), `sol A T v` is the solution of
`x' = A t x` with `x 0 = v` (defined on all of `ℝ` through the clamped coefficient `Aext A T`),
and `solOp A T : E →ₗ[ℝ] E` is `v ↦ sol A T v T`.

* `sol_zero`, `sol_hasDerivAt`, `solOp_apply`, `sol_add`, `sol_smul`.
* `eq_sol`, `eq_sol_of_hasDerivAt`, `eq_solOp`, `eq_solOp_of_hasDerivAt`: uniqueness on
  `Icc 0 T` (Gronwall with a Lipschitz bound from compactness), for curves with derivatives
  only within `Icc 0 T`.
* `eq_zero_of_zero`, `eq_zero_of_zero_at_T`, `solOp_injective`.
-/

namespace CollinearScattering.HndSolOp

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coefficient extended to `ℝ` by clamping the time to `[0, T]`. -/
def Aext (A : ℝ → E →L[ℝ] E) (T : ℝ) (t : ℝ) : E →L[ℝ] E := A (max 0 (min t T))

theorem Aext_eq (A : ℝ → E →L[ℝ] E) {T t : ℝ} (ht : t ∈ Icc 0 T) : Aext A T t = A t := by
  simp [Aext, min_eq_left ht.2, max_eq_right ht.1]

theorem continuous_Aext {A : ℝ → E →L[ℝ] E} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) : Continuous (Aext A T) := by
  have hc : Continuous fun t : ℝ => max 0 (min t T) :=
    continuous_const.max (continuous_id.min continuous_const)
  exact hA.comp_continuous hc fun t => ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

/-- Uniqueness on `Icc 0 T` for two curves with derivatives within `Icc 0 T`, agreeing at `0`
or at `T`. -/
theorem eqOn_of_within {A : ℝ → E →L[ℝ] E} {T : ℝ} (hA : ContinuousOn A (Icc 0 T))
    {f g : ℝ → E} (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (A t (f t)) (Icc 0 T) t)
    (hg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (A t (g t)) (Icc 0 T) t)
    (h : f 0 = g 0 ∨ f T = g T) : EqOn f g (Icc 0 T) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hA
  have hlip : ∀ u ∈ Icc 0 T, LipschitzOnWith ⟨max B 0, le_max_right _ _⟩ (fun z => A u z) univ :=
    fun u hu => (LipschitzWith.of_dist_le_mul fun z z' => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact ((A u).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((hB u hu).trans (le_max_left _ _)) (norm_nonneg _)))
      |>.lipschitzOnWith
  have hfc : ContinuousOn f (Icc 0 T) := fun t ht => (hf t ht).continuousWithinAt
  have hgc : ContinuousOn g (Icc 0 T) := fun t ht => (hg t ht).continuousWithinAt
  rcases h with h | h
  · exact ODE_solution_unique_of_mem_Icc_right (v := fun u z => A u z) (s := fun _ => univ)
      (fun u hu => hlip u (Ico_subset_Icc_self hu)) hfc
      (fun u hu => (hf u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hu))
      (fun _ _ => mem_univ _) hgc
      (fun u hu => (hg u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hu))
      (fun _ _ => mem_univ _) h
  · exact ODE_solution_unique_of_mem_Icc_left (v := fun u z => A u z) (s := fun _ => univ)
      (fun u hu => hlip u (Ioc_subset_Icc_self hu)) hfc
      (fun u hu => (hf u (Ioc_subset_Icc_self hu)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem hu))
      (fun _ _ => mem_univ _) hgc
      (fun u hu => (hg u (Ioc_subset_Icc_self hu)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem hu))
      (fun _ _ => mem_univ _) h

/-- A solution with zero initial value vanishes on `Icc 0 T`. -/
theorem eq_zero_of_zero {A : ℝ → E →L[ℝ] E} {T : ℝ} (hA : ContinuousOn A (Icc 0 T))
    {w : ℝ → E} (hw : ∀ t ∈ Icc 0 T, HasDerivWithinAt w (A t (w t)) (Icc 0 T) t)
    (h0 : w 0 = 0) : ∀ t ∈ Icc 0 T, w t = 0 := fun t ht =>
  eqOn_of_within hA hw (g := fun _ => 0)
    (fun s _ => by simpa using hasDerivWithinAt_const s (Icc 0 T) (0 : E)) (Or.inl h0) ht

/-- A solution with zero final value vanishes on `Icc 0 T`. -/
theorem eq_zero_of_zero_at_T {A : ℝ → E →L[ℝ] E} {T : ℝ} (hA : ContinuousOn A (Icc 0 T))
    {w : ℝ → E} (hw : ∀ t ∈ Icc 0 T, HasDerivWithinAt w (A t (w t)) (Icc 0 T) t)
    (hT : w T = 0) : ∀ t ∈ Icc 0 T, w t = 0 := fun t ht =>
  eqOn_of_within hA hw (g := fun _ => 0)
    (fun s _ => by simpa using hasDerivWithinAt_const s (Icc 0 T) (0 : E)) (Or.inr hT) ht

variable [CompleteSpace E]

open scoped Classical in
/-- The solution of `x' = A t x`, `x 0 = v` (for the clamped coefficient; the junk value
`fun _ => v` if the hypotheses fail). -/
noncomputable def sol (A : ℝ → E →L[ℝ] E) (T : ℝ) (v : E) : ℝ → E :=
  if h : 0 ≤ T ∧ ContinuousOn A (Icc 0 T) then
    Classical.choose (FlowTaylor.exists_linear_solution_zero (continuous_Aext h.1 h.2) v)
  else fun _ => v

section
variable {A : ℝ → E →L[ℝ] E} {T : ℝ} (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T))
include hT hA

theorem sol_spec (v : E) :
    sol A T v 0 = v ∧ ∀ t, HasDerivAt (sol A T v) (Aext A T t (sol A T v t)) t := by
  have h : 0 ≤ T ∧ ContinuousOn A (Icc 0 T) := ⟨hT, hA⟩
  rw [sol, dif_pos h]
  exact Classical.choose_spec (FlowTaylor.exists_linear_solution_zero (continuous_Aext h.1 h.2) v)

theorem sol_zero (v : E) : sol A T v 0 = v := (sol_spec hT hA v).1

theorem sol_hasDerivAt_ext (v : E) (t : ℝ) :
    HasDerivAt (sol A T v) (Aext A T t (sol A T v t)) t := (sol_spec hT hA v).2 t

theorem sol_hasDerivAt (v : E) : ∀ t ∈ Icc 0 T,
    HasDerivAt (sol A T v) (A t (sol A T v t)) t := fun t ht => by
  simpa [Aext_eq A ht] using sol_hasDerivAt_ext hT hA v t

theorem sol_add (v w : E) (t : ℝ) : sol A T (v + w) t = sol A T v t + sol A T w t := by
  have := FlowTaylor.linear_solution_unique (continuous_Aext hT hA)
    (x := sol A T (v + w)) (y := sol A T v + sol A T w)
    (sol_hasDerivAt_ext hT hA _)
    (fun t => by simpa using (sol_hasDerivAt_ext hT hA v t).add (sol_hasDerivAt_ext hT hA w t))
    (s := 0) (by simp [sol_zero hT hA])
  simpa using congrFun this t

theorem sol_smul (c : ℝ) (v : E) (t : ℝ) : sol A T (c • v) t = c • sol A T v t := by
  have := FlowTaylor.linear_solution_unique (continuous_Aext hT hA)
    (x := sol A T (c • v)) (y := c • sol A T v)
    (sol_hasDerivAt_ext hT hA _)
    (fun t => by simpa using (sol_hasDerivAt_ext hT hA v t).const_smul c)
    (s := 0) (by simp [sol_zero hT hA])
  simpa using congrFun this t

end

open scoped Classical in
/-- The transition operator `v ↦ sol A T v T` (zero if the hypotheses fail). -/
noncomputable def solOp (A : ℝ → E →L[ℝ] E) (T : ℝ) : E →ₗ[ℝ] E :=
  if h : 0 ≤ T ∧ ContinuousOn A (Icc 0 T) then
    { toFun := fun v => sol A T v T
      map_add' := fun v w => sol_add h.1 h.2 v w T
      map_smul' := fun c v => sol_smul h.1 h.2 c v T }
  else 0

section
variable {A : ℝ → E →L[ℝ] E} {T : ℝ} (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T))
include hT hA

theorem solOp_apply (v : E) : solOp A T v = sol A T v T := by
  rw [solOp, dif_pos (show 0 ≤ T ∧ ContinuousOn A (Icc 0 T) from ⟨hT, hA⟩)]
  rfl

/-- **Uniqueness on `Icc 0 T`**, for a curve with derivatives within `Icc 0 T`. -/
theorem eq_sol {v : E} {w : ℝ → E}
    (hw : ∀ t ∈ Icc 0 T, HasDerivWithinAt w (A t (w t)) (Icc 0 T) t) (h0 : w 0 = v) :
    ∀ t ∈ Icc 0 T, w t = sol A T v t := fun _ ht =>
  eqOn_of_within hA hw (fun s hs => (sol_hasDerivAt hT hA v s hs).hasDerivWithinAt)
    (Or.inl (h0.trans (sol_zero hT hA v).symm)) ht

theorem eq_sol_of_hasDerivAt {v : E} {w : ℝ → E}
    (hw : ∀ t ∈ Icc 0 T, HasDerivAt w (A t (w t)) t) (h0 : w 0 = v) :
    ∀ t ∈ Icc 0 T, w t = sol A T v t :=
  eq_sol hT hA (fun t ht => (hw t ht).hasDerivWithinAt) h0

theorem eq_solOp {v : E} {w : ℝ → E}
    (hw : ∀ t ∈ Icc 0 T, HasDerivWithinAt w (A t (w t)) (Icc 0 T) t) (h0 : w 0 = v) :
    w T = solOp A T v := by
  rw [solOp_apply hT hA]; exact eq_sol hT hA hw h0 T ⟨hT, le_rfl⟩

theorem eq_solOp_of_hasDerivAt {v : E} {w : ℝ → E}
    (hw : ∀ t ∈ Icc 0 T, HasDerivAt w (A t (w t)) t) (h0 : w 0 = v) :
    w T = solOp A T v :=
  eq_solOp hT hA (fun t ht => (hw t ht).hasDerivWithinAt) h0

/-- The transition operator is injective (uniqueness backward from `T`). -/
theorem solOp_injective : Function.Injective (solOp A T) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  rw [solOp_apply hT hA] at hv
  have := eq_zero_of_zero_at_T hA
    (fun s hs => (sol_hasDerivAt hT hA v s hs).hasDerivWithinAt) hv 0 ⟨le_rfl, hT⟩
  rwa [sol_zero hT hA] at this

end

end CollinearScattering.HndSolOp
