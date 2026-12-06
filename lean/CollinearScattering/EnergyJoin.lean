import CollinearScattering.EnergyTangency

/-!
# Joining nodes through the energy relation

The boundary value system of the computer-assisted part does not impose all six flow equations
between consecutive nodes. It imposes five of them, in all coordinates but one, and the energy
relation `G = 0` at the next node. The
certificate theorem of `AdmissibleCertificate.lean` asks that the solution piece from one node
end exactly at the next. This file proves that the first form implies the second:

* `Gvec_eq_zero_on_piece`: a solution piece that starts on the collision manifold stays on it;
* `eq_of_Gvec_zero_on_coordinate_line`: two points of the collision manifold that agree in all
  coordinates but one are equal, if the derivative of `G` in that coordinate does not vanish
  between them (Rolle);
* `piece_joins`: hence the end of the piece is the next node.

The condition on the derivative of `G` is the flag `mono` of the code.
-/

namespace CollinearScattering.Reduced

open Set Filter Topology

/-- **The collision manifold is invariant along a solution piece.** -/
theorem Gvec_eq_zero_on_piece {γ : ℝ → Fin 6 → ℝ} {d : ℝ}
    (hsol : Glue.SolOn fieldVec γ (Icc 0 d))
    (hreg : ∀ t ∈ Icc 0 d, (State.ofVec (γ t)).Regular) (h0 : Gvec (γ 0) = 0) :
    ∀ t ∈ Icc 0 d, Gvec (γ t) = 0 := by
  have hg : ∀ t ∈ Icc 0 d, HasDerivWithinAt (fun t => Gvec (γ t))
      (cvec (γ t) * Gvec (γ t)) (Icc 0 d) t := by
    intro t ht
    have h1 : HasFDerivAt Gvec (fderiv ℝ Gvec (γ t)) (γ t) :=
      ((contDiffAt_Gvec (hreg t ht)).differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasDerivWithinAt (Gvec ∘ γ) (fderiv ℝ Gvec (γ t) (fieldVec (γ t))) (Icc 0 d) t :=
      h1.comp_hasDerivWithinAt t (hsol t ht)
    rw [fderiv_Gvec_field (hreg t ht)] at h2
    exact h2
  have hcont : ContinuousOn γ (Icc 0 d) := fun t ht => (hsol t ht).continuousWithinAt
  have hcc : Continuous cvec :=
    continuous_iff_continuousAt.mpr fun x => (differentiableAt_cvec x).continuousAt
  have hcabs : ContinuousOn (fun t => |cvec (γ t)|) (Icc 0 d) :=
    hcc.abs.comp_continuousOn hcont
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hcabs
  have hgc : ContinuousOn (fun t => Gvec (γ t)) (Icc 0 d) := fun t ht =>
    (hg t ht).continuousWithinAt
  have key := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t => Gvec (γ t))
    (f' := fun t => cvec (γ t) * Gvec (γ t)) (δ := 0) (K := C) (ε := 0) (a := 0) (b := d) hgc
    (fun t ht => (hg t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (by show ‖Gvec (γ 0)‖ ≤ 0; rw [h0, norm_zero])
    (fun t ht => by
      show ‖cvec (γ t) * Gvec (γ t)‖ ≤ C * ‖Gvec (γ t)‖ + 0
      rw [add_zero, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩) (norm_nonneg _))
  intro t ht
  have h := key t ht
  rw [gronwallBound_ε0_δ0] at h
  exact norm_le_zero_iff.mp h

/-- **Two points of the collision manifold on a coordinate line.** -/
theorem eq_of_Gvec_zero_on_coordinate_line {y x' : Fin 6 → ℝ} {c₀ : Fin 6}
    (hagree : ∀ i, i ≠ c₀ → y i = x' i) (hy : Gvec y = 0) (hx' : Gvec x' = 0)
    (hreg : ∀ τ ∈ Icc (min (y c₀) (x' c₀)) (max (y c₀) (x' c₀)),
      (State.ofVec (Function.update y c₀ τ)).Regular)
    (hmono : ∀ τ ∈ Icc (min (y c₀) (x' c₀)) (max (y c₀) (x' c₀)),
      fderiv ℝ Gvec (Function.update y c₀ τ) (Pi.single c₀ 1) ≠ 0) : y = x' := by
  have hup : Function.update y c₀ (x' c₀) = x' := by
    funext i
    by_cases hi : i = c₀
    · rw [hi, Function.update_self]
    · rw [Function.update_of_ne hi, hagree i hi]
  have hself : Function.update y c₀ (y c₀) = y := Function.update_eq_self c₀ y
  have hd : ∀ τ ∈ Icc (min (y c₀) (x' c₀)) (max (y c₀) (x' c₀)),
      HasDerivAt (fun τ => Gvec (Function.update y c₀ τ))
        (fderiv ℝ Gvec (Function.update y c₀ τ) (Pi.single c₀ 1)) τ := by
    intro τ hτ
    have h1 : HasFDerivAt Gvec (fderiv ℝ Gvec (Function.update y c₀ τ))
        (Function.update y c₀ τ) :=
      ((contDiffAt_Gvec (hreg τ hτ)).differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasDerivAt (Gvec ∘ Function.update y c₀)
        (fderiv ℝ Gvec (Function.update y c₀ τ) (Pi.single c₀ 1)) τ :=
      h1.comp_hasDerivAt τ (hasDerivAt_update y c₀ τ)
    exact h2
  by_contra hne
  have hc : y c₀ ≠ x' c₀ := by
    intro h
    apply hne
    rw [← hup, ← h, hself]
  have hlt : min (y c₀) (x' c₀) < max (y c₀) (x' c₀) := min_lt_max.mpr hc
  have h1 : Gvec (Function.update y c₀ (y c₀)) = 0 := by rw [hself]; exact hy
  have h2 : Gvec (Function.update y c₀ (x' c₀)) = 0 := by rw [hup]; exact hx'
  have hends : (fun τ => Gvec (Function.update y c₀ τ)) (min (y c₀) (x' c₀))
      = (fun τ => Gvec (Function.update y c₀ τ)) (max (y c₀) (x' c₀)) := by
    rcases le_total (y c₀) (x' c₀) with h | h
    · simp only [min_eq_left h, max_eq_right h, h1, h2]
    · simp only [min_eq_right h, max_eq_left h, h1, h2]
  obtain ⟨τ, hτ, hzero⟩ := exists_hasDerivAt_eq_zero hlt
    (fun τ hτ => (hd τ hτ).continuousAt.continuousWithinAt) hends
    (fun τ hτ => hd τ ⟨hτ.1.le, hτ.2.le⟩)
  exact hmono τ ⟨hτ.1.le, hτ.2.le⟩ hzero

/-- **Five flow equations and the energy relation give the sixth.** If the solution piece from a
node on the collision manifold ends at a point that agrees with the next node in all coordinates
but one, the next node is on the collision manifold, and the derivative of `G` in the remaining
coordinate does not vanish between the two points, then the piece ends at the next node. -/
theorem piece_joins {γ : ℝ → Fin 6 → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hsol : Glue.SolOn fieldVec γ (Icc 0 d))
    (hreg : ∀ t ∈ Icc 0 d, (State.ofVec (γ t)).Regular) (h0 : Gvec (γ 0) = 0)
    {x' : Fin 6 → ℝ} {c₀ : Fin 6} (hagree : ∀ i, i ≠ c₀ → γ d i = x' i) (hx' : Gvec x' = 0)
    (hregl : ∀ τ ∈ Icc (min (γ d c₀) (x' c₀)) (max (γ d c₀) (x' c₀)),
      (State.ofVec (Function.update (γ d) c₀ τ)).Regular)
    (hmono : ∀ τ ∈ Icc (min (γ d c₀) (x' c₀)) (max (γ d c₀) (x' c₀)),
      fderiv ℝ Gvec (Function.update (γ d) c₀ τ) (Pi.single c₀ 1) ≠ 0) : γ d = x' :=
  eq_of_Gvec_zero_on_coordinate_line hagree
    (Gvec_eq_zero_on_piece hsol hreg h0 d (right_mem_Icc.mpr hd)) hx' hregl hmono

end CollinearScattering.Reduced
