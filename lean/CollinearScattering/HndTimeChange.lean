import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time change for the linearized equation

Abstract lemma: if `x` solves the time changed equation `x' = θ • f x` and `Q` is the
reparametrized curve, `Q (τ s) = x s` with `τ' = θ`, then a solution `W` of the
inhomogeneous linear equation `W' = θ • Df(x) W + κ • f x` equals
`w (τ s) + c s • f (x s)`, where `w` solves the variational equation along `Q`
and `c' = κ`.
-/

open Set

namespace CollinearScattering.HndTimeChange

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Time change lemma for the inhomogeneous variational equation. -/
theorem timeChange_variation {T : ℝ} (hT : 0 ≤ T)
    {f : F → F} {x W Q w : ℝ → F} {θ κ τ c : ℝ → ℝ}
    (hθ : ∀ s ∈ Icc 0 T, 0 ≤ θ s)
    (hx : ∀ s ∈ Icc 0 T, HasDerivAt x (θ s • f (x s)) s)
    (hW : ∀ s ∈ Icc 0 T,
      HasDerivAt W (θ s • fderiv ℝ f (x s) (W s) + κ s • f (x s)) s)
    (hτ0 : τ 0 = 0) (hτ : ∀ s ∈ Icc 0 T, HasDerivAt τ (θ s) s)
    (hQ : ∀ s ∈ Icc 0 T, Q (τ s) = x s)
    (hw : ∀ t ∈ Icc 0 (τ T), HasDerivAt w (fderiv ℝ f (Q t) (w t)) t)
    (hc : ∀ s ∈ Icc 0 T, HasDerivAt c (κ s) s)
    (hf : ∀ s ∈ Icc 0 T, DifferentiableAt ℝ f (x s))
    (hM : ContinuousOn (fun s => θ s • fderiv ℝ f (x s)) (Icc 0 T))
    (h0 : W 0 = w 0 + c 0 • f (x 0)) :
    ∀ s ∈ Icc 0 T, W s = w (τ s) + c s • f (x s) := by
  -- monotonicity of the clock
  have hτmono : MonotoneOn τ (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun s hs => (hτ s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hτ s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_)
    rw [(hτ s (interior_subset hs)).deriv]
    exact hθ s (interior_subset hs)
  have hτmem : ∀ s ∈ Icc 0 T, τ s ∈ Icc 0 (τ T) := fun s hs =>
    ⟨hτ0 ▸ hτmono ⟨le_refl 0, hT⟩ hs hs.1,
      hτmono hs ⟨hT, le_refl T⟩ hs.2⟩
  -- uniform bound on the coefficient
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn hM
  set d : ℝ → F := fun s => W s - (w (τ s) + c s • f (x s)) with hd_def
  have hd : ∀ s ∈ Icc 0 T,
      HasDerivAt d (θ s • fderiv ℝ f (x s) (d s)) s := by
    intro s hs
    have h1 : HasDerivAt (fun r => w (τ r))
        (θ s • fderiv ℝ f (x s) (w (τ s))) s := by
      have := (hw (τ s) (hτmem s hs)).scomp s (hτ s hs)
      rw [hQ s hs] at this
      exact this
    have h2 : HasDerivAt (fun r => f (x r)) (fderiv ℝ f (x s) (θ s • f (x s))) s :=
      (hf s hs).hasFDerivAt.comp_hasDerivAt s (hx s hs)
    have h3 := (hW s hs).sub (h1.add ((hc s hs).smul h2))
    convert h3 using 1
    · rfl
    simp only [hd_def, map_sub, map_add, map_smul, smul_sub, smul_add]
    rw [smul_comm (c s) (θ s)]
    abel
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K) (a := 0) (b := T)
    (f := d) (f' := fun s => θ s • fderiv ℝ f (x s) (d s))
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (by simp [hd_def, h0, hτ0])
    (fun s hs => by
      have hs' := Ico_subset_Icc_self hs
      calc ‖θ s • fderiv ℝ f (x s) (d s)‖ = ‖(θ s • fderiv ℝ f (x s)) (d s)‖ := rfl
        _ ≤ ‖θ s • fderiv ℝ f (x s)‖ * ‖d s‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ K * ‖d s‖ := mul_le_mul_of_nonneg_right (hK s hs') (norm_nonneg _))
  intro s hs
  exact sub_eq_zero.mp (hzero s hs)

/-- Corollary with the integral clock `c s = c0 + ∫_0^s κ`, where `κ` is continuous on an
open set `J` containing `Icc 0 T`. -/
theorem timeChange_variation_integral {T : ℝ} (hT : 0 ≤ T)
    {f : F → F} {x W Q w : ℝ → F} {θ κ τ : ℝ → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (hTJ : Icc 0 T ⊆ J) (hκ : ContinuousOn κ J)
    (hθ : ∀ s ∈ Icc 0 T, 0 ≤ θ s)
    (hx : ∀ s ∈ Icc 0 T, HasDerivAt x (θ s • f (x s)) s)
    (hW : ∀ s ∈ Icc 0 T,
      HasDerivAt W (θ s • fderiv ℝ f (x s) (W s) + κ s • f (x s)) s)
    (hτ0 : τ 0 = 0) (hτ : ∀ s ∈ Icc 0 T, HasDerivAt τ (θ s) s)
    (hQ : ∀ s ∈ Icc 0 T, Q (τ s) = x s)
    (hw : ∀ t ∈ Icc 0 (τ T), HasDerivAt w (fderiv ℝ f (Q t) (w t)) t)
    (hf : ∀ s ∈ Icc 0 T, DifferentiableAt ℝ f (x s))
    (hM : ContinuousOn (fun s => θ s • fderiv ℝ f (x s)) (Icc 0 T))
    {c0 : ℝ} (h0 : W 0 = w 0 + c0 • f (x 0)) :
    W T = w (τ T) + (c0 + ∫ s in (0:ℝ)..T, κ s) • f (x T) := by
  have hc : ∀ s ∈ Icc 0 T,
      HasDerivAt (fun r => c0 + ∫ u in (0:ℝ)..r, κ u) (κ s) s := by
    intro s hs
    have hsJ : s ∈ J := hTJ hs
    have hsub : uIcc 0 s ⊆ J := by
      rw [uIcc_of_le hs.1]
      exact (Icc_subset_Icc_right hs.2).trans hTJ
    exact (intervalIntegral.integral_hasDerivAt_right ((hκ.mono hsub).intervalIntegrable)
      (hκ.stronglyMeasurableAtFilter hJ s hsJ) (hκ.continuousAt (hJ.mem_nhds hsJ))).const_add c0
  have := timeChange_variation hT hθ hx hW hτ0 hτ hQ hw hc hf hM (by simpa using h0)
    T ⟨hT, le_refl T⟩
  simpa using this

end CollinearScattering.HndTimeChange
