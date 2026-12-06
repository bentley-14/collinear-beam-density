/-
Generic tools for the existence proof: bounds for a function whose derivative decays like
`c / (R + |t|)²` and which vanishes at minus infinity, and the construction of the first and
second primitives of such a derivative.
-/
import CollinearScattering.Deflection

open Filter Topology Set MeasureTheory

namespace CollinearScattering

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `W' = w`, `‖w t‖ ≤ c / (R + |t|)²` and `W → 0` at minus infinity, then `‖W‖ ≤ 2 c / R`. -/
theorem norm_le_of_deriv_decay {W w : ℝ → E} {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R)
    (hW : ∀ t, HasDerivAt W (w t) t) (hw : ∀ t, ‖w t‖ ≤ c * ((R + |t|) ^ 2)⁻¹)
    (hlim : Tendsto W atBot (𝓝 0)) (t : ℝ) : ‖W t‖ ≤ 2 * c / R := by
  have hRinv : 0 ≤ R⁻¹ := by positivity
  have hpast : ∀ t, t ≤ 0 → ‖W t‖ ≤ c * R⁻¹ := by
    intro t ht
    have hl : Tendsto (fun s => ‖W t - W s‖) atBot (𝓝 ‖W t - 0‖) :=
      (tendsto_const_nhds.sub hlim).norm
    rw [sub_zero] at hl
    refine le_of_tendsto hl ?_
    filter_upwards [eventually_le_atBot t] with s hs
    have key := norm_sub_le_of_norm_deriv_le (f := W) (f' := w)
      (B := fun x => c * (R - x)⁻¹) (B' := fun x => c * ((R - x) ^ 2)⁻¹) hs
      (fun x _ => hW x)
      (fun x hx => (hasDerivAt_inv_sub (by linarith [hx.2] : R - x ≠ 0)).const_mul _)
      (fun x hx => by
        have := hw x
        rwa [abs_of_nonpos (le_trans hx.2 ht), ← sub_eq_add_neg] at this)
    have h1 : 0 ≤ (R - s)⁻¹ := by
      have : 0 < R - s := by linarith
      positivity
    have h2 : (R - t)⁻¹ ≤ R⁻¹ := inv_anti₀ hR (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h1 hc
    have h4 := mul_le_mul_of_nonneg_left h2 hc
    linarith
  rcases le_total t 0 with ht | ht
  · have := hpast t ht
    rw [div_eq_mul_inv]; nlinarith [mul_nonneg hc hRinv]
  · have key := norm_sub_le_of_norm_deriv_le (f := W) (f' := w)
      (B := fun x => c * (-(R + x)⁻¹)) (B' := fun x => c * ((R + x) ^ 2)⁻¹) ht
      (fun x _ => hW x)
      (fun x hx => (hasDerivAt_neg_inv_add (by linarith [hx.1] : R + x ≠ 0)).const_mul _)
      (fun x hx => by
        have := hw x
        rwa [abs_of_nonneg hx.1] at this)
    have h0 := hpast 0 le_rfl
    have h1 : 0 ≤ (R + t)⁻¹ := by
      have : 0 < R + t := by linarith
      positivity
    have h3 := mul_le_mul_of_nonneg_left h1 hc
    simp only [add_zero] at key
    have h5 : ‖W t‖ ≤ ‖W t - W 0‖ + ‖W 0‖ := by
      calc ‖W t‖ = ‖(W t - W 0) + W 0‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    rw [div_eq_mul_inv]
    nlinarith

/-- If `Z' = W`, `‖W‖ ≤ K` and `Z 0 = 0`, then `‖Z t‖ ≤ K |t|`. -/
theorem norm_le_mul_abs_of_deriv_le {Z W : ℝ → E} {K : ℝ}
    (hZ : ∀ t, HasDerivAt Z (W t) t) (hW : ∀ t, ‖W t‖ ≤ K) (h0 : Z 0 = 0) (t : ℝ) :
    ‖Z t‖ ≤ K * |t| := by
  have hB : ∀ x : ℝ, HasDerivAt (fun y : ℝ => K * y) K x := fun x => by
    simpa using (hasDerivAt_id x).const_mul K
  rcases le_total 0 t with ht | ht
  · have key := norm_sub_le_of_norm_deriv_le (f := Z) (f' := W)
      (B := fun y => K * y) (B' := fun _ => K) ht (fun x _ => hZ x) (fun x _ => hB x)
      (fun x _ => hW x)
    rw [h0, sub_zero] at key
    rw [abs_of_nonneg ht]; simpa using key
  · have key := norm_sub_le_of_norm_deriv_le (f := Z) (f' := W)
      (B := fun y => K * y) (B' := fun _ => K) ht (fun x _ => hZ x) (fun x _ => hB x)
      (fun x _ => hW x)
    rw [h0, zero_sub, norm_neg] at key
    rw [abs_of_nonpos ht]; simp only [mul_zero] at key; linarith

/-- First and second primitives of a continuous function decaying like `c / (R + |t|)²`. -/
theorem exists_primitives [CompleteSpace E] {f : ℝ → E} {c R : ℝ} (hf : Continuous f)
    (hR : 1 ≤ R) (hb : ∀ u, ‖f u‖ ≤ c * ((R + |u|) ^ 2)⁻¹) :
    ∃ V Z : ℝ → E, (∀ t, HasDerivAt V (f t) t) ∧ (∀ t, HasDerivAt Z (V t) t) ∧ Z 0 = 0 ∧
      Tendsto V atBot (𝓝 0) ∧ ∃ l, Tendsto V atTop (𝓝 l) := by
  have hc : 0 ≤ c := by
    have h := (norm_nonneg (f 0)).trans (hb 0)
    have : 0 < ((R + |(0:ℝ)|) ^ 2)⁻¹ := by positivity
    exact nonneg_of_mul_nonneg_left h this
  have hint : Integrable f := by
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul c) hf.aestronglyMeasurable
      (Eventually.of_forall fun u => (hb u).trans ?_)
    apply mul_le_mul_of_nonneg_left _ hc
    apply inv_anti₀ (by positivity)
    nlinarith [abs_nonneg u, sq_abs u]
  set I0 : E := ∫ u in Iic (0:ℝ), f u with hI0
  set V : ℝ → E := fun s => I0 + ∫ u in (0:ℝ)..s, f u with hV
  have hVd : ∀ t, HasDerivAt V (f t) t := fun t =>
    ((hf.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add I0
  have hVc : Continuous V := continuous_iff_continuousAt.2 fun t => (hVd t).continuousAt
  refine ⟨V, fun t => ∫ s in (0:ℝ)..t, V s, hVd,
    fun t => (hVc.integral_hasStrictDerivAt 0 t).hasDerivAt, by simp, ?_, ?_⟩
  · have h1 : Tendsto (fun s : ℝ => ∫ u in s..(0:ℝ), f u) atBot (𝓝 I0) :=
      intervalIntegral_tendsto_integral_Iic 0 hint.integrableOn tendsto_id
    have h2 : Tendsto (fun s : ℝ => I0 - ∫ u in s..(0:ℝ), f u) atBot (𝓝 (I0 - I0)) :=
      tendsto_const_nhds.sub h1
    rw [sub_self] at h2
    refine h2.congr fun s => ?_
    simp only [hV]
    rw [intervalIntegral.integral_symm, sub_neg_eq_add]
  · refine ⟨I0 + ∫ u in Ioi (0:ℝ), f u, tendsto_const_nhds.add ?_⟩
    exact intervalIntegral_tendsto_integral_Ioi 0 hint.integrableOn tendsto_id

end CollinearScattering
