/-
The explicit second-order model.

`line0 e Y u s = Y f + (u s) e` is a pair line with zero longitudinal offset; `PP` is the
primitive of the kernel along it that vanishes at minus infinity. The free-line velocity
perturbation of a configuration `conf e x y` is a sum of time-shifted `PP`'s (`V0c`), and the
model integrand is a sum of time-shifted correlations `cor`.
-/
import CollinearScattering.LongRemainder

open Filter Topology Set

namespace CollinearScattering

/-- Pair line with transverse offset `Y`, relative speed `u`, zero longitudinal offset. -/
noncomputable def line0 (e : Pt) (Y u s : ℝ) : Pt := Y • perp e + (u * s) • e

theorem line0_eq (e : Pt) (Y u s : ℝ) : line0 e Y u s = Y • perp e + s • (u • e) := by
  unfold line0; rw [smul_smul, mul_comm]

theorem line0_eq' (e : Pt) (Y u s : ℝ) :
    line0 e Y u s = (Y • perp e + (0 : ℝ) • e) + s • (u • e) := by
  rw [line0_eq]; simp

theorem hasDerivAt_line0 (e : Pt) (Y u s : ℝ) : HasDerivAt (line0 e Y u) (u • e) s := by
  have h : line0 e Y u = fun x : ℝ => Y • perp e + x • (u • e) := funext (line0_eq e Y u)
  rw [h]
  simpa using ((hasDerivAt_id s).smul_const (u • e)).const_add (Y • perp e)

theorem norm_line0_sq {e : Pt} (he : ‖e‖ = 1) (Y u s : ℝ) :
    ‖line0 e Y u s‖ ^ 2 = Y ^ 2 + (u * s) ^ 2 := by
  have h0 : (inner ℝ (Y • perp e) ((u * s) • e) : ℝ) = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_perp_self]; simp
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
  unfold line0
  rw [sq, h1, norm_smul, norm_smul, norm_perp, he, Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [mul_one]
  rw [← sq, ← sq, sq_abs, sq_abs]

theorem line0_sep {e : Pt} (he : ‖e‖ = 1) {Y u κ₀ : ℝ} (hκ : 0 < κ₀) (hY : 2 * κ₀ ≤ |Y|)
    (hu : 2 * κ₀ ≤ |u|) (s : ℝ) : κ₀ * (1 + |s|) ≤ ‖line0 e Y u s‖ := by
  have hs : 0 ≤ |s| := abs_nonneg s
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [norm_line0_sq he]
  have h1 : 4 * κ₀ ^ 2 ≤ Y ^ 2 := by
    rw [← sq_abs Y]; nlinarith [abs_nonneg Y]
  have h2 : 4 * κ₀ ^ 2 ≤ u ^ 2 := by
    rw [← sq_abs u]; nlinarith [abs_nonneg u]
  have h3 : (1 + |s|) ^ 2 ≤ 2 * (1 + s ^ 2) := by
    nlinarith [sq_nonneg (1 - |s|), sq_abs s]
  have h4 : 4 * κ₀ ^ 2 * s ^ 2 ≤ u ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg s)
  have h5 : κ₀ ^ 2 * (1 + |s|) ^ 2 ≤ κ₀ ^ 2 * (2 * (1 + s ^ 2)) :=
    mul_le_mul_of_nonneg_left h3 (sq_nonneg κ₀)
  calc (κ₀ * (1 + |s|)) ^ 2 = κ₀ ^ 2 * (1 + |s|) ^ 2 := by ring
    _ ≤ Y ^ 2 + (u * s) ^ 2 := by nlinarith

theorem line0_ne_zero {e : Pt} (he : ‖e‖ = 1) {Y u : ℝ} (hY : Y ≠ 0) (s : ℝ) :
    line0 e Y u s ≠ 0 := by
  intro h
  have := norm_line0_sq he Y u s
  rw [h, norm_zero] at this
  have hY2 : 0 < Y ^ 2 := by positivity
  nlinarith [sq_nonneg (u * s)]

theorem norm_pairKernel_line0_le {e : Pt} (he : ‖e‖ = 1) {Y u κ₀ : ℝ} (hκ : 0 < κ₀)
    (hY : 2 * κ₀ ≤ |Y|) (hu : 2 * κ₀ ≤ |u|) (s : ℝ) :
    ‖pairKernel (line0 e Y u s)‖ ≤ (κ₀ ^ 2)⁻¹ * ((1 + |s|) ^ 2)⁻¹ := by
  have hs : 0 ≤ |s| := abs_nonneg s
  have := norm_pairKernel_le (by positivity : 0 < κ₀ * (1 + |s|)) (line0_sep he hκ hY hu s)
  rwa [mul_pow, mul_inv] at this

theorem continuous_pairKernel_line0 {e : Pt} (he : ‖e‖ = 1) {Y : ℝ} (hY : Y ≠ 0) (u : ℝ) :
    Continuous fun s => pairKernel (line0 e Y u s) :=
  continuous_iff_continuousAt.2 fun s =>
    (hasDerivAt_pairKernel (hasDerivAt_line0 e Y u s) (line0_ne_zero he hY s)).continuousAt

/-- Primitive of the kernel along `line0`, vanishing at minus infinity. -/
noncomputable def PP (e : Pt) (Y u s : ℝ) : Pt :=
  (-(1 / u) * ‖line0 e Y u s‖⁻¹) • e + ((1 / Y) * (s * ‖line0 e Y u s‖⁻¹ + |u|⁻¹)) • perp e

theorem hasDerivAt_PP {e : Pt} (he : ‖e‖ = 1) {Y u : ℝ} (hY : Y ≠ 0) (hu : u ≠ 0) (s : ℝ) :
    HasDerivAt (PP e Y u) (pairKernel (line0 e Y u s)) s := by
  have h0 := line0_ne_zero he (u := u) hY
  have hA : HasDerivAt (fun x => ‖line0 e Y u x‖⁻¹)
      (-(inner ℝ (pairKernel (line0 e Y u s)) (u • e) : ℝ)) s :=
    hasDerivAt_inv_norm (hasDerivAt_line0 e Y u s) (h0 s)
  have hB : HasDerivAt (fun x : ℝ => x * ‖line0 e Y u x‖⁻¹)
      (inner ℝ (Y • perp e) (pairKernel (line0 e Y u s)) : ℝ) s := by
    have := hasDerivAt_time_div_norm (d := Y • perp e) (v := u • e) (t := s)
      (by rw [← line0_eq]; exact h0 s)
    simpa only [← line0_eq] using this
  have h1 := ((hA.const_mul (-(1 / u))).smul_const e).fun_add
    (((hB.add_const (|u|⁻¹)).const_mul (1 / Y)).smul_const (perp e))
  refine h1.congr_deriv (Eq.symm ?_)
  conv_lhs => rw [frame_expansion he (pairKernel (line0 e Y u s))]
  rw [inner_smul_right, inner_smul_left, real_inner_comm e]
  simp only [conj_trivial]
  congr 2 <;> field_simp

theorem tendsto_PP_atBot {e : Pt} (he : ‖e‖ = 1) {Y u : ℝ} (hu : u ≠ 0) :
    Tendsto (PP e Y u) atBot (𝓝 0) := by
  have he0 : e ≠ 0 := by
    intro h; rw [h, norm_zero] at he; exact zero_ne_one he
  have hv : u • e ≠ 0 := smul_ne_zero hu he0
  have hfun : (fun s => ‖line0 e Y u s‖⁻¹) = fun s : ℝ => ‖Y • perp e + s • (u • e)‖⁻¹ :=
    funext fun s => by rw [line0_eq]
  have hA : Tendsto (fun s => ‖line0 e Y u s‖⁻¹) atBot (𝓝 0) := by
    rw [hfun]; exact tendsto_inv_norm_line tendsto_abs_atBot_atTop _ hv
  have hB : Tendsto (fun s : ℝ => s * ‖line0 e Y u s‖⁻¹) atBot (𝓝 (-|u|⁻¹)) := by
    have := tendsto_time_div_norm_atBot (d := Y • perp e) hv
    rw [norm_smul, he, mul_one, Real.norm_eq_abs] at this
    simpa only [← line0_eq] using this
  have h1 := ((hA.const_mul (-(1 / u))).smul_const e).add
    (((hB.add_const (|u|⁻¹)).const_mul (1 / Y)).smul_const (perp e))
  have hfun : PP e Y u = fun x => (-(1 / u) * ‖line0 e Y u x‖⁻¹) • e
      + ((1 / Y) * (x * ‖line0 e Y u x‖⁻¹ + |u|⁻¹)) • perp e := rfl
  rw [hfun]
  have hval : (-(1 / u) * 0) • e + ((1 / Y) * (-|u|⁻¹ + |u|⁻¹)) • perp e = 0 := by simp
  rw [hval] at h1
  exact h1

theorem norm_PP_le {e : Pt} (he : ‖e‖ = 1) {Y u κ₀ : ℝ} (hκ : 0 < κ₀) (hY : 2 * κ₀ ≤ |Y|)
    (hu : 2 * κ₀ ≤ |u|) (s : ℝ) : ‖PP e Y u s‖ ≤ 2 * (κ₀ ^ 2)⁻¹ := by
  have hY0 : Y ≠ 0 := abs_pos.mp (by linarith)
  have hu0 : u ≠ 0 := abs_pos.mp (by linarith)
  have := norm_le_of_deriv_decay (W := PP e Y u) (c := (κ₀ ^ 2)⁻¹) (R := 1) (by positivity)
    one_pos (hasDerivAt_PP he hY0 hu0) (norm_pairKernel_line0_le he hκ hY hu)
    (tendsto_PP_atBot he hu0) s
  simpa using this

theorem continuous_PP {e : Pt} (he : ‖e‖ = 1) {Y u : ℝ} (hY : Y ≠ 0) (hu : u ≠ 0) :
    Continuous (PP e Y u) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_PP he hY hu s).continuousAt

/-- Correlation integrand of two pair lines, the second shifted by `d`. -/
noncomputable def cor (e : Pt) (Yα uα Yβ uβ d s : ℝ) : ℝ :=
  inner ℝ (pairKernel (line0 e Yα uα s)) (PP e Yβ uβ (s + d))

theorem exists_total_cor {e : Pt} (he : ‖e‖ = 1) {Yα uα Yβ uβ : ℝ} (hYα : Yα ≠ 0)
    (huα : uα ≠ 0) (hYβ : Yβ ≠ 0) (huβ : uβ ≠ 0) (d : ℝ) :
    ∃ l, HasTotal (cor e Yα uα Yβ uβ d) l := by
  obtain ⟨κ₀, hκ, h1, h2, h3, h4⟩ : ∃ κ₀ : ℝ, 0 < κ₀ ∧ 2 * κ₀ ≤ |Yα| ∧ 2 * κ₀ ≤ |uα| ∧
      2 * κ₀ ≤ |Yβ| ∧ 2 * κ₀ ≤ |uβ| := by
    have a1 := abs_pos.mpr hYα
    have a2 := abs_pos.mpr huα
    have a3 := abs_pos.mpr hYβ
    have a4 := abs_pos.mpr huβ
    refine ⟨min (min |Yα| |uα|) (min |Yβ| |uβ|) / 2, by positivity, ?_, ?_, ?_, ?_⟩
    · linarith [min_le_left (min |Yα| |uα|) (min |Yβ| |uβ|), min_le_left |Yα| |uα|]
    · linarith [min_le_left (min |Yα| |uα|) (min |Yβ| |uβ|), min_le_right |Yα| |uα|]
    · linarith [min_le_right (min |Yα| |uα|) (min |Yβ| |uβ|), min_le_left |Yβ| |uβ|]
    · linarith [min_le_right (min |Yα| |uα|) (min |Yβ| |uβ|), min_le_right |Yβ| |uβ|]
  have hc : Continuous (cor e Yα uα Yβ uβ d) :=
    (continuous_pairKernel_line0 he hYα uα).inner
      ((continuous_PP he hYβ huβ).comp (continuous_id.add continuous_const))
  refine exists_hasTotal (c := (κ₀ ^ 2)⁻¹ * (2 * (κ₀ ^ 2)⁻¹)) hc le_rfl fun s => ?_
  have hb1 := norm_pairKernel_line0_le he hκ h1 h2 s
  have hb2 := norm_PP_le he hκ h3 h4 (s + d)
  have hs : 0 ≤ |s| := abs_nonneg s
  calc ‖cor e Yα uα Yβ uβ d s‖ ≤ ‖pairKernel (line0 e Yα uα s)‖ * ‖PP e Yβ uβ (s + d)‖ :=
        norm_inner_le_norm _ _
    _ ≤ ((κ₀ ^ 2)⁻¹ * ((1 + |s|) ^ 2)⁻¹) * (2 * (κ₀ ^ 2)⁻¹) :=
        mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
    _ = (κ₀ ^ 2)⁻¹ * (2 * (κ₀ ^ 2)⁻¹) * ((1 + |s|) ^ 2)⁻¹ := by ring

open Classical in
/-- The total of the correlation integrand (junk value if it does not exist). -/
noncomputable def Jtot (e : Pt) (Yα uα Yβ uβ d : ℝ) : ℝ :=
  if h : ∃ l, HasTotal (cor e Yα uα Yβ uβ d) l then h.choose else 0

theorem hasTotal_cor {e : Pt} (he : ‖e‖ = 1) {Yα uα Yβ uβ : ℝ} (hYα : Yα ≠ 0)
    (huα : uα ≠ 0) (hYβ : Yβ ≠ 0) (huβ : uβ ≠ 0) (d : ℝ) :
    HasTotal (cor e Yα uα Yβ uβ d) (Jtot e Yα uα Yβ uβ d) := by
  have h := exists_total_cor he hYα huα hYβ huβ d
  unfold Jtot
  rw [dif_pos h]
  exact h.choose_spec

end CollinearScattering
