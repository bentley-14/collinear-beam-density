/-
The correlation total `Jtot` is, near the base geometry `Y = u` and shift `0`,
approximately linear in the shift, with slope `sg uα * sg uβ * J0`, where `J0 > 0` is the total
of `‖g(f + s e)‖²` and `sg u = u / |u|³`.
-/
import CollinearScattering.ModelTotal

open Filter Topology Set

namespace CollinearScattering

/-- A positive integrand has a positive total. -/
theorem HasTotal.pos {f : ℝ → ℝ} {l : ℝ} (hf : HasTotal f l) (hpos : ∀ t, 0 < f t) : 0 < l := by
  obtain ⟨W, hW, h0, h1⟩ := hf
  have hmono : Monotone W :=
    monotone_of_deriv_nonneg (fun t => (hW t).differentiableAt)
      (fun t => by rw [(hW t).deriv]; exact (hpos t).le)
  have hW0 : 0 ≤ W 0 :=
    le_of_tendsto h0 ((eventually_le_atBot 0).mono fun s hs => hmono hs)
  have hl : W 1 ≤ l :=
    ge_of_tendsto h1 ((eventually_ge_atTop 1).mono fun s hs => hmono hs)
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope W f (zero_lt_one)
    (continuous_iff_continuousAt.2 fun t => (hW t).continuousAt).continuousOn
    (fun x _ => hW x)
  have : 0 < W 1 - W 0 := by
    have := hpos c
    rw [hc] at this
    simpa using this
  linarith

section Scaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `sg u = u / |u|³`, that is `sign u / u²`. -/
noncomputable def sg (u : ℝ) : ℝ := u * (|u| ^ 3)⁻¹

theorem pairKernel_smul (c : ℝ) (z : E) : pairKernel (c • z) = sg c • pairKernel z := by
  unfold pairKernel sg
  rw [norm_smul, Real.norm_eq_abs, mul_pow, mul_inv, smul_smul, smul_smul]
  congr 1
  ring

end Scaling

theorem line0_base (e : Pt) (u s : ℝ) : line0 e u u s = u • line0 e 1 1 s := by
  unfold line0
  rw [smul_add, smul_smul, smul_smul]
  simp

open Classical in
/-- The total of `‖g(f + s e)‖²`. -/
noncomputable def J0 (e : Pt) : ℝ :=
  if h : ∃ l, HasTotal (fun s => ‖pairKernel (line0 e 1 1 s)‖ ^ 2) l then h.choose else 0

theorem hasTotal_J0 {e : Pt} (he : ‖e‖ = 1) :
    HasTotal (fun s => ‖pairKernel (line0 e 1 1 s)‖ ^ 2) (J0 e) := by
  have hκ : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : 2 * (1 / 2 : ℝ) ≤ |(1 : ℝ)| := by norm_num
  have hex : ∃ l, HasTotal (fun s => ‖pairKernel (line0 e 1 1 s)‖ ^ 2) l := by
    refine exists_hasTotal (c := (((1 / 2 : ℝ) ^ 2)⁻¹) ^ 2)
      ((continuous_pairKernel_line0 he one_ne_zero 1).norm.pow 2) le_rfl fun s => ?_
    have hb := norm_pairKernel_line0_le he hκ h1 h1 s
    have hs : 0 ≤ |s| := abs_nonneg s
    have hi : ((1 + |s|) ^ 2)⁻¹ ≤ 1 := by
      apply inv_le_one_of_one_le₀
      nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖pairKernel (line0 e 1 1 s)‖ ^ 2
        ≤ (((1 / 2 : ℝ) ^ 2)⁻¹ * ((1 + |s|) ^ 2)⁻¹) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = (((1 / 2 : ℝ) ^ 2)⁻¹) ^ 2 * ((1 + |s|) ^ 2)⁻¹ * ((1 + |s|) ^ 2)⁻¹ := by ring
      _ ≤ (((1 / 2 : ℝ) ^ 2)⁻¹) ^ 2 * ((1 + |s|) ^ 2)⁻¹ * 1 := by gcongr
      _ = _ := by ring
  unfold J0
  rw [dif_pos hex]
  exact hex.choose_spec

theorem J0_pos {e : Pt} (he : ‖e‖ = 1) : 0 < J0 e := by
  refine (hasTotal_J0 he).pos fun s => ?_
  have h0 := line0_ne_zero he (Y := 1) (u := 1) one_ne_zero s
  have : pairKernel (line0 e 1 1 s) ≠ 0 := by
    unfold pairKernel
    exact smul_ne_zero (inv_ne_zero (pow_ne_zero 3 (norm_ne_zero_iff.mpr h0))) h0
  positivity

/-- Total of the base correlation of two kernels. -/
theorem total_base_kernels {e : Pt} (he : ‖e‖ = 1) (uα uβ : ℝ) :
    HasTotal (fun s => (inner ℝ (pairKernel (line0 e uα uα s)) (pairKernel (line0 e uβ uβ s)) : ℝ))
      (sg uα * sg uβ * J0 e) := by
  refine ((hasTotal_J0 he).const_mul (sg uα * sg uβ)).congr fun s => ?_
  rw [line0_base e uα, line0_base e uβ, pairKernel_smul, pairKernel_smul, inner_smul_left,
    inner_smul_right, real_inner_self_eq_norm_sq]
  simp only [conj_trivial]
  ring

theorem two_point_alg {κ₀ τ a b D : ℝ} (hκ : 0 < κ₀) (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hD : 0 ≤ D) :
    (κ₀ ^ 2)⁻¹ * ((1 + τ) ^ 2)⁻¹ * (4 * a / (κ₀ / 2 * (1 + τ)) ^ 3 * D)
        + D * (4 * b / (κ₀ * (1 + τ)) ^ 3 * ((κ₀ ^ 2)⁻¹ * ((1 + τ) ^ 2)⁻¹))
      ≤ (32 * a + 4 * b) / κ₀ ^ 5 * D * ((1 + τ) ^ 2)⁻¹ := by
  have hP : 0 < 1 + τ := by linarith
  have hi : ((1 + τ) ^ 3)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    have : (1 : ℝ) ≤ 1 + τ := by linarith
    calc (1 : ℝ) = 1 ^ 3 := by norm_num
      _ ≤ (1 + τ) ^ 3 := pow_le_pow_left₀ zero_le_one this 3
  have e1 : (κ₀ ^ 2)⁻¹ * ((1 + τ) ^ 2)⁻¹ * (4 * a / (κ₀ / 2 * (1 + τ)) ^ 3 * D)
        + D * (4 * b / (κ₀ * (1 + τ)) ^ 3 * ((κ₀ ^ 2)⁻¹ * ((1 + τ) ^ 2)⁻¹))
      = (32 * a + 4 * b) / κ₀ ^ 5 * D * ((1 + τ) ^ 2)⁻¹ * ((1 + τ) ^ 3)⁻¹ := by
    have h1 : κ₀ ≠ 0 := hκ.ne'
    have h2 : 1 + τ ≠ 0 := hP.ne'
    field_simp
    ring
  rw [e1]
  have hnn : 0 ≤ (32 * a + 4 * b) / κ₀ ^ 5 * D * ((1 + τ) ^ 2)⁻¹ := by positivity
  calc _ ≤ (32 * a + 4 * b) / κ₀ ^ 5 * D * ((1 + τ) ^ 2)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hi hnn
    _ = _ := mul_one _

/-- **Two-point linearization of the correlation total in the shift.** -/
theorem Jtot_two_point {e : Pt} (he : ‖e‖ = 1) {Yα uα Yβ uβ κ₀ δd d d' : ℝ} (hκ : 0 < κ₀)
    (hYα : 2 * κ₀ ≤ |Yα|) (huα : 2 * κ₀ ≤ |uα|) (hYβ : 2 * κ₀ ≤ |Yβ|) (huβ : 2 * κ₀ ≤ |uβ|)
    (hd : |d| ≤ δd) (hd' : |d'| ≤ δd) (hδ : δd ≤ 1 / 2) :
    |Jtot e Yα uα Yβ uβ d - Jtot e Yα uα Yβ uβ d' - (d - d') * (sg uα * sg uβ * J0 e)|
      ≤ 2 * ((32 * (|Yβ - uβ| + |uβ| * δd) + 4 * |Yα - uα|) / κ₀ ^ 5 * |d - d'|) := by
  have hYα0 : Yα ≠ 0 := abs_pos.mp (by linarith)
  have huα0 : uα ≠ 0 := abs_pos.mp (by linarith)
  have hYβ0 : Yβ ≠ 0 := abs_pos.mp (by linarith)
  have huβ0 : uβ ≠ 0 := abs_pos.mp (by linarith)
  have hδ0 : 0 ≤ δd := (abs_nonneg d).trans hd
  have htot := ((hasTotal_cor he hYα0 huα0 hYβ0 huβ0 d).sub
    (hasTotal_cor he hYα0 huα0 hYβ0 huβ0 d')).sub
    ((total_base_kernels he uα uβ).const_mul (d - d'))
  have key := htot.norm_le
    (c := (32 * (|Yβ - uβ| + |uβ| * δd) + 4 * |Yα - uα|) / κ₀ ^ 5 * |d - d'|) (R := 1)
    (by positivity) one_pos (fun s => ?_)
  · rw [Real.norm_eq_abs] at key
    linarith
  rw [Real.norm_eq_abs]
  have hs : 0 ≤ |s| := abs_nonneg s
  set gα := pairKernel (line0 e Yα uα s) with hgα
  set gα0 := pairKernel (line0 e uα uα s) with hgα0
  set gβ0 := pairKernel (line0 e uβ uβ s) with hgβ0
  have hsplit : cor e Yα uα Yβ uβ d s - cor e Yα uα Yβ uβ d' s - (d - d') * (inner ℝ gα0 gβ0 : ℝ)
      = (inner ℝ gα (PP e Yβ uβ (s + d) - PP e Yβ uβ (s + d') - (d - d') • gβ0) : ℝ)
        + (d - d') * (inner ℝ (gα - gα0) gβ0 : ℝ) := by
    unfold cor
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_sub_left]
    ring
  rw [hsplit]
  -- bounds
  have hbα := norm_pairKernel_line0_le he hκ hYα huα s
  have hbβ0 := norm_pairKernel_line0_le he hκ huβ huβ s
  have hr1 : 0 < κ₀ * (1 + |s|) := by positivity
  have hr2 : 0 < κ₀ / 2 * (1 + |s|) := by positivity
  -- part 2: gα - gα0
  have h2 : ‖gα - gα0‖ ≤ 4 * |Yα - uα| / (κ₀ * (1 + |s|)) ^ 3 := by
    have h := pairKernel_sub_le hr1 (line0_sep he hκ hYα huα s) (line0_sep he hκ huα huα s)
    have e1 : line0 e Yα uα s - line0 e uα uα s = (Yα - uα) • perp e := by
      unfold line0; rw [sub_smul]; abel
    rw [e1, norm_smul, norm_perp, he, mul_one, Real.norm_eq_abs] at h
    exact h
  -- part 1: mean value in the shift
  have hM : ∀ τ ∈ Icc (-δd) δd, ‖pairKernel (line0 e Yβ uβ (s + τ)) - gβ0‖
      ≤ 4 * (|Yβ - uβ| + |uβ| * δd) / (κ₀ / 2 * (1 + |s|)) ^ 3 := by
    intro τ hτ
    have hτa : |τ| ≤ δd := abs_le.mpr hτ
    have hsep1 : κ₀ / 2 * (1 + |s|) ≤ ‖line0 e Yβ uβ (s + τ)‖ := by
      have h := line0_sep he hκ hYβ huβ (s + τ)
      have h3 : |s| - |τ| ≤ |s + τ| := by
        have := abs_sub_abs_le_abs_sub s (-τ)
        simpa [abs_neg] using this
      have : κ₀ / 2 * (1 + |s|) ≤ κ₀ * (1 + |s + τ|) := by nlinarith
      linarith
    have hsep2 : κ₀ / 2 * (1 + |s|) ≤ ‖line0 e uβ uβ s‖ := by
      have h := line0_sep he hκ huβ huβ s
      nlinarith
    have h := pairKernel_sub_le hr2 hsep1 hsep2
    have e1 : line0 e Yβ uβ (s + τ) - line0 e uβ uβ s
        = (Yβ - uβ) • perp e + (uβ * τ) • e := by
      unfold line0
      rw [sub_smul, mul_add, add_smul]; abel
    have hn : ‖line0 e Yβ uβ (s + τ) - line0 e uβ uβ s‖ ≤ |Yβ - uβ| + |uβ| * δd := by
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_perp, he, mul_one, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul]
      have := mul_le_mul_of_nonneg_left hτa (abs_nonneg uβ)
      linarith
    have hr3 : 0 < (κ₀ / 2 * (1 + |s|)) ^ 3 := by positivity
    exact h.trans (div_le_div_of_nonneg_right (by linarith) hr3.le)
  have hφ : ∀ τ ∈ Icc (-δd) δd, HasDerivWithinAt
      (fun τ : ℝ => PP e Yβ uβ (s + τ) - τ • gβ0)
      (pairKernel (line0 e Yβ uβ (s + τ)) - gβ0) (Icc (-δd) δd) τ := by
    intro τ _
    have h1 : HasDerivAt (fun τ : ℝ => PP e Yβ uβ (s + τ)) (pairKernel (line0 e Yβ uβ (s + τ))) τ :=
      (hasDerivAt_PP he hYβ0 huβ0 (s + τ)).comp_const_add s τ
    have h2 : HasDerivAt (fun τ : ℝ => τ • gβ0) gβ0 τ := by
      simpa using (hasDerivAt_id τ).smul_const gβ0
    exact (h1.sub h2).hasDerivWithinAt
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ hM (convex_Icc _ _)
    (abs_le.mp hd') (abs_le.mp hd)
  have e2 : (PP e Yβ uβ (s + d) - d • gβ0) - (PP e Yβ uβ (s + d') - d' • gβ0)
      = PP e Yβ uβ (s + d) - PP e Yβ uβ (s + d') - (d - d') • gβ0 := by
    rw [sub_smul]; abel
  rw [e2, Real.norm_eq_abs] at hmv
  have t1 : |(inner ℝ gα (PP e Yβ uβ (s + d) - PP e Yβ uβ (s + d') - (d - d') • gβ0) : ℝ)|
      ≤ (κ₀ ^ 2)⁻¹ * ((1 + |s|) ^ 2)⁻¹
        * (4 * (|Yβ - uβ| + |uβ| * δd) / (κ₀ / 2 * (1 + |s|)) ^ 3 * |d - d'|) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hbα hmv (norm_nonneg _) (by positivity))
  have t2 : |(d - d') * (inner ℝ (gα - gα0) gβ0 : ℝ)|
      ≤ |d - d'| * (4 * |Yα - uα| / (κ₀ * (1 + |s|)) ^ 3 * ((κ₀ ^ 2)⁻¹ * ((1 + |s|) ^ 2)⁻¹)) := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h2 hbβ0 (norm_nonneg _) (by positivity))
  refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
  exact two_point_alg hκ hs (by positivity) (abs_nonneg _) (abs_nonneg _)

end CollinearScattering
