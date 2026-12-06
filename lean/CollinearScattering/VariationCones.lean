import CollinearScattering.ThreeBodyCertificate
import CollinearScattering.ConeCurves

/-!
# Variations along an orbit near a rest point lie in the invariant cones

Setting of `ManifoldOrbits.lean`: a field `F` on `E`, a rest point `p`, adapted coordinates
`W (x - p) = (u, s)` in which the field is `(gu, gs)`. `RestData` collects the hypotheses of the
manifold theorems in derivative form (those of `Perron.Hyp.of_fderiv`): on the closed ball of
radius `ρ` the derivatives of `gu`, `gs` differ from the reference linear parts `A`, `D` by at
most `ℓ` in operator norm. These are what a program checks with interval arithmetic.

Under these hypotheses, for a solution `w` of the variational equation `w' = DF(x(t)) w` along a
curve `x` that stays in the ball:

* `variation_backward`: if `x` stays in the ball and `w` is bounded for all `t ≤ 0`, then `w(0)`
  lies in the cone `|w_s| ≤ L |w_u|`, and `w(0) = 0` forces `w = 0` on `(-∞, 0]`;
* `variation_forward`: the same for `t ≥ T` and the cone `|w_u| ≤ L |w_s|`.

So the tangent vectors of the local unstable (stable) manifold are the only initial values of
variations that stay bounded in the past (future), and they lie in the cone that the boundary
value problem of the computer-assisted part uses at the two ends. No differentiability of the
manifolds or of the flow is used.
-/

namespace CollinearScattering

open Set Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

namespace Cone

variable {u : ℝ → X} {s : ℝ → Y} {du : ℝ → X} {ds : ℝ → Y} {I : Set ℝ} {a b e₁ e₂ L : ℝ}

/-- Reversal of time exchanges the two components and the two pairs of constants. -/
lemma CurveCone.reverse (h : CurveCone u s du ds I a b e₁ e₂) :
    CurveCone (fun t => s (-t)) (fun t => u (-t)) (fun t => -ds (-t)) (fun t => -du (-t))
      {t | -t ∈ I} b a e₂ e₁ := by
  refine ⟨fun t ht => hasDerivAt_comp_neg (h.ds_at (-t) ht),
    fun t ht => hasDerivAt_comp_neg (h.du_at (-t) ht), fun t ht => ?_, fun t ht => ?_⟩
  · have h1 := h.ineq_s (-t) ht
    simp only [inner_neg_right]
    linarith
  · have h1 := h.ineq_u (-t) ht
    simp only [inner_neg_right]
    linarith

/-- **A curve with bounded `u` for all later times lies in the cone `|u| ≤ L |s|`.** -/
theorem CurveCone.cone_of_bounded_forward {t₀ : ℝ} (h : CurveCone u s du ds (Ici t₀) a b e₁ e₂)
    (hL : 0 < L) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (h1 : e₁ < a * L) (h2 : e₂ * L < b)
    {R : ℝ} (hR : ∀ t ≥ t₀, ‖u t‖ ≤ R) : ‖u t₀‖ ≤ L * ‖s t₀‖ := by
  have hr : CurveCone (fun t => s (-t)) (fun t => u (-t)) (fun t => -ds (-t))
      (fun t => -du (-t)) (Iic (-t₀)) b a e₂ e₁ :=
    h.reverse.mono (fun t ht => by
      simp only [mem_Iic] at ht
      simp only [mem_setOf_eq, mem_Ici]
      linarith)
  have := hr.cone_of_bounded hL he₂ he₁ h1 h2 (R := R) (fun t ht => hR (-t) (by linarith))
  simpa using this

/-- **Inside the cone `|u| ≤ L |s|`, `|s|` decays at least at the rate `b - e₂ L`.** -/
theorem CurveCone.s_decay {t₀ : ℝ} (h : CurveCone u s du ds (Ici t₀) a b e₁ e₂)
    (he₂ : 0 ≤ e₂) (hcone : ∀ t ≥ t₀, ‖u t‖ ≤ L * ‖s t‖) {t₁ : ℝ} (h01 : t₀ ≤ t₁) :
    ‖s t₁‖ * Real.exp ((b - e₂ * L) * (t₁ - t₀)) ≤ ‖s t₀‖ := by
  have hr : CurveCone (fun t => s (-t)) (fun t => u (-t)) (fun t => -ds (-t))
      (fun t => -du (-t)) (Iic (-t₀)) b a e₂ e₁ :=
    h.reverse.mono (fun t ht => by
      simp only [mem_Iic] at ht
      simp only [mem_setOf_eq, mem_Ici]
      linarith)
  have h1 := hr.u_growth (L := L) (convex_Iic (-t₀)) he₂
    (fun t ht => hcone (-t) (by simp only [mem_Iic] at ht; linarith))
    (mem_Iic.mpr (by linarith : -t₁ ≤ -t₀)) (mem_Iic.mpr le_rfl) (by linarith : -t₁ ≤ -t₀)
  have e : -t₀ - -t₁ = t₁ - t₀ := by ring
  simp only [neg_neg] at h1
  rw [e] at h1
  exact h1

end Cone

/-- The hypotheses of the manifold theorems in derivative form, on the closed ball of radius
`ρ` in the adapted coordinates of a rest point. -/
structure RestData (gu : X × Y → X) (gs : X × Y → Y) (A : X →L[ℝ] X) (D : Y →L[ℝ] Y)
    (Du : X × Y → (X × Y →L[ℝ] X)) (Ds : X × Y → (X × Y →L[ℝ] Y)) (a b ℓ ρ : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hρ : 0 ≤ ρ
  hℓ : 0 ≤ ℓ
  hℓa : ℓ < a
  hℓb : ℓ < b
  hA : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪x, A x⟫
  hD : ∀ y, ⟪y, D y⟫ ≤ -b * ‖y‖ ^ 2
  hgu : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, HasFDerivAt gu (Du z) z
  hgs : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, HasFDerivAt gs (Ds z) z
  hbu : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ,
    ‖Du z - A.comp (ContinuousLinearMap.fst ℝ X Y)‖ ≤ ℓ
  hbs : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ,
    ‖Ds z - D.comp (ContinuousLinearMap.snd ℝ X Y)‖ ≤ ℓ
  h0u : gu 0 = 0
  h0s : gs 0 = 0

section restdata

variable {gu : X × Y → X} {gs : X × Y → Y} {A : X →L[ℝ] X} {D : Y →L[ℝ] Y}
  {Du : X × Y → (X × Y →L[ℝ] X)} {Ds : X × Y → (X × Y →L[ℝ] Y)} {a b ℓ ρ : ℝ}

/-- The hypotheses of the manifold theorems. -/
theorem RestData.hyp [CompleteSpace X] [CompleteSpace Y]
    (h : RestData gu gs A D Du Ds a b ℓ ρ) :
    Perron.Hyp A D (fun z => gu z - A z.1) (fun z => gs z - D z.2) a b ℓ ρ :=
  Perron.Hyp.of_fderiv h.ha h.hb h.hρ h.hℓ h.hℓa h.hℓb h.hA h.hD h.hgu h.hgs h.hbu h.hbs
    h.h0u h.h0s

lemma norm_le_fst_add_snd (ω : X × Y) : ‖ω‖ ≤ ‖ω.1‖ + ‖ω.2‖ := by
  rw [Prod.norm_def]
  exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)

/-- The cone inequality for the unstable block of the derivative. -/
lemma RestData.ineq_u (h : RestData gu gs A D Du Ds a b ℓ ρ) {z : X × Y}
    (hz : z ∈ Metric.closedBall (0 : X × Y) ρ) (ω : X × Y) :
    (a - ℓ) * ‖ω.1‖ ^ 2 - ℓ * ‖ω.1‖ * ‖ω.2‖ ≤ ⟪ω.1, Du z ω⟫ := by
  have h1 := h.hA ω.1
  have h2 : Du z ω = A ω.1 + (Du z - A.comp (ContinuousLinearMap.fst ℝ X Y)) ω := by simp
  have h3 : ‖(Du z - A.comp (ContinuousLinearMap.fst ℝ X Y)) ω‖ ≤ ℓ * (‖ω.1‖ + ‖ω.2‖) :=
    le_trans (ContinuousLinearMap.le_opNorm _ _)
      (mul_le_mul (h.hbu z hz) (norm_le_fst_add_snd ω) (norm_nonneg _) h.hℓ)
  have h4 : -(‖ω.1‖ * ‖(Du z - A.comp (ContinuousLinearMap.fst ℝ X Y)) ω‖)
      ≤ ⟪ω.1, (Du z - A.comp (ContinuousLinearMap.fst ℝ X Y)) ω⟫ :=
    neg_le_of_abs_le (abs_real_inner_le_norm _ _)
  have h5 : ‖ω.1‖ * ‖(Du z - A.comp (ContinuousLinearMap.fst ℝ X Y)) ω‖
      ≤ ‖ω.1‖ * (ℓ * (‖ω.1‖ + ‖ω.2‖)) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
  rw [h2, inner_add_right]
  nlinarith

/-- The cone inequality for the stable block of the derivative. -/
lemma RestData.ineq_s (h : RestData gu gs A D Du Ds a b ℓ ρ) {z : X × Y}
    (hz : z ∈ Metric.closedBall (0 : X × Y) ρ) (ω : X × Y) :
    ⟪ω.2, Ds z ω⟫ ≤ -(b - ℓ) * ‖ω.2‖ ^ 2 + ℓ * ‖ω.1‖ * ‖ω.2‖ := by
  have h1 := h.hD ω.2
  have h2 : Ds z ω = D ω.2 + (Ds z - D.comp (ContinuousLinearMap.snd ℝ X Y)) ω := by simp
  have h3 : ‖(Ds z - D.comp (ContinuousLinearMap.snd ℝ X Y)) ω‖ ≤ ℓ * (‖ω.1‖ + ‖ω.2‖) :=
    le_trans (ContinuousLinearMap.le_opNorm _ _)
      (mul_le_mul (h.hbs z hz) (norm_le_fst_add_snd ω) (norm_nonneg _) h.hℓ)
  have h4 : ⟪ω.2, (Ds z - D.comp (ContinuousLinearMap.snd ℝ X Y)) ω⟫
      ≤ ‖ω.2‖ * ‖(Ds z - D.comp (ContinuousLinearMap.snd ℝ X Y)) ω‖ := real_inner_le_norm _ _
  have h5 : ‖ω.2‖ * ‖(Ds z - D.comp (ContinuousLinearMap.snd ℝ X Y)) ω‖
      ≤ ‖ω.2‖ * (ℓ * (‖ω.1‖ + ‖ω.2‖)) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
  rw [h2, inner_add_right]
  nlinarith

variable {F : E → E} {p : E} {W : E ≃L[ℝ] X × Y}

/-- The derivative of the field in terms of the derivative of its adapted form. -/
lemma fderiv_of_conjugate (hconj : Conjugate F p W gu gs) {x : E}
    {Du₀ : X × Y →L[ℝ] X} {Ds₀ : X × Y →L[ℝ] Y}
    (hgu : HasFDerivAt gu Du₀ (W (x - p))) (hgs : HasFDerivAt gs Ds₀ (W (x - p))) (v : E) :
    fderiv ℝ F x v = W.symm (Du₀ (W v), Ds₀ (W v)) := by
  have hF : F = fun y => W.symm (gu (W y - W p), gs (W y - W p)) := by
    funext y
    have h := hconj y
    rw [map_sub] at h
    rw [← h, ContinuousLinearEquiv.symm_apply_apply]
  have hin : HasFDerivAt (fun y : E => W y - W p) (W : E →L[ℝ] X × Y) x :=
    (W : E →L[ℝ] X × Y).hasFDerivAt.sub_const (W p)
  have e : W x - W p = W (x - p) := (map_sub W x p).symm
  have h1 : HasFDerivAt (fun y : E => gu (W y - W p)) (Du₀.comp (W : E →L[ℝ] X × Y)) x := by
    have hgu' : HasFDerivAt gu Du₀ (W x - W p) := by rw [e]; exact hgu
    exact hgu'.comp x hin
  have h2 : HasFDerivAt (fun y : E => gs (W y - W p)) (Ds₀.comp (W : E →L[ℝ] X × Y)) x := by
    have hgs' : HasFDerivAt gs Ds₀ (W x - W p) := by rw [e]; exact hgs
    exact hgs'.comp x hin
  have h3 := (W.symm : X × Y →L[ℝ] E).hasFDerivAt.comp x (h1.prodMk h2)
  have h4 : HasFDerivAt F ((W.symm : X × Y →L[ℝ] E).comp
      ((Du₀.comp (W : E →L[ℝ] X × Y)).prod (Ds₀.comp (W : E →L[ℝ] X × Y)))) x := by
    rw [hF]; exact h3
  rw [h4.fderiv]
  rfl

/-- **A variation in adapted coordinates satisfies the cone inequalities** while the base curve
stays in the ball. -/
theorem variation_curveCone (hconj : Conjugate F p W gu gs)
    (hd : RestData gu gs A D Du Ds a b ℓ ρ) {I : Set ℝ} {x : ℝ → E}
    (hx : ∀ t ∈ I, W (x t - p) ∈ Metric.closedBall (0 : X × Y) ρ) {w : ℝ → E}
    (hw : ∀ t ∈ I, HasDerivAt w (fderiv ℝ F (x t) (w t)) t) :
    Cone.CurveCone (fun t => (W (w t)).1) (fun t => (W (w t)).2)
      (fun t => Du (W (x t - p)) (W (w t))) (fun t => Ds (W (x t - p)) (W (w t))) I
      (a - ℓ) (b - ℓ) ℓ ℓ := by
  have hfd : ∀ t ∈ I, fderiv ℝ F (x t) (w t)
      = W.symm (Du (W (x t - p)) (W (w t)), Ds (W (x t - p)) (W (w t))) := fun t ht =>
    fderiv_of_conjugate hconj (hd.hgu _ (hx t ht)) (hd.hgs _ (hx t ht)) (w t)
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => hd.ineq_u (hx t ht) _,
    fun t ht => hd.ineq_s (hx t ht) _⟩
  · have h1 := ((ContinuousLinearMap.fst ℝ X Y).comp
      (W : E →L[ℝ] X × Y)).hasFDerivAt.comp_hasDerivAt t (hw t ht)
    have e : ((ContinuousLinearMap.fst ℝ X Y).comp (W : E →L[ℝ] X × Y))
        (fderiv ℝ F (x t) (w t)) = Du (W (x t - p)) (W (w t)) := by
      rw [hfd t ht]; simp
    rw [← e]; exact h1
  · have h1 := ((ContinuousLinearMap.snd ℝ X Y).comp
      (W : E →L[ℝ] X × Y)).hasFDerivAt.comp_hasDerivAt t (hw t ht)
    have e : ((ContinuousLinearMap.snd ℝ X Y).comp (W : E →L[ℝ] X × Y))
        (fderiv ℝ F (x t) (w t)) = Ds (W (x t - p)) (W (w t)) := by
      rw [hfd t ht]; simp
    rw [← e]; exact h1

/-- **Bounded variations in the past lie in the unstable cone.** -/
theorem variation_backward (hconj : Conjugate F p W gu gs)
    (hd : RestData gu gs A D Du Ds a b ℓ ρ) {L : ℝ} (hL : 0 < L)
    (hL1 : ℓ < (b - ℓ) * L) (hL2 : ℓ * L < a - ℓ) {x : ℝ → E}
    (hx : ∀ t ≤ 0, W (x t - p) ∈ Metric.closedBall (0 : X × Y) ρ) {w : ℝ → E}
    (hw : ∀ t ≤ 0, HasDerivAt w (fderiv ℝ F (x t) (w t)) t)
    {R : ℝ} (hR : ∀ t ≤ 0, ‖w t‖ ≤ R) :
    ‖(W (w 0)).2‖ ≤ L * ‖(W (w 0)).1‖ ∧ (w 0 = 0 → ∀ t ≤ 0, w t = 0) := by
  have hcc := variation_curveCone hconj hd (I := Iic 0) hx hw
  have hbd : ∀ t ≤ 0, ‖(W (w t)).2‖ ≤ ‖(W : E →L[ℝ] X × Y)‖ * R := fun t ht =>
    le_trans (norm_snd_le _) (le_trans ((W : E →L[ℝ] X × Y).le_opNorm (w t))
      (mul_le_mul_of_nonneg_left (hR t ht) (norm_nonneg _)))
  have hcone : ∀ t ∈ Iic (0 : ℝ), ‖(W (w t)).2‖ ≤ L * ‖(W (w t)).1‖ := fun t ht =>
    (hcc.mono (Iic_subset_Iic.mpr ht)).cone_of_bounded hL hd.hℓ hd.hℓ hL1 hL2
      (fun τ hτ => hbd τ (le_trans hτ ht))
  refine ⟨hcone 0 (mem_Iic.mpr le_rfl), fun h0 t ht => ?_⟩
  have h1 := hcc.u_growth (convex_Iic 0) hd.hℓ hcone (mem_Iic.mpr ht) (mem_Iic.mpr le_rfl) ht
  simp only [h0, map_zero, Prod.fst_zero, norm_zero] at h1
  have h2 : ‖(W (w t)).1‖ ≤ 0 := by
    by_contra hcon
    push_neg at hcon
    have := mul_pos hcon (Real.exp_pos ((a - ℓ - ℓ * L) * (0 - t)))
    linarith
  have h3 : ‖(W (w t)).2‖ ≤ 0 := by
    have := hcone t ht
    nlinarith [norm_nonneg (W (w t)).1]
  have h4 : W (w t) = 0 :=
    Prod.ext (norm_le_zero_iff.mp h2) (norm_le_zero_iff.mp h3)
  exact (ContinuousLinearEquiv.map_eq_zero_iff W).mp h4

/-- **Bounded variations in the future lie in the stable cone.** -/
theorem variation_forward (hconj : Conjugate F p W gu gs)
    (hd : RestData gu gs A D Du Ds a b ℓ ρ) {L : ℝ} (hL : 0 < L)
    (hL1 : ℓ < (a - ℓ) * L) (hL2 : ℓ * L < b - ℓ) {T : ℝ} {x : ℝ → E}
    (hx : ∀ t ≥ T, W (x t - p) ∈ Metric.closedBall (0 : X × Y) ρ) {w : ℝ → E}
    (hw : ∀ t ≥ T, HasDerivAt w (fderiv ℝ F (x t) (w t)) t)
    {R : ℝ} (hR : ∀ t ≥ T, ‖w t‖ ≤ R) :
    ‖(W (w T)).1‖ ≤ L * ‖(W (w T)).2‖ ∧ (w T = 0 → ∀ t ≥ T, w t = 0) := by
  have hcc := variation_curveCone hconj hd (I := Ici T) hx hw
  have hbd : ∀ t ≥ T, ‖(W (w t)).1‖ ≤ ‖(W : E →L[ℝ] X × Y)‖ * R := fun t ht =>
    le_trans (norm_fst_le _) (le_trans ((W : E →L[ℝ] X × Y).le_opNorm (w t))
      (mul_le_mul_of_nonneg_left (hR t ht) (norm_nonneg _)))
  have hcone : ∀ t ≥ T, ‖(W (w t)).1‖ ≤ L * ‖(W (w t)).2‖ := fun t ht =>
    (hcc.mono (Ici_subset_Ici.mpr ht)).cone_of_bounded_forward hL hd.hℓ hd.hℓ hL1 hL2
      (fun τ hτ => hbd τ (le_trans ht hτ))
  refine ⟨hcone T le_rfl, fun h0 t ht => ?_⟩
  have h1 := hcc.s_decay hd.hℓ hcone ht
  simp only [h0, map_zero, Prod.snd_zero, norm_zero] at h1
  have h2 : ‖(W (w t)).2‖ ≤ 0 := by
    by_contra hcon
    push_neg at hcon
    have := mul_pos hcon (Real.exp_pos ((b - ℓ - ℓ * L) * (t - T)))
    linarith
  have h3 : ‖(W (w t)).1‖ ≤ 0 := by
    have := hcone t ht
    nlinarith [norm_nonneg (W (w t)).2]
  have h4 : W (w t) = 0 :=
    Prod.ext (norm_le_zero_iff.mp h3) (norm_le_zero_iff.mp h2)
  exact (ContinuousLinearEquiv.map_eq_zero_iff W).mp h4

end restdata

/-- A continuous curve that tends to zero in the past is bounded on every `(-∞, T]`. -/
lemma bounded_of_tendsto_atBot {w : ℝ → E} (hc : Continuous w) (h : Tendsto w atBot (𝓝 0))
    (T : ℝ) : ∃ R, ∀ t ≤ T, ‖w t‖ ≤ R := by
  have h1 : ∀ᶠ t in atBot, ‖w t‖ < 1 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp h).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨a, ha⟩ := eventually_atBot.mp h1
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image (hc.norm.continuousOn (s := Icc (min a T) T))
  refine ⟨max 1 B, fun t ht => ?_⟩
  rcases le_total t (min a T) with h2 | h2
  · exact le_trans (ha t (le_trans h2 (min_le_left _ _))).le (le_max_left _ _)
  · exact le_trans (hB ⟨t, ⟨h2, ht⟩, rfl⟩) (le_max_right _ _)

/-- A continuous curve that tends to zero in the future is bounded on every `[T, ∞)`. -/
lemma bounded_of_tendsto_atTop {w : ℝ → E} (hc : Continuous w) (h : Tendsto w atTop (𝓝 0))
    (T : ℝ) : ∃ R, ∀ t ≥ T, ‖w t‖ ≤ R := by
  have h1 : ∀ᶠ t in atTop, ‖w t‖ < 1 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp h).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨a, ha⟩ := eventually_atTop.mp h1
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image (hc.norm.continuousOn (s := Icc T (max a T)))
  refine ⟨max 1 B, fun t ht => ?_⟩
  rcases le_total (max a T) t with h2 | h2
  · exact le_trans (ha t (le_trans (le_max_left _ _) h2)).le (le_max_left _ _)
  · exact le_trans (hB ⟨t, ⟨ht, h2⟩, rfl⟩) (le_max_right _ _)

end CollinearScattering
