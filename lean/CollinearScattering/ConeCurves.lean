import CollinearScattering.ConeCondition

/-!
# Cone estimates along a single curve

`ConeCondition.lean` compares two orbits of an autonomous field. The same computation applies to
one curve `(u, s)` whose derivative `(du, ds)` satisfies, on a set of times `I`,

  `⟪u, du⟫ ≥ a |u|² - e₁ |u| |s|`,   `⟪s, ds⟫ ≤ -b |s|² + e₂ |u| |s|`

(`CurveCone`). No field is mentioned, so this covers solutions of a linear equation with
coefficients depending on time (variations along an orbit) and the components of an orbit in a
finer splitting (slow and fast stable directions). The constants `a`, `b` may have any sign;
what matters is the gap `a + b ≥ 0`.

* `CurveCone.cone_forward`: the cone `|s| ≤ L |u|` is invariant forward in time when
  `e₂ + L² e₁ ≤ (a + b) L`.
* `CurveCone.u_growth`: inside the cone, `|u(t₁)| ≥ |u(t₀)| exp((a - e₁ L)(t₁ - t₀))`.
* `CurveCone.cone_of_bounded`: a curve defined for all earlier times with bounded `s` lies in the
  cone (for `e₂ < b L`, `e₁ L < a`).
* `not_fast_of_slow_cone`: an orbit on a stable manifold that starts in the cone around the slow
  stable directions does not decay at the rate `exp(-t)` when the slow rate is smaller than `1`.
-/

namespace CollinearScattering.Cone

open Set Filter Topology
open scoped RealInnerProductSpace

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The differential inequalities of the cone condition for one curve `(u, s)` with derivative
`(du, ds)` on the set of times `I`. -/
structure CurveCone (u : ℝ → X) (s : ℝ → Y) (du : ℝ → X) (ds : ℝ → Y) (I : Set ℝ)
    (a b e₁ e₂ : ℝ) : Prop where
  du_at : ∀ t ∈ I, HasDerivAt u (du t) t
  ds_at : ∀ t ∈ I, HasDerivAt s (ds t) t
  ineq_u : ∀ t ∈ I, a * ‖u t‖ ^ 2 - e₁ * ‖u t‖ * ‖s t‖ ≤ ⟪u t, du t⟫
  ineq_s : ∀ t ∈ I, ⟪s t, ds t⟫ ≤ -b * ‖s t‖ ^ 2 + e₂ * ‖u t‖ * ‖s t‖

variable {u : ℝ → X} {s : ℝ → Y} {du : ℝ → X} {ds : ℝ → Y} {I : Set ℝ} {a b e₁ e₂ L : ℝ}

lemma CurveCone.mono {J : Set ℝ} (h : CurveCone u s du ds I a b e₁ e₂) (hJ : J ⊆ I) :
    CurveCone u s du ds J a b e₁ e₂ :=
  ⟨fun t ht => h.du_at t (hJ ht), fun t ht => h.ds_at t (hJ ht),
    fun t ht => h.ineq_u t (hJ ht), fun t ht => h.ineq_s t (hJ ht)⟩

/-- **The cone is invariant forward in time.** -/
theorem CurveCone.cone_forward (h : CurveCone u s du ds I a b e₁ e₂) (hI : Convex ℝ I)
    (hL : 0 < L) (hab : 0 ≤ a + b) (hK : e₂ + L ^ 2 * e₁ ≤ (a + b) * L)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ I) (ht₁ : t₁ ∈ I) (h01 : t₀ ≤ t₁)
    (hc : ‖s t₀‖ ≤ L * ‖u t₀‖) : ‖s t₁‖ ≤ L * ‖u t₁‖ := by
  have hdx : ∀ t ∈ I, HasDerivAt (fun t => ‖u t‖ ^ 2) (2 * ⟪u t, du t⟫) t :=
    fun t ht => (h.du_at t ht).norm_sq
  have hdy : ∀ t ∈ I, HasDerivAt (fun t => ‖s t‖ ^ 2) (2 * ⟪s t, ds t⟫) t :=
    fun t ht => (h.ds_at t ht).norm_sq
  have hΦ : ∀ t ∈ I, HasDerivAt
      (fun t => Real.exp ((b - a) * t) * (‖s t‖ ^ 2 - L ^ 2 * ‖u t‖ ^ 2))
      (Real.exp ((b - a) * t) * ((b - a) * (‖s t‖ ^ 2 - L ^ 2 * ‖u t‖ ^ 2)
        + (2 * ⟪s t, ds t⟫ - L ^ 2 * (2 * ⟪u t, du t⟫)))) t := by
    intro t ht
    have h' := (hasDerivAt_exp_mul (b - a) t).mul ((hdy t ht).sub ((hdx t ht).const_mul (L ^ 2)))
    refine h'.congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have hanti : AntitoneOn
      (fun t => Real.exp ((b - a) * t) * (‖s t‖ ^ 2 - L ^ 2 * ‖u t‖ ^ 2)) I := by
    apply antitoneOn_of_deriv_nonpos hI
    · exact fun t ht => (hΦ t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hΦ t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htI := interior_subset ht
      rw [(hΦ t htI).deriv]
      have hPt := h.ineq_u t htI
      have hQt := h.ineq_s t htI
      have h3 : L ^ 2 * (a * ‖u t‖ ^ 2 - e₁ * ‖u t‖ * ‖s t‖) ≤ L ^ 2 * ⟪u t, du t⟫ :=
        mul_le_mul_of_nonneg_left hPt (sq_nonneg L)
      have h4 : 0 ≤ (a + b) * (‖s t‖ - L * ‖u t‖) ^ 2 := mul_nonneg hab (sq_nonneg _)
      have h5 : 0 ≤ ((a + b) * L - e₂ - L ^ 2 * e₁) * (‖u t‖ * ‖s t‖) :=
        mul_nonneg (by linarith) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      nlinarith
  have h8 := hanti ht₀ ht₁ h01
  simp only at h8
  have h9 : ‖s t₀‖ ^ 2 - L ^ 2 * ‖u t₀‖ ^ 2 ≤ 0 := by
    have h6 : 0 ≤ L * ‖u t₀‖ := mul_nonneg hL.le (norm_nonneg _)
    nlinarith [norm_nonneg (s t₀)]
  have h10 : Real.exp ((b - a) * t₁) * (‖s t₁‖ ^ 2 - L ^ 2 * ‖u t₁‖ ^ 2) ≤ 0 :=
    le_trans h8 (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h9)
  have h11 : ‖s t₁‖ ^ 2 - L ^ 2 * ‖u t₁‖ ^ 2 ≤ 0 := by
    by_contra hcon
    push_neg at hcon
    have := mul_pos (Real.exp_pos ((b - a) * t₁)) hcon
    linarith
  by_contra h12
  push_neg at h12
  have h13 : 0 ≤ L * ‖u t₁‖ := mul_nonneg hL.le (norm_nonneg _)
  nlinarith [norm_nonneg (s t₁)]

/-- **Inside the cone, `|u|` grows at least at the rate `a - e₁ L`.** Read backward in time:
`|u(t₀)| ≤ |u(t₁)| exp(-(a - e₁ L)(t₁ - t₀))`. -/
theorem CurveCone.u_growth (h : CurveCone u s du ds I a b e₁ e₂) (hI : Convex ℝ I)
    (he₁ : 0 ≤ e₁) (hcone : ∀ t ∈ I, ‖s t‖ ≤ L * ‖u t‖)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ I) (ht₁ : t₁ ∈ I) (h01 : t₀ ≤ t₁) :
    ‖u t₀‖ * Real.exp ((a - e₁ * L) * (t₁ - t₀)) ≤ ‖u t₁‖ := by
  have hd : ∀ τ ∈ I, HasDerivAt (fun τ => ‖u τ‖ ^ 2) (2 * ⟪u τ, du τ⟫) τ :=
    fun τ hτ => (h.du_at τ hτ).norm_sq
  have hP : ∀ τ ∈ I, (a - e₁ * L) * ‖u τ‖ ^ 2 ≤ ⟪u τ, du τ⟫ := by
    intro τ hτ
    have h1 := h.ineq_u τ hτ
    have h3 : e₁ * ‖u τ‖ * ‖s τ‖ ≤ e₁ * ‖u τ‖ * (L * ‖u τ‖) :=
      mul_le_mul_of_nonneg_left (hcone τ hτ) (mul_nonneg he₁ (norm_nonneg _))
    nlinarith
  have hΘ : ∀ τ ∈ I, HasDerivAt
      (fun τ => Real.exp (-(2 * (a - e₁ * L)) * τ) * ‖u τ‖ ^ 2)
      (Real.exp (-(2 * (a - e₁ * L)) * τ)
        * (-(2 * (a - e₁ * L)) * ‖u τ‖ ^ 2 + 2 * ⟪u τ, du τ⟫)) τ := by
    intro τ hτ
    have h' := (hasDerivAt_exp_mul (-(2 * (a - e₁ * L))) τ).mul (hd τ hτ)
    refine h'.congr_deriv ?_
    ring
  have hmono : MonotoneOn (fun τ => Real.exp (-(2 * (a - e₁ * L)) * τ) * ‖u τ‖ ^ 2) I := by
    apply monotoneOn_of_deriv_nonneg hI
    · exact fun τ hτ => (hΘ τ hτ).continuousAt.continuousWithinAt
    · exact fun τ hτ => (hΘ τ (interior_subset hτ)).differentiableAt.differentiableWithinAt
    · intro τ hτ
      rw [(hΘ τ (interior_subset hτ)).deriv]
      exact mul_nonneg (Real.exp_pos _).le (by linarith [hP τ (interior_subset hτ)])
  have hm := hmono ht₀ ht₁ h01
  simp only at hm
  set F : ℝ := Real.exp ((a - e₁ * L) * (t₁ - t₀)) with hF
  have hFpos : 0 < F := Real.exp_pos _
  have e1 : Real.exp (-(2 * (a - e₁ * L)) * t₀)
      = Real.exp (-(2 * (a - e₁ * L)) * t₁) * (F * F) := by
    rw [hF, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [e1] at hm
  have h4 : F * F * ‖u t₀‖ ^ 2 ≤ ‖u t₁‖ ^ 2 := by
    have h5 : Real.exp (-(2 * (a - e₁ * L)) * t₁) * (F * F * ‖u t₀‖ ^ 2)
        ≤ Real.exp (-(2 * (a - e₁ * L)) * t₁) * ‖u t₁‖ ^ 2 := by
      calc Real.exp (-(2 * (a - e₁ * L)) * t₁) * (F * F * ‖u t₀‖ ^ 2)
          = Real.exp (-(2 * (a - e₁ * L)) * t₁) * (F * F) * ‖u t₀‖ ^ 2 := by ring
        _ ≤ Real.exp (-(2 * (a - e₁ * L)) * t₁) * ‖u t₁‖ ^ 2 := hm
    exact le_of_mul_le_mul_left h5 (Real.exp_pos _)
  by_contra h7
  push_neg at h7
  have h8 : 0 ≤ ‖u t₁‖ := norm_nonneg _
  nlinarith [mul_nonneg (norm_nonneg (u t₀)) hFpos.le]

/-- **A curve with bounded `s` for all earlier times lies in the cone.** -/
theorem CurveCone.cone_of_bounded {t₀ : ℝ} (h : CurveCone u s du ds (Iic t₀) a b e₁ e₂)
    (hL : 0 < L) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (h1 : e₂ < b * L) (h2 : e₁ * L < a)
    {R : ℝ} (hR : ∀ t ≤ t₀, ‖s t‖ ≤ R) : ‖s t₀‖ ≤ L * ‖u t₀‖ := by
  by_contra hcon
  push_neg at hcon
  have hapos : 0 < a := lt_of_le_of_lt (mul_nonneg he₁ hL.le) h2
  have hbL : 0 < b * L := lt_of_le_of_lt he₂ h1
  have hbpos : 0 < b := by
    by_contra hb
    push_neg at hb
    have := mul_nonpos_of_nonpos_of_nonneg hb hL.le
    linarith
  have hK : e₂ + L ^ 2 * e₁ ≤ (a + b) * L := by
    nlinarith [mul_pos hL (sub_pos.mpr h2)]
  -- the complement of the cone is invariant backward
  have hcone : ∀ t ≤ t₀, L * ‖u t‖ < ‖s t‖ := by
    intro t ht
    by_contra h12
    push_neg at h12
    have := h.cone_forward (convex_Iic t₀) hL (by linarith) hK (mem_Iic.mpr ht)
      (mem_Iic.mpr le_rfl) ht h12
    linarith
  -- there `exp(2 c t) |s|²` does not increase, `c = b - e₂ / L > 0`
  have hc0 : 0 < b - e₂ / L := by
    have : e₂ / L < b := by rw [div_lt_iff₀ hL]; exact h1
    linarith
  have hdy : ∀ t ≤ t₀, HasDerivAt (fun t => ‖s t‖ ^ 2) (2 * ⟪s t, ds t⟫) t :=
    fun t ht => (h.ds_at t ht).norm_sq
  have hΨ : ∀ t ≤ t₀, HasDerivAt (fun t => Real.exp (2 * (b - e₂ / L) * t) * ‖s t‖ ^ 2)
      (Real.exp (2 * (b - e₂ / L) * t)
        * (2 * (b - e₂ / L) * ‖s t‖ ^ 2 + 2 * ⟪s t, ds t⟫)) t := by
    intro t ht
    have h' := (hasDerivAt_exp_mul (2 * (b - e₂ / L)) t).mul (hdy t ht)
    refine h'.congr_deriv ?_
    ring
  have hanti2 : AntitoneOn (fun t => Real.exp (2 * (b - e₂ / L) * t) * ‖s t‖ ^ 2)
      (Iic t₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic t₀)
    · exact fun t ht => (hΨ t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Iic] at ht
      exact (hΨ t ht.le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Iic] at ht
      rw [(hΨ t ht.le).deriv]
      have hQt := h.ineq_s t (mem_Iic.mpr ht.le)
      have hxy : ‖u t‖ ≤ ‖s t‖ / L := by
        rw [le_div_iff₀ hL]
        linarith [hcone t ht.le]
      have h14 : e₂ * ‖u t‖ * ‖s t‖ ≤ e₂ * (‖s t‖ / L) * ‖s t‖ := by
        have := mul_le_mul_of_nonneg_left hxy he₂
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      have h15 : (b - e₂ / L) * ‖s t‖ ^ 2
          + (-b * ‖s t‖ ^ 2 + e₂ * (‖s t‖ / L) * ‖s t‖) = 0 := by ring
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      linarith
  -- contradiction with boundedness, at a time far enough in the past
  have hy0pos : 0 < ‖s t₀‖ := lt_of_le_of_lt (mul_nonneg hL.le (norm_nonneg _)) hcon
  have hybd : ∀ t ≤ t₀, ‖s t‖ ^ 2 ≤ R ^ 2 := fun t ht =>
    pow_le_pow_left₀ (norm_nonneg _) (hR t ht) 2
  set c : ℝ := b - e₂ / L with hcdef
  set T : ℝ := R ^ 2 / (‖s t₀‖ ^ 2 * (2 * c)) with hTdef
  have hT0 : 0 ≤ T := by positivity
  have hkey := hanti2 (mem_Iic.mpr (by linarith : t₀ - T ≤ t₀)) (mem_Iic.mpr le_rfl)
    (by linarith : t₀ - T ≤ t₀)
  simp only at hkey
  have hsplit : Real.exp (2 * c * t₀) = Real.exp (2 * c * (t₀ - T)) * Real.exp (2 * c * T) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp1 : 1 + 2 * c * T ≤ Real.exp (2 * c * T) := by
    linarith [Real.add_one_le_exp (2 * c * T)]
  have hprod : ‖s t₀‖ ^ 2 * (2 * c * T) = R ^ 2 := by
    have hne : ‖s t₀‖ ^ 2 * (2 * c) ≠ 0 :=
      mul_ne_zero (pow_pos hy0pos 2).ne' (mul_pos two_pos hc0).ne'
    calc ‖s t₀‖ ^ 2 * (2 * c * T) = T * (‖s t₀‖ ^ 2 * (2 * c)) := by ring
      _ = R ^ 2 := by rw [hTdef, div_mul_cancel₀ _ hne]
  have hpos : 0 < Real.exp (2 * c * (t₀ - T)) := Real.exp_pos _
  have h19 : Real.exp (2 * c * (t₀ - T)) * (Real.exp (2 * c * T) * ‖s t₀‖ ^ 2)
      ≤ Real.exp (2 * c * (t₀ - T)) * R ^ 2 := by
    calc Real.exp (2 * c * (t₀ - T)) * (Real.exp (2 * c * T) * ‖s t₀‖ ^ 2)
        = Real.exp (2 * c * t₀) * ‖s t₀‖ ^ 2 := by rw [hsplit]; ring
      _ ≤ Real.exp (2 * c * (t₀ - T)) * ‖s (t₀ - T)‖ ^ 2 := hkey
      _ ≤ Real.exp (2 * c * (t₀ - T)) * R ^ 2 :=
        mul_le_mul_of_nonneg_left (hybd _ (by linarith)) hpos.le
  have h20 : Real.exp (2 * c * T) * ‖s t₀‖ ^ 2 ≤ R ^ 2 := le_of_mul_le_mul_left h19 hpos
  have h21 : (1 + 2 * c * T) * ‖s t₀‖ ^ 2 ≤ Real.exp (2 * c * T) * ‖s t₀‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hexp1 (sq_nonneg _)
  have h22 : 0 < ‖s t₀‖ ^ 2 := pow_pos hy0pos 2
  nlinarith

/-- A function with `g(t) ≥ c exp(-θ t)` for `t ≥ 0`, `c > 0`, `θ < 1` is not `O(exp(-t))`. -/
lemma not_exp_bound_of_lower {g : ℝ → ℝ} {c θ : ℝ} (hc : 0 < c) (hθ : θ < 1)
    (hlow : ∀ t ≥ 0, c * Real.exp (-θ * t) ≤ g t) :
    ¬ ∃ C : ℝ, ∀ t ≥ 0, g t ≤ C * Real.exp (-t) := by
  rintro ⟨C, hC⟩
  have h1θ : 0 < 1 - θ := by linarith
  set t : ℝ := |C| / (c * (1 - θ)) with ht
  have ht0 : 0 ≤ t := by positivity
  have h1 := hlow t ht0
  have h2 := hC t ht0
  have h3 : c * Real.exp (-θ * t) ≤ C * Real.exp (-t) := le_trans h1 h2
  have h4 : Real.exp (-θ * t) = Real.exp (-t) * Real.exp ((1 - θ) * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h4] at h3
  have h5 : c * Real.exp ((1 - θ) * t) ≤ C := by
    have h6 : Real.exp (-t) * (c * Real.exp ((1 - θ) * t)) ≤ Real.exp (-t) * C := by
      calc Real.exp (-t) * (c * Real.exp ((1 - θ) * t))
          = c * (Real.exp (-t) * Real.exp ((1 - θ) * t)) := by ring
        _ ≤ C * Real.exp (-t) := h3
        _ = Real.exp (-t) * C := by ring
    exact le_of_mul_le_mul_left h6 (Real.exp_pos _)
  have h7 : 1 + (1 - θ) * t ≤ Real.exp ((1 - θ) * t) := by
    linarith [Real.add_one_le_exp ((1 - θ) * t)]
  have h8 : c * ((1 - θ) * t) = |C| := by
    have hne : c * (1 - θ) ≠ 0 := (mul_pos hc h1θ).ne'
    calc c * ((1 - θ) * t) = t * (c * (1 - θ)) := by ring
      _ = |C| := by rw [ht, div_mul_cancel₀ _ hne]
  have h9 : c * (1 + (1 - θ) * t) ≤ c * Real.exp ((1 - θ) * t) :=
    mul_le_mul_of_nonneg_left h7 hc.le
  have h10 : C ≤ |C| := le_abs_self C
  nlinarith

/-- **Slow approach from a cone around the slow stable directions.**
`s` is the stable part of an orbit, with `s' = gs (u, s)` and `gs = D + ` a remainder of size at
most `δ |s|` along the orbit (on a stable manifold `|u| ≤ L |s|`, so the Lipschitz constant of
the remainder times `max 1 L` is such a `δ`). The stable space splits by `πp`, `πr` into slow
directions, where `D` contracts at most at the rate `μ`, and fast ones, where it contracts at
least at the rate `ν`. If the orbit starts in the cone `|fast| ≤ Λ |slow|` with a nonzero slow
part, and `μ + δ (1 + Λ) < 1`, then it does not approach the rest point at the rate `exp(-t)`. -/
theorem not_fast_of_slow_cone {P R : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [NormedAddCommGroup R] [InnerProductSpace ℝ R]
    {gs : X × Y → Y} {D : Y →L[ℝ] Y} {u : ℝ → X} {s : ℝ → Y}
    (hds : ∀ t ≥ 0, HasDerivAt s (gs (u t, s t)) t)
    {δ : ℝ} (hδ : 0 ≤ δ) (hN : ∀ t ≥ 0, ‖gs (u t, s t) - D (s t)‖ ≤ δ * ‖s t‖)
    (πp : Y →L[ℝ] P) (πr : Y →L[ℝ] R) (Ap : P →L[ℝ] P) (Ar : R →L[ℝ] R)
    (hcp : ∀ y, πp (D y) = Ap (πp y)) (hcr : ∀ y, πr (D y) = Ar (πr y))
    (hnp : ∀ y, ‖πp y‖ ≤ ‖y‖) (hnr : ∀ y, ‖πr y‖ ≤ ‖y‖)
    (hsum : ∀ y, ‖y‖ ≤ ‖πp y‖ + ‖πr y‖)
    {μ ν Λ : ℝ} (hAp : ∀ x, -μ * ‖x‖ ^ 2 ≤ ⟪x, Ap x⟫) (hAr : ∀ y, ⟪y, Ar y⟫ ≤ -ν * ‖y‖ ^ 2)
    (hΛ : 0 < Λ) (hgap : δ * (1 + Λ ^ 2) ≤ (ν - μ - 2 * δ) * Λ)
    (hrate : μ + δ * (1 + Λ) < 1)
    (h0 : ‖πr (s 0)‖ ≤ Λ * ‖πp (s 0)‖) (hp0 : πp (s 0) ≠ 0) :
    ¬ ∃ C : ℝ, ∀ t ≥ 0, ‖s t‖ ≤ C * Real.exp (-t) := by
  -- the remainder and the two components
  set n : ℝ → Y := fun t => gs (u t, s t) - D (s t) with hn
  have hdp : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun t => πp (s t)) (Ap (πp (s t)) + πp (n t)) t := by
    intro t ht
    have h1 := πp.hasFDerivAt.comp_hasDerivAt t (hds t ht)
    have e : πp (gs (u t, s t)) = Ap (πp (s t)) + πp (n t) := by
      have h2 : gs (u t, s t) = D (s t) + n t := (add_sub_cancel (D (s t)) (gs (u t, s t))).symm
      rw [← hcp, ← map_add, ← h2]
    rw [← e]
    exact h1
  have hdr : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun t => πr (s t)) (Ar (πr (s t)) + πr (n t)) t := by
    intro t ht
    have h1 := πr.hasFDerivAt.comp_hasDerivAt t (hds t ht)
    have e : πr (gs (u t, s t)) = Ar (πr (s t)) + πr (n t) := by
      have h2 : gs (u t, s t) = D (s t) + n t := (add_sub_cancel (D (s t)) (gs (u t, s t))).symm
      rw [← hcr, ← map_add, ← h2]
    rw [← e]
    exact h1
  have hnb : ∀ t ∈ Ici (0 : ℝ), ‖n t‖ ≤ δ * (‖πp (s t)‖ + ‖πr (s t)‖) := fun t ht =>
    le_trans (hN t ht) (mul_le_mul_of_nonneg_left (hsum _) hδ)
  have hcc : CurveCone (fun t => πp (s t)) (fun t => πr (s t))
      (fun t => Ap (πp (s t)) + πp (n t)) (fun t => Ar (πr (s t)) + πr (n t)) (Ici 0)
      (-(μ + δ)) (ν - δ) δ δ := by
    refine ⟨hdp, hdr, fun t ht => ?_, fun t ht => ?_⟩
    · have h1 := hAp (πp (s t))
      have h2 : -(‖πp (s t)‖ * ‖πp (n t)‖) ≤ ⟪πp (s t), πp (n t)⟫ :=
        neg_le_of_abs_le (abs_real_inner_le_norm _ _)
      have h3 : ‖πp (s t)‖ * ‖πp (n t)‖
          ≤ ‖πp (s t)‖ * (δ * (‖πp (s t)‖ + ‖πr (s t)‖)) :=
        mul_le_mul_of_nonneg_left (le_trans (hnp _) (hnb t ht)) (norm_nonneg _)
      rw [inner_add_right]
      nlinarith
    · have h1 := hAr (πr (s t))
      have h2 : ⟪πr (s t), πr (n t)⟫ ≤ ‖πr (s t)‖ * ‖πr (n t)‖ := real_inner_le_norm _ _
      have h3 : ‖πr (s t)‖ * ‖πr (n t)‖
          ≤ ‖πr (s t)‖ * (δ * (‖πp (s t)‖ + ‖πr (s t)‖)) :=
        mul_le_mul_of_nonneg_left (le_trans (hnr _) (hnb t ht)) (norm_nonneg _)
      rw [inner_add_right]
      nlinarith
  have hgap0 : 0 ≤ ν - μ - 2 * δ := by
    have h1 : 0 ≤ δ * (1 + Λ ^ 2) := mul_nonneg hδ (by positivity)
    have h2 : 0 * Λ ≤ (ν - μ - 2 * δ) * Λ := by linarith
    exact le_of_mul_le_mul_right h2 hΛ
  have hcone : ∀ t ∈ Ici (0 : ℝ), ‖πr (s t)‖ ≤ Λ * ‖πp (s t)‖ := fun t ht =>
    hcc.cone_forward (convex_Ici 0) hΛ (by linarith) (by nlinarith) (mem_Ici.mpr le_rfl) ht ht h0
  have hgrow : ∀ t ≥ 0, ‖πp (s 0)‖ * Real.exp (-(μ + δ * (1 + Λ)) * t) ≤ ‖πp (s t)‖ := by
    intro t ht
    have h1 := hcc.u_growth (convex_Ici 0) hδ hcone (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    have e : (-(μ + δ) - δ * Λ) * (t - 0) = -(μ + δ * (1 + Λ)) * t := by ring
    rw [e] at h1
    exact h1
  have hneg := not_exp_bound_of_lower (g := fun t => ‖πp (s t)‖) (norm_pos_iff.mpr hp0) hrate hgrow
  rintro ⟨C, hC⟩
  exact hneg ⟨C, fun t ht => le_trans (hnp _) (hC t ht)⟩

end CollinearScattering.Cone
