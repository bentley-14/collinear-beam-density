import Mathlib

/-!
# The cone condition: local invariant manifolds as Lipschitz graphs

The cone condition is the statement that the computer-assisted part
uses for the local unstable manifold of the Lagrange collision point and (after reversal of time)
the local stable manifold of the Euler ejection point.

Setting: a vector field `(gu, gs)` on `X × Y` (unstable and stable coordinates) and a set `B`.
The *cone condition* with constants `a, b, e₁, e₂` is stated in difference form (`ConeField`):

  `⟪Δu, Δgu⟫ ≥ a |Δu|² - e₁ |Δu| |Δs|`,   `⟪Δs, Δgs⟫ ≤ -b |Δs|² + e₂ |Δu| |Δs|`

for any two points of `B`. It follows from the corresponding bounds on the blocks of the Jacobian
on a convex set by the mean value theorem (`coneField_of_fderiv`); those bounds are what the code
checks with interval arithmetic.

Proved here, for `e₂ < b L` and `e₁ L < a`:

* `cone_of_backward_orbits`: two orbits that stay in `B` for all earlier times differ by a vector
  of the cone `|Δs| ≤ L |Δu|`. So the set of points whose backward orbit stays in `B` is the graph
  of a function of `u` with Lipschitz constant `L`: at most one point over each `u`.
* `backward_orbit_in_cone`, `backward_orbit_decay`: if the origin is a rest point in `B`, such an
  orbit satisfies `|s| ≤ L |u|` and `|u(t)| ≤ |u(t₀)| exp((a - e₁ L)(t - t₀))` for `t ≤ t₀`.

Existence, that is, that over every `u` of the base there is such a point, is proved in
`Perron.lean` by a contraction on bounded orbits (Perron's method).
-/

namespace CollinearScattering.Cone

open Set Filter Topology
open scoped RealInnerProductSpace

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The cone condition in difference form on the set `B`. -/
structure ConeField (gu : X × Y → X) (gs : X × Y → Y) (B : Set (X × Y)) (a b e₁ e₂ : ℝ) :
    Prop where
  hu : ∀ z ∈ B, ∀ w ∈ B,
    a * ‖z.1 - w.1‖ ^ 2 - e₁ * ‖z.1 - w.1‖ * ‖z.2 - w.2‖ ≤ ⟪z.1 - w.1, gu z - gu w⟫
  hs : ∀ z ∈ B, ∀ w ∈ B,
    ⟪z.2 - w.2, gs z - gs w⟫ ≤ -b * ‖z.2 - w.2‖ ^ 2 + e₂ * ‖z.1 - w.1‖ * ‖z.2 - w.2‖

/-- An orbit `(u, s)` of the field that stays in `B` for all times `t ≤ t₀`. -/
structure BackwardOrbit (gu : X × Y → X) (gs : X × Y → Y) (B : Set (X × Y))
    (u : ℝ → X) (s : ℝ → Y) (t₀ : ℝ) : Prop where
  du : ∀ t ≤ t₀, HasDerivAt u (gu (u t, s t)) t
  ds : ∀ t ≤ t₀, HasDerivAt s (gs (u t, s t)) t
  mem : ∀ t ≤ t₀, (u t, s t) ∈ B

lemma BackwardOrbit.mono {gu : X × Y → X} {gs : X × Y → Y} {B : Set (X × Y)} {u : ℝ → X}
    {s : ℝ → Y} {t₀ t₁ : ℝ} (o : BackwardOrbit gu gs B u s t₀) (h : t₁ ≤ t₀) :
    BackwardOrbit gu gs B u s t₁ :=
  ⟨fun t ht => o.du t (ht.trans h), fun t ht => o.ds t (ht.trans h),
    fun t ht => o.mem t (ht.trans h)⟩

lemma hasDerivAt_exp_mul (k t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (k * t)) (Real.exp (k * t) * k) t := by
  have h := ((hasDerivAt_id t).const_mul k).exp
  simpa using h

section cone

variable {gu : X × Y → X} {gs : X × Y → Y} {B : Set (X × Y)} {a b e₁ e₂ L : ℝ}

/-- **Two backward orbits in `B` differ by a vector of the cone.** -/
theorem cone_of_backward_orbits (hc : ConeField gu gs B a b e₁ e₂) (hL : 0 < L)
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (h1 : e₂ < b * L) (h2 : e₁ * L < a)
    {R : ℝ} (hR : ∀ z ∈ B, ‖z.2‖ ≤ R)
    {u₁ u₂ : ℝ → X} {s₁ s₂ : ℝ → Y} {t₀ : ℝ}
    (o₁ : BackwardOrbit gu gs B u₁ s₁ t₀) (o₂ : BackwardOrbit gu gs B u₂ s₂ t₀) :
    ‖s₁ t₀ - s₂ t₀‖ ≤ L * ‖u₁ t₀ - u₂ t₀‖ := by
  by_contra hcon
  push_neg at hcon
  have hapos : 0 < a := lt_of_le_of_lt (mul_nonneg he₁ hL.le) h2
  have hbL : 0 < b * L := lt_of_le_of_lt he₂ h1
  have hbpos : 0 < b := by
    by_contra hb
    push_neg at hb
    have := mul_nonpos_of_nonpos_of_nonneg hb hL.le
    linarith
  -- the two quadratic quantities and their derivatives
  let x : ℝ → ℝ := fun t => ‖u₁ t - u₂ t‖
  let y : ℝ → ℝ := fun t => ‖s₁ t - s₂ t‖
  let P : ℝ → ℝ := fun t => ⟪u₁ t - u₂ t, gu (u₁ t, s₁ t) - gu (u₂ t, s₂ t)⟫
  let Q : ℝ → ℝ := fun t => ⟪s₁ t - s₂ t, gs (u₁ t, s₁ t) - gs (u₂ t, s₂ t)⟫
  have hx0 : ∀ t, 0 ≤ x t := fun t => norm_nonneg _
  have hy0 : ∀ t, 0 ≤ y t := fun t => norm_nonneg _
  have hP : ∀ t ≤ t₀, a * x t ^ 2 - e₁ * x t * y t ≤ P t := fun t ht =>
    hc.hu _ (o₁.mem t ht) _ (o₂.mem t ht)
  have hQ : ∀ t ≤ t₀, Q t ≤ -b * y t ^ 2 + e₂ * x t * y t := fun t ht =>
    hc.hs _ (o₁.mem t ht) _ (o₂.mem t ht)
  have hdx : ∀ t ≤ t₀, HasDerivAt (fun t => x t ^ 2) (2 * P t) t := fun t ht =>
    ((o₁.du t ht).sub (o₂.du t ht)).norm_sq
  have hdy : ∀ t ≤ t₀, HasDerivAt (fun t => y t ^ 2) (2 * Q t) t := fun t ht =>
    ((o₁.ds t ht).sub (o₂.ds t ht)).norm_sq
  -- Step 1: `exp((b - a) t) (y² - L² x²)` does not increase, so `y > L x` persists backward
  have hΦ : ∀ t ≤ t₀, HasDerivAt
      (fun t => Real.exp ((b - a) * t) * (y t ^ 2 - L ^ 2 * x t ^ 2))
      (Real.exp ((b - a) * t) * ((b - a) * (y t ^ 2 - L ^ 2 * x t ^ 2)
        + (2 * Q t - L ^ 2 * (2 * P t)))) t := by
    intro t ht
    have h := (hasDerivAt_exp_mul (b - a) t).mul ((hdy t ht).sub ((hdx t ht).const_mul (L ^ 2)))
    convert h using 1
    all_goals try rfl
    simp only [Pi.sub_apply]
    ring
  have hK : 0 < (a + b) * L - e₂ - L ^ 2 * e₁ := by nlinarith
  have hanti : AntitoneOn (fun t => Real.exp ((b - a) * t) * (y t ^ 2 - L ^ 2 * x t ^ 2))
      (Iic t₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic t₀)
    · exact fun t ht => (hΦ t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Iic] at ht
      exact (hΦ t ht.le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Iic] at ht
      rw [(hΦ t ht.le).deriv]
      have hPt := hP t ht.le
      have hQt := hQ t ht.le
      have h3 : L ^ 2 * (a * x t ^ 2 - e₁ * x t * y t) ≤ L ^ 2 * P t :=
        mul_le_mul_of_nonneg_left hPt (sq_nonneg L)
      have h4 : 0 ≤ (a + b) * (y t - L * x t) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have h5 : 0 ≤ ((a + b) * L - e₂ - L ^ 2 * e₁) * (x t * y t) :=
        mul_nonneg hK.le (mul_nonneg (hx0 t) (hy0 t))
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      nlinarith
  have hρ0 : 0 < y t₀ ^ 2 - L ^ 2 * x t₀ ^ 2 := by
    have h6 : 0 ≤ L * x t₀ := mul_nonneg hL.le (hx0 t₀)
    have h7 : L * x t₀ < y t₀ := hcon
    nlinarith
  have hcone : ∀ t ≤ t₀, L * x t < y t := by
    intro t ht
    have h8 := hanti (mem_Iic.mpr ht) (mem_Iic.mpr le_rfl) ht
    have h9 : 0 < Real.exp ((b - a) * t₀) * (y t₀ ^ 2 - L ^ 2 * x t₀ ^ 2) :=
      mul_pos (Real.exp_pos _) hρ0
    have h10 : 0 < Real.exp ((b - a) * t) * (y t ^ 2 - L ^ 2 * x t ^ 2) := lt_of_lt_of_le h9 h8
    have h11 : 0 < y t ^ 2 - L ^ 2 * x t ^ 2 :=
      (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp h10
    by_contra h12
    push_neg at h12
    have h13 : 0 ≤ L * x t := mul_nonneg hL.le (hx0 t)
    nlinarith [hy0 t]
  -- Step 2: in that region `exp(2 c t) y²` does not increase, `c = b - e₂ / L > 0`
  have hc0 : 0 < b - e₂ / L := by
    have : e₂ / L < b := by rw [div_lt_iff₀ hL]; exact h1
    linarith
  have hΨ : ∀ t ≤ t₀, HasDerivAt (fun t => Real.exp (2 * (b - e₂ / L) * t) * y t ^ 2)
      (Real.exp (2 * (b - e₂ / L) * t) * (2 * (b - e₂ / L) * y t ^ 2 + 2 * Q t)) t := by
    intro t ht
    have h := (hasDerivAt_exp_mul (2 * (b - e₂ / L)) t).mul (hdy t ht)
    convert h using 1
    all_goals try rfl
    ring
  have hanti2 : AntitoneOn (fun t => Real.exp (2 * (b - e₂ / L) * t) * y t ^ 2) (Iic t₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic t₀)
    · exact fun t ht => (hΨ t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Iic] at ht
      exact (hΨ t ht.le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Iic] at ht
      rw [(hΨ t ht.le).deriv]
      have hQt := hQ t ht.le
      have hxy : x t ≤ y t / L := by
        rw [le_div_iff₀ hL]
        linarith [hcone t ht.le]
      have h14 : e₂ * x t * y t ≤ e₂ * (y t / L) * y t := by
        have := mul_le_mul_of_nonneg_left hxy he₂
        exact mul_le_mul_of_nonneg_right this (hy0 t)
      have h15 : (b - e₂ / L) * y t ^ 2 + (-b * y t ^ 2 + e₂ * (y t / L) * y t) = 0 := by ring
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      linarith
  -- contradiction with boundedness, at a time far enough in the past
  have hy0pos : 0 < y t₀ := lt_of_le_of_lt (mul_nonneg hL.le (hx0 t₀)) hcon
  have hybd : ∀ t ≤ t₀, y t ^ 2 ≤ (2 * R) ^ 2 := by
    intro t ht
    have h16 : y t ≤ 2 * R := by
      have h17 := hR _ (o₁.mem t ht)
      have h18 := hR _ (o₂.mem t ht)
      calc y t ≤ ‖s₁ t‖ + ‖s₂ t‖ := norm_sub_le _ _
        _ ≤ 2 * R := by simp only at h17 h18; linarith
    exact pow_le_pow_left₀ (hy0 t) h16 2
  set c : ℝ := b - e₂ / L with hcdef
  set T : ℝ := (2 * R) ^ 2 / (y t₀ ^ 2 * (2 * c)) with hTdef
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
  have hprod : y t₀ ^ 2 * (2 * c * T) = (2 * R) ^ 2 := by
    have hne : y t₀ ^ 2 * (2 * c) ≠ 0 :=
      mul_ne_zero (pow_pos hy0pos 2).ne' (mul_pos two_pos hc0).ne'
    calc y t₀ ^ 2 * (2 * c * T) = T * (y t₀ ^ 2 * (2 * c)) := by ring
      _ = (2 * R) ^ 2 := by rw [hTdef, div_mul_cancel₀ _ hne]
  have hpos : 0 < Real.exp (2 * c * (t₀ - T)) := Real.exp_pos _
  have h19 : Real.exp (2 * c * (t₀ - T)) * (Real.exp (2 * c * T) * y t₀ ^ 2)
      ≤ Real.exp (2 * c * (t₀ - T)) * (2 * R) ^ 2 := by
    calc Real.exp (2 * c * (t₀ - T)) * (Real.exp (2 * c * T) * y t₀ ^ 2)
        = Real.exp (2 * c * t₀) * y t₀ ^ 2 := by rw [hsplit]; ring
      _ ≤ Real.exp (2 * c * (t₀ - T)) * y (t₀ - T) ^ 2 := hkey
      _ ≤ Real.exp (2 * c * (t₀ - T)) * (2 * R) ^ 2 :=
        mul_le_mul_of_nonneg_left (hybd _ (by linarith)) hpos.le
  have h20 : Real.exp (2 * c * T) * y t₀ ^ 2 ≤ (2 * R) ^ 2 := le_of_mul_le_mul_left h19 hpos
  have h21 : (1 + 2 * c * T) * y t₀ ^ 2 ≤ Real.exp (2 * c * T) * y t₀ ^ 2 :=
    mul_le_mul_of_nonneg_right hexp1 (sq_nonneg _)
  have h22 : 0 < y t₀ ^ 2 := pow_pos hy0pos 2
  nlinarith

/-- The rest point at the origin, as a backward orbit. -/
lemma backwardOrbit_zero (h0u : gu (0, 0) = 0) (h0s : gs (0, 0) = 0) (h0B : ((0 : X), (0 : Y)) ∈ B)
    (t₀ : ℝ) : BackwardOrbit gu gs B (fun _ => (0 : X)) (fun _ => (0 : Y)) t₀ := by
  refine ⟨fun t _ => ?_, fun t _ => ?_, fun _ _ => h0B⟩
  · simp only [h0u]; exact hasDerivAt_const t 0
  · simp only [h0s]; exact hasDerivAt_const t 0

/-- **A backward orbit in `B` lies in the cone `|s| ≤ L |u|`** (rest point at the origin). -/
theorem backward_orbit_in_cone (hc : ConeField gu gs B a b e₁ e₂) (hL : 0 < L)
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (h1 : e₂ < b * L) (h2 : e₁ * L < a)
    {R : ℝ} (hR : ∀ z ∈ B, ‖z.2‖ ≤ R)
    (h0u : gu (0, 0) = 0) (h0s : gs (0, 0) = 0) (h0B : ((0 : X), (0 : Y)) ∈ B)
    {u : ℝ → X} {s : ℝ → Y} {t₀ : ℝ} (o : BackwardOrbit gu gs B u s t₀) :
    ∀ t ≤ t₀, ‖s t‖ ≤ L * ‖u t‖ := by
  intro t ht
  have h := cone_of_backward_orbits hc hL he₁ he₂ h1 h2 hR (o.mono ht)
    (backwardOrbit_zero h0u h0s h0B t)
  simpa using h

/-- **Exponential decay backward in time.** A backward orbit in `B` satisfies
`|u(t)| ≤ |u(t₀)| exp((a - e₁ L)(t - t₀))` for `t ≤ t₀`; with the previous theorem, `|s(t)|` is
at most `L` times that. So the orbit tends to the rest point as `t → -∞`. -/
theorem backward_orbit_decay (hc : ConeField gu gs B a b e₁ e₂) (hL : 0 < L)
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (h1 : e₂ < b * L) (h2 : e₁ * L < a)
    {R : ℝ} (hR : ∀ z ∈ B, ‖z.2‖ ≤ R)
    (h0u : gu (0, 0) = 0) (h0s : gs (0, 0) = 0) (h0B : ((0 : X), (0 : Y)) ∈ B)
    {u : ℝ → X} {s : ℝ → Y} {t₀ : ℝ} (o : BackwardOrbit gu gs B u s t₀) :
    ∀ t ≤ t₀, ‖u t‖ ≤ ‖u t₀‖ * Real.exp ((a - e₁ * L) * (t - t₀)) := by
  have hκ : 0 < a - e₁ * L := by linarith
  have hcone := backward_orbit_in_cone hc hL he₁ he₂ h1 h2 hR h0u h0s h0B o
  have hd : ∀ τ ≤ t₀, HasDerivAt (fun τ => ‖u τ‖ ^ 2) (2 * ⟪u τ, gu (u τ, s τ)⟫) τ :=
    fun τ hτ => (o.du τ hτ).norm_sq
  have hP : ∀ τ ≤ t₀, (a - e₁ * L) * ‖u τ‖ ^ 2 ≤ ⟪u τ, gu (u τ, s τ)⟫ := by
    intro τ hτ
    have h := hc.hu _ (o.mem τ hτ) _ h0B
    simp only [sub_zero, h0u] at h
    have h3 : e₁ * ‖u τ‖ * ‖s τ‖ ≤ e₁ * ‖u τ‖ * (L * ‖u τ‖) :=
      mul_le_mul_of_nonneg_left (hcone τ hτ) (mul_nonneg he₁ (norm_nonneg _))
    nlinarith
  have hΘ : ∀ τ ≤ t₀, HasDerivAt
      (fun τ => Real.exp (-(2 * (a - e₁ * L)) * τ) * ‖u τ‖ ^ 2)
      (Real.exp (-(2 * (a - e₁ * L)) * τ)
        * (-(2 * (a - e₁ * L)) * ‖u τ‖ ^ 2 + 2 * ⟪u τ, gu (u τ, s τ)⟫)) τ := by
    intro τ hτ
    have h := (hasDerivAt_exp_mul (-(2 * (a - e₁ * L))) τ).mul (hd τ hτ)
    convert h using 1
    all_goals try rfl
    ring
  have hmono : MonotoneOn (fun τ => Real.exp (-(2 * (a - e₁ * L)) * τ) * ‖u τ‖ ^ 2) (Iic t₀) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic t₀)
    · exact fun τ hτ => (hΘ τ hτ).continuousAt.continuousWithinAt
    · intro τ hτ
      rw [interior_Iic] at hτ
      exact (hΘ τ hτ.le).differentiableAt.differentiableWithinAt
    · intro τ hτ
      rw [interior_Iic] at hτ
      rw [(hΘ τ hτ.le).deriv]
      exact mul_nonneg (Real.exp_pos _).le (by linarith [hP τ hτ.le])
  intro t ht
  have h := hmono (mem_Iic.mpr ht) (mem_Iic.mpr le_rfl) ht
  simp only at h
  set F : ℝ := Real.exp ((a - e₁ * L) * (t₀ - t)) with hF
  have hFpos : 0 < F := Real.exp_pos _
  have e1 : Real.exp (-(2 * (a - e₁ * L)) * t)
      = Real.exp (-(2 * (a - e₁ * L)) * t₀) * (F * F) := by
    rw [hF, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have e2 : F * Real.exp ((a - e₁ * L) * (t - t₀)) = 1 := by
    rw [hF, ← Real.exp_add]
    have : (a - e₁ * L) * (t₀ - t) + (a - e₁ * L) * (t - t₀) = 0 := by ring
    rw [this, Real.exp_zero]
  rw [e1] at h
  have hE : 0 < Real.exp (-(2 * (a - e₁ * L)) * t₀) := Real.exp_pos _
  have h4 : F * F * ‖u t‖ ^ 2 ≤ ‖u t₀‖ ^ 2 := by
    have h5 : Real.exp (-(2 * (a - e₁ * L)) * t₀) * (F * F * ‖u t‖ ^ 2)
        ≤ Real.exp (-(2 * (a - e₁ * L)) * t₀) * ‖u t₀‖ ^ 2 := by
      calc Real.exp (-(2 * (a - e₁ * L)) * t₀) * (F * F * ‖u t‖ ^ 2)
          = Real.exp (-(2 * (a - e₁ * L)) * t₀) * (F * F) * ‖u t‖ ^ 2 := by ring
        _ ≤ Real.exp (-(2 * (a - e₁ * L)) * t₀) * ‖u t₀‖ ^ 2 := h
    exact le_of_mul_le_mul_left h5 hE
  have h6 : F * ‖u t‖ ≤ ‖u t₀‖ := by
    by_contra h7
    push_neg at h7
    have h8 : 0 ≤ ‖u t₀‖ := norm_nonneg _
    nlinarith [mul_nonneg hFpos.le (norm_nonneg (u t))]
  calc ‖u t‖ = F * ‖u t‖ * Real.exp ((a - e₁ * L) * (t - t₀)) := by
        rw [mul_right_comm, e2, one_mul]
    _ ≤ ‖u t₀‖ * Real.exp ((a - e₁ * L) * (t - t₀)) :=
        mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le

end cone

/-- **From the Jacobian to the cone condition.** If on a convex set `B` the derivatives `Du`,
`Ds` of the two components of the field satisfy, for every vector `d = (ξ, η)`,
`⟪ξ, Du d⟫ ≥ a |ξ|² - e₁ |ξ| |η|` and `⟪η, Ds d⟫ ≤ -b |η|² + e₂ |ξ| |η|`, then the cone condition
holds on `B`. (The hypotheses follow from `⟪ξ, A_uu ξ⟫ ≥ a |ξ|²`, `|A_us| ≤ e₁`,
`⟪η, A_ss η⟫ ≤ -b |η|²`, `|A_su| ≤ e₂` for the blocks of the Jacobian.) -/
theorem coneField_of_fderiv {gu : X × Y → X} {gs : X × Y → Y} {B : Set (X × Y)}
    (hB : Convex ℝ B) {Du : X × Y → (X × Y →L[ℝ] X)} {Ds : X × Y → (X × Y →L[ℝ] Y)}
    (hgu : ∀ z ∈ B, HasFDerivAt gu (Du z) z) (hgs : ∀ z ∈ B, HasFDerivAt gs (Ds z) z)
    {a b e₁ e₂ : ℝ}
    (hu : ∀ z ∈ B, ∀ d : X × Y, a * ‖d.1‖ ^ 2 - e₁ * ‖d.1‖ * ‖d.2‖ ≤ ⟪d.1, Du z d⟫)
    (hs : ∀ z ∈ B, ∀ d : X × Y, ⟪d.2, Ds z d⟫ ≤ -b * ‖d.2‖ ^ 2 + e₂ * ‖d.1‖ * ‖d.2‖) :
    ConeField gu gs B a b e₁ e₂ := by
  have hγ : ∀ z ∈ B, ∀ w ∈ B, ∀ τ ∈ Icc (0 : ℝ) 1, w + τ • (z - w) ∈ B := by
    intro z hz w hw τ hτ
    have h := hB hw hz (by linarith [hτ.2] : 0 ≤ 1 - τ) hτ.1 (by ring)
    convert h using 1
    module
  have hline : ∀ (z w : X × Y) (τ : ℝ), HasDerivAt (fun τ : ℝ => w + τ • (z - w)) (z - w) τ := by
    intro z w τ
    have h := ((hasDerivAt_id τ).smul_const (z - w)).const_add w
    simpa using h
  constructor
  · intro z hz w hw
    have hφ : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt
        (fun τ : ℝ => ⟪(z - w).1, gu (w + τ • (z - w))⟫)
        ⟪(z - w).1, Du (w + τ • (z - w)) (z - w)⟫ τ := by
      intro τ hτ
      have h1 := (hgu _ (hγ z hz w hw τ hτ)).comp_hasDerivAt τ (hline z w τ)
      have h2 := HasDerivAt.inner ℝ (hasDerivAt_const τ (z - w).1) h1
      simpa using h2
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope
      (fun τ : ℝ => ⟪(z - w).1, gu (w + τ • (z - w))⟫)
      (fun τ : ℝ => ⟪(z - w).1, Du (w + τ • (z - w)) (z - w)⟫) zero_lt_one
      (fun τ hτ => (hφ τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => hφ τ ⟨hτ.1.le, hτ.2.le⟩)
    have hval := hu _ (hγ z hz w hw c ⟨hc.1.le, hc.2.le⟩) (z - w)
    have e : ⟪(z - w).1, Du (w + c • (z - w)) (z - w)⟫ = ⟪(z - w).1, gu z - gu w⟫ := by
      rw [hceq]
      simp [inner_sub_right]
    rw [e] at hval
    exact hval
  · intro z hz w hw
    have hφ : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt
        (fun τ : ℝ => ⟪(z - w).2, gs (w + τ • (z - w))⟫)
        ⟪(z - w).2, Ds (w + τ • (z - w)) (z - w)⟫ τ := by
      intro τ hτ
      have h1 := (hgs _ (hγ z hz w hw τ hτ)).comp_hasDerivAt τ (hline z w τ)
      have h2 := HasDerivAt.inner ℝ (hasDerivAt_const τ (z - w).2) h1
      simpa using h2
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope
      (fun τ : ℝ => ⟪(z - w).2, gs (w + τ • (z - w))⟫)
      (fun τ : ℝ => ⟪(z - w).2, Ds (w + τ • (z - w)) (z - w)⟫) zero_lt_one
      (fun τ hτ => (hφ τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => hφ τ ⟨hτ.1.le, hτ.2.le⟩)
    have hval := hs _ (hγ z hz w hw c ⟨hc.1.le, hc.2.le⟩) (z - w)
    have e : ⟪(z - w).2, Ds (w + c • (z - w)) (z - w)⟫ = ⟪(z - w).2, gs z - gs w⟫ := by
      rw [hceq]
      simp [inner_sub_right]
    rw [e] at hval
    exact hval

end CollinearScattering.Cone
