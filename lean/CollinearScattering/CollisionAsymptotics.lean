import Mathlib

/-!
# Asymptotics at a collinear triple collision: the parabolic scale

Time runs from the collision (ejection). The homothetic solution along the Euler ray has gaps
`e_i R(t)` with `R'' = -k / R²`, `R(0) = 0` and zero energy: `R(t) = (9k/2)^(1/3) t^(2/3)`.

* `scaleR`, `scaleR_cube`, `hasDerivAt_scaleR`, `hasDerivAt_scaleR'`, `scaleR_ode`: the scale,
  with `R³ = (9k/2) t²`, `R' = (2/3) R / t`, `R'' = -(2/9) R / t² = -k / R²`. All fractional
  powers of `t` that occur below are rational expressions in `R` and `t`
  (`t^(4/3) ∝ R²`, `t^(1/3) ∝ t / R`, `t^(-2/3) ∝ 1 / R`).
* `abs_deriv_le_of_second`: if `|δ''| ≤ K / R` and `|δ| ≤ C R²` on `(0, T]`, then
  `|δ'| ≤ 3 K t / R` there. In powers of `t`: `δ'' = O(t^(-2/3))` and `δ = O(t^(4/3))` give
  `δ' = O(t^(1/3))`. This is the step from the sharp two-sided bound for the gaps of a collision
  orbit to the asymptotics of their velocities.

* `gapForce`, `gapForce_antitone`, `gapForce_scale`, `abs_gapForce_sub_le`: the force on a gap,
  its monotonicity in the other gap, its homogeneity and a Lipschitz bound away from collisions.
* `le_of_supersolution`: comparison of the normalized gaps with a supersolution of
  `S'' = -k / S²` on `(0, t₁]` (maximum principle; at the larger normalized gap the acceleration
  is at least that of the homothetic motion).
* `super_ineq`, `sharp_upper`: `R + c R² - 2 k c² t²` is such a supersolution on a short interval,
  so a solution between the barriers `e_i R` and `e_i (R + B t)` satisfies
  `g_i ≤ e_i (R + c R²)` there. (The supersolution is local
  and needs no information at infinity.)
* `velocity_asymptotics`: for such a solution, `|g_i - e_i R| ≤ C R²` and
  `|g_i' - e_i R'| ≤ 3 K t / R` near the collision.

The existence of a solution between the barriers is proved in `GapCollisionOrbit.lean`
(`exists_gapSolution`), and the passage from the gaps to the reduced variables at the Euler point
in `CollisionReduced.lean` (`tendsto_Eplus_of_gapSolution`).
-/

open Set Filter Topology

namespace CollinearScattering.CollisionAsymptotics

/-- The parabolic ejection scale `R(t) = ((9k/2) t²)^(1/3)`. -/
noncomputable def scaleR (k t : ℝ) : ℝ := (9 * k / 2 * t ^ 2) ^ ((1 : ℝ) / 3)

variable {k t : ℝ}

lemma scaleR_pos (hk : 0 < k) (ht : 0 < t) : 0 < scaleR k t :=
  Real.rpow_pos_of_pos (by positivity) _

lemma scaleR_cube (hk : 0 < k) (ht : 0 < t) : scaleR k t ^ 3 = 9 * k / 2 * t ^ 2 := by
  unfold scaleR
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

lemma hasDerivAt_scaleR (hk : 0 < k) (ht : 0 < t) :
    HasDerivAt (scaleR k) (2 / 3 * scaleR k t / t) t := by
  have hu0 : (9 * k / 2 * t ^ 2) ≠ 0 := by positivity
  have hu : HasDerivAt (fun s : ℝ => 9 * k / 2 * s ^ 2) (9 * k / 2 * (2 * t)) t := by
    have h := ((hasDerivAt_id t).pow 2).const_mul (9 * k / 2)
    refine h.congr_deriv ?_
    simp
  have h := hu.rpow_const (p := (1 : ℝ) / 3) (Or.inl hu0)
  have e : 2 / 3 * scaleR k t / t
      = 9 * k / 2 * (2 * t) * (1 / 3) * (9 * k / 2 * t ^ 2) ^ ((1 : ℝ) / 3 - 1) := by
    rw [Real.rpow_sub_one hu0]
    unfold scaleR
    field_simp
  rw [e]
  exact h

lemma hasDerivAt_scaleR' (hk : 0 < k) (ht : 0 < t) :
    HasDerivAt (fun s => 2 / 3 * scaleR k s / s) (-(2 / 9) * scaleR k t / t ^ 2) t := by
  have h := ((hasDerivAt_scaleR hk ht).const_mul (2 / 3 : ℝ)).div (hasDerivAt_id t) ht.ne'
  have e : (fun s => 2 / 3 * scaleR k s / s) = fun s => (2 / 3 * scaleR k s) / id s := rfl
  rw [e]
  refine h.congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- `R'' = -k / R²`. -/
lemma scaleR_ode (hk : 0 < k) (ht : 0 < t) :
    -(2 / 9) * scaleR k t / t ^ 2 = -k / scaleR k t ^ 2 := by
  have hR := scaleR_pos hk ht
  have hc := scaleR_cube hk ht
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-(2 / 9 : ℝ)) * hc

lemma scaleR_mono (hk : 0 < k) {s : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    scaleR k s ≤ scaleR k t := by
  have ht : 0 < t := hs.trans_le hst
  have h3 : scaleR k s ^ 3 ≤ scaleR k t ^ 3 := by
    rw [scaleR_cube hk hs, scaleR_cube hk ht]
    have : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs.le hst 2
    nlinarith
  exact le_of_pow_le_pow_left₀ (by norm_num) (scaleR_pos hk ht).le h3

/-- `3 t / R` is a primitive of `1 / R`. -/
lemma hasDerivAt_three_t_div (hk : 0 < k) (ht : 0 < t) :
    HasDerivAt (fun s => 3 * s / scaleR k s) (1 / scaleR k t) t := by
  have hR := scaleR_pos hk ht
  have h := ((hasDerivAt_id t).const_mul (3 : ℝ)).div (hasDerivAt_scaleR hk ht) hR.ne'
  have e : (fun s => 3 * s / scaleR k s) = fun s => (3 * id s) / scaleR k s := rfl
  rw [e]
  refine h.congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-! ## From the second derivative to the first -/

private lemma deriv_le_of_second {δ δ' δ'' : ℝ → ℝ} {K C T : ℝ} (hk : 0 < k) (hK : 0 ≤ K)
    (hC : 0 ≤ C) (h1 : ∀ t ∈ Ioc 0 T, HasDerivAt δ (δ' t) t)
    (h2 : ∀ t ∈ Ioc 0 T, HasDerivAt δ' (δ'' t) t)
    (hb2 : ∀ t ∈ Ioc 0 T, δ'' t ≤ K / scaleR k t)
    (hb0 : ∀ t ∈ Ioc 0 T, |δ t| ≤ C * scaleR k t ^ 2) :
    ∀ t ∈ Ioc 0 T, δ' t ≤ 3 * K * t / scaleR k t := by
  intro t₀ ht₀
  by_contra hcon
  push_neg at hcon
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = δ' t₀ - 3 * K * t₀ / scaleR k t₀ := ⟨_, rfl⟩
  have hη0 : 0 < η := by linarith
  have hsub : ∀ t, t ∈ Ioc 0 t₀ → t ∈ Ioc 0 T := fun t ht => ⟨ht.1, ht.2.trans ht₀.2⟩
  -- `δ' - 3 K t / R` is antitone, so `δ' ≥ η` on `(0, t₀]`
  have hH : ∀ t ∈ Ioc 0 t₀, HasDerivAt (fun s => δ' s - K * (3 * s / scaleR k s))
      (δ'' t - K * (1 / scaleR k t)) t := fun t ht =>
    (h2 t (hsub t ht)).sub ((hasDerivAt_three_t_div hk ht.1).const_mul K)
  have hanti : AntitoneOn (fun s => δ' s - K * (3 * s / scaleR k s)) (Ioc 0 t₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 t₀)
      (fun t ht => (hH t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · have ht' : t ∈ Ioc 0 t₀ := interior_subset ht
      exact (hH t ht').differentiableAt.differentiableWithinAt
    · have ht' : t ∈ Ioc 0 t₀ := interior_subset ht
      rw [(hH t ht').deriv]
      have h := hb2 t (hsub t ht')
      rw [div_eq_mul_one_div] at h
      linarith
  have hlow : ∀ t ∈ Ioc 0 t₀, η ≤ δ' t := by
    intro t ht
    have h : δ' t₀ - K * (3 * t₀ / scaleR k t₀) ≤ δ' t - K * (3 * t / scaleR k t) :=
      hanti ht (right_mem_Ioc.mpr ht₀.1) ht.2
    have hpos : 0 ≤ K * (3 * t / scaleR k t) :=
      mul_nonneg hK (div_nonneg (by linarith [ht.1]) (scaleR_pos hk ht.1).le)
    have e : δ' t₀ - K * (3 * t₀ / scaleR k t₀) = η := by rw [hη]; ring
    linarith
  -- so `δ - η t` is monotone
  have hG : ∀ t ∈ Ioc 0 t₀, HasDerivAt (fun s => δ s - η * s) (δ' t - η * 1) t := fun t ht =>
    (h1 t (hsub t ht)).sub ((hasDerivAt_id t).const_mul η)
  have hmono : MonotoneOn (fun s => δ s - η * s) (Ioc 0 t₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 t₀)
      (fun t ht => (hG t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · have ht' : t ∈ Ioc 0 t₀ := interior_subset ht
      exact (hG t ht').differentiableAt.differentiableWithinAt
    · have ht' : t ∈ Ioc 0 t₀ := interior_subset ht
      rw [(hG t ht').deriv]
      linarith [hlow t ht']
  have hkey : ∀ t ∈ Ioc 0 t₀, η * t ≤ 4 * C * scaleR k t ^ 2 := by
    intro t ht
    have hth : t / 2 ∈ Ioc 0 t₀ := ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
    have h : δ (t / 2) - η * (t / 2) ≤ δ t - η * t := hmono hth ht (by linarith [ht.1])
    have b1 := abs_le.mp (hb0 t (hsub t ht))
    have b2 := abs_le.mp (hb0 (t / 2) (hsub _ hth))
    have hR : scaleR k (t / 2) ^ 2 ≤ scaleR k t ^ 2 :=
      pow_le_pow_left₀ (scaleR_pos hk hth.1).le (scaleR_mono hk hth.1 (by linarith [ht.1])) 2
    have hR' := mul_le_mul_of_nonneg_left hR hC
    linarith [b1.2, b2.1]
  -- which fails for small `t`, because `R² / t → 0`
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (4 * C) ^ 3 * (9 * k / 2) ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = min t₀ (η ^ 3 / (2 * (A + 1))) := ⟨_, rfl⟩
  have hτpos : 0 < τ := by rw [hτ]; exact lt_min ht₀.1 (by positivity)
  have hτmem : τ ∈ Ioc 0 t₀ := ⟨hτpos, by rw [hτ]; exact min_le_left _ _⟩
  have h := hkey τ hτmem
  have h3 : (η * τ) ^ 3 ≤ (4 * C * scaleR k τ ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) h 3
  have e : (4 * C * scaleR k τ ^ 2) ^ 3 = A * τ * τ ^ 3 := by
    have hc := scaleR_cube hk hτpos
    calc (4 * C * scaleR k τ ^ 2) ^ 3 = (4 * C) ^ 3 * (scaleR k τ ^ 3) ^ 2 := by ring
      _ = A * τ * τ ^ 3 := by rw [hc, hA]; ring
  have e2 : (η * τ) ^ 3 = η ^ 3 * τ ^ 3 := by ring
  rw [e, e2] at h3
  have h4 : η ^ 3 ≤ A * τ := le_of_mul_le_mul_right h3 (by positivity)
  have h5 : A * τ ≤ A * (η ^ 3 / (2 * (A + 1))) :=
    mul_le_mul_of_nonneg_left (by rw [hτ]; exact min_le_right _ _) hA0
  have h6 : A * (η ^ 3 / (2 * (A + 1))) < η ^ 3 := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    have hp : 0 < η ^ 3 := by positivity
    have hq := mul_nonneg hA0 hp.le
    linarith
  linarith

/-- **From the second derivative to the first, at the collision.** If `|δ''| ≤ K / R` and
`|δ| ≤ C R²` on `(0, T]`, where `R` is the parabolic scale, then `|δ'| ≤ 3 K t / R`. -/
theorem abs_deriv_le_of_second {δ δ' δ'' : ℝ → ℝ} {K C T : ℝ} (hk : 0 < k) (hK : 0 ≤ K)
    (hC : 0 ≤ C) (h1 : ∀ t ∈ Ioc 0 T, HasDerivAt δ (δ' t) t)
    (h2 : ∀ t ∈ Ioc 0 T, HasDerivAt δ' (δ'' t) t)
    (hb2 : ∀ t ∈ Ioc 0 T, |δ'' t| ≤ K / scaleR k t)
    (hb0 : ∀ t ∈ Ioc 0 T, |δ t| ≤ C * scaleR k t ^ 2) :
    ∀ t ∈ Ioc 0 T, |δ' t| ≤ 3 * K * t / scaleR k t := by
  intro t ht
  rw [abs_le]
  constructor
  · have h : -δ' t ≤ 3 * K * t / scaleR k t :=
      deriv_le_of_second (δ := fun s => -δ s) (δ' := fun s => -δ' s) (δ'' := fun s => -δ'' s)
        hk hK hC (fun s hs => (h1 s hs).neg) (fun s hs => (h2 s hs).neg)
        (fun s hs => by have := (abs_le.mp (hb2 s hs)).1; linarith)
        (fun s hs => by simpa using hb0 s hs) t ht
    linarith
  · exact deriv_le_of_second hk hK hC h1 h2 (fun s hs => (abs_le.mp (hb2 s hs)).2) hb0 t ht

/-! ## The gap force -/

/-- The acceleration of one gap of three bodies on a line: `-p / s² + q (1/y² - 1/(s+y)²)`,
where `s` is the gap and `y` the other gap. -/
noncomputable def gapForce (p q s y : ℝ) : ℝ := -p / s ^ 2 + q * (1 / y ^ 2 - 1 / (s + y) ^ 2)

private lemma tidal_factor {s y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    1 / y ^ 2 - 1 / (s + y) ^ 2 = (s / (y * (s + y))) * (1 / y + 1 / (s + y)) := by
  have h := (add_pos hs hy).ne'
  field_simp
  ring

/-- The force on a gap decreases when the other gap grows. -/
lemma gapForce_antitone {p q s x y : ℝ} (hq : 0 ≤ q) (hs : 0 < s) (hx : 0 < x) (hxy : x ≤ y) :
    gapForce p q s y ≤ gapForce p q s x := by
  have hy := lt_of_lt_of_le hx hxy
  unfold gapForce
  rw [tidal_factor hs hx, tidal_factor hs hy]
  gcongr

/-- Homogeneity of degree `-2`. -/
lemma gapForce_scale {r : ℝ} (hr : r ≠ 0) (p q x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x + y ≠ 0) : gapForce p q (r * x) (r * y) = gapForce p q x y / r ^ 2 := by
  unfold gapForce
  rw [← mul_add]
  field_simp

private lemma abs_inv_sq_sub_le {a b σ : ℝ} (hσ : 0 < σ) (ha : σ ≤ a) (hb : σ ≤ b) :
    |1 / a ^ 2 - 1 / b ^ 2| ≤ 2 / σ ^ 3 * |a - b| := by
  have ha0 : 0 < a := hσ.trans_le ha
  have hb0 : 0 < b := hσ.trans_le hb
  have e : 1 / a ^ 2 - 1 / b ^ 2 = (b - a) * ((a + b) / (a ^ 2 * b ^ 2)) := by
    field_simp
    ring
  have hfac : (a + b) / (a ^ 2 * b ^ 2) ≤ 2 / σ ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : σ ^ 3 ≤ a * b ^ 2 := by
      calc σ ^ 3 = σ * σ ^ 2 := by ring
        _ ≤ a * b ^ 2 := mul_le_mul ha (pow_le_pow_left₀ hσ.le hb 2) (by positivity) ha0.le
    have h2 : σ ^ 3 ≤ a ^ 2 * b := by
      calc σ ^ 3 = σ ^ 2 * σ := by ring
        _ ≤ a ^ 2 * b := mul_le_mul (pow_le_pow_left₀ hσ.le ha 2) hb hσ.le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h1 ha0.le, mul_le_mul_of_nonneg_left h2 hb0.le]
  rw [e, abs_mul, abs_sub_comm b a, abs_of_pos (by positivity : 0 < (a + b) / (a ^ 2 * b ^ 2))]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)

/-- Away from collisions the gap force is Lipschitz, with constant of order `σ⁻³`. -/
lemma abs_gapForce_sub_le {p q s s' y y' σ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hσ : 0 < σ)
    (hs : σ ≤ s) (hs' : σ ≤ s') (hy : σ ≤ y) (hy' : σ ≤ y') :
    |gapForce p q s y - gapForce p q s' y'| ≤ (2 * p + 4 * q) / σ ^ 3 * (|s - s'| + |y - y'|) := by
  have h1 := abs_inv_sq_sub_le hσ hs hs'
  have h2 := abs_inv_sq_sub_le hσ hy hy'
  have h3 := abs_inv_sq_sub_le hσ (show σ ≤ s + y by linarith) (show σ ≤ s' + y' by linarith)
  have h4 : |s + y - (s' + y')| ≤ |s - s'| + |y - y'| := by
    have : s + y - (s' + y') = (s - s') + (y - y') := by ring
    rw [this]
    exact abs_add_le _ _
  have e : gapForce p q s y - gapForce p q s' y'
      = -p * (1 / s ^ 2 - 1 / s' ^ 2) + q * (1 / y ^ 2 - 1 / y' ^ 2)
        - q * (1 / (s + y) ^ 2 - 1 / (s' + y') ^ 2) := by
    unfold gapForce
    ring
  have hc : 0 ≤ 2 / σ ^ 3 := by positivity
  have b1 : |-p * (1 / s ^ 2 - 1 / s' ^ 2)| ≤ p * (2 / σ ^ 3 * |s - s'|) := by
    rw [abs_mul, abs_neg, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left h1 hp
  have b2 : |q * (1 / y ^ 2 - 1 / y' ^ 2)| ≤ q * (2 / σ ^ 3 * |y - y'|) := by
    rw [abs_mul, abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left h2 hq
  have b3 : |q * (1 / (s + y) ^ 2 - 1 / (s' + y') ^ 2)|
      ≤ q * (2 / σ ^ 3 * (|s - s'| + |y - y'|)) := by
    rw [abs_mul, abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 hc)) hq
  rw [e]
  have t1 := abs_sub (-p * (1 / s ^ 2 - 1 / s' ^ 2) + q * (1 / y ^ 2 - 1 / y' ^ 2))
    (q * (1 / (s + y) ^ 2 - 1 / (s' + y') ^ 2))
  have t2 := abs_add_le (-p * (1 / s ^ 2 - 1 / s' ^ 2)) (q * (1 / y ^ 2 - 1 / y' ^ 2))
  have n1 := abs_nonneg (s - s')
  have n2 := abs_nonneg (y - y')
  have hpc := mul_nonneg hp hc
  have hqc := mul_nonneg hq hc
  have e2 : (2 * p + 4 * q) / σ ^ 3 * (|s - s'| + |y - y'|)
      = p * (2 / σ ^ 3 * |s - s'|) + q * (2 / σ ^ 3 * |y - y'|)
        + q * (2 / σ ^ 3 * (|s - s'| + |y - y'|))
        + (p * (2 / σ ^ 3)) * |y - y'| + (q * (2 / σ ^ 3)) * |s - s'| := by
    ring
  rw [e2]
  have x1 := mul_nonneg hpc n2
  have x2 := mul_nonneg hqc n1
  linarith

/-! ## A second derivative test -/

/-- A function whose derivative vanishes at `t` and has a positive derivative there has no local
maximum at `t`. -/
lemma not_isLocalMax_of_second_pos {w w' : ℝ → ℝ} {c t : ℝ}
    (hw : ∀ᶠ s in 𝓝 t, HasDerivAt w (w' s) s) (hw' : HasDerivAt w' c t) (h0 : w' t = 0)
    (hc : 0 < c) : ¬ IsLocalMax w t := by
  intro hmax
  -- the derivative is positive just to the right of `t`
  have hslope := hasDerivAt_iff_tendsto_slope.mp hw'
  have hpos : ∀ᶠ s in 𝓝[≠] t, 0 < slope w' t s := hslope.eventually (lt_mem_nhds hc)
  have hpos' : ∀ᶠ s in 𝓝[>] t, 0 < w' s := by
    have h1 : ∀ᶠ s in 𝓝[>] t, 0 < slope w' t s :=
      hpos.filter_mono (nhdsWithin_mono t fun s hs => ne_of_gt hs)
    filter_upwards [h1, self_mem_nhdsWithin] with s hs hst
    rw [slope_def_field, h0, sub_zero] at hs
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hst)).mp hs
  -- so `w` increases there
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hw.and hmax)
  obtain ⟨ε', hε', hball'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one t)).mp
    (hpos'.and (nhdsWithin_le_nhds (Metric.ball_mem_nhds t hε)))
  -- pick a point `s` in `(t, ε')`
  set s : ℝ := (t + ε') / 2 with hs
  have hε't : t < ε' := hε'
  have hs1 : t < s := by rw [hs]; linarith
  have hs2 : s < ε' := by rw [hs]; linarith
  have hderiv : ∀ x ∈ Ioo t ε', HasDerivAt w (w' x) x ∧ 0 < w' x := by
    intro x hx
    have h := hball' hx
    exact ⟨(hball h.2).1, h.1⟩
  have hcont : ContinuousOn w (Icc t s) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h]
      exact (hball (Metric.mem_ball_self hε)).1.continuousAt.continuousWithinAt
    · exact (hderiv x ⟨h, hx.2.trans_lt hs2⟩).1.continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope w w' hs1 hcont
    (fun x hx => (hderiv x ⟨hx.1, hx.2.trans hs2⟩).1)
  have hξpos := (hderiv ξ ⟨hξ.1, hξ.2.trans hs2⟩).2
  rw [hξeq] at hξpos
  have hlt : w t < w s := by
    have := (div_pos_iff_of_pos_right (sub_pos.mpr hs1)).mp hξpos
    linarith
  have hsball : s ∈ Metric.ball t ε := (hball' ⟨hs1, hs2⟩).2
  have hle : w s ≤ w t := (hball hsball).2
  linarith

/-! ## Comparison with a supersolution along the Euler ray -/

/-- At the gap with the larger normalized size the acceleration is at least that of the
homothetic motion of that size. -/
lemma accel_ge {p q e e' k u v : ℝ} (hq : 0 ≤ q) (he : 0 < e) (he' : 0 < e')
    (rel : gapForce p q e e' = -k * e) (hv : 0 < v) (huv : v ≤ u) :
    -k * e / u ^ 2 ≤ gapForce p q (u * e) (v * e') := by
  have hu : 0 < u := hv.trans_le huv
  have h1 : gapForce p q (u * e) (u * e') ≤ gapForce p q (u * e) (v * e') :=
    gapForce_antitone hq (mul_pos hu he) (mul_pos hv he') (mul_le_mul_of_nonneg_right huv he'.le)
  rw [gapForce_scale hu.ne' p q e e' he.ne' he'.ne' (add_pos he he').ne', rel] at h1
  exact h1

/-- One gap cannot have an interior positive maximum of `g / e - S` at a time when it is the
larger normalized gap, if `S` is a supersolution of `S'' = -k / S²`. -/
private lemma no_interior_max {p q e e' k : ℝ} {g g' v S S' S'' : ℝ → ℝ} {a b t : ℝ}
    (hq : 0 ≤ q) (he : 0 < e) (he' : 0 < e') (hk : 0 < k) (rel : gapForce p q e e' = -k * e)
    (ht : t ∈ Ioo a b) (hg : ∀ s ∈ Ioo a b, HasDerivAt g (v s) s)
    (hv : HasDerivAt v (gapForce p q (g t) (g' t)) t) (hg'pos : 0 < g' t) (hS : 0 < S t)
    (hS1 : ∀ s ∈ Ioo a b, HasDerivAt S (S' s) s) (hS2 : HasDerivAt S' (S'' t) t)
    (hsuper : S'' t ≤ -k / S t ^ 2) (hpos : 0 < g t / e - S t) (hother : g' t / e' ≤ g t / e)
    (hmax : ∀ s ∈ Ioo a b, g s / e - S s ≤ g t / e - S t) : False := by
  have hw : ∀ᶠ s in 𝓝 t, HasDerivAt (fun s => g s / e - S s) (v s / e - S' s) s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact ((hg s hs).div_const e).sub (hS1 s hs)
  have hw' : HasDerivAt (fun s => v s / e - S' s)
      (gapForce p q (g t) (g' t) / e - S'' t) t := (hv.div_const e).sub hS2
  have hlocal : IsLocalMax (fun s => g s / e - S s) t := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hmax s hs
  have h0 : v t / e - S' t = 0 :=
    hlocal.hasDerivAt_eq_zero (((hg t ht).div_const e).sub (hS1 t ht))
  have hu : S t < g t / e := by linarith
  have hu0 : 0 < g t / e := hS.trans hu
  have hvv : 0 < g' t / e' := div_pos hg'pos he'
  have hacc := accel_ge (p := p) hq he he' rel hvv hother
  have e1 : g t / e * e = g t := div_mul_cancel₀ _ he.ne'
  have e2 : g' t / e' * e' = g' t := div_mul_cancel₀ _ he'.ne'
  rw [e1, e2] at hacc
  have hstrict : -k / S t ^ 2 < -k / (g t / e) ^ 2 := by
    rw [neg_div, neg_div, neg_lt_neg_iff]
    exact div_lt_div_of_pos_left hk (pow_pos hS 2) (pow_lt_pow_left₀ hu hS.le (by norm_num))
  have hc : 0 < gapForce p q (g t) (g' t) / e - S'' t := by
    have h2 : -k / (g t / e) ^ 2 ≤ gapForce p q (g t) (g' t) / e := by
      rw [le_div_iff₀ he]
      have : -k / (g t / e) ^ 2 * e = -k * e / (g t / e) ^ 2 := by ring
      rw [this]
      exact hacc
    linarith
  exact not_isLocalMax_of_second_pos hw hw' h0 hc hlocal

/-- The inequality that makes `R + c R² - 2 k c² t²` a supersolution of `S'' = -k / S²`. -/
lemma super_ineq {k c R t : ℝ} (hk : 0 < k) (hc : 0 ≤ c) (hR : 0 < R) (ht : 0 < t)
    (hcube : R ^ 3 = 9 * k / 2 * t ^ 2) (hy : 2 * k * c * t ^ 2 ≤ R ^ 2) :
    -(2 / 9) * R / t ^ 2 + 4 / 9 * c * R ^ 2 / t ^ 2 - 4 * k * c ^ 2
      ≤ -k / (R + c * R ^ 2 - 2 * k * c ^ 2 * t ^ 2) ^ 2 := by
  obtain ⟨y, hyd⟩ : ∃ y : ℝ, y = c * R ^ 2 - 2 * k * c ^ 2 * t ^ 2 := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by
    have h := mul_nonneg hc (sub_nonneg.mpr hy)
    rw [hyd]
    linarith
  have hyle : y ≤ c * R ^ 2 := by
    have h : 0 ≤ 2 * k * c ^ 2 * t ^ 2 := by positivity
    rw [hyd]
    linarith
  have hSy : R + c * R ^ 2 - 2 * k * c ^ 2 * t ^ 2 = R + y := by rw [hyd]; ring
  rw [hSy]
  have hx0 : 0 ≤ y / R := div_nonneg hy0 hR.le
  have h1 : 1 ≤ (1 - 2 * (y / R) + 3 * (y / R) ^ 2) * (1 + y / R) ^ 2 := by
    nlinarith [pow_nonneg hx0 3, pow_nonneg hx0 4]
  have hS : R + y = R * (1 + y / R) := by field_simp
  have h2 : k / (R + y) ^ 2 ≤ k / R ^ 2 * (1 - 2 * (y / R) + 3 * (y / R) ^ 2) := by
    rw [hS, mul_pow, div_le_iff₀ (by positivity)]
    have e : k / R ^ 2 * (1 - 2 * (y / R) + 3 * (y / R) ^ 2) * (R ^ 2 * (1 + y / R) ^ 2)
        = k * ((1 - 2 * (y / R) + 3 * (y / R) ^ 2) * (1 + y / R) ^ 2) := by
      field_simp
    rw [e]
    exact le_mul_of_one_le_right hk.le h1
  have hkR : k / R ^ 2 = 2 / 9 * R / t ^ 2 := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(2 / 9 : ℝ)) * hcube
  have h3 : 2 / 9 * R / t ^ 2 * (1 - 2 * (y / R) + 3 * (y / R) ^ 2)
      ≤ 2 / 9 * R / t ^ 2 - 4 / 9 * c * R ^ 2 / t ^ 2 + 4 * k * c ^ 2 := by
    have e : 2 / 9 * R / t ^ 2 * (1 - 2 * (y / R) + 3 * (y / R) ^ 2)
        = 2 / 9 * R / t ^ 2 - 4 / 9 * y / t ^ 2 + 2 / 3 * y ^ 2 / (R * t ^ 2) := by
      field_simp
      ring
    have hy2 : y ^ 2 ≤ (c * R ^ 2) ^ 2 := pow_le_pow_left₀ hy0 hyle 2
    have h4 : 2 / 3 * y ^ 2 / (R * t ^ 2) ≤ 3 * k * c ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have e3 : 2 / 3 * (c * R ^ 2) ^ 2 = 3 * k * c ^ 2 * (R * t ^ 2) := by
        linear_combination (2 / 3 * c ^ 2 * R) * hcube
      linarith
    have e2 : 4 / 9 * y / t ^ 2 = 4 / 9 * c * R ^ 2 / t ^ 2 - 8 / 9 * k * c ^ 2 := by
      rw [hyd]
      field_simp
      ring
    have hkc : 0 ≤ k * c ^ 2 := by positivity
    rw [e, e2]
    linarith
  rw [hkR] at h2
  have h5 := h2.trans h3
  have hAB : -(2 / 9) * R / t ^ 2 + 4 / 9 * c * R ^ 2 / t ^ 2 - 4 * k * c ^ 2
      = -(2 / 9 * R / t ^ 2 - 4 / 9 * c * R ^ 2 / t ^ 2 + 4 * k * c ^ 2) := by ring
  rw [neg_div, hAB]
  exact neg_le_neg h5

/-! ## Solutions of the gap equations between the Euler barriers -/

/-- Euler proportions `e₀, e₁` of the two gaps: the homothetic motion `e_i R` solves the gap
equations when `R'' = -k / R²`. -/
structure EulerRay (p₀ q₀ p₁ q₁ e₀ e₁ k : ℝ) : Prop where
  he₀ : 0 < e₀
  he₁ : 0 < e₁
  hk : 0 < k
  hp₀ : 0 ≤ p₀
  hp₁ : 0 ≤ p₁
  hq₀ : 0 ≤ q₀
  hq₁ : 0 ≤ q₁
  rel₀ : gapForce p₀ q₀ e₀ e₁ = -k * e₀
  rel₁ : gapForce p₁ q₁ e₁ e₀ = -k * e₁

/-- A solution of the gap equations on `(0, T]`, with velocities `v₀, v₁`. -/
structure GapSolution (p₀ q₀ p₁ q₁ : ℝ) (g₀ g₁ v₀ v₁ : ℝ → ℝ) (T : ℝ) : Prop where
  d₀ : ∀ t ∈ Ioc 0 T, HasDerivAt g₀ (v₀ t) t
  d₁ : ∀ t ∈ Ioc 0 T, HasDerivAt g₁ (v₁ t) t
  dd₀ : ∀ t ∈ Ioc 0 T, HasDerivAt v₀ (gapForce p₀ q₀ (g₀ t) (g₁ t)) t
  dd₁ : ∀ t ∈ Ioc 0 T, HasDerivAt v₁ (gapForce p₁ q₁ (g₁ t) (g₀ t)) t

variable {p₀ q₀ p₁ q₁ e₀ e₁ T : ℝ} {g₀ g₁ v₀ v₁ : ℝ → ℝ}

/-- **Comparison with a supersolution.** Let `S > 0` satisfy `S'' ≤ -k / S²` on `(0, t₁]`. If
both normalized gaps `g_i / e_i` are at most `S` at `t₁` and at most `S + ε` near `0` for every
`ε > 0`, then they are at most `S` on `(0, t₁]`. -/
theorem le_of_supersolution (E : EulerRay p₀ q₀ p₁ q₁ e₀ e₁ k)
    (hsol : GapSolution p₀ q₀ p₁ q₁ g₀ g₁ v₀ v₁ T)
    (hpos : ∀ t ∈ Ioc 0 T, 0 < g₀ t ∧ 0 < g₁ t) {S S' S'' : ℝ → ℝ} {t₁ : ℝ}
    (ht₁ : t₁ ∈ Ioc 0 T) (hS : ∀ t ∈ Ioc 0 t₁, 0 < S t)
    (hS1 : ∀ t ∈ Ioc 0 t₁, HasDerivAt S (S' t) t)
    (hS2 : ∀ t ∈ Ioc 0 t₁, HasDerivAt S' (S'' t) t)
    (hsuper : ∀ t ∈ Ioc 0 t₁, S'' t ≤ -k / S t ^ 2)
    (hend : g₀ t₁ ≤ e₀ * S t₁ ∧ g₁ t₁ ≤ e₁ * S t₁)
    (hzero : ∀ ε > 0, ∃ a ∈ Ioc 0 t₁, ∀ t ∈ Ioc 0 a,
      g₀ t ≤ e₀ * (S t + ε) ∧ g₁ t ≤ e₁ * (S t + ε)) :
    ∀ t ∈ Ioc 0 t₁, g₀ t ≤ e₀ * S t ∧ g₁ t ≤ e₁ * S t := by
  have he₀ := E.he₀
  have he₁ := E.he₁
  by_contra hcon
  push_neg at hcon
  obtain ⟨t₀, ht₀, hbad⟩ := hcon
  obtain ⟨η, hηd⟩ : ∃ η : ℝ, η = max (g₀ t₀ / e₀ - S t₀) (g₁ t₀ / e₁ - S t₀) := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηd]
    by_cases h : g₀ t₀ ≤ e₀ * S t₀
    · have h1 := hbad h
      refine lt_max_of_lt_right ?_
      rw [sub_pos, lt_div_iff₀ he₁]
      linarith [mul_comm (S t₀) e₁]
    · push_neg at h
      refine lt_max_of_lt_left ?_
      rw [sub_pos, lt_div_iff₀ he₀]
      linarith [mul_comm (S t₀) e₀]
  obtain ⟨a, ha, hsmall⟩ := hzero (η / 2) (by positivity)
  have hMa : ∀ t ∈ Ioc 0 a, max (g₀ t / e₀ - S t) (g₁ t / e₁ - S t) ≤ η / 2 := by
    intro t ht
    obtain ⟨h0, h1⟩ := hsmall t ht
    refine max_le ?_ ?_
    · rw [sub_le_iff_le_add, div_le_iff₀ he₀]
      linarith [mul_comm e₀ (S t + η / 2)]
    · rw [sub_le_iff_le_add, div_le_iff₀ he₁]
      linarith [mul_comm e₁ (S t + η / 2)]
  have hat₀ : a < t₀ := by
    by_contra h
    push_neg at h
    have h2 := hMa t₀ ⟨ht₀.1, h⟩
    rw [← hηd] at h2
    linarith
  have hsubT : ∀ t, t ∈ Icc a t₁ → t ∈ Ioc 0 T := fun t ht =>
    ⟨ha.1.trans_le ht.1, ht.2.trans ht₁.2⟩
  have hsub1 : ∀ t, t ∈ Icc a t₁ → t ∈ Ioc 0 t₁ := fun t ht => ⟨ha.1.trans_le ht.1, ht.2⟩
  have hc₀ : ∀ t ∈ Icc a t₁, ContinuousWithinAt (fun t => g₀ t / e₀ - S t) (Icc a t₁) t :=
    fun t ht => (((hsol.d₀ t (hsubT t ht)).continuousAt.div_const e₀).sub
      (hS1 t (hsub1 t ht)).continuousAt).continuousWithinAt
  have hc₁ : ∀ t ∈ Icc a t₁, ContinuousWithinAt (fun t => g₁ t / e₁ - S t) (Icc a t₁) t :=
    fun t ht => (((hsol.d₁ t (hsubT t ht)).continuousAt.div_const e₁).sub
      (hS1 t (hsub1 t ht)).continuousAt).continuousWithinAt
  have hcont : ContinuousOn (fun t => max (g₀ t / e₀ - S t) (g₁ t / e₁ - S t)) (Icc a t₁) :=
    fun t ht => Filter.Tendsto.max (hc₀ t ht) (hc₁ t ht)
  obtain ⟨ts, hts, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀, ⟨hat₀.le, ht₀.2⟩⟩ hcont
  have hmax' := isMaxOn_iff.mp hmax
  have hMts : η ≤ max (g₀ ts / e₀ - S ts) (g₁ ts / e₁ - S ts) := by
    rw [hηd]
    exact hmax' t₀ ⟨hat₀.le, ht₀.2⟩
  have hts_a : ts ≠ a := by
    rintro rfl
    have h2 := hMa ts ⟨ha.1, le_rfl⟩
    linarith
  have hts_1 : ts ≠ t₁ := by
    rintro rfl
    have h0 : g₀ ts / e₀ - S ts ≤ 0 := by
      rw [sub_nonpos, div_le_iff₀ he₀]
      linarith [hend.1, mul_comm e₀ (S ts)]
    have h1 : g₁ ts / e₁ - S ts ≤ 0 := by
      rw [sub_nonpos, div_le_iff₀ he₁]
      linarith [hend.2, mul_comm e₁ (S ts)]
    have h2 := max_le h0 h1
    linarith
  have hint : ts ∈ Ioo a t₁ :=
    ⟨lt_of_le_of_ne hts.1 (Ne.symm hts_a), lt_of_le_of_ne hts.2 hts_1⟩
  have hI : ∀ s, s ∈ Ioo a t₁ → s ∈ Ioc 0 t₁ := fun s hs => ⟨ha.1.trans hs.1, hs.2.le⟩
  have hIT : ∀ s, s ∈ Ioo a t₁ → s ∈ Ioc 0 T := fun s hs =>
    ⟨ha.1.trans hs.1, hs.2.le.trans ht₁.2⟩
  rcases le_total (g₁ ts / e₁ - S ts) (g₀ ts / e₀ - S ts) with h | h
  · have hM : max (g₀ ts / e₀ - S ts) (g₁ ts / e₁ - S ts) = g₀ ts / e₀ - S ts := max_eq_left h
    rw [hM] at hMts
    refine no_interior_max (p := p₀) (q := q₀) (e := e₀) (e' := e₁) (g := g₀) (g' := g₁)
      (v := v₀) (S := S) (S' := S') (S'' := S'') E.hq₀ he₀ he₁ E.hk E.rel₀ hint
      (fun s hs => hsol.d₀ s (hIT s hs)) (hsol.dd₀ ts (hIT ts hint)) (hpos ts (hIT ts hint)).2
      (hS ts (hI ts hint)) (fun s hs => hS1 s (hI s hs)) (hS2 ts (hI ts hint))
      (hsuper ts (hI ts hint)) (by linarith) (by linarith) ?_
    intro s hs
    have h1 := hmax' s ⟨hs.1.le, hs.2.le⟩
    rw [hM] at h1
    exact (le_max_left _ _).trans h1
  · have hM : max (g₀ ts / e₀ - S ts) (g₁ ts / e₁ - S ts) = g₁ ts / e₁ - S ts := max_eq_right h
    rw [hM] at hMts
    refine no_interior_max (p := p₁) (q := q₁) (e := e₁) (e' := e₀) (g := g₁) (g' := g₀)
      (v := v₁) (S := S) (S' := S') (S'' := S'') E.hq₁ he₁ he₀ E.hk E.rel₁ hint
      (fun s hs => hsol.d₁ s (hIT s hs)) (hsol.dd₁ ts (hIT ts hint)) (hpos ts (hIT ts hint)).1
      (hS ts (hI ts hint)) (fun s hs => hS1 s (hI s hs)) (hS2 ts (hI ts hint))
      (hsuper ts (hI ts hint)) (by linarith) (by linarith) ?_
    intro s hs
    have h1 := hmax' s ⟨hs.1.le, hs.2.le⟩
    rw [hM] at h1
    exact (le_max_right _ _).trans h1

/-! ## The sharp upper bound -/

/-- The local supersolution `R + c R² - 2 k c² t²`. -/
noncomputable def superS (k c t : ℝ) : ℝ :=
  scaleR k t + c * scaleR k t ^ 2 - 2 * k * c ^ 2 * t ^ 2

lemma hasDerivAt_superS (hk : 0 < k) (c : ℝ) (ht : 0 < t) :
    HasDerivAt (superS k c)
      (2 / 3 * scaleR k t / t + 4 / 3 * c * scaleR k t ^ 2 / t - 4 * k * c ^ 2 * t) t := by
  have hR := hasDerivAt_scaleR hk ht
  have h := (hR.add ((hR.pow 2).const_mul c)).sub
    (((hasDerivAt_id t).pow 2).const_mul (2 * k * c ^ 2))
  have e : superS k c = fun s => scaleR k s + c * scaleR k s ^ 2 - 2 * k * c ^ 2 * id s ^ 2 := rfl
  rw [e]
  refine h.congr_deriv ?_
  simp only [id]
  ring

lemma hasDerivAt_superS' (hk : 0 < k) (c : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => 2 / 3 * scaleR k s / s + 4 / 3 * c * scaleR k s ^ 2 / s
        - 4 * k * c ^ 2 * s)
      (-(2 / 9) * scaleR k t / t ^ 2 + 4 / 9 * c * scaleR k t ^ 2 / t ^ 2 - 4 * k * c ^ 2) t := by
  have hR := hasDerivAt_scaleR hk ht
  have h1 := hasDerivAt_scaleR' hk ht
  have h2 := ((hR.pow 2).const_mul (4 / 3 * c)).div (hasDerivAt_id t) ht.ne'
  have h3 := (hasDerivAt_id t).const_mul (4 * k * c ^ 2)
  have h := (h1.add h2).sub h3
  have e : (fun s => 2 / 3 * scaleR k s / s + 4 / 3 * c * scaleR k s ^ 2 / s - 4 * k * c ^ 2 * s)
      = fun s => 2 / 3 * scaleR k s / s + (4 / 3 * c * scaleR k s ^ 2) / id s
        - 4 * k * c ^ 2 * id s := rfl
  rw [e]
  refine h.congr_deriv ?_
  simp only [id, Pi.pow_apply]
  field_simp
  ring

/-- **The sharp upper bound.** A solution of the gap equations on `(0, T]` that lies between the
Euler barriers `e_i R` and `e_i (R + B t)` satisfies `g_i ≤ e_i (R + c R²)` on the interval
`(0, 32 B³ / (81 k² c³)]`, for every `c ≥ B² / k` for which this interval lies in `(0, T]`. In
powers of `t`: the gaps are `e_i R + O(t^(4/3))`. -/
theorem sharp_upper (E : EulerRay p₀ q₀ p₁ q₁ e₀ e₁ k)
    (hsol : GapSolution p₀ q₀ p₁ q₁ g₀ g₁ v₀ v₁ T) {B c : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hcB : B ^ 2 ≤ k * c) (ht₁T : 32 * B ^ 3 / (81 * k ^ 2 * c ^ 3) ≤ T)
    (hlow : ∀ t ∈ Ioc 0 T, e₀ * scaleR k t ≤ g₀ t ∧ e₁ * scaleR k t ≤ g₁ t)
    (hup : ∀ t ∈ Ioc 0 T,
      g₀ t ≤ e₀ * (scaleR k t + B * t) ∧ g₁ t ≤ e₁ * (scaleR k t + B * t)) :
    ∀ t ∈ Ioc 0 (32 * B ^ 3 / (81 * k ^ 2 * c ^ 3)),
      g₀ t ≤ e₀ * (scaleR k t + c * scaleR k t ^ 2) ∧
        g₁ t ≤ e₁ * (scaleR k t + c * scaleR k t ^ 2) := by
  have hk := E.hk
  have he₀ := E.he₀
  have he₁ := E.he₁
  obtain ⟨t₁, ht₁d⟩ : ∃ t₁ : ℝ, t₁ = 32 * B ^ 3 / (81 * k ^ 2 * c ^ 3) := ⟨_, rfl⟩
  rw [← ht₁d] at ht₁T ⊢
  have ht₁pos : 0 < t₁ := by rw [ht₁d]; positivity
  have ht₁e : 81 * k ^ 2 * c ^ 3 * t₁ = 32 * B ^ 3 := by rw [ht₁d]; field_simp
  have hkc : 0 < k * c := mul_pos hk hc
  have hB6 : B ^ 6 ≤ (k * c) ^ 3 := by
    have h := pow_le_pow_left₀ (sq_nonneg B) hcB 3
    calc B ^ 6 = (B ^ 2) ^ 3 := by ring
      _ ≤ (k * c) ^ 3 := h
  have ht1sq : 256 * k * c ^ 3 * t₁ ^ 2 ≤ 81 := by
    have h1 : (81 * k ^ 2 * c ^ 3 * t₁) ^ 2 = (32 * B ^ 3) ^ 2 := by rw [ht₁e]
    have h1' : 6561 * k ^ 4 * c ^ 6 * t₁ ^ 2 = 1024 * B ^ 6 := by linear_combination h1
    have e4 : 6561 * (k * c ^ 3 * t₁ ^ 2) * (k * c) ^ 3 = 6561 * k ^ 4 * c ^ 6 * t₁ ^ 2 := by ring
    have h3 : 6561 * (k * c ^ 3 * t₁ ^ 2) * (k * c) ^ 3 ≤ 1024 * (k * c) ^ 3 := by
      rw [e4, h1']
      linarith
    have h4 := le_of_mul_le_mul_right h3 (pow_pos hkc 3)
    linarith
  have hyt : ∀ t ∈ Ioc 0 t₁, 4 * k * c * t ^ 2 ≤ scaleR k t ^ 2 := by
    intro t ht
    have htt : t ^ 2 ≤ t₁ ^ 2 := pow_le_pow_left₀ ht.1.le ht.2 2
    have h1 : 256 * k * c ^ 3 * t ^ 2 ≤ 81 := by
      have h : 256 * k * c ^ 3 * t ^ 2 ≤ 256 * k * c ^ 3 * t₁ ^ 2 :=
        mul_le_mul_of_nonneg_left htt (by positivity)
      linarith
    have hc3 := scaleR_cube hk ht.1
    have h2 : (4 * k * c * t ^ 2) ^ 3 ≤ (scaleR k t ^ 2) ^ 3 := by
      have e1 : (scaleR k t ^ 2) ^ 3 = (9 * k / 2 * t ^ 2) ^ 2 := by rw [← hc3]; ring
      have e2 : (4 * k * c * t ^ 2) ^ 3 = k ^ 2 * t ^ 4 / 4 * (256 * k * c ^ 3 * t ^ 2) := by ring
      have e3 : (9 * k / 2 * t ^ 2) ^ 2 = k ^ 2 * t ^ 4 / 4 * 81 := by ring
      rw [e1, e2, e3]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h2
  have hRpos : ∀ t ∈ Ioc 0 t₁, 0 < scaleR k t := fun t ht => scaleR_pos hk ht.1
  have hSge : ∀ t ∈ Ioc 0 t₁, scaleR k t + c * scaleR k t ^ 2 / 2 ≤ superS k c t := by
    intro t ht
    have h := mul_le_mul_of_nonneg_left (hyt t ht) hc.le
    unfold superS
    linarith
  have hSle : ∀ t ∈ Ioc 0 t₁, superS k c t ≤ scaleR k t + c * scaleR k t ^ 2 := by
    intro t ht
    have h : 0 ≤ 2 * k * c ^ 2 * t ^ 2 := by positivity
    unfold superS
    linarith
  have hSR : ∀ t ∈ Ioc 0 t₁, scaleR k t ≤ superS k c t := by
    intro t ht
    have h : 0 ≤ c * scaleR k t ^ 2 / 2 := by positivity
    linarith [hSge t ht]
  have hsubT : ∀ t, t ∈ Ioc 0 t₁ → t ∈ Ioc 0 T := fun t ht => ⟨ht.1, ht.2.trans ht₁T⟩
  have hmain := le_of_supersolution (S := superS k c)
    (S' := fun s => 2 / 3 * scaleR k s / s + 4 / 3 * c * scaleR k s ^ 2 / s - 4 * k * c ^ 2 * s)
    (S'' := fun s => -(2 / 9) * scaleR k s / s ^ 2 + 4 / 9 * c * scaleR k s ^ 2 / s ^ 2
      - 4 * k * c ^ 2) E hsol
    (fun t ht => ⟨(mul_pos he₀ (scaleR_pos hk ht.1)).trans_le (hlow t ht).1,
      (mul_pos he₁ (scaleR_pos hk ht.1)).trans_le (hlow t ht).2⟩)
    (t₁ := t₁) ⟨ht₁pos, ht₁T⟩ (fun t ht => (hRpos t ht).trans_le (hSR t ht))
    (fun t ht => hasDerivAt_superS hk c ht.1) (fun t ht => hasDerivAt_superS' hk c ht.1)
    (fun t ht => by
      have h2 : 2 * k * c * t ^ 2 ≤ scaleR k t ^ 2 := by
        have h0 : 0 ≤ 2 * k * c * t ^ 2 := by positivity
        linarith [hyt t ht]
      exact super_ineq hk hc.le (hRpos t ht) ht.1 (scaleR_cube hk ht.1) h2)
    (by
      have ht₁m : t₁ ∈ Ioc 0 t₁ := ⟨ht₁pos, le_rfl⟩
      have hb : 2 * B * t₁ ≤ c * scaleR k t₁ ^ 2 := by
        refine le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) (le_of_eq ?_)
        have hc3 := scaleR_cube hk ht₁pos
        calc (2 * B * t₁) ^ 3 = (32 * B ^ 3) * t₁ ^ 3 / 4 := by ring
          _ = (81 * k ^ 2 * c ^ 3 * t₁) * t₁ ^ 3 / 4 := by rw [ht₁e]
          _ = c ^ 3 * (9 * k / 2 * t₁ ^ 2) ^ 2 := by ring
          _ = (c * scaleR k t₁ ^ 2) ^ 3 := by rw [← hc3]; ring
      have hS := hSge t₁ ht₁m
      have hu := hup t₁ (hsubT t₁ ht₁m)
      have hle : scaleR k t₁ + B * t₁ ≤ superS k c t₁ := by linarith
      exact ⟨hu.1.trans (mul_le_mul_of_nonneg_left hle he₀.le),
        hu.2.trans (mul_le_mul_of_nonneg_left hle he₁.le)⟩)
    (by
      intro ε hε
      refine ⟨min t₁ (ε / B), ⟨lt_min ht₁pos (div_pos hε hB), min_le_left _ _⟩, fun t ht => ?_⟩
      have htm : t ∈ Ioc 0 t₁ := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
      have hBt : B * t ≤ ε := by
        have h := mul_le_mul_of_nonneg_left (ht.2.trans (min_le_right _ _)) hB.le
        rwa [mul_div_cancel₀ _ hB.ne'] at h
      have hu := hup t (hsubT t htm)
      have hle : scaleR k t + B * t ≤ superS k c t + ε := by linarith [hSR t htm]
      exact ⟨hu.1.trans (mul_le_mul_of_nonneg_left hle he₀.le),
        hu.2.trans (mul_le_mul_of_nonneg_left hle he₁.le)⟩)
  intro t ht
  obtain ⟨h0, h1⟩ := hmain t ht
  exact ⟨h0.trans (mul_le_mul_of_nonneg_left (hSle t ht) he₀.le),
    h1.trans (mul_le_mul_of_nonneg_left (hSle t ht) he₁.le)⟩

/-! ## The velocities at the collision -/

/-- The difference between the force on a gap and the force on the Euler ray of the same size,
for gaps within `C R²` of the ray. -/
private lemma abs_force_diff_le {p q e e' m C R g g' P : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (he : 0 < e) (he' : 0 < e') (rel : gapForce p q e e' = -k * e) (hm : 0 < m) (hme : m ≤ e)
    (hme' : m ≤ e') (hR : 0 < R) (hC : 0 ≤ C) (hP : 2 * p + 4 * q ≤ P) (hg : e * R ≤ g)
    (hg' : e' * R ≤ g') (hd : |g - e * R| ≤ C * R ^ 2) (hd' : |g' - e' * R| ≤ C * R ^ 2) :
    |gapForce p q g g' - e * (-k / R ^ 2)| ≤ P * (2 * C) / m ^ 3 / R := by
  have hray : e * (-k / R ^ 2) = gapForce p q (R * e) (R * e') := by
    rw [gapForce_scale hR.ne' p q e e' he.ne' he'.ne' (add_pos he he').ne', rel]
    ring
  rw [hray]
  have hσ : 0 < m * R := mul_pos hm hR
  have s1 : m * R ≤ g := (mul_le_mul_of_nonneg_right hme hR.le).trans hg
  have s2 : m * R ≤ R * e := by
    rw [mul_comm R e]
    exact mul_le_mul_of_nonneg_right hme hR.le
  have s3 : m * R ≤ g' := (mul_le_mul_of_nonneg_right hme' hR.le).trans hg'
  have s4 : m * R ≤ R * e' := by
    rw [mul_comm R e']
    exact mul_le_mul_of_nonneg_right hme' hR.le
  have h := abs_gapForce_sub_le hp hq hσ s1 s2 s3 s4
  have hd1 : |g - R * e| ≤ C * R ^ 2 := by rwa [mul_comm R e]
  have hd2 : |g' - R * e'| ≤ C * R ^ 2 := by rwa [mul_comm R e']
  have hpq : 0 ≤ 2 * p + 4 * q := by positivity
  have hden : 0 < (m * R) ^ 3 := by positivity
  have hCR : 0 ≤ 2 * (C * R ^ 2) := by positivity
  calc |gapForce p q g g' - gapForce p q (R * e) (R * e')|
      ≤ (2 * p + 4 * q) / (m * R) ^ 3 * (|g - R * e| + |g' - R * e'|) := h
    _ ≤ (2 * p + 4 * q) / (m * R) ^ 3 * (2 * (C * R ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hpq hden.le)
    _ ≤ P / (m * R) ^ 3 * (2 * (C * R ^ 2)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hP hden.le) hCR
    _ = P * (2 * C) / m ^ 3 / R := by
        field_simp

/-- **Asymptotics at a collinear triple collision.** A solution of the gap equations on `(0, T]`
between the Euler barriers `e_i R` and `e_i (R + B t)` satisfies, on a shorter interval,
`|g_i - e_i R| ≤ C R²` and `|g_i' - e_i R'| ≤ 3 K t / R`, where `R` is the parabolic scale and
`R' = (2/3) R / t`. In powers of `t`: the gaps are `e_i R + O(t^(4/3))` and their velocities
`e_i R' + O(t^(1/3))`, while `R ~ t^(2/3)` and `R' ~ t^(-1/3)`. -/
theorem velocity_asymptotics (E : EulerRay p₀ q₀ p₁ q₁ e₀ e₁ k)
    (hsol : GapSolution p₀ q₀ p₁ q₁ g₀ g₁ v₀ v₁ T) {B : ℝ} (hB : 0 < B) (hT : 0 < T)
    (hlow : ∀ t ∈ Ioc 0 T, e₀ * scaleR k t ≤ g₀ t ∧ e₁ * scaleR k t ≤ g₁ t)
    (hup : ∀ t ∈ Ioc 0 T,
      g₀ t ≤ e₀ * (scaleR k t + B * t) ∧ g₁ t ≤ e₁ * (scaleR k t + B * t)) :
    ∃ t₁ ∈ Ioc 0 T, ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ t ∈ Ioc 0 t₁,
      |g₀ t - e₀ * scaleR k t| ≤ C * scaleR k t ^ 2 ∧
      |g₁ t - e₁ * scaleR k t| ≤ C * scaleR k t ^ 2 ∧
      |v₀ t - e₀ * (2 / 3 * scaleR k t / t)| ≤ 3 * K * t / scaleR k t ∧
      |v₁ t - e₁ * (2 / 3 * scaleR k t / t)| ≤ 3 * K * t / scaleR k t := by
  have hk := E.hk
  have he₀ := E.he₀
  have he₁ := E.he₁
  -- the constant of the sharp bound and the length of the interval
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = B ^ 2 / k + 1 + 32 * B ^ 3 / (81 * k ^ 2 * T) := ⟨_, rfl⟩
  have hx1 : 0 ≤ B ^ 2 / k := by positivity
  have hx2 : 0 ≤ 32 * B ^ 3 / (81 * k ^ 2 * T) := by positivity
  have hc1 : 1 ≤ c := by rw [hcd]; linarith
  have hc : 0 < c := by linarith
  have hcB : B ^ 2 ≤ k * c := by
    have h : k * (B ^ 2 / k) = B ^ 2 := by field_simp
    have h2 : k * (B ^ 2 / k) ≤ k * c := mul_le_mul_of_nonneg_left (by rw [hcd]; linarith) hk.le
    linarith
  have hc3 : c ≤ c ^ 3 := by
    have h := mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hc1)) (show (0 : ℝ) ≤ c + 1 by linarith)
    have e : c * (c - 1) * (c + 1) = c ^ 3 - c := by ring
    linarith
  have ht₁T : 32 * B ^ 3 / (81 * k ^ 2 * c ^ 3) ≤ T := by
    have hcT : 32 * B ^ 3 / (81 * k ^ 2 * T) ≤ c := by rw [hcd]; linarith
    rw [div_le_iff₀ (by positivity)] at hcT ⊢
    have h2 : c * (81 * k ^ 2 * T) ≤ c ^ 3 * (81 * k ^ 2 * T) :=
      mul_le_mul_of_nonneg_right hc3 (by positivity)
    linarith
  have hsharp := sharp_upper E hsol hB hc hcB ht₁T hlow hup
  obtain ⟨t₁, ht₁d⟩ : ∃ t₁ : ℝ, t₁ = 32 * B ^ 3 / (81 * k ^ 2 * c ^ 3) := ⟨_, rfl⟩
  rw [← ht₁d] at ht₁T hsharp
  have ht₁pos : 0 < t₁ := by rw [ht₁d]; positivity
  have hsubT : ∀ t, t ∈ Ioc 0 t₁ → t ∈ Ioc 0 T := fun t ht => ⟨ht.1, ht.2.trans ht₁T⟩
  -- the constants
  obtain ⟨C, hCd⟩ : ∃ C : ℝ, C = (e₀ + e₁) * c := ⟨_, rfl⟩
  have hC : 0 ≤ C := by rw [hCd]; positivity
  obtain ⟨m, hmd⟩ : ∃ m : ℝ, m = min e₀ e₁ := ⟨_, rfl⟩
  have hm : 0 < m := by rw [hmd]; exact lt_min he₀ he₁
  have hm₀ : m ≤ e₀ := by rw [hmd]; exact min_le_left _ _
  have hm₁ : m ≤ e₁ := by rw [hmd]; exact min_le_right _ _
  obtain ⟨P, hPd⟩ : ∃ P : ℝ, P = 2 * (p₀ + p₁) + 4 * (q₀ + q₁) := ⟨_, rfl⟩
  have hP₀ : 2 * p₀ + 4 * q₀ ≤ P := by rw [hPd]; linarith [E.hp₁, E.hq₁]
  have hP₁ : 2 * p₁ + 4 * q₁ ≤ P := by rw [hPd]; linarith [E.hp₀, E.hq₀]
  have hPn : 0 ≤ P := by rw [hPd]; linarith [E.hp₀, E.hp₁, E.hq₀, E.hq₁]
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = P * (2 * C) / m ^ 3 := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKd]; positivity
  -- the gaps are within `C R²` of the ray
  have hd₀ : ∀ t ∈ Ioc 0 t₁, |g₀ t - e₀ * scaleR k t| ≤ C * scaleR k t ^ 2 := by
    intro t ht
    have h1 := (hlow t (hsubT t ht)).1
    have h2 := (hsharp t ht).1
    have h3 : 0 ≤ e₁ * c * scaleR k t ^ 2 := by positivity
    rw [abs_of_nonneg (by linarith), hCd]
    linarith
  have hd₁ : ∀ t ∈ Ioc 0 t₁, |g₁ t - e₁ * scaleR k t| ≤ C * scaleR k t ^ 2 := by
    intro t ht
    have h1 := (hlow t (hsubT t ht)).2
    have h2 := (hsharp t ht).2
    have h3 : 0 ≤ e₀ * c * scaleR k t ^ 2 := by positivity
    rw [abs_of_nonneg (by linarith), hCd]
    linarith
  -- the second derivatives of the differences
  have hb₀ : ∀ t ∈ Ioc 0 t₁,
      |gapForce p₀ q₀ (g₀ t) (g₁ t) - e₀ * (-(2 / 9) * scaleR k t / t ^ 2)|
        ≤ K / scaleR k t := by
    intro t ht
    rw [scaleR_ode hk ht.1, hKd]
    exact abs_force_diff_le E.hp₀ E.hq₀ he₀ he₁ E.rel₀ hm hm₀ hm₁ (scaleR_pos hk ht.1) hC hP₀
      (hlow t (hsubT t ht)).1 (hlow t (hsubT t ht)).2 (hd₀ t ht) (hd₁ t ht)
  have hb₁ : ∀ t ∈ Ioc 0 t₁,
      |gapForce p₁ q₁ (g₁ t) (g₀ t) - e₁ * (-(2 / 9) * scaleR k t / t ^ 2)|
        ≤ K / scaleR k t := by
    intro t ht
    rw [scaleR_ode hk ht.1, hKd]
    exact abs_force_diff_le E.hp₁ E.hq₁ he₁ he₀ E.rel₁ hm hm₁ hm₀ (scaleR_pos hk ht.1) hC hP₁
      (hlow t (hsubT t ht)).2 (hlow t (hsubT t ht)).1 (hd₁ t ht) (hd₀ t ht)
  have hv₀ := abs_deriv_le_of_second (δ := fun s => g₀ s - e₀ * scaleR k s)
    (δ' := fun s => v₀ s - e₀ * (2 / 3 * scaleR k s / s))
    (δ'' := fun s => gapForce p₀ q₀ (g₀ s) (g₁ s) - e₀ * (-(2 / 9) * scaleR k s / s ^ 2))
    hk hK hC
    (fun t ht => (hsol.d₀ t (hsubT t ht)).sub ((hasDerivAt_scaleR hk ht.1).const_mul e₀))
    (fun t ht => (hsol.dd₀ t (hsubT t ht)).sub ((hasDerivAt_scaleR' hk ht.1).const_mul e₀))
    hb₀ hd₀
  have hv₁ := abs_deriv_le_of_second (δ := fun s => g₁ s - e₁ * scaleR k s)
    (δ' := fun s => v₁ s - e₁ * (2 / 3 * scaleR k s / s))
    (δ'' := fun s => gapForce p₁ q₁ (g₁ s) (g₀ s) - e₁ * (-(2 / 9) * scaleR k s / s ^ 2))
    hk hK hC
    (fun t ht => (hsol.d₁ t (hsubT t ht)).sub ((hasDerivAt_scaleR hk ht.1).const_mul e₁))
    (fun t ht => (hsol.dd₁ t (hsubT t ht)).sub ((hasDerivAt_scaleR' hk ht.1).const_mul e₁))
    hb₁ hd₁
  exact ⟨t₁, ⟨ht₁pos, ht₁T⟩, C, K, hC, hK, fun t ht =>
    ⟨hd₀ t ht, hd₁ t ht, hv₀ t ht, hv₁ t ht⟩⟩

end CollinearScattering.CollisionAsymptotics
