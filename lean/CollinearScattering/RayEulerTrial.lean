import Mathlib

/-!
# The Hardy trial for the minimizing ray

The explicit Euler trial used in the endpoint argument. With the triangle
`tri s = max 0 (1 - |s| / 4)` and a shift `s0`, put

  `beta s0 u = sqrt u * tri (log u - s0)`.

Then `beta` is continuous, vanishes outside `(exp (s0 - 4), exp (s0 + 4))`, is
differentiable off the three kinks with derivative `betaD s0`, and

* `∫ beta ^ 2 / u ^ 2 = 8 / 3`,
* `∫ betaD ^ 2 = 7 / 6`,
* `∫ (betaD ^ 2 - (1 / 2) * beta ^ 2 / u ^ 2) = -1 / 6`,

for every shift `s0`. Consequently, if `k u * u ^ 2 ≥ 1 / 2` on `(0, u0)` with
`k` continuous there, a shift puts the support inside `(0, u0)` and
`∫ (betaD ^ 2 - k * beta ^ 2) < 0`.

All integrals are computed by the fundamental theorem of calculus applied to
cubes of affine functions of `log u`.
-/

namespace CollinearScattering.RayEulerTrial

open Set Filter Topology MeasureTheory

/-- The triangle profile. -/
noncomputable def tri (s : ℝ) : ℝ := max 0 (1 - |s| / 4)

/-- Its derivative off the kinks `-4, 0, 4`. -/
noncomputable def triD (s : ℝ) : ℝ :=
  if s ≤ -4 then 0 else if s ≤ 0 then 1 / 4 else if s ≤ 4 then -1 / 4 else 0

/-- The trial function. -/
noncomputable def beta (s0 u : ℝ) : ℝ := Real.sqrt u * tri (Real.log u - s0)

/-- Its derivative off the kinks. -/
noncomputable def betaD (s0 u : ℝ) : ℝ :=
  (tri (Real.log u - s0) / 2 + triD (Real.log u - s0)) / Real.sqrt u

/-- Left end, middle kink and right end of the support. -/
noncomputable def lo (s0 : ℝ) : ℝ := Real.exp (s0 - 4)
noncomputable def mid (s0 : ℝ) : ℝ := Real.exp s0
noncomputable def hi (s0 : ℝ) : ℝ := Real.exp (s0 + 4)

lemma lo_pos (s0 : ℝ) : 0 < lo s0 := Real.exp_pos _
lemma lo_lt_mid (s0 : ℝ) : lo s0 < mid s0 := Real.exp_lt_exp.2 (by linarith)
lemma mid_lt_hi (s0 : ℝ) : mid s0 < hi s0 := Real.exp_lt_exp.2 (by linarith)
lemma mid_pos (s0 : ℝ) : 0 < mid s0 := Real.exp_pos _
lemma lo_lt_hi (s0 : ℝ) : lo s0 < hi s0 := (lo_lt_mid s0).trans (mid_lt_hi s0)

/-! ## The triangle -/

lemma continuous_tri : Continuous tri :=
  continuous_const.max (continuous_const.sub (continuous_abs.div_const 4))

lemma tri_of_nonpos {s : ℝ} (h1 : -4 ≤ s) (h2 : s ≤ 0) : tri s = 1 + s / 4 := by
  unfold tri
  rw [abs_of_nonpos h2, max_eq_right (by linarith)]
  ring

lemma tri_of_nonneg {s : ℝ} (h1 : 0 ≤ s) (h2 : s ≤ 4) : tri s = 1 - s / 4 := by
  unfold tri
  rw [abs_of_nonneg h1, max_eq_right (by linarith)]

lemma tri_of_le {s : ℝ} (h : s ≤ -4) : tri s = 0 := by
  unfold tri
  rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]

lemma tri_of_ge {s : ℝ} (h : 4 ≤ s) : tri s = 0 := by
  unfold tri
  rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]

/-! ## Calculus of `(c + d log u) ^ 2 / u` -/

lemma pos_of_mem_uIcc {x y u : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hu : u ∈ uIcc x y) :
    0 < u := by
  rw [uIcc_of_le hxy] at hu
  exact lt_of_lt_of_le hx hu.1

lemma continuousOn_log_sq_div (c d x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    ContinuousOn (fun u => (c + d * Real.log u) ^ 2 / u) (uIcc x y) := by
  apply ContinuousOn.div
  · exact (continuousOn_const.add (continuousOn_const.mul (Real.continuousOn_log.mono
      fun u hu => (pos_of_mem_uIcc hx hxy hu).ne'))).pow 2
  · exact continuousOn_id
  · intro u hu
    exact (pos_of_mem_uIcc hx hxy hu).ne'

lemma intervalIntegrable_log_sq_div (c d x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    IntervalIntegrable (fun u => (c + d * Real.log u) ^ 2 / u) volume x y :=
  (continuousOn_log_sq_div c d x y hx hxy).intervalIntegrable

lemma integral_log_sq_div (c d x y : ℝ) (hd : d ≠ 0) (hx : 0 < x) (hxy : x ≤ y) :
    ∫ u in x..y, (c + d * Real.log u) ^ 2 / u
      = ((c + d * Real.log y) ^ 3 - (c + d * Real.log x) ^ 3) / (3 * d) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => (c + d * Real.log u) ^ 3 / (3 * d))]
  · ring
  · intro u hu
    have hu0 := pos_of_mem_uIcc hx hxy hu
    have h := ((((Real.hasDerivAt_log hu0.ne').const_mul d).const_add c).pow 3).div_const
      (3 * d)
    refine h.congr_deriv ?_
    push_cast
    field_simp
  · exact intervalIntegrable_log_sq_div c d x y hx hxy

/-! ## The pieces -/

lemma log_bounds {s0 u : ℝ} (hu : 0 < u) :
    (lo s0 ≤ u ↔ s0 - 4 ≤ Real.log u) ∧ (lo s0 < u ↔ s0 - 4 < Real.log u) ∧
    (u ≤ mid s0 ↔ Real.log u ≤ s0) ∧ (mid s0 < u ↔ s0 < Real.log u) ∧
    (u ≤ hi s0 ↔ Real.log u ≤ s0 + 4) ∧ (hi s0 < u ↔ s0 + 4 < Real.log u) ∧
    (u < lo s0 ↔ Real.log u < s0 - 4) ∧ (u < mid s0 ↔ Real.log u < s0) := by
  refine ⟨(Real.le_log_iff_exp_le hu).symm, (Real.lt_log_iff_exp_lt hu).symm,
    (Real.log_le_iff_le_exp hu).symm, (Real.lt_log_iff_exp_lt hu).symm,
    (Real.log_le_iff_le_exp hu).symm, (Real.lt_log_iff_exp_lt hu).symm,
    (Real.log_lt_iff_lt_exp hu).symm, (Real.log_lt_iff_lt_exp hu).symm⟩

lemma beta_piece1 {s0 u : ℝ} (h : u ∈ Icc (lo s0) (mid s0)) :
    beta s0 u = Real.sqrt u * ((1 - s0 / 4) + (1 / 4) * Real.log u) := by
  have hu : 0 < u := lt_of_lt_of_le (lo_pos s0) h.1
  obtain ⟨b1, -, b3, -⟩ := log_bounds (s0 := s0) hu
  have h1 := b1.1 h.1
  have h2 := b3.1 h.2
  unfold beta
  rw [tri_of_nonpos (by linarith) (by linarith)]
  ring

lemma beta_piece2 {s0 u : ℝ} (h : u ∈ Icc (mid s0) (hi s0)) :
    beta s0 u = Real.sqrt u * ((1 + s0 / 4) + (-1 / 4) * Real.log u) := by
  have hu : 0 < u := lt_of_lt_of_le (Real.exp_pos _) h.1
  have h1 : s0 ≤ Real.log u := (Real.le_log_iff_exp_le hu).2 h.1
  have h2 : Real.log u ≤ s0 + 4 := (Real.log_le_iff_le_exp hu).2 h.2
  unfold beta
  rw [tri_of_nonneg (by linarith) (by linarith)]
  ring

lemma betaD_piece1 {s0 u : ℝ} (h : u ∈ Ioc (lo s0) (mid s0)) :
    betaD s0 u = ((3 / 4 - s0 / 8) + (1 / 8) * Real.log u) / Real.sqrt u := by
  have hu : 0 < u := (lo_pos s0).trans h.1
  have h1 : s0 - 4 < Real.log u := (Real.lt_log_iff_exp_lt hu).2 h.1
  have h2 : Real.log u ≤ s0 := (Real.log_le_iff_le_exp hu).2 h.2
  unfold betaD triD
  rw [tri_of_nonpos (by linarith) (by linarith), if_neg (by linarith),
    if_pos (by linarith)]
  ring

lemma betaD_piece2 {s0 u : ℝ} (h : u ∈ Ioc (mid s0) (hi s0)) :
    betaD s0 u = ((1 / 4 + s0 / 8) + (-1 / 8) * Real.log u) / Real.sqrt u := by
  have hu : 0 < u := (Real.exp_pos _).trans h.1
  have h1 : s0 < Real.log u := (Real.lt_log_iff_exp_lt hu).2 h.1
  have h2 : Real.log u ≤ s0 + 4 := (Real.log_le_iff_le_exp hu).2 h.2
  unfold betaD triD
  rw [tri_of_nonneg (by linarith) (by linarith), if_neg (by linarith),
    if_neg (by linarith), if_pos (by linarith)]
  ring

lemma sq_sqrt_mul_div {u X : ℝ} (hu : 0 < u) :
    (Real.sqrt u * X) ^ 2 / u ^ 2 = X ^ 2 / u := by
  rw [mul_pow, Real.sq_sqrt hu.le]
  field_simp

lemma sq_div_sqrt {u X : ℝ} (hu : 0 < u) : (X / Real.sqrt u) ^ 2 = X ^ 2 / u := by
  rw [div_pow, Real.sq_sqrt hu.le]

/-! ## Support -/

lemma beta_eq_zero {s0 u : ℝ} (h : u ∉ Ioo (lo s0) (hi s0)) : beta s0 u = 0 := by
  unfold beta
  rcases le_or_gt u 0 with hu | hu
  · rw [Real.sqrt_eq_zero'.2 hu, zero_mul]
  · rcases le_or_gt u (lo s0) with h1 | h1
    · have := (Real.log_le_iff_le_exp hu).2 h1
      rw [tri_of_le (by linarith), mul_zero]
    · have h2 : hi s0 ≤ u := by
        by_contra h2
        exact h ⟨h1, lt_of_not_ge h2⟩
      have := (Real.le_log_iff_exp_le hu).2 h2
      rw [tri_of_ge (by linarith), mul_zero]

lemma betaD_eq_zero {s0 u : ℝ} (h : u ∉ Ioc (lo s0) (hi s0)) : betaD s0 u = 0 := by
  unfold betaD
  rcases le_or_gt u 0 with hu | hu
  · rw [Real.sqrt_eq_zero'.2 hu, div_zero]
  · rcases le_or_gt u (lo s0) with h1 | h1
    · have := (Real.log_le_iff_le_exp hu).2 h1
      unfold triD
      rw [tri_of_le (by linarith), if_pos (by linarith)]
      simp
    · have h2 : hi s0 < u := by
        by_contra h2
        exact h ⟨h1, le_of_not_gt h2⟩
      have := (Real.lt_log_iff_exp_lt hu).2 h2
      unfold triD
      rw [tri_of_ge (by linarith), if_neg (by linarith), if_neg (by linarith),
        if_neg (by linarith)]
      simp

/-! ## Regularity: continuity and derivative off the kinks -/

lemma continuous_beta (s0 : ℝ) : Continuous (beta s0) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with hx | hx
  · subst hx
    have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 0] beta s0 := by
      filter_upwards [Iio_mem_nhds (lo_pos s0)] with u hu
      exact (beta_eq_zero fun h => by linarith [h.1, (show u < lo s0 from hu)]).symm
    exact continuousAt_const.congr hev
  · exact Real.continuous_sqrt.continuousAt.mul
      (continuous_tri.continuousAt.comp ((Real.continuousAt_log hx).sub continuousAt_const))

lemma deriv_model {c d u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v => Real.sqrt v * (c + d * Real.log v))
      (((c / 2 + d) + (d / 2) * Real.log u) / Real.sqrt u) u := by
  have h := (Real.hasDerivAt_sqrt hu.ne').mul
    (((Real.hasDerivAt_log hu.ne').const_mul d).const_add c)
  refine h.congr_deriv ?_
  have hr : Real.sqrt u ≠ 0 := (Real.sqrt_pos.2 hu).ne'
  have hs : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  generalize Real.log u = L
  generalize Real.sqrt u = r at hr hs
  subst hs
  field_simp
  ring

theorem hasDerivAt_beta (s0 : ℝ) {u : ℝ} (h1 : u ≠ lo s0) (h2 : u ≠ mid s0)
    (h3 : u ≠ hi s0) : HasDerivAt (beta s0) (betaD s0 u) u := by
  rcases lt_or_gt_of_ne h1 with hl | hl
  · have hev : beta s0 =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hl] with v hv
      exact beta_eq_zero fun h => by linarith [h.1, (show v < lo s0 from hv)]
    rw [betaD_eq_zero fun h => by linarith [h.1]]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  have hu : 0 < u := (lo_pos s0).trans hl
  rcases lt_or_gt_of_ne h2 with hm | hm
  · have hev : beta s0 =ᶠ[𝓝 u]
        fun v => Real.sqrt v * ((1 - s0 / 4) + (1 / 4) * Real.log v) := by
      filter_upwards [Ioo_mem_nhds hl hm] with v hv
      exact beta_piece1 ⟨hv.1.le, hv.2.le⟩
    rw [betaD_piece1 ⟨hl, hm.le⟩]
    have h := deriv_model (c := 1 - s0 / 4) (d := 1 / 4) hu
    exact (h.congr_of_eventuallyEq hev).congr_deriv (by ring)
  rcases lt_or_gt_of_ne h3 with hh | hh
  · have hev : beta s0 =ᶠ[𝓝 u]
        fun v => Real.sqrt v * ((1 + s0 / 4) + (-1 / 4) * Real.log v) := by
      filter_upwards [Ioo_mem_nhds hm hh] with v hv
      exact beta_piece2 ⟨hv.1.le, hv.2.le⟩
    rw [betaD_piece2 ⟨hm, hh.le⟩]
    have h := deriv_model (c := 1 + s0 / 4) (d := -1 / 4) hu
    exact (h.congr_of_eventuallyEq hev).congr_deriv (by ring)
  · have hev : beta s0 =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hh] with v hv
      exact beta_eq_zero fun h => by linarith [h.2, (show hi s0 < v from hv)]
    rw [betaD_eq_zero fun h => by linarith [h.2]]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev

/-! ## The integrals on the two pieces -/

lemma Ioc_empty_aux {a b u : ℝ} (hab : a ≤ b) (hu : u ∈ Ioc b a) : False := by
  have := hu.1
  have := hu.2
  rcases hab.lt_or_eq with h | h
  · linarith
  · subst h; linarith

lemma eqOn_betaD_sq_piece1 (s0 : ℝ) :
    EqOn (fun u => ((3 / 4 - s0 / 8) + (1 / 8) * Real.log u) ^ 2 / u)
      (fun u => betaD s0 u ^ 2) (uIoc (lo s0) (mid s0)) := by
  intro u hu
  rw [uIoc_of_le (lo_lt_mid s0).le] at hu
  simp only
  rw [betaD_piece1 hu, sq_div_sqrt ((lo_pos s0).trans hu.1)]

lemma eqOn_betaD_sq_piece2 (s0 : ℝ) :
    EqOn (fun u => ((1 / 4 + s0 / 8) + (-1 / 8) * Real.log u) ^ 2 / u)
      (fun u => betaD s0 u ^ 2) (uIoc (mid s0) (hi s0)) := by
  intro u hu
  rw [uIoc_of_le (mid_lt_hi s0).le] at hu
  simp only
  rw [betaD_piece2 hu, sq_div_sqrt ((Real.exp_pos _).trans hu.1)]

lemma intervalIntegrable_betaD_sq (s0 : ℝ) :
    IntervalIntegrable (fun u => betaD s0 u ^ 2) volume (lo s0) (hi s0) := by
  have h1 := (intervalIntegrable_congr (eqOn_betaD_sq_piece1 s0)).1
    (intervalIntegrable_log_sq_div _ _ _ _ (lo_pos s0) (lo_lt_mid s0).le)
  have h2 := (intervalIntegrable_congr (eqOn_betaD_sq_piece2 s0)).1
    (intervalIntegrable_log_sq_div _ _ _ _ (mid_pos s0) (mid_lt_hi s0).le)
  exact h1.trans h2

lemma continuousOn_beta_sq_div (s0 : ℝ) :
    ContinuousOn (fun u => beta s0 u ^ 2 / u ^ 2) (uIcc (lo s0) (hi s0)) := by
  apply ContinuousOn.div ((continuous_beta s0).pow 2).continuousOn (continuous_pow 2).continuousOn
  intro u hu
  exact pow_ne_zero 2 (pos_of_mem_uIcc (lo_pos s0) (lo_lt_hi s0).le hu).ne'

/-- `∫ beta ^ 2 / u ^ 2 = 8 / 3` over the support. -/
theorem integral_beta_sq_div (s0 : ℝ) :
    ∫ u in lo s0..hi s0, beta s0 u ^ 2 / u ^ 2 = 8 / 3 := by
  have hmem : mid s0 ∈ uIcc (lo s0) (hi s0) :=
    mem_uIcc_of_le (lo_lt_mid s0).le (mid_lt_hi s0).le
  have hi1 := ((continuousOn_beta_sq_div s0).intervalIntegrable (μ := volume)).mono_set
    (uIcc_subset_uIcc left_mem_uIcc hmem)
  have hi2 := ((continuousOn_beta_sq_div s0).intervalIntegrable (μ := volume)).mono_set
    (uIcc_subset_uIcc hmem right_mem_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := mid s0) hi1 hi2]
  have e1 : ∫ u in lo s0..mid s0, beta s0 u ^ 2 / u ^ 2
      = ∫ u in lo s0..mid s0, ((1 - s0 / 4) + (1 / 4) * Real.log u) ^ 2 / u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (lo_lt_mid s0).le] at hu
    simp only
    rw [beta_piece1 hu, sq_sqrt_mul_div (lt_of_lt_of_le (lo_pos s0) hu.1)]
  have e2 : ∫ u in mid s0..hi s0, beta s0 u ^ 2 / u ^ 2
      = ∫ u in mid s0..hi s0, ((1 + s0 / 4) + (-1 / 4) * Real.log u) ^ 2 / u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (mid_lt_hi s0).le] at hu
    simp only
    rw [beta_piece2 hu, sq_sqrt_mul_div (lt_of_lt_of_le (Real.exp_pos s0) hu.1)]
  rw [e1, e2, integral_log_sq_div _ _ _ _ (by norm_num) (lo_pos s0) (lo_lt_mid s0).le,
    integral_log_sq_div _ _ _ _ (by norm_num) (mid_pos s0) (mid_lt_hi s0).le]
  simp only [lo, mid, hi, Real.log_exp]
  ring

/-- `∫ betaD ^ 2 = 7 / 6` over the support. -/
theorem integral_betaD_sq (s0 : ℝ) :
    ∫ u in lo s0..hi s0, betaD s0 u ^ 2 = 7 / 6 := by
  have h1 := (intervalIntegrable_congr (eqOn_betaD_sq_piece1 s0)).1
    (intervalIntegrable_log_sq_div _ _ _ _ (lo_pos s0) (lo_lt_mid s0).le)
  have h2 := (intervalIntegrable_congr (eqOn_betaD_sq_piece2 s0)).1
    (intervalIntegrable_log_sq_div _ _ _ _ (mid_pos s0) (mid_lt_hi s0).le)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have e1 : ∫ u in lo s0..mid s0, betaD s0 u ^ 2
      = ∫ u in lo s0..mid s0, ((3 / 4 - s0 / 8) + (1 / 8) * Real.log u) ^ 2 / u := by
    apply intervalIntegral.integral_congr_ae'
    · exact Eventually.of_forall fun u hu => by
        rw [betaD_piece1 hu, sq_div_sqrt ((lo_pos s0).trans hu.1)]
    · exact Eventually.of_forall fun u hu => (Ioc_empty_aux (lo_lt_mid s0).le hu).elim
  have e2 : ∫ u in mid s0..hi s0, betaD s0 u ^ 2
      = ∫ u in mid s0..hi s0, ((1 / 4 + s0 / 8) + (-1 / 8) * Real.log u) ^ 2 / u := by
    apply intervalIntegral.integral_congr_ae'
    · exact Eventually.of_forall fun u hu => by
        rw [betaD_piece2 hu, sq_div_sqrt ((Real.exp_pos s0).trans hu.1)]
    · exact Eventually.of_forall fun u hu => (Ioc_empty_aux (mid_lt_hi s0).le hu).elim
  rw [e1, e2, integral_log_sq_div _ _ _ _ (by norm_num) (lo_pos s0) (lo_lt_mid s0).le,
    integral_log_sq_div _ _ _ _ (by norm_num) (mid_pos s0) (mid_lt_hi s0).le]
  simp only [lo, mid, hi, Real.log_exp]
  ring

/-- The Hardy defect of the trial: `∫ (betaD ^ 2 - (1 / 2) beta ^ 2 / u ^ 2) = -1 / 6`. -/
theorem integral_hardy_trial (s0 : ℝ) :
    ∫ u in lo s0..hi s0, (betaD s0 u ^ 2 - 1 / 2 * (beta s0 u ^ 2 / u ^ 2)) = -1 / 6 := by
  rw [intervalIntegral.integral_sub (intervalIntegrable_betaD_sq s0)
    (((continuousOn_beta_sq_div s0).intervalIntegrable (μ := volume)).const_mul _),
    intervalIntegral.integral_const_mul, integral_beta_sq_div, integral_betaD_sq]
  norm_num

/-! ## The same integrals over the whole line -/

lemma whole_line {s0 : ℝ} {f : ℝ → ℝ} (hf : ∀ u, u ∉ Ioc (lo s0) (hi s0) → f u = 0) :
    ∫ u, f u = ∫ u in lo s0..hi s0, f u := by
  rw [intervalIntegral.integral_of_le (lo_lt_hi s0).le,
    setIntegral_eq_integral_of_forall_compl_eq_zero hf]

lemma beta_eq_zero_of_Ioc {s0 u : ℝ} (h : u ∉ Ioc (lo s0) (hi s0)) : beta s0 u = 0 :=
  beta_eq_zero fun h' => h ⟨h'.1, h'.2.le⟩

theorem integral_beta_sq_div_line (s0 : ℝ) : ∫ u, beta s0 u ^ 2 / u ^ 2 = 8 / 3 := by
  rw [whole_line (s0 := s0) fun u hu => by simp [beta_eq_zero_of_Ioc hu], integral_beta_sq_div]

theorem integral_betaD_sq_line (s0 : ℝ) : ∫ u, betaD s0 u ^ 2 = 7 / 6 := by
  rw [whole_line (s0 := s0) fun u hu => by simp [betaD_eq_zero hu], integral_betaD_sq]

theorem integral_hardy_trial_line (s0 : ℝ) :
    ∫ u, (betaD s0 u ^ 2 - 1 / 2 * (beta s0 u ^ 2 / u ^ 2)) = -1 / 6 := by
  rw [whole_line (s0 := s0) fun u hu => by simp [betaD_eq_zero hu, beta_eq_zero_of_Ioc hu],
    integral_hardy_trial]

/-! ## The abstract consequence -/

/-- If `k u * u ^ 2 ≥ 1 / 2` on `(0, u0)` with `k` continuous there, some shift of
the trial has support in `(0, u0)` and negative quadratic form
`∫ (betaD ^ 2 - k * beta ^ 2)`. The trial is continuous, vanishes outside
`(lo s0, hi s0)`, and has derivative `betaD s0` off the three kinks
(`continuous_beta`, `beta_eq_zero`, `betaD_eq_zero`, `hasDerivAt_beta`). -/
theorem exists_negative_trial {k : ℝ → ℝ} {u0 : ℝ} (hu0 : 0 < u0)
    (hk : ContinuousOn k (Ioo 0 u0)) (hkb : ∀ u ∈ Ioo 0 u0, 1 / 2 ≤ k u * u ^ 2) :
    ∃ s0 : ℝ, 0 < lo s0 ∧ hi s0 < u0 ∧
      ∫ u in lo s0..hi s0, (betaD s0 u ^ 2 - k u * beta s0 u ^ 2) < 0 ∧
      ∫ u, (betaD s0 u ^ 2 - k u * beta s0 u ^ 2) < 0 := by
  set s0 := Real.log u0 - 5
  have hhi : hi s0 < u0 := (Real.lt_log_iff_exp_lt hu0).1 (by simp only [s0]; linarith)
  have hle := (lo_lt_hi s0).le
  have hsub : uIcc (lo s0) (hi s0) ⊆ Ioo 0 u0 := by
    intro u hu
    rw [uIcc_of_le hle] at hu
    exact ⟨lt_of_lt_of_le (lo_pos s0) hu.1, lt_of_le_of_lt hu.2 hhi⟩
  have hkI : IntervalIntegrable (fun u => k u * beta s0 u ^ 2) volume (lo s0) (hi s0) :=
    ((hk.mono hsub).mul ((continuous_beta s0).pow 2).continuousOn).intervalIntegrable
  have hHI : IntervalIntegrable (fun u => 1 / 2 * (beta s0 u ^ 2 / u ^ 2)) volume
      (lo s0) (hi s0) :=
    (continuousOn_beta_sq_div s0).intervalIntegrable.const_mul _
  have hmono : ∫ u in lo s0..hi s0, 1 / 2 * (beta s0 u ^ 2 / u ^ 2)
      ≤ ∫ u in lo s0..hi s0, k u * beta s0 u ^ 2 := by
    apply intervalIntegral.integral_mono_on hle hHI hkI
    intro u hu
    have hu' := hsub (by rw [uIcc_of_le hle]; exact hu)
    have hkb' := hkb u hu'
    have hu2 : 0 < u ^ 2 := by have := hu'.1; positivity
    rw [mul_div_assoc', div_le_iff₀ hu2]
    nlinarith [mul_nonneg (sq_nonneg (beta s0 u)) (sub_nonneg.2 hkb')]
  have hneg : ∫ u in lo s0..hi s0, (betaD s0 u ^ 2 - k u * beta s0 u ^ 2) < 0 := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_betaD_sq s0) hkI,
      integral_betaD_sq]
    rw [intervalIntegral.integral_const_mul, integral_beta_sq_div] at hmono
    linarith
  refine ⟨s0, lo_pos s0, hhi, hneg, ?_⟩
  rw [whole_line (s0 := s0) fun u hu => by simp [betaD_eq_zero hu, beta_eq_zero_of_Ioc hu]]
  exact hneg

end CollinearScattering.RayEulerTrial
