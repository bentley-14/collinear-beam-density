import CollinearScattering.LagrangeSide

/-!
# An explicit outcome chart on the energy sphere of three bodies

The chart `coord` of `RegularPreimageBox` must separate outcomes. Here a fixed explicit chart is used instead of a local inverse of the outcome map.

For velocities `b : Fin 3 → Pt` put `z₁ = toC (b 1 - b 0)`, `z₂ = toC (b 2 - b 0)` and the shape
ratio `w = z₂ / z₁`. For an angle offset `c` the chart is

    chart c b = (Re w, Im w, arg (z₁ exp (-c i))).

* `chart_separates`: two velocity triples with zero total momentum, equal kinetic energy and
  `b 1 ≠ b 0` that have the same chart value are equal (positive masses). In particular the chart
  separates the whole `EnergySphere` (`chart_separates_energySphere`), parallel targets included.
* `chart_rot`: rotation by `φ` is the shift of the offset, `chart (c + φ) (rot φ b) = chart c b`.
  So rotating an outcome changes only the angle coordinate (exactly, away from the cut).
* `continuousAt_chart`: the chart is continuous where `z₁ exp (-c i)` lies in the slit plane.
-/

open Set Filter Topology

namespace CollinearScattering.OutcomeChart

open CollinearScattering

noncomputable section

/-- The first relative velocity as a complex number. -/
def z₁ (b : Fin 3 → Pt) : ℂ := toC (b 1 - b 0)

/-- The second relative velocity as a complex number. -/
def z₂ (b : Fin 3 → Pt) : ℂ := toC (b 2 - b 0)

/-- The shape ratio. -/
def ratio (b : Fin 3 → Pt) : ℂ := z₂ b / z₁ b

/-- The outcome chart with angle offset `c`. -/
def chart (c : ℝ) (b : Fin 3 → Pt) : Fin 3 → ℝ :=
  ![(ratio b).re, (ratio b).im, Complex.arg (z₁ b * Complex.exp (-(c : ℂ) * Complex.I))]

lemma toC_smul_real (t : ℝ) (x : Pt) : toC (t • x) = (t : ℂ) * toC x := by
  rw [map_smul, Complex.real_smul]

lemma z₁_ne_zero {b : Fin 3 → Pt} (h : b 1 ≠ b 0) : z₁ b ≠ 0 := by
  intro h0
  apply h
  have : toC (b 1 - b 0) = toC 0 := by rw [map_zero]; exact h0
  exact sub_eq_zero.mp (toC_injective this)

/-- Equal arguments of two nonzero complex numbers: they differ by a positive real factor. -/
lemma eq_pos_mul_of_arg_eq {Z Z' : ℂ} (hZ' : Z' ≠ 0) (h : Complex.arg Z = Complex.arg Z') :
    Z = ((‖Z‖ / ‖Z'‖ : ℝ) : ℂ) * Z' := by
  have hn : (‖Z'‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hZ'
  calc Z = (‖Z‖ : ℂ) * Complex.exp (Complex.arg Z * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I Z).symm
    _ = (‖Z‖ : ℂ) / (‖Z'‖ : ℂ) * ((‖Z'‖ : ℂ) * Complex.exp (Complex.arg Z' * Complex.I)) := by
        rw [h, ← mul_assoc, div_mul_cancel₀ _ hn]
    _ = ((‖Z‖ / ‖Z'‖ : ℝ) : ℂ) * Z' := by
        rw [Complex.norm_mul_exp_arg_mul_I Z', Complex.ofReal_div]

/-- Positivity of the kinetic energy when two velocities differ. -/
lemma energy_pos {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) {v : Fin 3 → Pt} (hv : v 1 ≠ v 0) :
    0 < ∑ i, m i * ‖v i‖ ^ 2 := by
  rw [Fin.sum_univ_three]
  have h0 := mul_nonneg (hm 0).le (sq_nonneg ‖v 0‖)
  have h1 := mul_nonneg (hm 1).le (sq_nonneg ‖v 1‖)
  have h2 := mul_nonneg (hm 2).le (sq_nonneg ‖v 2‖)
  by_contra hS
  push Not at hS
  have e0 : m 0 * ‖v 0‖ ^ 2 = 0 := by linarith
  have e1 : m 1 * ‖v 1‖ ^ 2 = 0 := by linarith
  have z0 : v 0 = 0 := by
    rcases mul_eq_zero.mp e0 with h | h
    · exact absurd h (hm 0).ne'
    · exact norm_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h)
  have z1 : v 1 = 0 := by
    rcases mul_eq_zero.mp e1 with h | h
    · exact absurd h (hm 1).ne'
    · exact norm_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h)
  exact hv (z1.trans z0.symm)

/-- **The chart separates.** Positive masses, zero total momentum for both triples, equal
kinetic energy, `b 1 ≠ b 0` for both, and equal chart values give equal triples. -/
theorem chart_separates {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) (c : ℝ) {u v : Fin 3 → Pt}
    (hu : ∑ i, m i • u i = 0) (hv : ∑ i, m i • v i = 0)
    (hE : ∑ i, m i * ‖u i‖ ^ 2 = ∑ i, m i * ‖v i‖ ^ 2)
    (hu10 : u 1 ≠ u 0) (hv10 : v 1 ≠ v 0) (h : ∀ i, chart c u i = chart c v i) : u = v := by
  have hre : (ratio u).re = (ratio v).re := by simpa [chart] using h 0
  have him : (ratio u).im = (ratio v).im := by simpa [chart] using h 1
  have harg : Complex.arg (z₁ u * Complex.exp (-(c : ℂ) * Complex.I))
      = Complex.arg (z₁ v * Complex.exp (-(c : ℂ) * Complex.I)) := by simpa [chart] using h 2
  have hw : ratio u = ratio v := Complex.ext hre him
  have hzu := z₁_ne_zero hu10
  have hzv := z₁_ne_zero hv10
  have hE0 : Complex.exp (-(c : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  -- the first relative velocities differ by a positive factor `t`
  set Z := z₁ u * Complex.exp (-(c : ℂ) * Complex.I) with hZd
  set Z' := z₁ v * Complex.exp (-(c : ℂ) * Complex.I) with hZ'd
  have hZ' : Z' ≠ 0 := mul_ne_zero hzv hE0
  have hZ : Z ≠ 0 := mul_ne_zero hzu hE0
  set t : ℝ := ‖Z‖ / ‖Z'‖ with htd
  have ht : 0 < t := div_pos (norm_pos_iff.mpr hZ) (norm_pos_iff.mpr hZ')
  have hZZ := eq_pos_mul_of_arg_eq hZ' harg
  rw [← htd] at hZZ
  have h1c : z₁ u = (t : ℂ) * z₁ v := by
    apply mul_right_cancel₀ hE0
    rw [mul_assoc]
    exact hZZ
  have h2c : z₂ u = (t : ℂ) * z₂ v := by
    have eu : z₂ u = ratio u * z₁ u := (div_mul_cancel₀ _ hzu).symm
    have ev : z₂ v = ratio v * z₁ v := (div_mul_cancel₀ _ hzv).symm
    rw [eu, ev, hw, h1c]
    ring
  have d1 : u 1 - u 0 = t • (v 1 - v 0) := by
    apply toC_injective
    rw [toC_smul_real]
    exact h1c
  have d2 : u 2 - u 0 = t • (v 2 - v 0) := by
    apply toC_injective
    rw [toC_smul_real]
    exact h2c
  have hu1 : u 1 = u 0 + t • (v 1 - v 0) := by rw [← d1]; abel
  have hu2 : u 2 = u 0 + t • (v 2 - v 0) := by rw [← d2]; abel
  -- the momentum fixes `u 0 = t v 0`
  have hu' : m 0 • u 0 + m 1 • u 1 + m 2 • u 2 = 0 := by simpa [Fin.sum_univ_three] using hu
  have hv' : m 0 • v 0 + m 1 • v 1 + m 2 • v 2 = 0 := by simpa [Fin.sum_univ_three] using hv
  have key : (m 0 + m 1 + m 2) • (u 0 - t • v 0)
      = (m 0 • u 0 + m 1 • u 1 + m 2 • u 2) - t • (m 0 • v 0 + m 1 • v 1 + m 2 • v 2) := by
    rw [hu1, hu2]
    module
  rw [hu', hv', smul_zero, sub_zero] at key
  have hM : m 0 + m 1 + m 2 ≠ 0 := by linarith [hm 0, hm 1, hm 2]
  have h0 : u 0 = t • v 0 := sub_eq_zero.mp ((smul_eq_zero.mp key).resolve_left hM)
  have huv : u = fun i => t • v i := by
    funext i
    fin_cases i
    · exact h0
    · show u 1 = t • v 1
      rw [hu1, h0, smul_sub]; abel
    · show u 2 = t • v 2
      rw [hu2, h0, smul_sub]; abel
  -- the energy fixes `t = 1`
  have hS := energy_pos hm hv10
  have hEt : ∑ i, m i * ‖u i‖ ^ 2 = t ^ 2 * ∑ i, m i * ‖v i‖ ^ 2 := by
    rw [huv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    ring
  rw [hEt] at hE
  have ht2 : t ^ 2 = 1 := by
    have := mul_right_cancel₀ hS.ne' (hE.trans (one_mul _).symm)
    exact this
  have ht1 : t = 1 := by nlinarith
  rw [huv, ht1]
  funext i
  exact one_smul ℝ (v i)

/-- **The chart separates the energy sphere.** -/
theorem chart_separates_energySphere {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) (c : ℝ)
    {a u v : Fin 3 → Pt} (hu : u ∈ EnergySphere m a) (hv : v ∈ EnergySphere m a)
    (h : ∀ i, chart c u i = chart c v i) : u = v :=
  chart_separates hm c hu.1 hv.1 (hu.2.1.trans hv.2.1.symm)
    (hu.2.2 1 0 (by decide)) (hv.2.2 1 0 (by decide)) h

lemma z₁_rot (φ : ℝ) (b : Fin 3 → Pt) :
    z₁ (fun i => rot φ (b i)) = Complex.exp (φ * Complex.I) * z₁ b := by
  unfold z₁
  rw [← rot_sub, LagrangeSide.toC_rot]

lemma z₂_rot (φ : ℝ) (b : Fin 3 → Pt) :
    z₂ (fun i => rot φ (b i)) = Complex.exp (φ * Complex.I) * z₂ b := by
  unfold z₂
  rw [← rot_sub, LagrangeSide.toC_rot]

/-- **Rotation shifts the offset.** -/
theorem chart_rot (c φ : ℝ) (b : Fin 3 → Pt) :
    chart (c + φ) (fun i => rot φ (b i)) = chart c b := by
  have hr : ratio (fun i => rot φ (b i)) = ratio b := by
    unfold ratio
    rw [z₁_rot, z₂_rot]
    exact mul_div_mul_left _ _ (Complex.exp_ne_zero _)
  have ha : z₁ (fun i => rot φ (b i)) * Complex.exp (-((c + φ : ℝ) : ℂ) * Complex.I)
      = z₁ b * Complex.exp (-(c : ℂ) * Complex.I) := by
    rw [z₁_rot]
    have e : Complex.exp (φ * Complex.I) * z₁ b * Complex.exp (-((c + φ : ℝ) : ℂ) * Complex.I)
        = z₁ b * (Complex.exp (φ * Complex.I) * Complex.exp (-((c + φ : ℝ) : ℂ) * Complex.I)) := by
      ring
    rw [e, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  unfold chart
  rw [hr, ha]

/-- **Continuity of the chart** where the rotated first relative velocity lies in the slit
plane. -/
theorem continuousAt_chart {c : ℝ} {b : Fin 3 → Pt} (hb : b 1 ≠ b 0)
    (hs : z₁ b * Complex.exp (-(c : ℂ) * Complex.I) ∈ Complex.slitPlane) :
    ContinuousAt (chart c) b := by
  have hz1 : Continuous z₁ :=
    toCL.continuous.comp ((continuous_apply 1).sub (continuous_apply 0))
  have hz2 : Continuous z₂ :=
    toCL.continuous.comp ((continuous_apply 2).sub (continuous_apply 0))
  have hrat : ContinuousAt ratio b := (hz2.continuousAt).div hz1.continuousAt (z₁_ne_zero hb)
  have harg : ContinuousAt (fun b => Complex.arg (z₁ b * Complex.exp (-(c : ℂ) * Complex.I))) b :=
    (Complex.continuousAt_arg hs).comp
      (f := fun b => z₁ b * Complex.exp (-(c : ℂ) * Complex.I))
      (hz1.mul continuous_const).continuousAt
  refine continuousAt_pi.mpr fun i => ?_
  fin_cases i
  · exact Complex.continuous_re.continuousAt.comp hrat
  · exact Complex.continuous_im.continuousAt.comp hrat
  · exact harg

end

end CollinearScattering.OutcomeChart
