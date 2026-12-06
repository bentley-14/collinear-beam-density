/-
Closed form of the straight-line impulse for a parallel beam.
For the line `d + s v` with `d = Y f + X e`, `v = u e`, `e` a unit vector and `f = perp e`:
the total of `g(d + s v)` is `(2 / (Y |u|)) f`. Hence the first-order impulse on body `k` is
`G * Bimp k` in the direction `f`, with no component along `e`.
-/
import CollinearScattering.Totals
import CollinearScattering.MinimalDeflection

open Filter Topology Set

namespace CollinearScattering

/-- The vector `e` rotated by a quarter turn. -/
noncomputable def perp (e : Pt) : Pt := !₂[-e 1, e 0]

theorem inner_perp_self (e : Pt) : (inner ℝ (perp e) e : ℝ) = 0 := by
  simp [perp, PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem norm_perp (e : Pt) : ‖perp e‖ = ‖e‖ := by
  simp only [perp, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  congr 1
  simp
  ring

theorem coord_sq_of_unit {e : Pt} (he : ‖e‖ = 1) : e 0 * e 0 + e 1 * e 1 = 1 := by
  have h : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at h
  linarith

/-- Expansion in the orthonormal frame `(e, perp e)`. -/
theorem frame_expansion {e : Pt} (he : ‖e‖ = 1) (z : Pt) :
    z = (inner ℝ e z : ℝ) • e + (inner ℝ (perp e) z : ℝ) • perp e := by
  have h := coord_sq_of_unit he
  ext i
  fin_cases i
  · simp [perp, PiLp.inner_apply, Fin.sum_univ_two]
    linear_combination (-(z 0)) * h
  · simp [perp, PiLp.inner_apply, Fin.sum_univ_two]
    linear_combination (-(z 1)) * h

section Line

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem tendsto_inv_norm_line {l : Filter ℝ} (hl : Tendsto (fun s : ℝ => |s|) l atTop)
    (d : E) {v : E} (hv : v ≠ 0) : Tendsto (fun s : ℝ => ‖d + s • v‖⁻¹) l (𝓝 0) := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h1 : Tendsto (fun s : ℝ => |s| * ‖v‖ - ‖d‖) l atTop :=
    tendsto_atTop_add_const_right l (-‖d‖) (hl.atTop_mul_const hvn)
  have h2 : Tendsto (fun s : ℝ => ‖d + s • v‖) l atTop := by
    refine tendsto_atTop_mono (fun s => ?_) h1
    have : ‖s • v‖ ≤ ‖d + s • v‖ + ‖d‖ := by
      calc ‖s • v‖ = ‖(d + s • v) - d‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    rw [norm_smul, Real.norm_eq_abs] at this
    linarith
  exact (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp h2

theorem line_ne_zero_of_inner {d v w : E} (hw : (inner ℝ w v : ℝ) = 0) (hd : (inner ℝ w d : ℝ) ≠ 0)
    (s : ℝ) : d + s • v ≠ 0 := by
  intro h
  have : (inner ℝ w (d + s • v) : ℝ) = 0 := by rw [h, inner_zero_right]
  rw [inner_add_right, inner_smul_right, hw, mul_zero, add_zero] at this
  exact hd this

theorem HasTotal.smul_const {φ : ℝ → ℝ} {c : ℝ} (h : HasTotal φ c) (z : E) :
    HasTotal (fun s => φ s • z) (c • z) := by
  obtain ⟨W, hW, h0, h1⟩ := h
  exact ⟨fun s => W s • z, fun s => (hW s).smul_const z, by simpa using h0.smul_const z,
    h1.smul_const z⟩

/-- Total of `⟨v, g(d + s v)⟩` is zero. -/
theorem total_inner_dir {d v : E} (hv : v ≠ 0) (h0 : ∀ s : ℝ, d + s • v ≠ 0) :
    HasTotal (fun s : ℝ => (inner ℝ v (pairKernel (d + s • v)) : ℝ)) 0 := by
  have hline : ∀ s : ℝ, HasDerivAt (fun x : ℝ => d + x • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add d
  have hW : ∀ s : ℝ, HasDerivAt (fun x : ℝ => -‖d + x • v‖⁻¹)
      (inner ℝ v (pairKernel (d + s • v)) : ℝ) s := fun s => by
    have := (hasDerivAt_inv_norm (hline s) (h0 s)).neg
    rwa [neg_neg, real_inner_comm] at this
  have := HasTotal.of_primitive' hW
    (by simpa using (tendsto_inv_norm_line tendsto_abs_atBot_atTop d hv).neg)
    (by simpa using (tendsto_inv_norm_line tendsto_abs_atTop_atTop d hv).neg)
  simpa using this

/-- Total of `⟨d, g(d + s v)⟩` is `2 / ‖v‖`. -/
theorem total_inner_base {d v : E} (hv : v ≠ 0) (h0 : ∀ s : ℝ, d + s • v ≠ 0) :
    HasTotal (fun s : ℝ => (inner ℝ d (pairKernel (d + s • v)) : ℝ)) (2 * ‖v‖⁻¹) := by
  have := HasTotal.of_primitive' (fun s => hasDerivAt_time_div_norm (h0 s))
    (tendsto_time_div_norm_atBot (d := d) hv) (tendsto_time_div_norm_atTop (d := d) hv)
  convert this using 1
  ring

end Line

/-- Total of the kernel along the line `(Y f + X e) + s (u e)`. -/
theorem total_pairKernel_line {e : Pt} (he : ‖e‖ = 1) {X Y u : ℝ} (hY : Y ≠ 0) (hu : u ≠ 0) :
    HasTotal (fun s : ℝ => pairKernel ((Y • perp e + X • e) + s • (u • e)))
      ((2 / (Y * |u|)) • perp e) := by
  have he0 : e ≠ 0 := by
    intro h; rw [h, norm_zero] at he; exact zero_ne_one he
  have hv : u • e ≠ 0 := smul_ne_zero hu he0
  have hfe : (inner ℝ (perp e) e : ℝ) = 0 := inner_perp_self e
  have hff : (inner ℝ (perp e) (perp e) : ℝ) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_perp, he]; norm_num
  have hee : (inner ℝ e e : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have h0 : ∀ s : ℝ, (Y • perp e + X • e) + s • (u • e) ≠ 0 := by
    refine line_ne_zero_of_inner (w := perp e) ?_ ?_
    · rw [inner_smul_right, hfe, mul_zero]
    · rw [inner_add_right, inner_smul_right, inner_smul_right, hff, hfe]
      simpa using hY
  have hA := total_inner_dir hv h0
  have hB := total_inner_base hv h0
  have hnv : ‖u • e‖ = |u| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  rw [hnv] at hB
  -- component along e
  have hAe : HasTotal (fun s : ℝ =>
      (inner ℝ e (pairKernel ((Y • perp e + X • e) + s • (u • e))) : ℝ)) 0 := by
    have := hA.const_mul (1 / u)
    rw [mul_zero] at this
    refine this.congr fun s => ?_
    rw [inner_smul_left]
    simp only [conj_trivial]
    field_simp
  -- component along perp e
  have hAf : HasTotal (fun s : ℝ =>
      (inner ℝ (perp e) (pairKernel ((Y • perp e + X • e) + s • (u • e))) : ℝ))
      (2 / (Y * |u|)) := by
    have := (hB.sub (hAe.const_mul X)).const_mul (1 / Y)
    have hval : 1 / Y * (2 * |u|⁻¹ - X * 0) = 2 / (Y * |u|) := by
      have : |u| ≠ 0 := abs_ne_zero.mpr hu
      field_simp
      ring
    rw [hval] at this
    refine this.congr fun s => ?_
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    field_simp
    ring
  have hsum := (hAe.smul_const e).add (hAf.smul_const (perp e))
  rw [zero_smul, zero_add] at hsum
  exact hsum.congr fun s => (frame_expansion he _).symm

variable {n : ℕ}

/-- Configuration with longitudinal offsets `x` and transverse offsets `y`. -/
noncomputable def conf (e : Pt) (x y : Fin n → ℝ) : Fin n → Pt :=
  fun i => x i • e + y i • perp e

/-- Parallel beam with speeds `v` along `e`. -/
noncomputable def beam (e : Pt) (v : Fin n → ℝ) : Fin n → Pt := fun i => v i • e

theorem conf_free_sep (e : Pt) (x y v : Fin n → ℝ) (t : ℝ) (k l : Fin n) :
    (conf e x y + t • beam e v) l - (conf e x y + t • beam e v) k
      = ((y l - y k) • perp e + (x l - x k) • e) + t • ((v l - v k) • e) := by
  simp only [conf, beam, Pi.add_apply, Pi.smul_apply, sub_smul, smul_sub]
  abel

/-- First-order transverse impulse coefficient. -/
noncomputable def Bimp (m v y : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ l, if l = k then 0 else m l * (2 / ((y l - y k) * |v l - v k|))

theorem hasTotal_pi {f : ℝ → Fin n → Pt} {l : Fin n → Pt}
    (h : ∀ k, HasTotal (fun t => f t k) (l k)) : HasTotal f l := by
  choose W hW h0 h1 using h
  exact ⟨fun t k => W k t, fun t => hasDerivAt_pi.2 fun k => hW k t,
    tendsto_pi_nhds.2 fun k => by simpa using h0 k, tendsto_pi_nhds.2 h1⟩

/-- **Free-line impulse.** Along the free lines of a parallel beam the total of the force on
each body is `G * Bimp k` times `perp e`. -/
theorem total_accel_free {G : ℝ} {m : Fin n → ℝ} {e : Pt} (he : ‖e‖ = 1) {x y v : Fin n → ℝ}
    (hy : ∀ k l, l ≠ k → y l - y k ≠ 0) (hv : ∀ k l, l ≠ k → v l - v k ≠ 0) :
    HasTotal (fun t : ℝ => accel G m (conf e x y + t • beam e v))
      (fun k => (G * Bimp m v y k) • perp e) := by
  refine hasTotal_pi fun k => ?_
  have hterm : ∀ l, HasTotal (fun t : ℝ => if l = k then (0 : Pt) else
      m l • pairKernel ((conf e x y + t • beam e v) l - (conf e x y + t • beam e v) k))
      (if l = k then 0 else (m l * (2 / ((y l - y k) * |v l - v k|))) • perp e) := by
    intro l
    by_cases h : l = k
    · simp only [if_pos h]; exact hasTotal_zero
    · simp only [if_neg h]
      have := (total_pairKernel_line he (X := x l - x k) (hy k l h) (hv k l h)).const_smul (m l)
      rw [smul_smul] at this
      exact this.congr fun t => by rw [conf_free_sep]
  have hsum := (HasTotal.sum Finset.univ fun l _ => hterm l).const_smul G
  have hval : G • ∑ l, (if l = k then (0 : Pt)
      else (m l * (2 / ((y l - y k) * |v l - v k|))) • perp e) = (G * Bimp m v y k) • perp e := by
    unfold Bimp
    rw [mul_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp
  rw [hval] at hsum
  exact hsum.congr fun t => by rw [accel_eq]

end CollinearScattering
