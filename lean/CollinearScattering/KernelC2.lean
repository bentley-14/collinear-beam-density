/-
First derivative of the pair kernel `g(x) = x / |x|³`, its bound, its Lipschitz bound, and the
resulting second-difference estimate
  ‖g(u + k) - g(u) - g(u' + k') + g(u')‖ ≤ C (max(‖k‖,‖k'‖) ‖u - u'‖ / r⁴ + ‖k - k'‖ / r³).
-/
import CollinearScattering.Kernel

open Set

namespace CollinearScattering

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unit vector in the direction of `u`. -/
noncomputable def unitVec (u : E) : E := ‖u‖⁻¹ • u

theorem norm_unitVec {u : E} (hu : u ≠ 0) : ‖unitVec u‖ = 1 := by
  unfold unitVec
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

theorem norm_unitVec_sub_le {u u' : E} {r : ℝ} (hr : 0 < r) (hu : r ≤ ‖u‖) (hu' : r ≤ ‖u'‖) :
    ‖unitVec u - unitVec u'‖ ≤ 2 * ‖u - u'‖ / r := by
  have h0 : 0 < ‖u‖ := lt_of_lt_of_le hr hu
  have h0' : 0 < ‖u'‖ := lt_of_lt_of_le hr hu'
  have split : unitVec u - unitVec u' = ‖u‖⁻¹ • (u - u') + (‖u‖⁻¹ - ‖u'‖⁻¹) • u' := by
    unfold unitVec; rw [smul_sub, sub_smul]; abel
  have h1 : |‖u‖⁻¹ - ‖u'‖⁻¹| * ‖u'‖ ≤ ‖u‖⁻¹ * ‖u - u'‖ := by
    have e : ‖u‖⁻¹ - ‖u'‖⁻¹ = (‖u'‖ - ‖u‖) * (‖u‖⁻¹ * ‖u'‖⁻¹) := by
      field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < ‖u‖⁻¹ * ‖u'‖⁻¹)]
    have h2 : |‖u'‖ - ‖u‖| ≤ ‖u - u'‖ := by
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le u u'
    calc |‖u'‖ - ‖u‖| * (‖u‖⁻¹ * ‖u'‖⁻¹) * ‖u'‖ = |‖u'‖ - ‖u‖| * ‖u‖⁻¹ := by
          field_simp
      _ ≤ ‖u - u'‖ * ‖u‖⁻¹ := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ‖u‖⁻¹ * ‖u - u'‖ := mul_comm _ _
  have h3 : ‖u‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr hu
  calc ‖unitVec u - unitVec u'‖
      ≤ ‖‖u‖⁻¹ • (u - u')‖ + ‖(‖u‖⁻¹ - ‖u'‖⁻¹) • u'‖ := by rw [split]; exact norm_add_le _ _
    _ = ‖u‖⁻¹ * ‖u - u'‖ + |‖u‖⁻¹ - ‖u'‖⁻¹| * ‖u'‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (by positivity : 0 < ‖u‖⁻¹)]
    _ ≤ 2 * (‖u‖⁻¹ * ‖u - u'‖) := by linarith
    _ ≤ 2 * (r⁻¹ * ‖u - u'‖) := by
        have := mul_le_mul_of_nonneg_right h3 (norm_nonneg (u - u'))
        linarith
    _ = 2 * ‖u - u'‖ / r := by rw [div_eq_mul_inv]; ring

theorem abs_inv_cube_sub_le {a b r : ℝ} (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    |(a⁻¹) ^ 3 - (b⁻¹) ^ 3| ≤ 3 * |a - b| / r ^ 4 := by
  have ha0 : 0 < a := lt_of_lt_of_le hr ha
  have hb0 : 0 < b := lt_of_lt_of_le hr hb
  have hx : a⁻¹ ≤ r⁻¹ := inv_anti₀ hr ha
  have hy : b⁻¹ ≤ r⁻¹ := inv_anti₀ hr hb
  have hx0 : 0 < a⁻¹ := by positivity
  have hy0 : 0 < b⁻¹ := by positivity
  have hρ : 0 < r⁻¹ := by positivity
  have e : (a⁻¹) ^ 3 - (b⁻¹) ^ 3
      = (b - a) * (a⁻¹ * b⁻¹ * ((a⁻¹) ^ 2 + a⁻¹ * b⁻¹ + (b⁻¹) ^ 2)) := by
    field_simp; ring
  have hbig : a⁻¹ * b⁻¹ * ((a⁻¹) ^ 2 + a⁻¹ * b⁻¹ + (b⁻¹) ^ 2) ≤ 3 * (r⁻¹) ^ 4 := by
    have h1 : a⁻¹ * b⁻¹ ≤ r⁻¹ * r⁻¹ := mul_le_mul hx hy hy0.le hρ.le
    have h2 : (a⁻¹) ^ 2 ≤ (r⁻¹) ^ 2 := pow_le_pow_left₀ hx0.le hx 2
    have h3 : (b⁻¹) ^ 2 ≤ (r⁻¹) ^ 2 := pow_le_pow_left₀ hy0.le hy 2
    have h4 : (a⁻¹) ^ 2 + a⁻¹ * b⁻¹ + (b⁻¹) ^ 2 ≤ 3 * (r⁻¹ * r⁻¹) := by nlinarith
    calc a⁻¹ * b⁻¹ * ((a⁻¹) ^ 2 + a⁻¹ * b⁻¹ + (b⁻¹) ^ 2)
        ≤ (r⁻¹ * r⁻¹) * (3 * (r⁻¹ * r⁻¹)) := mul_le_mul h1 h4 (by positivity) (by positivity)
      _ = 3 * (r⁻¹) ^ 4 := by ring
  rw [e, abs_mul, abs_of_pos (by positivity :
    0 < a⁻¹ * b⁻¹ * ((a⁻¹) ^ 2 + a⁻¹ * b⁻¹ + (b⁻¹) ^ 2)), abs_sub_comm b a]
  calc |a - b| * (a⁻¹ * b⁻¹ * ((a⁻¹) ^ 2 + a⁻¹ * b⁻¹ + (b⁻¹) ^ 2))
      ≤ |a - b| * (3 * (r⁻¹) ^ 4) := mul_le_mul_of_nonneg_left hbig (abs_nonneg _)
    _ = 3 * |a - b| / r ^ 4 := by rw [div_eq_mul_inv, inv_pow]; ring

/-- The derivative of the pair kernel at `u` applied to `k`. -/
noncomputable def pairKernelD (u k : E) : E :=
  (‖u‖⁻¹) ^ 3 • (k - (3 * (inner ℝ (unitVec u) k : ℝ)) • unitVec u)

theorem norm_pairKernelD_le {u k : E} {r : ℝ} (hr : 0 < r) (hu : r ≤ ‖u‖) :
    ‖pairKernelD u k‖ ≤ 4 * ‖k‖ / r ^ 3 := by
  have h0 : 0 < ‖u‖ := lt_of_lt_of_le hr hu
  have hu0 : u ≠ 0 := norm_pos_iff.mp h0
  have hx : ‖u‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr hu
  have hx3 : (‖u‖⁻¹) ^ 3 ≤ (r⁻¹) ^ 3 := pow_le_pow_left₀ (by positivity) hx 3
  have hin : |(inner ℝ (unitVec u) k : ℝ)| ≤ ‖k‖ := by
    have := abs_real_inner_le_norm (unitVec u) k
    rwa [norm_unitVec hu0, one_mul] at this
  have h1 : ‖k - (3 * (inner ℝ (unitVec u) k : ℝ)) • unitVec u‖ ≤ 4 * ‖k‖ := by
    calc ‖k - (3 * (inner ℝ (unitVec u) k : ℝ)) • unitVec u‖
        ≤ ‖k‖ + ‖(3 * (inner ℝ (unitVec u) k : ℝ)) • unitVec u‖ := norm_sub_le _ _
      _ = ‖k‖ + 3 * |(inner ℝ (unitVec u) k : ℝ)| := by
          rw [norm_smul, norm_unitVec hu0, mul_one, Real.norm_eq_abs, abs_mul]
          norm_num
      _ ≤ 4 * ‖k‖ := by linarith
  unfold pairKernelD
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (‖u‖⁻¹) ^ 3 * ‖k - (3 * (inner ℝ (unitVec u) k : ℝ)) • unitVec u‖
      ≤ (r⁻¹) ^ 3 * (4 * ‖k‖) := mul_le_mul hx3 h1 (norm_nonneg _) (by positivity)
    _ = 4 * ‖k‖ / r ^ 3 := by rw [div_eq_mul_inv, inv_pow]; ring

theorem norm_pairKernelD_sub_le {u u' k : E} {r : ℝ} (hr : 0 < r) (hu : r ≤ ‖u‖)
    (hu' : r ≤ ‖u'‖) :
    ‖pairKernelD u k - pairKernelD u' k‖ ≤ 24 * ‖u - u'‖ * ‖k‖ / r ^ 4 := by
  have h0 : 0 < ‖u‖ := lt_of_lt_of_le hr hu
  have h0' : 0 < ‖u'‖ := lt_of_lt_of_le hr hu'
  have hu0 : u ≠ 0 := norm_pos_iff.mp h0
  have hu0' : u' ≠ 0 := norm_pos_iff.mp h0'
  set w := unitVec u with hw
  set w' := unitVec u' with hw'
  have hn : ‖w‖ = 1 := norm_unitVec hu0
  have hn' : ‖w'‖ = 1 := norm_unitVec hu0'
  have hδ := norm_unitVec_sub_le hr hu hu'
  rw [← hw, ← hw'] at hδ
  have hk := norm_nonneg k
  have hin : |(inner ℝ w k : ℝ)| ≤ ‖k‖ := by
    have := abs_real_inner_le_norm w k
    rwa [hn, one_mul] at this
  have hA : ‖k - (3 * (inner ℝ w k : ℝ)) • w‖ ≤ 4 * ‖k‖ := by
    calc ‖k - (3 * (inner ℝ w k : ℝ)) • w‖ ≤ ‖k‖ + ‖(3 * (inner ℝ w k : ℝ)) • w‖ := norm_sub_le _ _
      _ = ‖k‖ + 3 * |(inner ℝ w k : ℝ)| := by
          rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_mul]; norm_num
      _ ≤ 4 * ‖k‖ := by linarith
  have hB : ‖(inner ℝ w k : ℝ) • w - (inner ℝ w' k : ℝ) • w'‖ ≤ 2 * ‖w - w'‖ * ‖k‖ := by
    have e : (inner ℝ w k : ℝ) • w - (inner ℝ w' k : ℝ) • w'
        = (inner ℝ w k : ℝ) • (w - w') + (inner ℝ (w - w') k : ℝ) • w' := by
      rw [inner_sub_left, smul_sub, sub_smul]; abel
    have h2 : |(inner ℝ (w - w') k : ℝ)| ≤ ‖w - w'‖ * ‖k‖ := abs_real_inner_le_norm _ _
    calc ‖(inner ℝ w k : ℝ) • w - (inner ℝ w' k : ℝ) • w'‖
        ≤ ‖(inner ℝ w k : ℝ) • (w - w')‖ + ‖(inner ℝ (w - w') k : ℝ) • w'‖ := by
          rw [e]; exact norm_add_le _ _
      _ = |(inner ℝ w k : ℝ)| * ‖w - w'‖ + |(inner ℝ (w - w') k : ℝ)| := by
          rw [norm_smul, norm_smul, hn', mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖k‖ * ‖w - w'‖ + ‖w - w'‖ * ‖k‖ := by
          have := mul_le_mul_of_nonneg_right hin (norm_nonneg (w - w'))
          linarith
      _ = 2 * ‖w - w'‖ * ‖k‖ := by ring
  have hsc := abs_inv_cube_sub_le hr hu hu'
  have habs : |‖u‖ - ‖u'‖| ≤ ‖u - u'‖ := abs_norm_sub_norm_le u u'
  have hx' : (‖u'‖⁻¹) ^ 3 ≤ (r⁻¹) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (inv_anti₀ hr hu') 3
  have split : pairKernelD u k - pairKernelD u' k
      = ((‖u‖⁻¹) ^ 3 - (‖u'‖⁻¹) ^ 3) • (k - (3 * (inner ℝ w k : ℝ)) • w)
        - ((‖u'‖⁻¹) ^ 3 * 3) • ((inner ℝ w k : ℝ) • w - (inner ℝ w' k : ℝ) • w') := by
    unfold pairKernelD
    rw [← hw, ← hw']
    module
  have hr4 : 0 < r ^ 4 := by positivity
  have t1 : ‖((‖u‖⁻¹) ^ 3 - (‖u'‖⁻¹) ^ 3) • (k - (3 * (inner ℝ w k : ℝ)) • w)‖
      ≤ 12 * ‖u - u'‖ * ‖k‖ / r ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |(‖u‖⁻¹) ^ 3 - (‖u'‖⁻¹) ^ 3| * ‖k - (3 * (inner ℝ w k : ℝ)) • w‖
        ≤ (3 * |‖u‖ - ‖u'‖| / r ^ 4) * (4 * ‖k‖) :=
          mul_le_mul hsc hA (norm_nonneg _) (by positivity)
      _ ≤ (3 * ‖u - u'‖ / r ^ 4) * (4 * ‖k‖) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply div_le_div_of_nonneg_right _ hr4.le
          linarith
      _ = 12 * ‖u - u'‖ * ‖k‖ / r ^ 4 := by ring
  have t2 : ‖((‖u'‖⁻¹) ^ 3 * 3) • ((inner ℝ w k : ℝ) • w - (inner ℝ w' k : ℝ) • w')‖
      ≤ 12 * ‖u - u'‖ * ‖k‖ / r ^ 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (‖u'‖⁻¹) ^ 3 * 3 * ‖(inner ℝ w k : ℝ) • w - (inner ℝ w' k : ℝ) • w'‖
        ≤ (r⁻¹) ^ 3 * 3 * (2 * (2 * ‖u - u'‖ / r) * ‖k‖) := by
          apply mul_le_mul (by linarith) _ (norm_nonneg _) (by positivity)
          exact hB.trans (by
            apply mul_le_mul_of_nonneg_right _ hk
            linarith)
      _ = 12 * ‖u - u'‖ * ‖k‖ / r ^ 4 := by
          have : r ≠ 0 := hr.ne'
          field_simp; ring
  calc ‖pairKernelD u k - pairKernelD u' k‖
      ≤ 12 * ‖u - u'‖ * ‖k‖ / r ^ 4 + 12 * ‖u - u'‖ * ‖k‖ / r ^ 4 := by
        rw [split]; exact (norm_sub_le _ _).trans (add_le_add t1 t2)
    _ = 24 * ‖u - u'‖ * ‖k‖ / r ^ 4 := by ring

/-- Chain rule for the pair kernel along a curve. -/
theorem hasDerivAt_pairKernel {γ : ℝ → E} {γ' : E} {s : ℝ} (hγ : HasDerivAt γ γ' s)
    (h0 : γ s ≠ 0) : HasDerivAt (fun x => pairKernel (γ x)) (pairKernelD (γ s) γ') s := by
  have hn : ‖γ s‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have h1 := hasDerivAt_inv_norm hγ h0
  have h3 := (h1.pow 3).smul hγ
  have hfun : (fun x => pairKernel (γ x)) = fun x => (‖γ x‖⁻¹) ^ 3 • γ x := by
    funext x; unfold pairKernel; rw [inv_pow]
  rw [hfun]
  convert h3 using 1
  all_goals try rfl
  unfold pairKernelD unitVec pairKernel
  rw [← inv_pow]
  simp only [inner_smul_left, conj_trivial, Nat.cast_ofNat, Nat.add_one_sub_one, Pi.pow_apply]
  module

end CollinearScattering
