/-
Two ingredients of the assembly:
* the transverse impulse `Bimp` is approximately linear in `y` near `y = v`, with linear part
  `Dlin`, whose quadratic form is a weighted Laplacian;
* a point of the momentum and energy sphere near the beam is determined by the transverse
  components of all bodies but one and the longitudinal components of all bodies but two.
-/
import CollinearScattering.ModelX
import CollinearScattering.Laplacian

namespace CollinearScattering

variable {n : ℕ}

/-- Linear part of `Bimp` at `y = v`. -/
noncomputable def Dlin (m v η : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ l, if l = k then 0 else m l * (2 * (η k - η l) / ((v l - v k) ^ 2 * |v l - v k|))

theorem inv_two_point {Y Y' u ρ : ℝ} (hu : u ≠ 0) (hY : |Y - u| ≤ 2 * ρ) (hY' : |Y' - u| ≤ 2 * ρ)
    (hρ : 4 * ρ ≤ |u|) (hρ0 : 0 ≤ ρ) :
    |1 / Y - 1 / Y' + (Y - Y') / u ^ 2| ≤ 12 * ρ / |u| ^ 3 * |Y - Y'| := by
  have hua : 0 < |u| := abs_pos.mpr hu
  have hYl : |u| / 2 ≤ |Y| := by
    have := abs_sub_abs_le_abs_sub u Y
    rw [abs_sub_comm] at this
    linarith
  have hYl' : |u| / 2 ≤ |Y'| := by
    have := abs_sub_abs_le_abs_sub u Y'
    rw [abs_sub_comm] at this
    linarith
  have hY0 : Y ≠ 0 := abs_pos.mp (by linarith)
  have hY0' : Y' ≠ 0 := abs_pos.mp (by linarith)
  have e : 1 / Y - 1 / Y' + (Y - Y') / u ^ 2
      = (Y - Y') * ((Y * (Y' - u) + u * (Y - u)) / (u ^ 2 * Y * Y')) := by
    field_simp; ring
  rw [e, abs_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_div, abs_mul, abs_mul, abs_pow, sq_abs]
  have hnum : |Y * (Y' - u) + u * (Y - u)| ≤ |Y| * (2 * ρ) + |u| * (2 * ρ) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hY' (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hY (abs_nonneg _))
  have hYp : 0 < |Y| := by linarith
  have hYp' : 0 < |Y'| := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : |Y| * (2 * ρ) * |u| ^ 3 ≤ 4 * ρ * (u ^ 2 * |Y| * |Y'|) := by
    have : |u| ^ 3 ≤ 2 * (u ^ 2 * |Y'|) := by
      have h := mul_le_mul_of_nonneg_left hYl' (sq_nonneg u)
      have : |u| ^ 3 = u ^ 2 * |u| := by rw [← sq_abs u]; ring
      nlinarith
    nlinarith [mul_nonneg hρ0 hYp.le]
  have h2 : |u| * (2 * ρ) * |u| ^ 3 ≤ 8 * ρ * (u ^ 2 * |Y| * |Y'|) := by
    have h3 : |u| ^ 2 ≤ 4 * (|Y| * |Y'|) := by nlinarith
    have h4 : |u| * |u| ^ 3 = u ^ 2 * |u| ^ 2 := by rw [← sq_abs u]; ring
    have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg u)
    nlinarith [mul_nonneg hρ0 (sq_nonneg u)]
  calc |Y * (Y' - u) + u * (Y - u)| * |u| ^ 3
      ≤ (|Y| * (2 * ρ) + |u| * (2 * ρ)) * |u| ^ 3 :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
    _ ≤ 12 * ρ * (u ^ 2 * |Y| * |Y'|) := by nlinarith

/-- **Two-point linearization of the transverse impulse.** -/
theorem Bimp_two_point {m v y y' : Fin n → ℝ} {umin ρ : ℝ} (hm : ∀ j, 0 ≤ m j) (hu : 0 < umin)
    (hvmin : ∀ i l, l ≠ i → umin ≤ |v l - v i|) (hy : ‖y - v‖ ≤ ρ) (hy' : ‖y' - v‖ ≤ ρ)
    (hρ : 4 * ρ ≤ umin) (k : Fin n) :
    |Bimp m v y k - Bimp m v y' k - Dlin m v (y - y') k|
      ≤ (∑ l, m l) * (48 * ρ / umin ^ 4 * ‖y - y'‖) := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hy
  have hpair : ∀ (z : Fin n → ℝ) (l : Fin n), |z l - z k| ≤ 2 * ‖z‖ := by
    intro z l
    have a := norm_le_pi_norm z l
    have b := norm_le_pi_norm z k
    rw [Real.norm_eq_abs] at a b
    exact (abs_sub _ _).trans (by linarith)
  unfold Bimp Dlin
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  by_cases hl : l = k
  · simp only [if_pos hl, sub_self, abs_zero]
    have := hm l
    positivity
  · simp only [if_neg hl]
    have hul := hvmin k l hl
    have hu0 : v l - v k ≠ 0 := abs_pos.mp (lt_of_lt_of_le hu hul)
    have hua : 0 < |v l - v k| := lt_of_lt_of_le hu hul
    have h1 : |(y l - y k) - (v l - v k)| ≤ 2 * ρ := by
      have e1 : (y l - y k) - (v l - v k) = (y - v) l - (y - v) k := by
        simp only [Pi.sub_apply]; ring
      rw [e1]; exact (hpair (y - v) l).trans (by linarith)
    have h2 : |(y' l - y' k) - (v l - v k)| ≤ 2 * ρ := by
      have e1 : (y' l - y' k) - (v l - v k) = (y' - v) l - (y' - v) k := by
        simp only [Pi.sub_apply]; ring
      rw [e1]; exact (hpair (y' - v) l).trans (by linarith)
    have key := inv_two_point hu0 h1 h2 (by linarith) hρ0
    have e : m l * (2 / ((y l - y k) * |v l - v k|)) - m l * (2 / ((y' l - y' k) * |v l - v k|))
        - m l * (2 * ((y - y') k - (y - y') l) / ((v l - v k) ^ 2 * |v l - v k|))
        = m l * (2 / |v l - v k|) * (1 / (y l - y k) - 1 / (y' l - y' k)
          + ((y l - y k) - (y' l - y' k)) / (v l - v k) ^ 2) := by
      simp only [Pi.sub_apply]
      have hYl : |v l - v k| / 2 ≤ |y l - y k| := by
        have := abs_sub_abs_le_abs_sub (v l - v k) (y l - y k)
        rw [abs_sub_comm (v l - v k) (y l - y k)] at this
        linarith
      have hYl' : |v l - v k| / 2 ≤ |y' l - y' k| := by
        have := abs_sub_abs_le_abs_sub (v l - v k) (y' l - y' k)
        rw [abs_sub_comm (v l - v k) (y' l - y' k)] at this
        linarith
      have hY0 : y l - y k ≠ 0 := abs_pos.mp (by linarith)
      have hY0' : y' l - y' k ≠ 0 := abs_pos.mp (by linarith)
      have hua' : |v l - v k| ≠ 0 := hua.ne'
      field_simp
      ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg (hm l), abs_of_pos (by positivity : 0 < 2 / |v l - v k|),
      mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hm l)
    have hdy : |(y l - y k) - (y' l - y' k)| ≤ 2 * ‖y - y'‖ := by
      have e1 : (y l - y k) - (y' l - y' k) = (y - y') l - (y - y') k := by
        simp only [Pi.sub_apply]; ring
      rw [e1]; exact hpair (y - y') l
    have hinv : 2 / |v l - v k| ≤ 2 / umin := div_le_div_of_nonneg_left (by norm_num) hu hul
    have hinv3 : 12 * ρ / |v l - v k| ^ 3 ≤ 12 * ρ / umin ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hu.le hul 3)
    calc 2 / |v l - v k| * |1 / (y l - y k) - 1 / (y' l - y' k)
            + ((y l - y k) - (y' l - y' k)) / (v l - v k) ^ 2|
        ≤ 2 / umin * (12 * ρ / umin ^ 3 * (2 * ‖y - y'‖)) := by
          refine mul_le_mul hinv (key.trans ?_) (abs_nonneg _) (by positivity)
          exact mul_le_mul hinv3 hdy (abs_nonneg _) (by positivity)
      _ = 48 * ρ / umin ^ 4 * ‖y - y'‖ := by
          have : umin ≠ 0 := hu.ne'
          field_simp; ring

/-- The quadratic form of `Dlin` is half a weighted Laplacian form. -/
theorem Dlin_form (m v η : Fin n → ℝ) :
    2 * ∑ k, m k * η k * Dlin m v η k
      = laplacianForm (fun k l => m k * m l * (2 / ((v l - v k) ^ 2 * |v l - v k|))) η := by
  have h1 : ∑ k, m k * η k * Dlin m v η k = ∑ k, ∑ l, (if l = k then 0 else
      m k * m l * (2 / ((v l - v k) ^ 2 * |v l - v k|)) * (η k * (η k - η l))) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold Dlin
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> ring
  have h2 : ∑ k, ∑ l, (if l = k then 0 else
        m k * m l * (2 / ((v l - v k) ^ 2 * |v l - v k|)) * (η k * (η k - η l)))
      = ∑ k, ∑ l, (if l = k then 0 else
        m k * m l * (2 / ((v l - v k) ^ 2 * |v l - v k|)) * (η l * (η l - η k))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases h : l = k
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h), ← neg_sub (v l) (v k), abs_neg]
      ring
  rw [two_mul]
  nth_rewrite 2 [h1]
  rw [h2, h1, ← Finset.sum_add_distrib]
  unfold laplacianForm
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : l = k
  · subst h; simp
  · rw [if_neg h, if_neg h, if_neg (Ne.symm h)]
    ring

/-- **Injectivity on the momentum and energy sphere.** -/
theorem sphere_injective {m v : Fin n → ℝ} {e : Pt} (he : ‖e‖ = 1) (hm : ∀ i, 0 < m i)
    {i0 i1 i2 : Fin n} (h01 : i0 ≠ i1) {c c' : Fin n → Pt}
    (hmom : ∑ i, m i • c i = ∑ i, m i • c' i)
    (hen : ∑ i, m i * ‖c i‖ ^ 2 = ∑ i, m i * ‖c' i‖ ^ 2)
    (hf : ∀ k, k ≠ i2 → (inner ℝ (perp e) (c k) : ℝ) = inner ℝ (perp e) (c' k))
    (hl : ∀ k, k ≠ i0 → k ≠ i1 → (inner ℝ e (c k) : ℝ) = inner ℝ e (c' k))
    (hnear : ∀ i, |(inner ℝ e (c i) : ℝ) - v i| < |v i0 - v i1| / 2)
    (hnear' : ∀ i, |(inner ℝ e (c' i) : ℝ) - v i| < |v i0 - v i1| / 2) : c = c' := by
  -- transverse components
  have hY : ∀ k, (inner ℝ (perp e) (c k) : ℝ) = inner ℝ (perp e) (c' k) := by
    intro k
    by_cases hk : k = i2
    · have h1 : ∑ i, m i * ((inner ℝ (perp e) (c i) : ℝ) - inner ℝ (perp e) (c' i)) = 0 := by
        have := congrArg (fun z => (inner ℝ (perp e) z : ℝ)) hmom
        simp only [inner_sum, inner_smul_right] at this
        simp only [mul_sub, Finset.sum_sub_distrib, this, sub_self]
      rw [Finset.sum_eq_single i2 (fun b _ hb => by rw [hf b hb, sub_self, mul_zero])
        (fun h => absurd (Finset.mem_univ i2) h)] at h1
      rw [hk]
      have := (mul_eq_zero.mp h1).resolve_left (hm i2).ne'
      linarith
    · exact hf k hk
  -- longitudinal components
  set δ : Fin n → ℝ := fun i => (inner ℝ e (c i) : ℝ) - inner ℝ e (c' i) with hδ
  have hδ0 : ∀ k, k ≠ i0 → k ≠ i1 → δ k = 0 := fun k h0 h1 => by
    simp only [hδ]; rw [hl k h0 h1, sub_self]
  have hsum1 : m i0 * δ i0 + m i1 * δ i1 = 0 := by
    have h1 : ∑ i, m i * δ i = 0 := by
      have := congrArg (fun z => (inner ℝ e z : ℝ)) hmom
      simp only [inner_sum, inner_smul_right] at this
      simp only [hδ, mul_sub, Finset.sum_sub_distrib, this, sub_self]
    rwa [Finset.sum_eq_add i0 i1 h01
      (fun k _ hk => by rw [hδ0 k hk.1 hk.2, mul_zero])
      (fun h => absurd (Finset.mem_univ i0) h) (fun h => absurd (Finset.mem_univ i1) h)] at h1
  have hnorm : ∀ z : Pt, ‖z‖ ^ 2 = (inner ℝ e z : ℝ) ^ 2 + (inner ℝ (perp e) z : ℝ) ^ 2 := by
    intro z
    have hfe : (inner ℝ (perp e) e : ℝ) = 0 := inner_perp_self e
    have h0 : (inner ℝ ((inner ℝ e z : ℝ) • e) ((inner ℝ (perp e) z : ℝ) • perp e) : ℝ) = 0 := by
      rw [inner_smul_left, inner_smul_right, real_inner_comm (perp e) e, hfe]; simp
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
    rw [← frame_expansion he z, norm_smul, norm_smul, he, norm_perp, he, Real.norm_eq_abs,
      Real.norm_eq_abs] at h1
    rw [sq, h1, ← sq_abs (inner ℝ e z : ℝ), ← sq_abs (inner ℝ (perp e) z : ℝ)]
    ring
  have hsum2 : m i0 * δ i0 * ((inner ℝ e (c i0) : ℝ) + inner ℝ e (c' i0))
      + m i1 * δ i1 * ((inner ℝ e (c i1) : ℝ) + inner ℝ e (c' i1)) = 0 := by
    have h1 : ∑ i, m i * δ i * ((inner ℝ e (c i) : ℝ) + inner ℝ e (c' i)) = 0 := by
      have h2 : ∀ i, m i * δ i * ((inner ℝ e (c i) : ℝ) + inner ℝ e (c' i))
          = m i * ‖c i‖ ^ 2 - m i * ‖c' i‖ ^ 2 := by
        intro i
        rw [hnorm (c i), hnorm (c' i), hY i]
        simp only [hδ]; ring
      simp only [h2, Finset.sum_sub_distrib, hen, sub_self]
    rwa [Finset.sum_eq_add i0 i1 h01
      (fun k _ hk => by rw [hδ0 k hk.1 hk.2, mul_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ i0) h) (fun h => absurd (Finset.mem_univ i1) h)] at h1
  have hbr : ((inner ℝ e (c i0) : ℝ) + inner ℝ e (c' i0)) - ((inner ℝ e (c i1) : ℝ) + inner ℝ e (c' i1))
      ≠ 0 := by
    have b1 := hnear i0
    have b2 := hnear' i0
    have b3 := hnear i1
    have b4 := hnear' i1
    intro h
    rcases lt_trichotomy (v i0 - v i1) 0 with hs | hs | hs
    · rw [abs_of_neg hs] at b1 b2 b3 b4
      have a1 := abs_lt.mp b1
      have a2 := abs_lt.mp b2
      have a3 := abs_lt.mp b3
      have a4 := abs_lt.mp b4
      linarith [a1.2, a2.2, a3.1, a4.1]
    · rw [hs, abs_zero] at b1
      linarith [abs_nonneg ((inner ℝ e (c i0) : ℝ) - v i0)]
    · rw [abs_of_pos hs] at b1 b2 b3 b4
      have a1 := abs_lt.mp b1
      have a2 := abs_lt.mp b2
      have a3 := abs_lt.mp b3
      have a4 := abs_lt.mp b4
      linarith [a1.1, a2.1, a3.2, a4.2]
  have hd0 : δ i0 = 0 := by
    have h1 : m i0 * δ i0 * (((inner ℝ e (c i0) : ℝ) + inner ℝ e (c' i0))
        - ((inner ℝ e (c i1) : ℝ) + inner ℝ e (c' i1))) = 0 := by
      have : m i1 * δ i1 = -(m i0 * δ i0) := by linarith
      rw [this] at hsum2
      linarith
    have := (mul_eq_zero.mp h1).resolve_right hbr
    exact (mul_eq_zero.mp this).resolve_left (hm i0).ne'
  have hd1 : δ i1 = 0 := by
    rw [hd0, mul_zero, zero_add] at hsum1
    exact (mul_eq_zero.mp hsum1).resolve_left (hm i1).ne'
  have hX : ∀ k, (inner ℝ e (c k) : ℝ) = inner ℝ e (c' k) := by
    intro k
    by_cases h0 : k = i0
    · rw [h0]; have := hd0; simp only [hδ] at this; linarith
    · by_cases h1 : k = i1
      · rw [h1]; have := hd1; simp only [hδ] at this; linarith
      · exact hl k h0 h1
  funext k
  rw [frame_expansion he (c k), frame_expansion he (c' k), hX k, hY k]

end CollinearScattering
