/-
Scaled component estimates for two solutions of the family: the transverse outcome divided by
`g` is close to `Dlin`, the longitudinal outcome divided by `g²` is close to `J0 Nlin`, in the
two-point (Lipschitz) sense.
-/
import CollinearScattering.Family

open Filter Topology Set

namespace CollinearScattering

variable {n : ℕ}

theorem forceConst_hom (g κ : ℝ) (m : Fin n → ℝ) : forceConst g κ m = g * forceConst 1 κ m := by
  unfold forceConst; ring

theorem lipK_hom (g κ : ℝ) (m : Fin n → ℝ) : lipK g κ m = g * lipK 1 κ m := by
  unfold lipK; ring

theorem lipConst_hom (g κ : ℝ) (m : Fin n → ℝ) : lipConst g κ m = g * lipConst 1 κ m := by
  unfold lipConst; ring

theorem remConst_hom (g κ R : ℝ) (m : Fin n → ℝ) :
    remConst g κ R m = g ^ 2 * remConst 1 κ R m := by
  unfold remConst
  rw [lipK_hom, forceConst_hom]
  ring

theorem cH_hom (g κ : ℝ) (m v : Fin n → ℝ) (k : Fin n) : cH g κ m v k = g ^ 3 * cH 1 κ m v k := by
  unfold cH
  rw [remConst_hom, lipK_hom, forceConst_hom]
  ring

theorem LamK_hom (g : ℝ) (m : Fin n → ℝ) (e : Pt) (x y v : Fin n → ℝ) (k : Fin n) :
    LamK g m e x y v k = g ^ 2 * LamK 1 m e x y v k := by
  unfold LamK
  rw [neg_mul, neg_mul, mul_neg, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem cH_one_nonneg {κ : ℝ} (hκ : 0 < κ) {m : Fin n → ℝ} (hm : ∀ j, 0 ≤ m j)
    (v : Fin n → ℝ) (k : Fin n) : 0 ≤ cH 1 κ m v k := by
  have hC := forceConst_nonneg (G := 1) (m := m) zero_le_one hm hκ
  have hL := lipK_nonneg (G := 1) (m := m) zero_le_one hm hκ
  have hMk := Mk_nonneg m v k
  have hrem : 0 ≤ remConst 1 κ 1 m := by unfold remConst; positivity
  unfold cH; positivity

variable {g umin : ℝ} {m v x y x' y' : Fin n → ℝ} {e : Pt} {c c' : Fin n → Pt}

/-- Transverse component, scaled by `1/g`. -/
theorem T_est (he : ‖e‖ = 1) (hg : 0 < g) (hm : ∀ j, 0 ≤ m j) (hu : 0 < umin)
    (hvmin : ∀ i l, l ≠ i → umin ≤ |v l - v i|) {ρ : ℝ} (hρ : 4 * ρ ≤ umin)
    (hy : ‖y - v‖ ≤ ρ) (hx : ‖x‖ ≤ umin / 4) (hy' : ‖y' - v‖ ≤ ρ) (hx' : ‖x'‖ ≤ umin / 4)
    (hL : 4 * lipK g (umin / 16) m ≤ 1) (hC16 : 16 * forceConst g (umin / 16) m ≤ umin / 16)
    (hβ : ‖conf e x y - conf e x' y'‖ ≤ umin / 16 / 8)
    (h : Sol g m e v umin x y c) (h' : Sol g m e v umin x' y' c') (k : Fin n) :
    |(inner ℝ (perp e) (c k - beam e v k) : ℝ) / g - (inner ℝ (perp e) (c' k - beam e v k) : ℝ) / g
        - Dlin m v (y - y') k|
      ≤ (∑ l, m l) * (48 * ρ / umin ^ 4 * ‖y - y'‖)
        + g * remConst 1 (umin / 16) 1 m * ‖conf e x y - conf e x' y'‖ := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hy
  have hr := (remainders_diff he hg.le hm hu hvmin (hy.trans (by linarith)) hx
    (hy'.trans (by linarith)) hx' hL hC16 hβ h h').1
  have hB := Bimp_two_point hm hu hvmin hy hy' hρ k
  have hff : (inner ℝ (perp e) (perp e) : ℝ) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_perp, he]; norm_num
  have hexp : ∀ (y : Fin n → ℝ) (c : Fin n → Pt), (inner ℝ (perp e) (c k - beam e v k) : ℝ)
      = g * Bimp m v y k + inner ℝ (perp e) (rT g m e v y c k) := by
    intro y c
    have e1 : c k - beam e v k = rT g m e v y c k + (g * Bimp m v y k) • perp e := by
      simp only [rT, Pi.sub_apply]; abel
    rw [e1, inner_add_right, inner_smul_right, hff]; ring
  rw [hexp y c, hexp y' c']
  have hg0 : g ≠ 0 := hg.ne'
  have e2 : (g * Bimp m v y k + inner ℝ (perp e) (rT g m e v y c k)) / g
      - (g * Bimp m v y' k + inner ℝ (perp e) (rT g m e v y' c' k)) / g - Dlin m v (y - y') k
      = (Bimp m v y k - Bimp m v y' k - Dlin m v (y - y') k)
        + (inner ℝ (perp e) (rT g m e v y c k - rT g m e v y' c' k) : ℝ) / g := by
    rw [inner_sub_right]; field_simp; ring
  rw [e2]
  refine (abs_add_le _ _).trans (add_le_add hB ?_)
  rw [abs_div, abs_of_pos hg, div_le_iff₀ hg]
  have h1 : |(inner ℝ (perp e) (rT g m e v y c k - rT g m e v y' c' k) : ℝ)|
      ≤ ‖rT g m e v y c - rT g m e v y' c'‖ := by
    have a := abs_real_inner_le_norm (perp e) (rT g m e v y c k - rT g m e v y' c' k)
    rw [norm_perp, he, one_mul] at a
    exact a.trans (norm_le_pi_norm (rT g m e v y c - rT g m e v y' c') k)
  rw [remConst_hom] at hr
  calc _ ≤ g ^ 2 * remConst 1 (umin / 16) 1 m * ‖conf e x y - conf e x' y'‖ := h1.trans hr
    _ = _ := by ring

/-- Longitudinal component, scaled by `1/g²`. -/
theorem L_est (he : ‖e‖ = 1) (hg : 0 < g) (hm : ∀ j, 0 ≤ m j) (hu : 0 < umin)
    (hvmin : ∀ i l, l ≠ i → umin ≤ |v l - v i|) {umax ρ : ℝ}
    (hvmax : ∀ i l, |v l - v i| ≤ umax) (hρ : ρ ≤ umin / 8)
    (hy : ‖y - v‖ ≤ umin / 4) (hx : ‖x‖ ≤ ρ) (hy' : ‖y' - v‖ ≤ umin / 4) (hx' : ‖x'‖ ≤ ρ)
    (hL : 4 * lipK g (umin / 16) m ≤ 1) (hC16 : 16 * forceConst g (umin / 16) m ≤ umin / 16)
    (hβ : ‖conf e x y - conf e x' y'‖ ≤ umin / 16 / 8)
    (h : Sol g m e v umin x y c) (h' : Sol g m e v umin x' y' c') (k : Fin n) :
    |((inner ℝ e (c k - beam e v k) : ℝ) - inner ℝ e (c' k - beam e v k)) / g ^ 2
        - J0 e * Nlin m v (x - x') k|
      ≤ Mk m v k * (2 * (∑ l, m l) * (twoPtC umin umax * (‖y - v‖ + ρ) * ‖x - x'‖))
        + 2 * (Mk m v k * (32 * forceConst 1 (umin / 8) m / (umin / 8) ^ 3
          + 4 * lipK 1 (umin / 8) m / (umin / 8) ^ 2) * ‖y - y'‖)
        + 2 * g * cH 1 (umin / 16) m v k * ‖conf e x y - conf e x' y'‖ := by
  have hx4 : ‖x‖ ≤ umin / 4 := hx.trans (by linarith)
  have hx4' : ‖x'‖ ≤ umin / 4 := hx'.trans (by linarith)
  have hr := (remainders_diff he hg.le hm hu hvmin hy hx4 hy' hx4' hL hC16 hβ h h').2 k
  have hA := LamK_two_point (G := 1) he hm hu hvmin hvmax hy hx hx' hρ k
  -- model Lipschitz in y at fixed x'
  have hyne : ∀ {y : Fin n → ℝ}, ‖y - v‖ ≤ umin / 4 → ∀ i l, l ≠ i → y l - y i ≠ 0 := by
    intro y hy i l hli h0
    have a := norm_le_pi_norm (y - v) l
    have b := norm_le_pi_norm (y - v) i
    rw [Real.norm_eq_abs] at a b
    have e1 : v l - v i = -((y - v) l - (y - v) i) := by
      simp only [Pi.sub_apply]; linarith
    have h1 : |v l - v i| ≤ umin / 2 := by
      rw [e1, abs_neg]; exact (abs_sub _ _).trans (by linarith)
    have := hvmin i l hli
    linarith
  have hvne : ∀ i l, l ≠ i → v l - v i ≠ 0 := fun i l hli =>
    abs_pos.mp (lt_of_lt_of_le hu (hvmin i l hli))
  have hBm := model_lipschitz (G := 1) (m := m) (v := v) (k := k)
    (b := conf e x' y) (b' := conf e x' y') (a := beam e v) (κ := umin / 8)
    zero_le_one hm (by positivity)
    (conf_free_sep_region he hu hvmin hy hx4') (conf_free_sep_region he hu hvmin hy' hx4')
    (hasDerivAt_V0c he (hyne hy) hvne) (hasDerivAt_V0c he (hyne hy') hvne)
    (tendsto_V0c_atBot he hvne) (tendsto_V0c_atBot he hvne)
    (total_model he (hyne hy) hvne k) (total_model he (hyne hy') hvne k)
  have hcy : ‖conf e x' y - conf e x' y'‖ ≤ ‖y - y'‖ := by
    have := norm_conf_sub_le he x' y x' y'
    simpa using this
  have hg0 : g ≠ 0 := hg.ne'
  have hexp : ∀ (x y : Fin n → ℝ) (c : Fin n → Pt), (inner ℝ e (c k - beam e v k) : ℝ)
      = g ^ 2 * LamK 1 m e x y v k + rL g m e v x y c k := by
    intro x y c
    unfold rL
    rw [LamK_hom g]; ring
  rw [hexp x y c, hexp x' y' c']
  have e2 : (g ^ 2 * LamK 1 m e x y v k + rL g m e v x y c k
        - (g ^ 2 * LamK 1 m e x' y' v k + rL g m e v x' y' c' k)) / g ^ 2
        - J0 e * Nlin m v (x - x') k
      = (LamK 1 m e x y v k - LamK 1 m e x' y v k - 1 ^ 2 * J0 e * Nlin m v (x - x') k)
        + (LamK 1 m e x' y v k - LamK 1 m e x' y' v k)
        + (rL g m e v x y c k - rL g m e v x' y' c' k) / g ^ 2 := by
    field_simp; ring
  rw [e2]
  have habs : ∀ a b d : ℝ, |a + b + d| ≤ |a| + |b| + |d| := fun a b d =>
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  refine (habs _ _ _).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · simpa using hA
  · refine hBm.trans ?_
    have hMk := Mk_nonneg m v k
    have hC := forceConst_nonneg (G := 1) (m := m) zero_le_one hm (by positivity : 0 < umin / 8)
    have hLk := lipK_nonneg (G := 1) (m := m) zero_le_one hm (by positivity : 0 < umin / 8)
    have : 0 ≤ Mk m v k * (32 * forceConst 1 (umin / 8) m / (umin / 8) ^ 3
        + 4 * lipK 1 (umin / 8) m / (umin / 8) ^ 2) := by positivity
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcy this) (by norm_num)
  · rw [abs_div, abs_of_pos (by positivity : 0 < g ^ 2), div_le_iff₀ (by positivity)]
    rw [cH_hom] at hr
    calc _ ≤ 2 * (g ^ 3 * cH 1 (umin / 16) m v k * ‖conf e x y - conf e x' y'‖) := hr
      _ = _ := by ring

end CollinearScattering
