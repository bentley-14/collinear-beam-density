/-
Near the base point (`y = v`, `x = 0`) the model `LamK` is approximately linear
in the longitudinal offsets `x`, with linear part `G² J0 Nlin`.
-/
import CollinearScattering.TimingLink

open Filter Topology Set

namespace CollinearScattering

variable {n : ℕ}

theorem sig_symm (x v : Fin n → ℝ) (i l : Fin n) : sig x v l i = sig x v i l := by
  unfold sig
  rw [← neg_sub (x l) (x i), ← neg_sub (v l) (v i), neg_div_neg_eq]

theorem sig_sub (x x' v : Fin n → ℝ) (i l : Fin n) :
    sig (x - x') v i l = sig x v i l - sig x' v i l := by
  unfold sig; simp only [Pi.sub_apply]; ring

theorem abs_sig_le {x v : Fin n → ℝ} {umin : ℝ} (hu : 0 < umin) {i l : Fin n}
    (h : umin ≤ |v l - v i|) : |sig x v i l| ≤ 2 * ‖x‖ / umin := by
  unfold sig
  rw [abs_div]
  have h1 : |x l - x i| ≤ 2 * ‖x‖ := by
    have a := norm_le_pi_norm x l
    have b := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at a b
    exact (abs_sub _ _).trans (by linarith)
  have hpos : 0 < |v l - v i| := lt_of_lt_of_le hu h
  rw [div_le_div_iff₀ hpos hu]
  nlinarith [norm_nonneg x, abs_nonneg (x l - x i)]

theorem Nlin_eq (m v ζ : Fin n → ℝ) (k : Fin n) :
    Nlin m v ζ k = -∑ j, coefK m v k j *
      ((∑ l, if l = j then 0 else m l *
          ((sig ζ v j l - sig ζ v k j) * (sg (v j - v k) * sg (v l - v j))))
        - ∑ l, if l = k then 0 else m l *
          ((sig ζ v k l - sig ζ v k j) * (sg (v j - v k) * sg (v l - v k)))) := by
  unfold Nlin
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold nTerm coefK
  by_cases hjk : j = k
  · subst hjk; simp
  · by_cases hlj : l = j
    · subst hlj
      simp [hjk]
    · by_cases hlk : l = k
      · subst hlk
        have : ¬(l = j ∨ j = l ∨ l = l) ↔ False := by simp
        simp [hjk, hlj, sig_symm ζ v j l]
      · have hd : ¬(k = j ∨ j = l ∨ k = l) := by
          push_neg
          exact ⟨fun h => hjk h.symm, fun h => hlj h.symm, fun h => hlk h.symm⟩
        rw [if_neg hd, if_neg hjk, if_neg hlj, if_neg hlk]
        ring

theorem lam_lin (c P P' Q : Fin n → ℝ) (G J : ℝ) :
    (-G * ∑ j, c j * (G * P j)) - (-G * ∑ j, c j * (G * P' j)) - G ^ 2 * J * (-∑ j, c j * Q j)
      = -G * ∑ j, c j * (G * (P j - P' j - J * Q j)) := by
  have e1 : ∀ P : Fin n → ℝ, ∑ j, c j * (G * P j) = G * ∑ j, c j * P j := fun P => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have e3 : ∑ j, c j * (G * (P j - P' j - J * Q j))
      = G * ∑ j, c j * P j - G * ∑ j, c j * P' j - G * J * ∑ j, c j * Q j := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1 P, e1 P', e3]
  ring

/-- Constant in the two-point estimate. -/
noncomputable def twoPtC (umin umax : ℝ) : ℝ :=
  2 * ((32 * (2 + umax * (4 / umin)) + 8) / (umin / 4) ^ 5) * (4 / umin)

/-- **Two-point linearization of the model in the longitudinal offsets.** -/
theorem LamK_two_point {G : ℝ} {m : Fin n → ℝ} {e : Pt} (he : ‖e‖ = 1) (hm : ∀ j, 0 ≤ m j)
    {x x' y v : Fin n → ℝ} {umin umax ρ : ℝ} (hu : 0 < umin)
    (hvmin : ∀ i l, l ≠ i → umin ≤ |v l - v i|) (hvmax : ∀ i l, |v l - v i| ≤ umax)
    (hy : ‖y - v‖ ≤ umin / 4) (hx : ‖x‖ ≤ ρ) (hx' : ‖x'‖ ≤ ρ) (hρ : ρ ≤ umin / 8) (k : Fin n) :
    |LamK G m e x y v k - LamK G m e x' y v k - G ^ 2 * J0 e * Nlin m v (x - x') k|
      ≤ G ^ 2 * Mk m v k * (2 * (∑ l, m l) * (twoPtC umin umax * (‖y - v‖ + ρ) * ‖x - x'‖)) := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg x).trans hx
  have hM : 0 ≤ ∑ l, m l := Finset.sum_nonneg fun l _ => hm l
  have hκ : 0 < umin / 4 := by positivity
  have hdev : 0 ≤ ‖y - v‖ + ρ := by positivity
  have hβ0 := norm_nonneg (x - x')
  have humax : 0 ≤ umax := (abs_nonneg _).trans (hvmax k k)
  -- geometry of the pair lines
  have hYu : ∀ i l, |(y l - y i) - (v l - v i)| ≤ 2 * ‖y - v‖ := by
    intro i l
    have a := norm_le_pi_norm (y - v) l
    have b := norm_le_pi_norm (y - v) i
    rw [Real.norm_eq_abs] at a b
    have e1 : (y l - y i) - (v l - v i) = (y - v) l - (y - v) i := by
      simp only [Pi.sub_apply]; ring
    rw [e1]
    exact (abs_sub _ _).trans (by linarith)
  have hY : ∀ i l, l ≠ i → 2 * (umin / 4) ≤ |y l - y i| := by
    intro i l hli
    have h1 := hYu i l
    have h2 := hvmin i l hli
    have h3 : |v l - v i| - |y l - y i| ≤ |(y l - y i) - (v l - v i)| := by
      rw [abs_sub_comm (y l - y i)]; exact abs_sub_abs_le_abs_sub _ _
    linarith
  have hU : ∀ i l, l ≠ i → 2 * (umin / 4) ≤ |v l - v i| := fun i l hli => by
    have := hvmin i l hli; linarith
  have hσ : ∀ (z : Fin n → ℝ), ‖z‖ ≤ ρ → ∀ i l, l ≠ i → |sig z v i l| ≤ 2 * ρ / umin := by
    intro z hz i l hli
    refine (abs_sig_le hu (hvmin i l hli)).trans ?_
    exact div_le_div_of_nonneg_right (by linarith) hu.le
  have hdd : ∀ i l i' l', l ≠ i → l' ≠ i' →
      |(sig x v i l - sig x v i' l') - (sig x' v i l - sig x' v i' l')| ≤ 4 / umin * ‖x - x'‖ := by
    intro i l i' l' h1 h2
    have e1 : (sig x v i l - sig x v i' l') - (sig x' v i l - sig x' v i' l')
        = sig (x - x') v i l - sig (x - x') v i' l' := by rw [sig_sub, sig_sub]; ring
    rw [e1]
    have a := abs_sig_le (x := x - x') hu (hvmin i l h1)
    have b := abs_sig_le (x := x - x') hu (hvmin i' l' h2)
    refine (abs_sub _ _).trans ?_
    have : 2 * ‖x - x'‖ / umin + 2 * ‖x - x'‖ / umin = 4 / umin * ‖x - x'‖ := by ring
    linarith
  have hd : ∀ (z : Fin n → ℝ), ‖z‖ ≤ ρ → ∀ i l i' l', l ≠ i → l' ≠ i' →
      |sig z v i l - sig z v i' l'| ≤ 4 * ρ / umin := by
    intro z hz i l i' l' h1 h2
    refine (abs_sub _ _).trans ?_
    have a := hσ z hz i l h1
    have b := hσ z hz i' l' h2
    have : 2 * ρ / umin + 2 * ρ / umin = 4 * ρ / umin := by ring
    linarith
  have hδ : 4 * ρ / umin ≤ 1 / 2 := by
    rw [div_le_iff₀ hu]; linarith
  -- the two-point estimate for one correlation total
  have hJ : ∀ (iα lα iβ lβ i1 l1 i2 l2 : Fin n), lα ≠ iα → lβ ≠ iβ → l1 ≠ i1 → l2 ≠ i2 →
      |Jtot e (y lα - y iα) (v lα - v iα) (y lβ - y iβ) (v lβ - v iβ)
            (sig x v i1 l1 - sig x v i2 l2)
          - Jtot e (y lα - y iα) (v lα - v iα) (y lβ - y iβ) (v lβ - v iβ)
            (sig x' v i1 l1 - sig x' v i2 l2)
          - ((sig x v i1 l1 - sig x v i2 l2) - (sig x' v i1 l1 - sig x' v i2 l2))
            * (sg (v lα - v iα) * sg (v lβ - v iβ) * J0 e)|
        ≤ twoPtC umin umax * (‖y - v‖ + ρ) * ‖x - x'‖ := by
    intro iα lα iβ lβ i1 l1 i2 l2 hα hβ h1 h2
    have key := Jtot_two_point he hκ (hY iα lα hα) (hU iα lα hα) (hY iβ lβ hβ) (hU iβ lβ hβ)
      (hd x hx i1 l1 i2 l2 h1 h2) (hd x' hx' i1 l1 i2 l2 h1 h2) hδ
    refine key.trans ?_
    have a1 := hYu iα lα
    have a2 := hYu iβ lβ
    have a3 := hvmax iβ lβ
    have a4 := hdd i1 l1 i2 l2 h1 h2
    have hnum : 32 * (|(y lβ - y iβ) - (v lβ - v iβ)| + |v lβ - v iβ| * (4 * ρ / umin))
        + 4 * |(y lα - y iα) - (v lα - v iα)|
        ≤ (32 * (2 + umax * (4 / umin)) + 8) * (‖y - v‖ + ρ) := by
      have b1 : |v lβ - v iβ| * (4 * ρ / umin) ≤ umax * (4 / umin) * ρ := by
        have : |v lβ - v iβ| * (4 * ρ / umin) ≤ umax * (4 * ρ / umin) :=
          mul_le_mul_of_nonneg_right a3 (by positivity)
        calc _ ≤ umax * (4 * ρ / umin) := this
          _ = umax * (4 / umin) * ρ := by ring
      have b2 : 0 ≤ umax * (4 / umin) := by positivity
      nlinarith [norm_nonneg (y - v)]
    have hκ5 : 0 < (umin / 4) ^ 5 := by positivity
    unfold twoPtC
    calc 2 * ((32 * (|(y lβ - y iβ) - (v lβ - v iβ)| + |v lβ - v iβ| * (4 * ρ / umin))
            + 4 * |(y lα - y iα) - (v lα - v iα)|) / (umin / 4) ^ 5
          * |(sig x v i1 l1 - sig x v i2 l2) - (sig x' v i1 l1 - sig x' v i2 l2)|)
        ≤ 2 * ((32 * (2 + umax * (4 / umin)) + 8) * (‖y - v‖ + ρ) / (umin / 4) ^ 5
          * (4 / umin * ‖x - x'‖)) := by
          gcongr
      _ = _ := by ring
  -- assemble
  set B := twoPtC umin umax * (‖y - v‖ + ρ) * ‖x - x'‖ with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ twoPtC umin umax := by unfold twoPtC; positivity
    positivity
  set E1 : Fin n → Fin n → ℝ := fun j l =>
    Jtot e (y j - y k) (v j - v k) (y l - y j) (v l - v j) (sig x v j l - sig x v k j)
      - Jtot e (y j - y k) (v j - v k) (y l - y j) (v l - v j) (sig x' v j l - sig x' v k j)
      - ((sig x v j l - sig x v k j) - (sig x' v j l - sig x' v k j))
        * (sg (v j - v k) * sg (v l - v j) * J0 e) with hE1
  set E2 : Fin n → Fin n → ℝ := fun j l =>
    Jtot e (y j - y k) (v j - v k) (y l - y k) (v l - v k) (sig x v k l - sig x v k j)
      - Jtot e (y j - y k) (v j - v k) (y l - y k) (v l - v k) (sig x' v k l - sig x' v k j)
      - ((sig x v k l - sig x v k j) - (sig x' v k l - sig x' v k j))
        * (sg (v j - v k) * sg (v l - v k) * J0 e) with hE2
  have hrewrite : LamK G m e x y v k - LamK G m e x' y v k - G ^ 2 * J0 e * Nlin m v (x - x') k
      = -G * ∑ j, coefK m v k j * (G * ((∑ l, if l = j then 0 else m l * E1 j l)
          - ∑ l, if l = k then 0 else m l * E2 j l)) := by
    rw [Nlin_eq]
    unfold LamK
    rw [lam_lin]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    have hlin : ∀ (A B A' B' C D : Fin n → ℝ) (J : ℝ),
        (∑ l, A l - ∑ l, B l) - (∑ l, A' l - ∑ l, B' l) - J * (∑ l, C l - ∑ l, D l)
          = ∑ l, (A l - A' l - J * C l) - ∑ l, (B l - B' l - J * D l) := by
      intro A B A' B' C D J
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    refine (hlin _ _ _ _ _ _ _).trans ?_
    congr 1
    · refine Finset.sum_congr rfl fun l _ => ?_
      simp only [hE1, sig_sub]
      split_ifs <;> ring
    · refine Finset.sum_congr rfl fun l _ => ?_
      simp only [hE2, sig_sub]
      split_ifs <;> ring
  rw [hrewrite]
  have hE1b : ∀ j l, j ≠ k → l ≠ j → |E1 j l| ≤ B := fun j l hj hl =>
    hJ k j j l j l k j hj hl hl hj
  have hE2b : ∀ j l, j ≠ k → l ≠ k → |E2 j l| ≤ B := fun j l hj hl =>
    hJ k j k l k l k j hj hl hl hj
  have hT1 : ∀ j, j ≠ k → |∑ l, if l = j then 0 else m l * E1 j l| ≤ (∑ l, m l) * B := by
    intro j hj
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    by_cases hl : l = j
    · rw [if_pos hl, abs_zero]; exact mul_nonneg (hm l) hB0
    · rw [if_neg hl, abs_mul, abs_of_nonneg (hm l)]
      exact mul_le_mul_of_nonneg_left (hE1b j l hj hl) (hm l)
  have hT2 : ∀ j, j ≠ k → |∑ l, if l = k then 0 else m l * E2 j l| ≤ (∑ l, m l) * B := by
    intro j hj
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    by_cases hl : l = k
    · rw [if_pos hl, abs_zero]; exact mul_nonneg (hm l) hB0
    · rw [if_neg hl, abs_mul, abs_of_nonneg (hm l)]
      exact mul_le_mul_of_nonneg_left (hE2b j l hj hl) (hm l)
  have hform : -G * ∑ j, coefK m v k j * (G * ((∑ l, if l = j then 0 else m l * E1 j l)
        - ∑ l, if l = k then 0 else m l * E2 j l))
      = -(G ^ 2) * ∑ j, coefK m v k j * ((∑ l, if l = j then 0 else m l * E1 j l)
        - ∑ l, if l = k then 0 else m l * E2 j l) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hform, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg G), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg G)
  unfold Mk
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  by_cases hj : j = k
  · have : coefK m v k j = 0 := by simp [coefK, hj]
    rw [this, abs_zero, zero_mul, zero_mul]
  · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h1 := hT1 j hj
    have h2 := hT2 j hj
    refine (abs_sub _ _).trans ?_
    linarith

end CollinearScattering
