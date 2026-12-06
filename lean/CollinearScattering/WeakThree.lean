/-
The weak regime with a three-piece separation profile: one pair recedes linearly, one pair
approaches linearly, and the third separation stays above a constant. This is the shape of the
flight between two binary passages.
-/
import CollinearScattering.WeakGeneral

open Filter Topology Set

namespace CollinearScattering

variable {n : ℕ} {G rc : ℝ} {m : Fin n → ℝ} {X : ℝ → PS n}

set_option maxHeartbeats 1600000 in
theorem weak_three (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hX : IsCutSolution G m rc X)
    {c1 c2 c3 A Tf F t₀ ε : ℝ} (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3) (hA : 0 < A)
    (hF : F < Tf)
    (hrc1 : rc ≤ c1 * A) (hrc2 : rc ≤ c2 * (Tf - F)) (hrc3 : rc ≤ c3)
    (hfree : ∀ τ ∈ Icc 0 F, ∀ p q, p ≠ q →
      2 * min (c1 * (A + τ)) (min (c2 * (Tf - τ)) c3)
        ≤ ‖freeLine X t₀ (t₀ + τ) q - freeLine X t₀ (t₀ + τ) p‖)
    (hε : G * (∑ j, m j) * (1 / (c1 ^ 2 * A) + 1 / (c2 ^ 2 * (Tf - F)) + F / c3 ^ 2) ≤ ε)
    (hp1 : 4 * ε ≤ c1) (hp2 : 4 * ε * F ≤ c2 * (Tf - F)) (hp3 : 4 * ε * F ≤ c3)
    {τ : ℝ} (hτ : τ ∈ Icc 0 F) :
    (∀ p q, p ≠ q → rc ≤ ‖(X (t₀ + τ)).1 q - (X (t₀ + τ)).1 p‖) ∧
    ‖(X (t₀ + τ)).2 - (X t₀).2‖ ≤ ε ∧
    ‖(X (t₀ + τ)).1 - freeLine X t₀ (t₀ + τ)‖ ≤ ε * τ := by
  have hF0 : 0 ≤ F := hτ.1.trans hτ.2
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = G * (∑ j, m j) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]; exact mul_nonneg hG (Finset.sum_nonneg fun j _ => hm j)
  rw [← hK] at hε
  have hTF : 0 < Tf - F := by linarith
  have hε0 : 0 ≤ ε := by
    refine le_trans ?_ hε
    have : 0 ≤ 1 / (c1 ^ 2 * A) + 1 / (c2 ^ 2 * (Tf - F)) + F / c3 ^ 2 := by positivity
    exact mul_nonneg hK0 this
  have key := weak_general (G := G) (m := m) (rc := rc) (X := X) (t₀ := t₀) (t₁ := t₀ + F)
    (ε := ε)
    (σ := fun t => min (c1 * (A + (t - t₀))) (min (c2 * (Tf - (t - t₀))) c3))
    (bf := fun t => K * ((c1 * (A + (t - t₀))) ^ 2)⁻¹ + K * ((c2 * (Tf - (t - t₀))) ^ 2)⁻¹
      + K * (c3 ^ 2)⁻¹)
    (Bf := fun t => K * (-(c1 ^ 2)⁻¹ * (A + (t - t₀))⁻¹ + (c2 ^ 2)⁻¹ * (Tf - (t - t₀))⁻¹
      + (c3 ^ 2)⁻¹ * (t - t₀)))
    hG hm hX (by fun_prop) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (t := t₀ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  · beta_reduce at key
    obtain ⟨k1, k2, k3⟩ := key
    rw [add_sub_cancel_left] at k1 k3
    refine ⟨fun p q hpq => ?_, k2, k3⟩
    refine le_trans ?_ (k1 p q hpq).le
    refine le_min ?_ (le_min ?_ hrc3)
    · exact hrc1.trans (mul_le_mul_of_nonneg_left (by linarith [hτ.1]) hc1.le)
    · exact hrc2.trans (mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hc2.le)
  · -- positivity of the profile
    intro t ht
    have h1 : 0 ≤ t - t₀ := by linarith [ht.1]
    have h2 : t - t₀ ≤ F := by linarith [ht.2]
    exact lt_min (by positivity) (lt_min (mul_pos hc2 (by linarith)) hc3)
  · intro t ht
    have h1 : 0 ≤ t - t₀ := by linarith [ht.1]
    have h2 : t - t₀ ≤ F := by linarith [ht.2]
    refine le_min ?_ (le_min ?_ hrc3)
    · exact hrc1.trans (mul_le_mul_of_nonneg_left (by linarith) hc1.le)
    · exact hrc2.trans (mul_le_mul_of_nonneg_left (by linarith) hc2.le)
  · intro t ht p q hpq
    have h1 : 0 ≤ t - t₀ := by linarith [ht.1]
    have h2 : t - t₀ ≤ F := by linarith [ht.2]
    have := hfree (t - t₀) ⟨h1, h2⟩ p q hpq
    rw [add_sub_cancel] at this
    exact this
  · -- the force bound dominates the inverse square of the profile
    intro t ht
    have h1 : 0 ≤ t - t₀ := by linarith [ht.1]
    have h2 : t - t₀ ≤ F := by linarith [ht.2]
    have a1 : 0 ≤ K * ((c1 * (A + (t - t₀))) ^ 2)⁻¹ := by positivity
    have a2 : 0 ≤ K * ((c2 * (Tf - (t - t₀))) ^ 2)⁻¹ := by positivity
    have a3 : 0 ≤ K * (c3 ^ 2)⁻¹ := by positivity
    rw [← hK]
    beta_reduce
    rcases min_choice (c1 * (A + (t - t₀))) (min (c2 * (Tf - (t - t₀))) c3) with h | h
    · rw [h]; linarith
    · rw [h]
      rcases min_choice (c2 * (Tf - (t - t₀))) c3 with h' | h'
      · rw [h']; linarith
      · rw [h']; linarith
  · -- the antiderivative
    intro t ht
    have h1 : 0 ≤ t - t₀ := by linarith [ht.1]
    have h2 : t - t₀ ≤ F := by linarith [ht.2]
    have hA' : A + (t - t₀) ≠ 0 := by positivity
    have hT' : Tf - (t - t₀) ≠ 0 := by linarith
    have d0 : HasDerivAt (fun s : ℝ => s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    have d1 : HasDerivAt (fun s : ℝ => A + (s - t₀)) 1 t := d0.const_add A
    have d2 : HasDerivAt (fun s : ℝ => Tf - (s - t₀)) (-1) t := d0.const_sub Tf
    have d1i := d1.inv hA'
    have d2i := d2.inv hT'
    have d := (((d1i.const_mul (-(c1 ^ 2)⁻¹)).add (d2i.const_mul ((c2 ^ 2)⁻¹))).add
      (d0.const_mul ((c3 ^ 2)⁻¹))).const_mul K
    convert d using 1
    all_goals try rfl
    field_simp
  · -- the total impulse
    intro t ht
    have h1 : 0 ≤ t - t₀ := by linarith [ht.1]
    have h2 : t - t₀ ≤ F := by linarith [ht.2]
    show K * (-(c1 ^ 2)⁻¹ * (A + (t - t₀))⁻¹ + (c2 ^ 2)⁻¹ * (Tf - (t - t₀))⁻¹
        + (c3 ^ 2)⁻¹ * (t - t₀))
      - K * (-(c1 ^ 2)⁻¹ * (A + (t₀ - t₀))⁻¹ + (c2 ^ 2)⁻¹ * (Tf - (t₀ - t₀))⁻¹
        + (c3 ^ 2)⁻¹ * (t₀ - t₀)) ≤ ε
    rw [sub_self, add_zero, sub_zero, mul_zero, add_zero, ← mul_sub]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hK0) hε
    have b1 : 0 ≤ (c1 ^ 2)⁻¹ * (A + (t - t₀))⁻¹ := by positivity
    have b2 : (c2 ^ 2)⁻¹ * (Tf - (t - t₀))⁻¹ ≤ 1 / (c2 ^ 2 * (Tf - F)) := by
      rw [one_div, mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hTF (by linarith)) (by positivity)
    have b3 : 0 ≤ (c2 ^ 2)⁻¹ * Tf⁻¹ := by
      have : 0 < Tf := by linarith
      positivity
    have b4 : (c3 ^ 2)⁻¹ * (t - t₀) ≤ F / c3 ^ 2 := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have b5 : (c1 ^ 2)⁻¹ * A⁻¹ = 1 / (c1 ^ 2 * A) := by rw [one_div, mul_inv]
    linarith
  · -- the deviation stays below the profile
    intro t ht
    have h1 : 0 ≤ t - t₀ := by linarith [ht.1]
    have h2 : t - t₀ ≤ F := by linarith [ht.2]
    have e1 : 4 * (ε * (t - t₀)) ≤ c1 * (t - t₀) := by
      have := mul_le_mul_of_nonneg_right hp1 h1
      linarith
    have e2 : 4 * (ε * (t - t₀)) ≤ 4 * ε * F := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * ε)
      linarith
    refine le_min ?_ (le_min ?_ (by linarith))
    · have : c1 * (A + (t - t₀)) = c1 * A + c1 * (t - t₀) := by ring
      have : 0 ≤ c1 * A := by positivity
      linarith
    · have : c2 * (Tf - F) ≤ c2 * (Tf - (t - t₀)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc2.le
      linarith

end CollinearScattering
