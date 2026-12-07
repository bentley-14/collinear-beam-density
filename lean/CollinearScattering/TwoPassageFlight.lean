/-
Stage 3 of the two-passage construction: the flight between the two passages, on
`[tA, tA + (T - S2)]`, and the state at its end.
-/
import CollinearScattering.TwoPassageFirst

open Filter Topology Set

namespace CollinearScattering

namespace TP

variable (D : TP)

/-- The state at the start of the second passage. -/
structure Mid (D : TP) (tB T S2 σ ηB EB EB' : ℝ) (X : ℝ → PS 3) : Prop where
  vel : ‖(X tB).2 - D.b‖ ≤ ηB
  rel : ‖relPos X D.j D.k tB - (-S2 • D.w2 + σ • D.n2)‖ ≤ EB
  far : ‖relPos X D.i D.j tB - T • D.x0‖ ≤ EB'

set_option maxHeartbeats 6400000 in
theorem flight {rc tA T Sg S2 σ ηA pe ε3 Efl : ℝ} {X : ℝ → PS 3}
    (hX : IsCutSolution D.G D.m rc X) (h : D.AtA tA T σ ηA pe X)
    (hσ : |σ| ≤ Sg) (htA : 0 < tA) (hS2 : 0 < S2) (hS2T : S2 ≤ T)
    (hηA : ηA ≤ |D.u| / 4)
    (hEfl : Efl = 2 * pe + 2 * D.wa * tA + 2 * T * ηA)
    (hE1 : Sg + Efl ≤ S2 * ‖D.w2‖ / 2) (hE2 : Sg + Efl ≤ T * |D.βj| / 2)
    (hrc1 : rc ≤ |D.u| / 16 * tA) (hrc2 : rc ≤ ‖D.w2‖ / 4 * S2) (hrc3 : rc ≤ T * |D.βj| / 4)
    (hε : D.G * D.Ms * (1 / ((|D.u| / 16) ^ 2 * tA) + 1 / ((‖D.w2‖ / 4) ^ 2 * S2)
      + (T - S2) / (T * |D.βj| / 4) ^ 2) ≤ ε3)
    (hp1 : 4 * ε3 ≤ |D.u| / 16) (hp2 : 4 * ε3 * (T - S2) ≤ ‖D.w2‖ / 4 * S2)
    (hp3 : 4 * ε3 * (T - S2) ≤ T * |D.βj| / 4) :
    (∀ t ∈ Icc tA (tA + (T - S2)), ∀ p q, p ≠ q → rc ≤ ‖(X t).1 q - (X t).1 p‖) ∧
      D.Mid (tA + (T - S2)) T S2 σ (ηA + ε3) (Efl + 2 * ε3 * T)
        (S2 * |D.u| + 2 * D.wa * tA + 2 * T * ηA + 2 * ε3 * T) X := by
  have hT0 : 0 < T := by linarith
  have hM : (0 : ℝ) < D.m D.i + D.m D.j := D.hM1
  have hu0 : 0 < |D.u| := abs_pos.mpr D.hu
  have hw20 := D.norm_w2_pos
  have hβ0 : 0 < |D.βj| := abs_pos.mpr D.βj_ne
  obtain ⟨F, hFd⟩ : ∃ F : ℝ, F = T - S2 := ⟨_, rfl⟩
  rw [← hFd] at hε hp2 hp3 ⊢
  have hF0 : 0 ≤ F := by rw [hFd]; linarith
  have hFT : F ≤ T := by rw [hFd]; linarith
  have hTF : T - F = S2 := by rw [hFd]; ring
  obtain ⟨rA, hrA⟩ : ∃ rA : Pt, rA = relPos X D.i D.j tA := ⟨_, rfl⟩
  obtain ⟨wA, hwA⟩ : ∃ wA : Pt, wA = relVel X D.i D.j tA := ⟨_, rfl⟩
  have hout := h.out
  have hrlo := h.rlo
  have hrhi := h.rhi
  rw [← hrA] at hout hrlo hrhi
  rw [← hwA] at hout
  obtain ⟨dv, hdv⟩ : ∃ dv : Fin 3 → Pt, dv = (X tA).2 - D.b := ⟨_, rfl⟩
  have hV : ∀ l, (X tA).2 l = D.b l + dv l := fun l => by rw [hdv]; simp
  have hdvn : ∀ l, ‖dv l‖ ≤ ηA := fun l => (norm_le_pi_norm dv l).trans (by rw [hdv]; exact h.vel)
  have hηA0 : 0 ≤ ηA := (norm_nonneg _).trans h.vel
  obtain ⟨Ek, hEk⟩ : ∃ Ek : Pt,
      Ek = (X tA).1 D.k - ((tA * D.c1) • D.e - T • D.w2 + σ • D.n2) := ⟨_, rfl⟩
  obtain ⟨Ec, hEc⟩ : ∃ Ec : Pt,
      Ec = (D.m D.i + D.m D.j)⁻¹ • pairPos D.m X D.i D.j tA - (tA * D.c1) • D.e := ⟨_, rfl⟩
  have hEkn : ‖Ek‖ ≤ pe := by rw [hEk]; exact h.posk
  have hEcn : ‖Ec‖ ≤ pe := by rw [hEc]; exact h.com
  have hXk : (X tA).1 D.k = (tA * D.c1) • D.e - T • D.w2 + σ • D.n2 + Ek := by rw [hEk]; abel
  have hXi : (X tA).1 D.i
      = (tA * D.c1) • D.e + Ec - ((D.m D.i + D.m D.j)⁻¹ * D.m D.j) • rA := by
    rw [pos_fst_eq (m := D.m) (X := X) (α := D.i) (β := D.j) hM.ne' tA, hEc, hrA, smul_sub,
      smul_smul]
    abel
  have hXj : (X tA).1 D.j
      = (tA * D.c1) • D.e + Ec + ((D.m D.i + D.m D.j)⁻¹ * D.m D.i) • rA := by
    rw [pos_snd_eq (m := D.m) (X := X) (α := D.i) (β := D.j) hM.ne' tA, hEc, hrA, smul_add,
      smul_smul]
    abel
  have hfi : |(D.m D.i + D.m D.j)⁻¹ * D.m D.i| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hM.le) (D.hm D.i).le), inv_mul_le_iff₀ hM]
    linarith [D.hm D.j]
  have hfj : |(D.m D.i + D.m D.j)⁻¹ * D.m D.j| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hM.le) (D.hm D.j).le), inv_mul_le_iff₀ hM]
    linarith [D.hm D.i]
  have hFL : ∀ (τ : ℝ) (l : Fin 3),
      freeLine X tA (tA + τ) l = (X tA).1 l + τ • (X tA).2 l := by
    intro τ l; unfold freeLine; simp
  have hRem : ∀ c : ℝ, |c| ≤ 1 → ∀ (l : Fin 3) (τ : ℝ), 0 ≤ τ → τ ≤ F →
      ‖Ek - Ec + c • rA + τ • (dv D.k - dv l)‖ ≤ Efl := by
    intro c hc l τ h0 h1
    have n1 : ‖c • rA‖ ≤ 2 * D.wa * tA := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |c| * ‖rA‖ ≤ 1 * ‖rA‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hrhi
    have n2 : ‖τ • (dv D.k - dv l)‖ ≤ 2 * T * ηA := by
      rw [norm_smul, Real.norm_of_nonneg h0]
      have : ‖dv D.k - dv l‖ ≤ 2 * ηA :=
        (norm_sub_le _ _).trans (by linarith [hdvn D.k, hdvn l])
      calc τ * ‖dv D.k - dv l‖ ≤ T * (2 * ηA) :=
            mul_le_mul (h1.trans hFT) this (norm_nonneg _) hT0.le
        _ = 2 * T * ηA := by ring
    have n3 : ‖Ek - Ec + c • rA + τ • (dv D.k - dv l)‖
        ≤ ‖Ek‖ + ‖Ec‖ + ‖c • rA‖ + ‖τ • (dv D.k - dv l)‖ :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
    rw [hEfl]; linarith
  have hkj : ∀ τ : ℝ, freeLine X tA (tA + τ) D.k - freeLine X tA (tA + τ) D.j
      = (-(T - τ) • D.w2 + σ • D.n2)
        + (Ek - Ec + (-((D.m D.i + D.m D.j)⁻¹ * D.m D.i)) • rA + τ • (dv D.k - dv D.j)) := by
    intro τ
    rw [hFL, hFL, hXk, hXj, hV D.k, hV D.j]
    unfold w2
    module
  have hki : ∀ τ : ℝ, freeLine X tA (tA + τ) D.k - freeLine X tA (tA + τ) D.i
      = (-T • D.w2 + τ • (D.b D.k - D.b D.i))
        + (σ • D.n2
          + (Ek - Ec + ((D.m D.i + D.m D.j)⁻¹ * D.m D.j) • rA + τ • (dv D.k - dv D.i))) := by
    intro τ
    rw [hFL, hFL, hXk, hXi, hV D.k, hV D.i]
    module
  have hji : ∀ τ : ℝ, freeLine X tA (tA + τ) D.j - freeLine X tA (tA + τ) D.i
      = rA + τ • wA := by
    intro τ
    rw [hFL, hFL, hrA, hwA]
    unfold relPos relVel
    module
  have hwx : wA - D.x0 = dv D.j - dv D.i := by
    rw [hwA, ← D.bj_sub_bi]; unfold relVel; rw [hV D.j, hV D.i]; abel
  have hwlo : |D.u| / 2 ≤ ‖wA‖ := by
    have h1 := norm_le_insert' D.x0 wA
    rw [D.norm_x0, norm_sub_rev, hwx] at h1
    have h2 : ‖dv D.j - dv D.i‖ ≤ 2 * ηA :=
      (norm_sub_le _ _).trans (by linarith [hdvn D.j, hdvn D.i])
    linarith
  have hσn : ‖σ • D.n2‖ ≤ Sg := by
    rw [norm_smul, D.norm_n2, mul_one, Real.norm_eq_abs]; exact hσ
  have hfree : ∀ τ ∈ Icc 0 F, ∀ p q, p ≠ q →
      2 * min (|D.u| / 16 * (tA + τ)) (min (‖D.w2‖ / 4 * (T - τ)) (T * |D.βj| / 4))
        ≤ ‖freeLine X tA (tA + τ) q - freeLine X tA (tA + τ) p‖ := by
    intro τ hτ
    have hsep : Sep3 (freeLine X tA (tA + τ)) (|D.u| / 8 * (tA + τ))
        (min (‖D.w2‖ / 2 * (T - τ)) (T * |D.βj| / 2)) D.i D.j D.k := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hji τ]
        have h1 := norm_add_smul_ge hout hτ.1
        have h2 : τ * (|D.u| / 2) ≤ τ * ‖wA‖ := mul_le_mul_of_nonneg_left hwlo hτ.1
        have h3 : 0 ≤ τ * |D.u| := mul_nonneg hτ.1 hu0.le
        linarith
      · refine (min_le_right _ _).trans ?_
        rw [hki τ]
        obtain ⟨Y0, hY0⟩ : ∃ Y0 : Pt, Y0 = -T • D.w2 + τ • (D.b D.k - D.b D.i) := ⟨_, rfl⟩
        obtain ⟨R, hR⟩ : ∃ R : Pt, R = σ • D.n2
            + (Ek - Ec + ((D.m D.i + D.m D.j)⁻¹ * D.m D.j) • rA + τ • (dv D.k - dv D.i)) :=
          ⟨_, rfl⟩
        rw [← hY0, ← hR]
        have hinY : (inner ℝ D.f Y0 : ℝ) = (T + τ * (D.m D.j / D.m D.i)) * D.βj := by
          rw [hY0, inner_add_right, inner_smul_right, inner_smul_right, inner_sub_right,
            D.inner_f_w2, D.inner_f_bi, D.b_k, inner_smul_right, D.inner_f_e, D.βi_eq]
          ring
        have hRn : ‖R‖ ≤ Sg + Efl := by
          rw [hR]
          exact (norm_add_le _ _).trans (add_le_add hσn (hRem _ hfj D.i τ hτ.1 hτ.2))
        have h1 := D.abs_inner_f_le (Y0 + R)
        rw [inner_add_right] at h1
        have h2 := D.abs_inner_f_le R
        have h3 : |(inner ℝ D.f Y0 : ℝ)| ≤ |(inner ℝ D.f Y0 : ℝ) + (inner ℝ D.f R : ℝ)|
            + |(inner ℝ D.f R : ℝ)| := by
          have := abs_sub ((inner ℝ D.f Y0 : ℝ) + (inner ℝ D.f R : ℝ)) (inner ℝ D.f R : ℝ)
          rw [add_sub_cancel_right] at this
          exact this
        have hq : 0 ≤ τ * (D.m D.j / D.m D.i) :=
          mul_nonneg hτ.1 (div_nonneg (D.hm D.j).le (D.hm D.i).le)
        have h4 : T * |D.βj| ≤ |(inner ℝ D.f Y0 : ℝ)| := by
          rw [hinY, abs_mul,
            abs_of_nonneg (show (0 : ℝ) ≤ T + τ * (D.m D.j / D.m D.i) by linarith)]
          exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        linarith
      · refine (min_le_left _ _).trans ?_
        rw [hkj τ]
        obtain ⟨R, hR⟩ : ∃ R : Pt, R = Ek - Ec
            + (-((D.m D.i + D.m D.j)⁻¹ * D.m D.i)) • rA + τ • (dv D.k - dv D.j) := ⟨_, rfl⟩
        rw [← hR]
        have hRn : ‖R‖ ≤ Efl := by
          rw [hR]; exact hRem _ (by rw [abs_neg]; exact hfi) D.j τ hτ.1 hτ.2
        have hTτ : S2 ≤ T - τ := by linarith [hτ.2]
        have h1 : ‖-(T - τ) • D.w2‖ = (T - τ) * ‖D.w2‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (show (0 : ℝ) ≤ T - τ by linarith)]
        have h2 : ‖-(T - τ) • D.w2‖ ≤ ‖-(T - τ) • D.w2 + σ • D.n2 + R‖ + ‖σ • D.n2‖ + ‖R‖ := by
          have a1 := norm_le_insert' (-(T - τ) • D.w2) (-(T - τ) • D.w2 + σ • D.n2 + R)
          have e : -(T - τ) • D.w2 - (-(T - τ) • D.w2 + σ • D.n2 + R)
              = -(σ • D.n2 + R) := by abel
          rw [e, norm_neg] at a1
          have a2 := norm_add_le (σ • D.n2) R
          linarith
        have h3 : S2 * ‖D.w2‖ ≤ (T - τ) * ‖D.w2‖ := mul_le_mul_of_nonneg_right hTτ hw20.le
        linarith
    refine hsep.all D.hij D.hjk D.hik ?_ ?_ 
    · have := min_le_left (|D.u| / 16 * (tA + τ)) (min (‖D.w2‖ / 4 * (T - τ)) (T * |D.βj| / 4))
      linarith
    · have a1 := min_le_right (|D.u| / 16 * (tA + τ))
        (min (‖D.w2‖ / 4 * (T - τ)) (T * |D.βj| / 4))
      have a2 := min_le_left (‖D.w2‖ / 4 * (T - τ)) (T * |D.βj| / 4)
      have a3 := min_le_right (‖D.w2‖ / 4 * (T - τ)) (T * |D.βj| / 4)
      refine le_min ?_ ?_ <;> linarith
  have hε0 : 0 ≤ ε3 := by
    refine le_trans ?_ hε
    have := D.Ms_pos
    have := D.hG
    positivity
  have W3 : ∀ τ ∈ Icc 0 F,
      (∀ p q, p ≠ q → rc ≤ ‖(X (tA + τ)).1 q - (X (tA + τ)).1 p‖) ∧
      ‖(X (tA + τ)).2 - (X tA).2‖ ≤ ε3 ∧
      ‖(X (tA + τ)).1 - freeLine X tA (tA + τ)‖ ≤ ε3 * τ := fun τ hτ =>
    weak_three (G := D.G) (m := D.m) (rc := rc) (X := X) D.hG.le (fun l => (D.hm l).le) hX
      (c1 := |D.u| / 16) (c2 := ‖D.w2‖ / 4) (c3 := T * |D.βj| / 4) (A := tA) (Tf := T) (F := F)
      (t₀ := tA) (ε := ε3) (by positivity) (by positivity) (by positivity) htA (by linarith)
      hrc1 (by rw [hTF]; exact hrc2) hrc3 hfree (by rw [hTF]; exact hε) hp1
      (by rw [hTF]; exact hp2) hp3 hτ
  refine ⟨?_, ?_⟩
  · intro t ht p q hpq
    have := (W3 (t - tA) ⟨by linarith [ht.1], by linarith [ht.2]⟩).1 p q hpq
    rw [add_sub_cancel] at this
    exact this
  · obtain ⟨-, w2', w3'⟩ := W3 F ⟨hF0, le_rfl⟩
    have hdev : ∀ l, ‖(X (tA + F)).1 l - freeLine X tA (tA + F) l‖ ≤ ε3 * T := fun l =>
      ((norm_le_pi_norm ((X (tA + F)).1 - freeLine X tA (tA + F)) l).trans w3').trans
        (mul_le_mul_of_nonneg_left hFT hε0)
    refine ⟨?_, ?_, ?_⟩
    · have := norm_sub_le_norm_sub_add_norm_sub (X (tA + F)).2 (X tA).2 D.b
      linarith [h.vel]
    · have e : relPos X D.j D.k (tA + F) - (-S2 • D.w2 + σ • D.n2)
          = (Ek - Ec + (-((D.m D.i + D.m D.j)⁻¹ * D.m D.i)) • rA + F • (dv D.k - dv D.j))
            + (((X (tA + F)).1 D.k - freeLine X tA (tA + F) D.k)
              - ((X (tA + F)).1 D.j - freeLine X tA (tA + F) D.j)) := by
        have e0 : relPos X D.j D.k (tA + F)
            = (freeLine X tA (tA + F) D.k - freeLine X tA (tA + F) D.j)
              + (((X (tA + F)).1 D.k - freeLine X tA (tA + F) D.k)
                - ((X (tA + F)).1 D.j - freeLine X tA (tA + F) D.j)) := by
          unfold relPos; abel
        rw [e0, hkj F, hTF]; abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have h1 := hRem _ (by rw [abs_neg]; exact hfi) D.j F hF0 le_rfl
      have h2 := norm_sub_le ((X (tA + F)).1 D.k - freeLine X tA (tA + F) D.k)
        ((X (tA + F)).1 D.j - freeLine X tA (tA + F) D.j)
      linarith [hdev D.k, hdev D.j]
    · have e : relPos X D.i D.j (tA + F) - T • D.x0
          = rA + F • (wA - D.x0) - S2 • D.x0
            + (((X (tA + F)).1 D.j - freeLine X tA (tA + F) D.j)
              - ((X (tA + F)).1 D.i - freeLine X tA (tA + F) D.i)) := by
        have e0 : relPos X D.i D.j (tA + F)
            = (freeLine X tA (tA + F) D.j - freeLine X tA (tA + F) D.i)
              + (((X (tA + F)).1 D.j - freeLine X tA (tA + F) D.j)
                - ((X (tA + F)).1 D.i - freeLine X tA (tA + F) D.i)) := by
          unfold relPos; abel
        have e1 : T • D.x0 = F • D.x0 + S2 • D.x0 := by rw [← add_smul, hFd]; congr 1; ring
        rw [e0, hji F, e1, smul_sub]; abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖rA + F • (wA - D.x0) - S2 • D.x0‖
          ≤ ‖rA‖ + ‖F • (wA - D.x0)‖ + ‖S2 • D.x0‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have h2 : ‖F • (wA - D.x0)‖ ≤ 2 * T * ηA := by
        rw [norm_smul, Real.norm_of_nonneg hF0, hwx]
        have : ‖dv D.j - dv D.i‖ ≤ 2 * ηA :=
          (norm_sub_le _ _).trans (by linarith [hdvn D.j, hdvn D.i])
        calc F * ‖dv D.j - dv D.i‖ ≤ T * (2 * ηA) := mul_le_mul hFT this (norm_nonneg _) hT0.le
          _ = 2 * T * ηA := by ring
      have h3 : ‖S2 • D.x0‖ = S2 * |D.u| := by
        rw [norm_smul, Real.norm_of_nonneg hS2.le, D.norm_x0]
      have h4 := norm_sub_le ((X (tA + F)).1 D.j - freeLine X tA (tA + F) D.j)
        ((X (tA + F)).1 D.i - freeLine X tA (tA + F) D.i)
      linarith [hdev D.j, hdev D.i]

end TP

end CollinearScattering
