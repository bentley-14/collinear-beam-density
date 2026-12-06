/-
Stages 3 to 5 of the two-passage construction for all large `N`.
-/
import CollinearScattering.Scales

open Filter Topology Set

namespace CollinearScattering

namespace TP

variable (D : TP)

set_option maxHeartbeats 6400000 in
/-- Stage 3 for all large `N`. -/
theorem ev_flight : ∀ᶠ N : ℝ in atTop, ∀ (σ : ℝ) (X : ℝ → PS 3), |σ| ≤ N ^ 6 →
    IsCutSolution D.G D.m D.rc X →
    D.AtA (D.cA * N ^ 4) (N ^ 8) σ (D.KA * (N ^ 3)⁻¹) D.Kpe X →
    (∀ t ∈ Icc (D.cA * N ^ 4) (D.cA * N ^ 4 + (N ^ 8 - N ^ 7)), ∀ p q, p ≠ q →
      D.rc ≤ ‖(X t).1 q - (X t).1 p‖) ∧
      D.Mid (D.cA * N ^ 4 + (N ^ 8 - N ^ 7)) (N ^ 8) (N ^ 7) σ (D.KB * (N ^ 3)⁻¹)
        (D.KEB * N ^ 5) (D.KEB' * N ^ 7) X := by
  have hu0 : 0 < |D.u| := abs_pos.mpr D.hu
  have hβ0 : 0 < |D.βj| := abs_pos.mpr D.βj_ne
  have hw0 := D.norm_w2_pos
  have hcA := D.cA_pos
  have hu2 : 0 < D.u ^ 2 := by rw [← sq_abs]; positivity
  have hβ2 : 0 < D.βj ^ 2 := by rw [← sq_abs]; positivity
  have hKA := D.KA_pos
  have hKpe := D.Kpe_pos
  have hK3 := D.K3_pos
  have hwa : 0 < D.wa := by linarith [D.wa_ge]
  have hG := D.hG
  have hMs := D.Ms_pos
  filter_upwards [eventually_ge_atTop 1, ev_lin D.KA (d := |D.u| / 4) (by positivity),
    ev_lin 1 (d := ‖D.w2‖ / 8) (by positivity), ev_lin (2 * D.Kpe) (d := ‖D.w2‖ / 8) (by positivity),
    ev_lin (2 * D.wa * D.cA) (d := ‖D.w2‖ / 8) (by positivity),
    ev_lin (2 * D.KA) (d := ‖D.w2‖ / 8) (by positivity),
    ev_lin 1 (d := |D.βj| / 8) (by positivity), ev_lin (2 * D.Kpe) (d := |D.βj| / 8) (by positivity),
    ev_lin (2 * D.wa * D.cA) (d := |D.βj| / 8) (by positivity),
    ev_lin (2 * D.KA) (d := |D.βj| / 8) (by positivity),
    ev_lin D.rc (d := |D.u| / 16 * D.cA) (by positivity),
    ev_lin D.rc (d := ‖D.w2‖ / 4) (by positivity), ev_lin D.rc (d := |D.βj| / 4) (by positivity),
    ev_lin (4 * D.K3) (d := |D.u| / 16) (by positivity),
    ev_lin (4 * D.K3) (d := ‖D.w2‖ / 4) (by positivity),
    ev_lin (4 * D.K3) (d := |D.βj| / 4) (by positivity)] with N hN f1 f2 f3 f4 f5 f6 f7 f8 f9
      f10 f11 f12 f13 f14 f15
  intro σ X hσ hX hA
  have hN0 : 0 < N := by linarith
  have h1N4 : 1 ≤ N ^ 4 := one_le_pow₀ hN
  have h78 : N ^ 7 ≤ N ^ 8 := pow_le_pow_right₀ hN (by norm_num)
  have eT : N ^ 8 * (N ^ 3)⁻¹ = N ^ 5 := pow_mul_inv hN0 5 3
  have eE : 2 * N ^ 8 * (D.KA * (N ^ 3)⁻¹) = 2 * D.KA * N ^ 5 := by rw [← eT]; ring
  obtain ⟨ε3, hε3d⟩ : ∃ ε3 : ℝ, ε3 = D.G * D.Ms * (1 / ((|D.u| / 16) ^ 2 * (D.cA * N ^ 4))
      + 1 / ((‖D.w2‖ / 4) ^ 2 * N ^ 7) + (N ^ 8 - N ^ 7) / (N ^ 8 * |D.βj| / 4) ^ 2) := ⟨_, rfl⟩
  have hε30 : 0 ≤ ε3 := by
    rw [hε3d]
    have : 0 ≤ (N ^ 8 - N ^ 7) / (N ^ 8 * |D.βj| / 4) ^ 2 :=
      div_nonneg (by linarith) (sq_nonneg _)
    have : 0 ≤ 1 / ((|D.u| / 16) ^ 2 * (D.cA * N ^ 4)) := by positivity
    have : 0 ≤ 1 / ((‖D.w2‖ / 4) ^ 2 * N ^ 7) := by positivity
    positivity
  have hε3 : ε3 ≤ D.K3 * (N ^ 4)⁻¹ := by
    have t1 : 1 / ((|D.u| / 16) ^ 2 * (D.cA * N ^ 4)) = 256 / (D.u ^ 2 * D.cA) * (N ^ 4)⁻¹ := by
      have : (|D.u| / 16) ^ 2 = D.u ^ 2 / 256 := by rw [div_pow, sq_abs]; norm_num
      rw [this]; field_simp
    have t2 : 1 / ((‖D.w2‖ / 4) ^ 2 * N ^ 7) ≤ 16 / ‖D.w2‖ ^ 2 * (N ^ 4)⁻¹ := by
      have e : 1 / ((‖D.w2‖ / 4) ^ 2 * N ^ 7) = 16 / ‖D.w2‖ ^ 2 * (N ^ 7)⁻¹ := by
        field_simp; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (inv_pow_anti hN (by norm_num)) (by positivity)
    have t3 : (N ^ 8 - N ^ 7) / (N ^ 8 * |D.βj| / 4) ^ 2 ≤ 16 / D.βj ^ 2 * (N ^ 4)⁻¹ := by
      have e0 : (N ^ 8 * |D.βj| / 4) ^ 2 = N ^ 16 * D.βj ^ 2 / 16 := by
        rw [div_pow, mul_pow, sq_abs]; ring
      rw [e0]
      have a1 : (N ^ 8 - N ^ 7) / (N ^ 16 * D.βj ^ 2 / 16) ≤ N ^ 8 / (N ^ 16 * D.βj ^ 2 / 16) :=
        div_le_div_of_nonneg_right (by linarith [pow_pos hN0 7]) (by positivity)
      have e : N ^ 8 / (N ^ 16 * D.βj ^ 2 / 16) = 16 / D.βj ^ 2 * (N ^ 8)⁻¹ := by
        field_simp
      have a2 : 16 / D.βj ^ 2 * (N ^ 8)⁻¹ ≤ 16 / D.βj ^ 2 * (N ^ 4)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_pow_anti hN (by norm_num)) (by positivity)
      linarith
    rw [hε3d, t1]
    have e : D.K3 * (N ^ 4)⁻¹ = D.G * D.Ms * (256 / (D.u ^ 2 * D.cA) * (N ^ 4)⁻¹
        + 16 / ‖D.w2‖ ^ 2 * (N ^ 4)⁻¹ + 16 / D.βj ^ 2 * (N ^ 4)⁻¹) := by unfold K3; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e84 : N ^ 8 * (N ^ 4)⁻¹ = N ^ 4 := pow_mul_inv hN0 4 4
  have hε3T : ε3 * N ^ 8 ≤ D.K3 * N ^ 4 := by
    have := mul_le_mul_of_nonneg_right hε3 (pow_pos hN0 8).le
    have e : D.K3 * (N ^ 4)⁻¹ * N ^ 8 = D.K3 * N ^ 4 := by
      calc D.K3 * (N ^ 4)⁻¹ * N ^ 8 = D.K3 * (N ^ 8 * (N ^ 4)⁻¹) := by ring
        _ = D.K3 * N ^ 4 := by rw [e84]
    linarith
  have hF8 : ε3 * (N ^ 8 - N ^ 7) ≤ ε3 * N ^ 8 :=
    mul_le_mul_of_nonneg_left (by linarith [pow_pos hN0 7]) hε30
  have key := D.flight (rc := D.rc) (tA := D.cA * N ^ 4) (T := N ^ 8) (Sg := N ^ 6)
    (S2 := N ^ 7) (σ := σ) (ηA := D.KA * (N ^ 3)⁻¹) (pe := D.Kpe) (ε3 := ε3)
    (Efl := 2 * D.Kpe + 2 * D.wa * (D.cA * N ^ 4) + 2 * N ^ 8 * (D.KA * (N ^ 3)⁻¹)) hX hA hσ
    (by positivity) (by positivity) h78
    (inv_dom hN (by positivity) (by norm_num) f1) rfl ?_ ?_ ?_ ?_ ?_ (le_of_eq hε3d.symm)
    ?_ ?_ ?_
  · obtain ⟨ksep, kM⟩ := key
    refine ⟨ksep, kM.mono D ?_ ?_ ?_⟩
    · have a1 : D.K3 * (N ^ 4)⁻¹ ≤ D.K3 * (N ^ 3)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_pow_anti hN (by norm_num)) hK3.le
      unfold KB; linarith
    · rw [eE]
      have a1 : D.K3 * N ^ 4 ≤ D.K3 * N ^ 5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN (by norm_num)) hK3.le
      have a2 : 2 * D.Kpe ≤ 2 * D.Kpe * N ^ 5 :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ hN)
      have a3 : 2 * D.wa * D.cA * N ^ 4 ≤ 2 * D.wa * D.cA * N ^ 5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN (by norm_num)) (by positivity)
      unfold KEB KE
      linarith
    · rw [eE]
      have a1 : D.K3 * N ^ 4 ≤ D.K3 * N ^ 7 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN (by norm_num)) hK3.le
      have a2 : 2 * D.KA * N ^ 5 ≤ 2 * D.KA * N ^ 7 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN (by norm_num)) (by positivity)
      have a3 : 2 * D.wa * D.cA * N ^ 4 ≤ 2 * D.wa * D.cA * N ^ 7 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN (by norm_num)) (by positivity)
      unfold KEB'
      linarith
  · -- hE1
    rw [eE]
    have a1 := pow_dom (a := 6) (b := 7) hN (by positivity : (0 : ℝ) ≤ ‖D.w2‖ / 8)
      (by norm_num) f2
    have a2 := le_pow_dom (b := 7) hN (by positivity : (0 : ℝ) ≤ ‖D.w2‖ / 8) (by norm_num) f3
    have a3 := pow_dom (a := 4) (b := 7) hN (by positivity : (0 : ℝ) ≤ ‖D.w2‖ / 8)
      (by norm_num) f4
    have a4 := pow_dom (a := 5) (b := 7) hN (by positivity : (0 : ℝ) ≤ ‖D.w2‖ / 8)
      (by norm_num) f5
    linarith
  · -- hE2
    rw [eE]
    have a1 := pow_dom (a := 6) (b := 8) hN (by positivity : (0 : ℝ) ≤ |D.βj| / 8)
      (by norm_num) f6
    have a2 := le_pow_dom (b := 8) hN (by positivity : (0 : ℝ) ≤ |D.βj| / 8) (by norm_num) f7
    have a3 := pow_dom (a := 4) (b := 8) hN (by positivity : (0 : ℝ) ≤ |D.βj| / 8)
      (by norm_num) f8
    have a4 := pow_dom (a := 5) (b := 8) hN (by positivity : (0 : ℝ) ≤ |D.βj| / 8)
      (by norm_num) f9
    linarith
  · -- hrc1
    have := le_pow_dom (b := 4) hN (by positivity : (0 : ℝ) ≤ |D.u| / 16 * D.cA)
      (by norm_num) f10
    linarith
  · -- hrc2
    exact le_pow_dom hN (by positivity) (by norm_num) f11
  · -- hrc3
    have := le_pow_dom (b := 8) hN (by positivity : (0 : ℝ) ≤ |D.βj| / 4) (by norm_num) f12
    linarith
  · -- hp1
    have := inv_dom (b := 4) hN (by positivity : (0 : ℝ) ≤ |D.u| / 16) (by norm_num) f13
    linarith
  · -- hp2
    have := pow_dom (a := 4) (b := 7) hN (by positivity : (0 : ℝ) ≤ ‖D.w2‖ / 4)
      (by norm_num) f14
    linarith
  · -- hp3
    have := pow_dom (a := 4) (b := 8) hN (by positivity : (0 : ℝ) ≤ |D.βj| / 4)
      (by norm_num) f15
    linarith

/-- The angular momentum of the second pair covers the target value for large `N`. -/
theorem ev_ang : ∀ᶠ N : ℝ in atTop, ∀ (σ : ℝ) (X : ℝ → PS 3) (tB : ℝ), |σ| ≤ N ^ 6 →
    D.Mid tB (N ^ 8) (N ^ 7) σ (D.KB * (N ^ 3)⁻¹) (D.KEB * N ^ 5) (D.KEB' * N ^ 7) X →
    |kAng (relPos X D.j D.k tB) (relVel X D.j D.k tB) + σ * ‖D.w2‖| + |D.L2|
      ≤ N ^ 6 * ‖D.w2‖ := by
  have hw0 := D.norm_w2_pos
  filter_upwards [eventually_ge_atTop 1, ev_lin 1 (d := ‖D.w2‖ / 4) (by positivity),
    ev_lin D.KEB (d := ‖D.w2‖ / 4) (by positivity),
    ev_lin (D.KEB * ‖D.w2‖) (d := ‖D.w2‖ / 3) (by positivity),
    ev_lin (4 * ‖D.w2‖ * D.KB) (d := ‖D.w2‖ / 3) (by positivity),
    ev_lin |D.L2| (d := ‖D.w2‖ / 3) (by positivity)] with N hN g1 g2 g3 g4 g5
  intro σ X tB hσ hM
  have hN0 : 0 < N := by linarith
  have hE : N ^ 6 + D.KEB * N ^ 5 ≤ N ^ 7 * ‖D.w2‖ / 2 := by
    have a1 := pow_dom (a := 6) (b := 7) hN (by positivity : (0 : ℝ) ≤ ‖D.w2‖ / 4)
      (by norm_num) g1
    have a2 := pow_dom (a := 5) (b := 7) hN (by positivity : (0 : ℝ) ≤ ‖D.w2‖ / 4)
      (by norm_num) g2
    linarith
  have h := hM.ang D hσ (by positivity) hE
  have e73 : N ^ 7 * (N ^ 3)⁻¹ = N ^ 4 := pow_mul_inv hN0 4 3
  have e : 2 * N ^ 7 * ‖D.w2‖ * (2 * (D.KB * (N ^ 3)⁻¹)) = 4 * ‖D.w2‖ * D.KB * N ^ 4 := by
    rw [← e73]; ring
  rw [e] at h
  have a1 := pow_dom (a := 5) (b := 6) hN (by positivity : (0 : ℝ) ≤ ‖D.w2‖ / 3)
    (by norm_num) g3
  have a2 := pow_dom (a := 4) (b := 6) hN (by positivity : (0 : ℝ) ≤ ‖D.w2‖ / 3)
    (by norm_num) g4
  have a3 := le_pow_dom (b := 6) hN (by positivity : (0 : ℝ) ≤ ‖D.w2‖ / 3) (by norm_num) g5
  linarith

set_option maxHeartbeats 6400000 in
/-- Stage 4 for all large `N`. -/
theorem ev_stageB : ∀ᶠ N : ℝ in atTop, ∀ (σ : ℝ) (X : ℝ → PS 3) (tB : ℝ), |σ| ≤ N ^ 6 →
    IsCutSolution D.G D.m D.rc X →
    D.Mid tB (N ^ 8) (N ^ 7) σ (D.KB * (N ^ 3)⁻¹) (D.KEB * N ^ 5) (D.KEB' * N ^ 7) X →
    kAng (relPos X D.j D.k tB) (relVel X D.j D.k tB) = D.L2 →
    (∀ t ∈ Icc tB (tB + 16 * N ^ 7), ∀ p q, p ≠ q → D.rc ≤ ‖(X t).1 q - (X t).1 p‖) ∧
      D.AtC (tB + 16 * N ^ 7) (N ^ 8) (N ^ 7) (D.KC * (N ^ 1)⁻¹) (D.KEC * N ^ 7) X := by
  have hu0 : 0 < |D.u| := abs_pos.mpr D.hu
  have hw0 := D.norm_w2_pos
  have hL0 : 0 < |D.L2| := abs_pos.mpr D.L2_ne
  have hu2 : 0 < D.u ^ 2 := by rw [← sq_abs]; positivity
  have hKB := D.KB_pos
  have hwb : 0 < D.wb := by linarith [D.wb_ge]
  have hK2 := D.K2_nonneg
  have hb0 : 0 ≤ ‖D.b‖ := norm_nonneg _
  filter_upwards [eventually_ge_atTop 1, ev_lin 1 (d := ‖D.w2‖ / 4) (by positivity),
    ev_lin 1 (d := ‖D.w2‖ ^ 2 / 64) (by positivity), ev_lin 1 (d := |D.L2| / 4) (by positivity),
    ev_lin (2 * D.KB) one_pos, ev_lin (8 * D.KB) hw0,
    ev_lin D.KEB (d := ‖D.w2‖ / 4) (by positivity),
    ev_lin (D.ρb + 1) (d := ‖D.w2‖ / 2) (by positivity),
    ev_lin D.μ2 (d := ‖D.w2‖ / 2) (by positivity), ev_lin D.rc (d := |D.u| / 4) (by positivity),
    ev_lin (4 * D.G * D.Ms * D.wb ^ 2 * 256) (d := D.u ^ 2 / 16) (by positivity),
    ev_lin 2 (d := |D.u| / 8) (by positivity), ev_lin (32 * D.wb) (d := |D.u| / 8) (by positivity),
    ev_lin (D.KEB' + 2 * ‖D.w2‖ + 32 * (‖D.b‖ + D.KB)) (d := |D.u| / 2) (by positivity)]
    with N hN k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13
  intro σ X tB hσ hX hM hang
  have hN0 : 0 < N := by linarith
  have hi3 : (N ^ 3)⁻¹ ≤ 1 := inv_pow_le_one hN 3
  have hi31 : (N ^ 3)⁻¹ ≤ (N ^ 1)⁻¹ := inv_pow_anti hN (by norm_num)
  have hi1 : (N ^ 1)⁻¹ ≤ 1 := inv_pow_le_one hN 1
  have hi30 : 0 < (N ^ 3)⁻¹ := by positivity
  have hN7 : 1 ≤ N ^ 7 := one_le_pow₀ hN
  have hpredL : D.KEB' * N ^ 7 + 2 * N ^ 7 * ‖D.w2‖ + 32 * N ^ 7 * (‖D.b‖ + D.KB * (N ^ 3)⁻¹)
      ≤ (D.KEB' + 2 * ‖D.w2‖ + 32 * (‖D.b‖ + D.KB)) * N ^ 7 := by
    have a1 : D.KB * (N ^ 3)⁻¹ ≤ D.KB := by
      have := mul_le_mul_of_nonneg_left hi3 hKB.le; linarith
    have a2 : 32 * N ^ 7 * (‖D.b‖ + D.KB * (N ^ 3)⁻¹) ≤ 32 * N ^ 7 * (‖D.b‖ + D.KB) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have key := D.stageB (rc := D.rc) (tB := tB) (T := N ^ 8) (Sg := N ^ 6) (S2 := N ^ 7)
    (σ := σ) (ηB := D.KB * (N ^ 3)⁻¹) (EB := D.KEB * N ^ 5) (EB' := D.KEB' * N ^ 7)
    (η2 := (N ^ 1)⁻¹) (ηC := D.KB * (N ^ 3)⁻¹ + (1 + D.K2) * (N ^ 1)⁻¹)
    (EC := D.KEB' * N ^ 7 + 2 * N ^ 7 * ‖D.w2‖ + 32 * N ^ 7 * (‖D.b‖ + D.KB * (N ^ 3)⁻¹)
      + 2 * (N ^ 1)⁻¹ + 32 * D.wb * N ^ 7) hX hM hσ hN7 (by positivity) hang (min_le_right _ _)
    (by positivity) hi1
    (by have := inv_dom (b := 1) hN (by positivity) (by norm_num) k1; rwa [one_mul] at this)
    (by have := inv_dom (b := 1) hN (by positivity) (by norm_num) k2; rwa [one_mul] at this)
    (by have := inv_dom (b := 1) hN (by positivity) (by norm_num) k3; rwa [one_mul] at this)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl
  · obtain ⟨ksep, kC⟩ := key
    refine ⟨ksep, kC.mono D ?_ ?_⟩
    · have a1 : D.KB * (N ^ 3)⁻¹ ≤ D.KB * (N ^ 1)⁻¹ := mul_le_mul_of_nonneg_left hi31 hKB.le
      unfold KC
      have e : (D.KB + 1 + D.K2) * (N ^ 1)⁻¹ = D.KB * (N ^ 1)⁻¹ + (1 + D.K2) * (N ^ 1)⁻¹ := by
        ring
      rw [e]; linarith
    · have a1 : 2 * (N ^ 1)⁻¹ ≤ 2 * N ^ 7 := by linarith
      unfold KEC
      linarith
  · -- hw
    have := inv_inv_dom (a := 1) (b := 3) hN zero_le_one (by norm_num) k4
    linarith
  · -- hηB
    have := inv_dom (b := 3) hN hw0.le (by norm_num) k5
    linarith
  · -- hE
    have a1 := pow_dom (a := 6) (b := 7) hN (by positivity : (0 : ℝ) ≤ ‖D.w2‖ / 4)
      (by norm_num) k1
    have a2 := pow_dom (a := 5) (b := 7) hN (by positivity : (0 : ℝ) ≤ ‖D.w2‖ / 4)
      (by norm_num) k6
    linarith
  · -- hρ
    have := le_pow_dom (b := 7) hN (by positivity : (0 : ℝ) ≤ ‖D.w2‖ / 2) (by norm_num) k7
    linarith
  · -- hμρ
    have e : (N ^ 1)⁻¹ * (N ^ 7 * ‖D.w2‖ / 2) = ‖D.w2‖ / 2 * N ^ 6 := by
      have := pow_mul_inv hN0 6 1
      rw [← this]; ring
    rw [e]
    exact le_pow_dom hN (by positivity) (by norm_num) k8
  · -- hrcD
    have := le_pow_dom (b := 8) hN (by positivity : (0 : ℝ) ≤ |D.u| / 4) (by norm_num) k9
    linarith
  · -- hdrift
    have ea : 4 * D.G * D.Ms * D.wb ^ 2 * (16 * N ^ 7) ^ 2
        = 4 * D.G * D.Ms * D.wb ^ 2 * 256 * N ^ 14 := by ring
    have eb : (N ^ 1)⁻¹ * (N ^ 8 * |D.u| / 4) ^ 2 = D.u ^ 2 / 16 * N ^ 15 := by
      have h1 : (N ^ 8 * |D.u| / 4) ^ 2 = N ^ 16 * D.u ^ 2 / 16 := by
        rw [div_pow, mul_pow, sq_abs]; ring
      have h2 := pow_mul_inv hN0 15 1
      rw [h1, ← h2]; ring
    rw [ea, eb]
    exact pow_dom hN (by positivity) (by norm_num) k10
  · -- hDh
    have a1 := le_pow_dom (b := 8) hN (by positivity : (0 : ℝ) ≤ |D.u| / 8) (by norm_num) k11
    have a2 := pow_dom (a := 7) (b := 8) hN (by positivity : (0 : ℝ) ≤ |D.u| / 8)
      (by norm_num) k12
    linarith
  · -- hpred
    have := pow_dom (a := 7) (b := 8) hN (by positivity : (0 : ℝ) ≤ |D.u| / 2) (by norm_num) k13
    linarith

/-- Stage 5 for all large `N`. -/
theorem ev_final (hgood : D.Good) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ (X : ℝ → PS 3) (tC : ℝ),
    IsCutSolution D.G D.m D.rc X →
    D.AtC tC (N ^ 8) (N ^ 7) (D.KC * (N ^ 1)⁻¹) (D.KEC * N ^ 7) X →
    (∀ t, tC ≤ t → ∀ p q, p ≠ q → D.rc ≤ ‖(X t).1 q - (X t).1 p‖) ∧
    ∃ c : Fin 3 → Pt, Tendsto (fun t => (X t).2) atTop (𝓝 c) ∧ ‖c - D.cs‖ ≤ ε := by
  have hw0 := D.norm_w2_pos
  have hgm := D.gm_pos hgood
  have hκ6 := D.κ6_pos hgood
  filter_upwards [eventually_ge_atTop 1, ev_lin (4 * D.KC) hw0, ev_lin (4 * D.KC) hgm,
    ev_lin D.KEC (d := D.gm / 2) (by positivity), ev_lin (4 * D.Fc6) hκ6,
    ev_lin D.rc (d := D.κ6 / 2) (by positivity), ev_lin D.KC (d := ε / 2) (by positivity),
    ev_lin D.Fc6 (d := ε / 2) (by positivity)] with N hN m1 m2 m3 m4 m5 m6 m7
  intro X tC hX hC
  have hN0 : 0 < N := by linarith
  have key := D.final (rc := D.rc) (tC := tC) (T := N ^ 8) (S2 := N ^ 7)
    (ηC := D.KC * (N ^ 1)⁻¹) (EC := D.KEC * N ^ 7) hgood hX hC D.rc_pos (one_le_pow₀ hN)
    (pow_le_pow_right₀ hN (by norm_num))
    (by have := inv_dom (b := 1) hN hw0.le (by norm_num) m1; linarith)
    (by have := inv_dom (b := 1) hN hgm.le (by norm_num) m2; linarith)
    (by have := pow_dom (a := 7) (b := 8) hN (by positivity : (0 : ℝ) ≤ D.gm / 2)
          (by norm_num) m3
        linarith)
    (le_pow_dom hN hκ6.le (by norm_num) m4)
    (le_pow_dom hN (by positivity) (by norm_num) m5)
  obtain ⟨ksep, c, hc1, hc2⟩ := key
  refine ⟨ksep, c, hc1, hc2.trans ?_⟩
  have a1 := inv_dom (b := 1) hN (by positivity : (0 : ℝ) ≤ ε / 2) (by norm_num) m6
  have a2 := inv_dom (b := 7) hN (by positivity : (0 : ℝ) ≤ ε / 2) (by norm_num) m7
  rw [div_eq_mul_inv]
  linarith

end TP

end CollinearScattering
