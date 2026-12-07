/-
Scales of the two-passage construction as powers of one large number `N`:
`S1 = N^4`, `tA = cA N^4`, `Σ = N^6`, `S2 = N^7`, `T = N^8`, `η1 = N^-3`, `η2 = N^-1`.
This file has the elementary tools for monomial inequalities and the first two stages
"for all large `N`".
-/
import CollinearScattering.TwoPassageOutcome

open Filter Topology Set

namespace CollinearScattering

theorem ev_lin (c : ℝ) {d : ℝ} (hd : 0 < d) : ∀ᶠ N : ℝ in atTop, c ≤ d * N := by
  filter_upwards [eventually_ge_atTop (c / d)] with N hN
  rw [div_le_iff₀ hd] at hN; linarith

theorem pow_dom {c d N : ℝ} {a b : ℕ} (hN : 1 ≤ N) (hd : 0 ≤ d) (hab : a < b)
    (h : c ≤ d * N) : c * N ^ a ≤ d * N ^ b := by
  have hN0 : 0 ≤ N := by linarith
  calc c * N ^ a ≤ d * N * N ^ a := mul_le_mul_of_nonneg_right h (pow_nonneg hN0 a)
    _ = d * N ^ (a + 1) := by ring
    _ ≤ d * N ^ b := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN hab) hd

theorem le_pow_dom {c d N : ℝ} {b : ℕ} (hN : 1 ≤ N) (hd : 0 ≤ d) (hb : 0 < b)
    (h : c ≤ d * N) : c ≤ d * N ^ b := by
  have := pow_dom (a := 0) hN hd hb h
  simpa using this

theorem inv_dom {c d N : ℝ} {b : ℕ} (hN : 1 ≤ N) (hd : 0 ≤ d) (hb : 0 < b)
    (h : c ≤ d * N) : c * (N ^ b)⁻¹ ≤ d := by
  have hN0 : 0 < N := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hN0 b)]
  exact le_pow_dom hN hd hb h

theorem inv_inv_dom {c d N : ℝ} {a b : ℕ} (hN : 1 ≤ N) (hd : 0 ≤ d) (hab : a < b)
    (h : c ≤ d * N) : c * (N ^ b)⁻¹ ≤ d * (N ^ a)⁻¹ := by
  have hN0 : 0 < N := by linarith
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hN0 b) (pow_pos hN0 a)]
  exact pow_dom hN hd hab h

theorem pow_mul_inv {N : ℝ} (hN : 0 < N) (a b : ℕ) : N ^ (a + b) * (N ^ b)⁻¹ = N ^ a := by
  rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_pos hN b).ne', mul_one]

theorem inv_pow_anti {N : ℝ} (hN : 1 ≤ N) {a b : ℕ} (hab : a ≤ b) : (N ^ b)⁻¹ ≤ (N ^ a)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith) a) (pow_le_pow_right₀ hN hab)

theorem inv_pow_le_one {N : ℝ} (hN : 1 ≤ N) (b : ℕ) : (N ^ b)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ hN)

namespace TP

variable (D : TP)

noncomputable def cA : ℝ := 8 * (|D.u| + |D.σ1|) / |D.u|
noncomputable def KA : ℝ := 2 + D.K1
noncomputable def Kpe : ℝ := 1 + 2 * D.cA * D.Fc
noncomputable def KE : ℝ := 2 * D.Kpe + 2 * D.wa * D.cA + 2 * D.KA
noncomputable def K3 : ℝ :=
  D.G * D.Ms * (256 / (D.u ^ 2 * D.cA) + 16 / ‖D.w2‖ ^ 2 + 16 / D.βj ^ 2)
noncomputable def KB : ℝ := D.KA + D.K3
noncomputable def KEB : ℝ := D.KE + 2 * D.K3
noncomputable def KEB' : ℝ := |D.u| + 2 * D.wa * D.cA + 2 * D.KA + 2 * D.K3
noncomputable def KC : ℝ := D.KB + 1 + D.K2
noncomputable def KEC : ℝ := D.KEB' + 2 * ‖D.w2‖ + 32 * (‖D.b‖ + D.KB) + 2 + 32 * D.wb

theorem cA_pos : 0 < D.cA := by
  unfold cA
  have h1 : 0 < |D.u| := abs_pos.mpr D.hu
  have h2 := abs_nonneg D.σ1
  positivity

theorem cA_ge : 8 ≤ D.cA := by
  unfold cA
  have h1 : 0 < |D.u| := abs_pos.mpr D.hu
  rw [le_div_iff₀ h1]
  linarith [abs_nonneg D.σ1]

theorem u_cA : |D.u| * D.cA = 8 * (|D.u| + |D.σ1|) := by
  unfold cA
  have h1 : |D.u| ≠ 0 := abs_ne_zero.mpr D.hu
  field_simp

theorem KA_pos : 0 < D.KA := by unfold KA; linarith [D.K1_nonneg]
theorem Kpe_pos : 0 < D.Kpe := by
  unfold Kpe; have := D.cA_pos; have := D.Fc_nonneg; positivity
theorem KE_pos : 0 < D.KE := by
  unfold KE; have := D.Kpe_pos; have := D.KA_pos; have := D.cA_pos; have := D.wa_ge; positivity
theorem K3_pos : 0 < D.K3 := by
  unfold K3
  have h1 := D.hG
  have h2 := D.Ms_pos
  have h3 := D.cA_pos
  have h4 := D.norm_w2_pos
  have h5 : 0 < D.u ^ 2 := by rw [← sq_abs]; have := abs_pos.mpr D.hu; positivity
  have h6 : 0 < D.βj ^ 2 := by rw [← sq_abs]; have := abs_pos.mpr D.βj_ne; positivity
  positivity
theorem KB_pos : 0 < D.KB := by unfold KB; linarith [D.KA_pos, D.K3_pos]

theorem AtA.mono {tA T σ ηA pe ηA' pe' : ℝ} {X : ℝ → PS 3} (h : D.AtA tA T σ ηA pe X)
    (h1 : ηA ≤ ηA') (h2 : pe ≤ pe') : D.AtA tA T σ ηA' pe' X :=
  ⟨h.vel.trans h1, h.out, h.rlo, h.rhi, h.posk.trans h2, h.com.trans h2⟩

theorem Mid.mono {tB T S2 σ ηB EB EB' ηB' EB1 EB1' : ℝ} {X : ℝ → PS 3}
    (h : D.Mid tB T S2 σ ηB EB EB' X) (h1 : ηB ≤ ηB') (h2 : EB ≤ EB1) (h3 : EB' ≤ EB1') :
    D.Mid tB T S2 σ ηB' EB1 EB1' X :=
  ⟨h.vel.trans h1, h.rel.trans h2, h.far.trans h3⟩

theorem AtC.mono {tC T S2 ηC EC ηC' EC' : ℝ} {X : ℝ → PS 3} (h : D.AtC tC T S2 ηC EC X)
    (h1 : ηC ≤ ηC') (h2 : EC ≤ EC') : D.AtC tC T S2 ηC' EC' X :=
  ⟨h.vel.trans h1, h.out, h.rlo, h.farj.trans h2, h.fark.trans h2⟩

/-- Stage 1 for all large `N`. -/
theorem ev_start : ∀ᶠ N : ℝ in atTop, ∀ σ : ℝ, |σ| ≤ N ^ 6 →
    ∃ X, D.Start D.rc (N ^ 4) (D.cA * N ^ 4) (N ^ 8) σ X := by
  have hβ0 : 0 < |D.βj| := abs_pos.mpr D.βj_ne
  have hκ0 := D.κ0_pos
  have hκ3 := D.κ3_pos
  filter_upwards [eventually_ge_atTop 1, ev_lin D.cA one_pos,
    ev_lin 1 (d := |D.βj| / 4) (by positivity), ev_lin |D.σ1| (d := |D.βj| / 4) (by positivity),
    ev_lin (8 * D.Fc) hκ0, ev_lin (4 * lipConst D.G D.κ0 D.m) one_pos,
    ev_lin D.rc (d := D.κ0 / 2) (by positivity), ev_lin (8 * D.Fc) hκ3,
    ev_lin (4 * D.Fc) one_pos] with N hN e1 e2 e3 e4 e5 e6 e7 e8
  intro σ hσ
  have hN0 : 0 < N := by linarith
  have hcA := D.cA_pos
  refine D.exists_start (S1 := N ^ 4) (tA := D.cA * N ^ 4) (T := N ^ 8) (Sg := N ^ 6)
    (one_le_pow₀ hN) (pow_le_pow_right₀ hN (by norm_num)) (by positivity) ?_ hσ ?_
    (pow_le_pow_right₀ hN (by norm_num)) ?_ ?_ D.rc_pos ?_ ?_ ?_
  · have := pow_dom (a := 4) (b := 8) hN zero_le_one (by norm_num) e1
    rwa [one_mul] at this
  · have a1 := pow_dom (a := 6) (b := 8) hN (by positivity : (0 : ℝ) ≤ |D.βj| / 4)
      (by norm_num) e2
    have a2 := le_pow_dom (b := 8) hN (by positivity : (0 : ℝ) ≤ |D.βj| / 4) (by norm_num) e3
    linarith
  · exact le_pow_dom hN hκ0.le (by norm_num) e4
  · have := le_pow_dom (b := 4) hN zero_le_one (by norm_num) e5
    rwa [one_mul] at this
  · exact le_pow_dom hN (by positivity) (by norm_num) e6
  · exact le_pow_dom hN hκ3.le (by norm_num) e7
  · have := le_pow_dom (b := 4) hN zero_le_one (by norm_num) e8
    rwa [one_mul] at this

set_option maxHeartbeats 3200000 in
/-- Stage 2 for all large `N`. -/
theorem ev_stageA : ∀ᶠ N : ℝ in atTop, ∀ (σ : ℝ) (X : ℝ → PS 3), |σ| ≤ N ^ 6 →
    D.Start D.rc (N ^ 4) (D.cA * N ^ 4) (N ^ 8) σ X →
    (∀ t ∈ Icc 0 (D.cA * N ^ 4), ∀ p q, p ≠ q → D.rc ≤ ‖(X t).1 q - (X t).1 p‖) ∧
      D.AtA (D.cA * N ^ 4) (N ^ 8) σ (D.KA * (N ^ 3)⁻¹) D.Kpe X := by
  have hu0 : 0 < |D.u| := abs_pos.mpr D.hu
  have hβ0 : 0 < |D.βj| := abs_pos.mpr D.βj_ne
  have hL0 : 0 < |D.L1| := abs_pos.mpr D.L1_ne
  have hcA := D.cA_pos
  have hu2 : 0 < D.u ^ 2 := by rw [← sq_abs]; positivity
  have hβ2 : 0 < D.βj ^ 2 := by rw [← sq_abs]; positivity
  have hFc := D.Fc_nonneg
  filter_upwards [eventually_ge_atTop 1, ev_lin 1 (d := |D.u| / 4) (by positivity),
    ev_lin 1 (d := |D.u| ^ 2 / 64) (by positivity), ev_lin 1 (d := |D.L1| / 4) (by positivity),
    ev_lin 1 hcA, ev_lin (4 * D.Fc) one_pos, ev_lin (2 * D.KL) one_pos,
    ev_lin ((|D.u| + |D.σ1|) * (4 * D.Fc)) hu2, ev_lin (D.ρa + 1) hu0, ev_lin D.μ1 hu0,
    ev_lin D.rc (d := |D.βj| / 4) (by positivity),
    ev_lin (4 * D.G * D.Ms * D.wa ^ 2 * D.cA ^ 2) (d := D.βj ^ 2 / 16) (by positivity),
    ev_lin 2 (d := |D.βj| / 8) (by positivity),
    ev_lin (2 * D.wa * D.cA) (d := |D.βj| / 8) (by positivity),
    ev_lin 1 (d := |D.βj| / 4) (by positivity),
    ev_lin (4 * D.cA * D.Fc) (d := |D.βj| / 4) (by positivity)] with N hN e1 e2 e3 e4 e5 e6
      e7 e8 e9 e10 e11 e12 e13 e14 e15
  intro σ X hσ hS
  have hN0 : 0 < N := by linarith
  have hN4 : 0 < N ^ 4 := by positivity
  have h1N4 : 1 ≤ N ^ 4 := one_le_pow₀ hN
  have hw : 2 * (2 * D.Fc / N ^ 4) ≤ (N ^ 3)⁻¹ := by
    have := inv_inv_dom (a := 3) (b := 4) hN zero_le_one (by norm_num) e5
    have e : 2 * (2 * D.Fc / N ^ 4) = 4 * D.Fc * (N ^ 4)⁻¹ := by rw [div_eq_mul_inv]; ring
    rw [e]; linarith
  have hεv0 : 0 ≤ 2 * D.Fc / N ^ 4 := by positivity
  have hσ1N : |D.σ1| ≤ |D.σ1| * N ^ 4 := le_mul_of_one_le_right (abs_nonneg _) h1N4
  have key := D.stageA (rc := D.rc) (S1 := N ^ 4) (tA := D.cA * N ^ 4) (T := N ^ 8) (Sg := N ^ 6)
    (σ := σ) (η1 := (N ^ 3)⁻¹) (εv := 2 * D.Fc / N ^ 4)
    (ηA := 2 * D.Fc / N ^ 4 + (1 + D.K1) * (N ^ 3)⁻¹)
    (pe := (N ^ 3)⁻¹ + D.cA * N ^ 4 * (2 * D.Fc / N ^ 4)) hS h1N4 hσ rfl (min_le_left _ _)
    (by positivity) (inv_pow_le_one hN 3)
    (by have := inv_dom (b := 3) hN (by positivity) (by norm_num) e1; rwa [one_mul] at this)
    (by have := inv_dom (b := 3) hN (by positivity) (by norm_num) e2; rwa [one_mul] at this)
    (by have := inv_dom (b := 3) hN (by positivity) (by norm_num) e3; rwa [one_mul] at this)
    (le_pow_dom hN hcA.le (by norm_num) e4) hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl
  · obtain ⟨ksep, kA⟩ := key
    refine ⟨ksep, kA.mono D ?_ ?_⟩
    · unfold KA
      have : 2 * D.Fc / N ^ 4 ≤ (N ^ 3)⁻¹ := by linarith
      have e : (2 + D.K1) * (N ^ 3)⁻¹ = (N ^ 3)⁻¹ + (1 + D.K1) * (N ^ 3)⁻¹ := by ring
      rw [e]; linarith
    · unfold Kpe
      have e : D.cA * N ^ 4 * (2 * D.Fc / N ^ 4) = 2 * D.cA * D.Fc := by field_simp
      rw [e]
      linarith [inv_pow_le_one hN 3]
  · -- hL
    have e : D.KL * (1 / N ^ 4 + N ^ 4 / N ^ 8) = 2 * D.KL * (N ^ 4)⁻¹ := by
      field_simp; ring
    rw [e]
    have := inv_inv_dom (a := 3) (b := 4) hN zero_le_one (by norm_num) e6
    linarith
  · -- happ
    have a1 : (N ^ 4 * |D.u| + |D.σ1|) * (2 * (2 * D.Fc / N ^ 4))
        ≤ (N ^ 4 * |D.u| + |D.σ1| * N ^ 4) * (2 * (2 * D.Fc / N ^ 4)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e : (N ^ 4 * |D.u| + |D.σ1| * N ^ 4) * (2 * (2 * D.Fc / N ^ 4))
        = (|D.u| + |D.σ1|) * (4 * D.Fc) := by field_simp; ring
    have a2 := le_pow_dom (b := 4) hN hu2.le (by norm_num) e7
    linarith
  · -- hρ
    have := le_pow_dom (b := 4) hN hu0.le (by norm_num) e8
    linarith
  · -- hμρ
    have e : (N ^ 3)⁻¹ * (N ^ 4 * |D.u|) = |D.u| * N := by field_simp
    rw [e]; exact e9
  · -- hWr
    have e : |D.u| * (D.cA * N ^ 4) = 8 * (|D.u| + |D.σ1|) * N ^ 4 := by
      rw [← mul_assoc, D.u_cA]
    rw [e]; linarith
  · -- hrcD
    have := le_pow_dom (b := 8) hN (by positivity : (0 : ℝ) ≤ |D.βj| / 4) (by norm_num) e10
    linarith
  · -- hdrift
    have ea : 4 * D.G * D.Ms * D.wa ^ 2 * (D.cA * N ^ 4) ^ 2
        = 4 * D.G * D.Ms * D.wa ^ 2 * D.cA ^ 2 * N ^ 8 := by ring
    have eb : (N ^ 3)⁻¹ * (N ^ 8 * |D.βj| / 4) ^ 2 = D.βj ^ 2 / 16 * N ^ 13 := by
      have : (N ^ 8 * |D.βj| / 4) ^ 2 = N ^ 16 * D.βj ^ 2 / 16 := by
        rw [div_pow, mul_pow, sq_abs]; ring
      rw [this]; field_simp
    rw [ea, eb]
    exact pow_dom hN (by positivity) (by norm_num) e11
  · -- hDh
    have a1 := le_pow_dom (b := 8) hN (by positivity : (0 : ℝ) ≤ |D.βj| / 8) (by norm_num) e12
    have a2 := pow_dom (a := 4) (b := 8) hN (by positivity : (0 : ℝ) ≤ |D.βj| / 8)
      (by norm_num) e13
    linarith
  · -- hpred
    have e : 2 * (D.cA * N ^ 4) * (2 * D.Fc / N ^ 4) = 4 * D.cA * D.Fc := by field_simp; ring
    rw [e]
    have a1 := pow_dom (a := 6) (b := 8) hN (by positivity : (0 : ℝ) ≤ |D.βj| / 4)
      (by norm_num) e14
    have a2 := le_pow_dom (b := 8) hN (by positivity : (0 : ℝ) ≤ |D.βj| / 4) (by norm_num) e15
    linarith

end TP

end CollinearScattering
