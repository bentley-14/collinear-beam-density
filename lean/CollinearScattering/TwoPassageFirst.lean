/-
Stage 2 of the two-passage construction: the first binary passage, on the window `[0, tA]`,
and the state at its end.
-/
import CollinearScattering.TwoPassageInitial
import CollinearScattering.WeakThree

open Filter Topology Set

namespace CollinearScattering

theorem abs_four_ge (a b c d : ℝ) : |a| - |b| - |c| - |d| ≤ |a + b + c + d| := by
  have h1 : |a| ≤ |a + b + c + d| + |b| + |c| + |d| := by
    calc |a| = |(a + b + c + d) - b - c - d| := by ring_nf
      _ ≤ |(a + b + c + d) - b - c| + |d| := abs_sub _ _
      _ ≤ |(a + b + c + d) - b| + |c| + |d| := by gcongr; exact abs_sub _ _
      _ ≤ |a + b + c + d| + |b| + |c| + |d| := by gcongr; exact abs_sub _ _
  linarith

/-- A periapsis lower bound compatible with the passage lemma. -/
noncomputable def rhoOf (μ ζ L : ℝ) : ℝ := min 1 (L ^ 2 / (8 * ((ζ + 1) ^ 2 + 3 + 2 * μ)))

theorem rhoOf_pos {μ ζ L : ℝ} (hμ : 0 ≤ μ) (hL : L ≠ 0) : 0 < rhoOf μ ζ L := by
  unfold rhoOf
  have : 0 < L ^ 2 := by positivity
  exact lt_min one_pos (by positivity)

theorem rhoOf_spec {μ ζ L : ℝ} (hμ : 0 ≤ μ) (hL : L ≠ 0) :
    ((ζ + 1) ^ 2 + 3) * rhoOf μ ζ L ^ 2 + 2 * μ * rhoOf μ ζ L < (|L| / 2) ^ 2 := by
  have hρ := rhoOf_pos (ζ := ζ) hμ hL
  obtain ⟨ρ, hρd⟩ : ∃ ρ, ρ = rhoOf μ ζ L := ⟨_, rfl⟩
  rw [← hρd] at hρ ⊢
  have h1 : ρ ≤ 1 := by rw [hρd]; exact min_le_left _ _
  have hc : 0 < (ζ + 1) ^ 2 + 3 + 2 * μ := by positivity
  have h2 : ρ ≤ L ^ 2 / (8 * ((ζ + 1) ^ 2 + 3 + 2 * μ)) := by rw [hρd]; exact min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at h2
  have h3 : ρ ^ 2 ≤ ρ := by rw [sq]; exact mul_le_of_le_one_left hρ.le h1
  have h4 : ((ζ + 1) ^ 2 + 3) * ρ ^ 2 ≤ ((ζ + 1) ^ 2 + 3) * ρ :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : (|L| / 2) ^ 2 = L ^ 2 / 4 := by rw [div_pow, sq_abs]; norm_num
  have h6 : 0 < L ^ 2 := by positivity
  rw [h5]
  linarith

/-- A speed cap compatible with the passage lemma. -/
noncomputable def wcapOf (μ ζ ρ : ℝ) : ℝ := (ζ + 1) ^ 2 + 4 + 2 * μ * ρ⁻¹

theorem wcapOf_spec {μ ζ ρ : ℝ} (hμ : 0 ≤ μ) (hρ : 0 < ρ) :
    (ζ + 1) ^ 2 + 3 + 2 * μ * ρ⁻¹ < wcapOf μ ζ ρ ^ 2 ∧ 1 ≤ wcapOf μ ζ ρ := by
  have h0 : 0 ≤ 2 * μ * ρ⁻¹ := by positivity
  have h1 : 1 ≤ wcapOf μ ζ ρ := by unfold wcapOf; linarith [sq_nonneg (ζ + 1)]
  refine ⟨?_, h1⟩
  have : wcapOf μ ζ ρ ≤ wcapOf μ ζ ρ ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_left (by linarith) h1
  unfold wcapOf at this ⊢
  linarith

namespace TP

variable (D : TP)

noncomputable def ρa : ℝ := rhoOf D.μ1 |D.u| D.L1
noncomputable def wa : ℝ := wcapOf D.μ1 |D.u| D.ρa
noncomputable def K1 : ℝ := Kturn D.μ1 |D.u| D.L1 D.wa
noncomputable def ρb : ℝ := rhoOf D.μ2 ‖D.w2‖ D.L2
noncomputable def wb : ℝ := wcapOf D.μ2 ‖D.w2‖ D.ρb
noncomputable def K2 : ℝ := Kturn D.μ2 ‖D.w2‖ D.L2 D.wb
noncomputable def rc : ℝ := min D.ρa D.ρb
noncomputable def Ms : ℝ := ∑ l, D.m l

theorem ρa_pos : 0 < D.ρa := rhoOf_pos D.hμ1.le D.L1_ne
theorem ρb_pos : 0 < D.ρb := rhoOf_pos D.hμ2.le D.L2_ne
theorem rc_pos : 0 < D.rc := lt_min D.ρa_pos D.ρb_pos
theorem wa_ge : 1 ≤ D.wa := (wcapOf_spec D.hμ1.le D.ρa_pos).2
theorem wb_ge : 1 ≤ D.wb := (wcapOf_spec D.hμ2.le D.ρb_pos).2
theorem K1_nonneg : 0 ≤ D.K1 :=
  Kturn_nonneg D.hμ1 (abs_pos.mpr D.hu) (by linarith [D.wa_ge])
theorem K2_nonneg : 0 ≤ D.K2 :=
  Kturn_nonneg D.hμ2 D.norm_w2_pos (by linarith [D.wb_ge])
theorem Ms_eq : D.Ms = D.m D.i + D.m D.j + D.m D.k := sum_three D.hij D.hjk D.hik D.m
theorem Ms_pos : 0 < D.Ms := by
  rw [D.Ms_eq]; have := D.hm D.i; have := D.hm D.j; have := D.hm D.k; positivity

theorem inner_f_a (l : Fin 3) : (inner ℝ D.f (D.a l) : ℝ) = 0 := by
  rw [D.a_apply, inner_smul_right, D.inner_f_e, mul_zero]

theorem inner_f_Qk (S1 tA T σ : ℝ) :
    (inner ℝ D.f (D.Q S1 tA T σ D.k) : ℝ) = T * D.βj + σ * (inner ℝ D.f D.n2 : ℝ) := by
  rw [D.Q_k, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_smul_right, D.inner_f_e, D.inner_f_w2]
  ring

theorem abs_inner_f_n2 : |(inner ℝ D.f D.n2 : ℝ)| ≤ 1 := by
  have := abs_real_inner_le_norm D.f D.n2
  rw [D.norm_f, D.norm_n2] at this; linarith

theorem abs_inner_f_le (y : Pt) : |(inner ℝ D.f y : ℝ)| ≤ ‖y‖ := by
  have := abs_real_inner_le_norm D.f y
  rw [D.norm_f, one_mul] at this; exact this

theorem pairPos0 (S1 tA T σ : ℝ) :
    D.m D.i • D.Q S1 tA T σ D.i + D.m D.j • D.Q S1 tA T σ D.j = 0 := by
  rw [D.Q_i, D.Q_j, smul_smul, smul_smul, ← add_smul]
  have : D.m D.i * -(D.m D.j / D.M1) + D.m D.j * (D.m D.i / D.M1) = 0 := by ring
  rw [this, zero_smul]

theorem com1' :
    (D.m D.i + D.m D.j) • (D.c1 • D.e) = D.m D.i • D.a D.i + D.m D.j • D.a D.j := by
  have h : D.m D.i + D.m D.j ≠ 0 := D.hM1.ne'
  rw [← D.com1, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- The state at the end of the first passage. -/
structure AtA (D : TP) (tA T σ ηA pe : ℝ) (X : ℝ → PS 3) : Prop where
  vel : ‖(X tA).2 - D.b‖ ≤ ηA
  out : 0 ≤ (inner ℝ (relPos X D.i D.j tA) (relVel X D.i D.j tA) : ℝ)
  rlo : |D.u| * tA / 4 ≤ ‖relPos X D.i D.j tA‖
  rhi : ‖relPos X D.i D.j tA‖ ≤ 2 * D.wa * tA
  posk : ‖(X tA).1 D.k - ((tA * D.c1) • D.e - T • D.w2 + σ • D.n2)‖ ≤ pe
  com : ‖(D.m D.i + D.m D.j)⁻¹ • pairPos D.m X D.i D.j tA - (tA * D.c1) • D.e‖ ≤ pe

set_option maxHeartbeats 3200000 in
theorem stageA {rc S1 tA T Sg σ η1 εv ηA pe : ℝ} {X : ℝ → PS 3}
    (h : D.Start rc S1 tA T σ X) (hS1 : 1 ≤ S1) (hσ : |σ| ≤ Sg) (hεv : εv = 2 * D.Fc / S1)
    (hrca : rc ≤ D.ρa)
    (hη0 : 0 < η1) (hη1 : η1 ≤ 1) (hη2 : η1 ≤ |D.u| / 4) (hη3 : η1 ≤ |D.u| ^ 2 / 64)
    (hη4 : η1 ≤ |D.L1| / 4)
    (htA : 1 ≤ tA) (hw : 2 * εv ≤ η1) (hL : D.KL * (1 / S1 + S1 / T) ≤ η1)
    (happ : (S1 * |D.u| + |D.σ1|) * (2 * εv) ≤ S1 * D.u ^ 2)
    (hρ : D.ρa < S1 * |D.u|) (hμρ : D.μ1 ≤ η1 * (S1 * |D.u|))
    (hWr : 8 * (S1 * |D.u| + |D.σ1|) ≤ |D.u| * tA)
    (hrcD : rc ≤ T * |D.βj| / 4)
    (hdrift : 4 * D.G * D.Ms * D.wa ^ 2 * tA ^ 2 ≤ η1 * (T * |D.βj| / 4) ^ 2)
    (hDh : 2 + 2 * D.wa * tA ≤ T * |D.βj| / 4)
    (hpred : Sg + 2 * tA * εv ≤ T * |D.βj| / 2)
    (hηA : ηA = εv + (1 + D.K1) * η1) (hpe : pe = η1 + tA * εv) :
    (∀ t ∈ Icc 0 tA, ∀ p q, p ≠ q → rc ≤ ‖(X t).1 q - (X t).1 p‖) ∧
      D.AtA tA T σ ηA pe X := by
  have hX := h.sol
  have hM1 : (0 : ℝ) < D.m D.i + D.m D.j := D.hM1
  have hS0 : 0 < S1 := by linarith
  have htA0 : 0 < tA := by linarith
  have hFc := D.Fc_nonneg
  have hεv0 : 0 ≤ εv := by rw [hεv]; positivity
  have hv0 : ∀ l, ‖(X 0).2 l - D.a l‖ ≤ εv := fun l => by
    have := (norm_le_pi_norm ((X 0).2 - D.a) l).trans h.vel0
    rw [hεv]; exact this
  have hr0 : relPos X D.i D.j 0 = D.r1 S1 := by unfold relPos; rw [h.pos0, D.Qj_sub_Qi]
  have hδ : ‖relVel X D.i D.j 0 - D.u • D.e‖ ≤ 2 * εv := by
    have e : relVel X D.i D.j 0 - D.u • D.e
        = ((X 0).2 D.j - D.a D.j) - ((X 0).2 D.i - D.a D.i) := by
      unfold relVel; rw [← D.aj_sub_ai]; abel
    rw [e]; refine (norm_sub_le _ _).trans ?_
    linarith [hv0 D.i, hv0 D.j]
  have hnr1 := D.norm_r1_le hS0.le (S1 := S1)
  have happ' : (inner ℝ (relPos X D.i D.j 0) (relVel X D.i D.j 0) : ℝ) ≤ 0 := by
    rw [hr0]
    obtain ⟨δ, hδd⟩ : ∃ δ : Pt, δ = relVel X D.i D.j 0 - D.u • D.e := ⟨_, rfl⟩
    have e : relVel X D.i D.j 0 = D.u • D.e + δ := by rw [hδd]; abel
    rw [e, inner_add_right, inner_smul_right, real_inner_comm D.e (D.r1 S1), D.inner_e_r1]
    have h1 := real_inner_le_norm (D.r1 S1) δ
    have h2 : ‖D.r1 S1‖ * ‖δ‖ ≤ (S1 * |D.u| + |D.σ1|) * (2 * εv) :=
      mul_le_mul hnr1 (by rw [hδd]; exact hδ) (norm_nonneg _) (by positivity)
    have h3 : D.u * -(S1 * D.u) = -(S1 * D.u ^ 2) := by ring
    linarith
  have hρs : S1 * |D.u| ≤ ‖relPos X D.i D.j 0‖ := by
    rw [hr0]
    have := abs_real_inner_le_norm D.e (D.r1 S1)
    rw [D.inner_e_r1, D.he, one_mul, abs_neg, abs_mul, abs_of_pos hS0] at this
    exact this
  have hrbar : ‖relPos X D.i D.j 0‖ ≤ S1 * |D.u| + |D.σ1| := by rw [hr0]; exact hnr1
  have hfV : ∀ l, |(inner ℝ D.f ((X 0).2 l) : ℝ)| ≤ εv := by
    intro l
    have e : (inner ℝ D.f ((X 0).2 l) : ℝ) = inner ℝ D.f ((X 0).2 l - D.a l) := by
      rw [inner_sub_right, D.inner_f_a, sub_zero]
    rw [e]
    exact (D.abs_inner_f_le _).trans (hv0 l)
  have hpp0 : pairPos D.m X D.i D.j 0 = 0 := by
    unfold pairPos; rw [h.pos0]; exact D.pairPos0 S1 tA T σ
  have hpred' : ∀ τ ∈ Icc (0 : ℝ) (0 + tA), 2 * (T * |D.βj| / 4)
      ≤ ‖((X 0).1 D.k + (τ - 0) • (X 0).2 D.k) - (D.m D.i + D.m D.j)⁻¹ •
        (pairPos D.m X D.i D.j 0 + (τ - 0) • pairMom D.m X D.i D.j 0)‖ := by
    intro τ hτ
    rw [zero_add] at hτ
    rw [sub_zero, hpp0, zero_add, h.pos0]
    obtain ⟨y, hy⟩ : ∃ y : Pt, y = (D.Q S1 tA T σ D.k + τ • (X 0).2 D.k)
        - (D.m D.i + D.m D.j)⁻¹ • (τ • pairMom D.m X D.i D.j 0) := ⟨_, rfl⟩
    rw [← hy]
    have hle := D.abs_inner_f_le y
    have hin : (inner ℝ D.f y : ℝ) = T * D.βj + σ * (inner ℝ D.f D.n2 : ℝ)
        + τ * (inner ℝ D.f ((X 0).2 D.k) : ℝ)
        + -((D.m D.i + D.m D.j)⁻¹ * (τ * (D.m D.i * (inner ℝ D.f ((X 0).2 D.i) : ℝ)
          + D.m D.j * (inner ℝ D.f ((X 0).2 D.j) : ℝ)))) := by
      simp only [hy, pairMom, inner_sub_right, inner_add_right, inner_smul_right, D.inner_f_Qk]
      ring
    have b1 : |σ * (inner ℝ D.f D.n2 : ℝ)| ≤ Sg := by
      rw [abs_mul]
      calc |σ| * |(inner ℝ D.f D.n2 : ℝ)| ≤ Sg * 1 :=
            mul_le_mul hσ D.abs_inner_f_n2 (abs_nonneg _) ((abs_nonneg _).trans hσ)
        _ = Sg := mul_one _
    have b2 : |τ * (inner ℝ D.f ((X 0).2 D.k) : ℝ)| ≤ tA * εv := by
      rw [abs_mul, abs_of_nonneg hτ.1]
      exact mul_le_mul hτ.2 (hfV D.k) (abs_nonneg _) htA0.le
    have b3 : |-((D.m D.i + D.m D.j)⁻¹ * (τ * (D.m D.i * (inner ℝ D.f ((X 0).2 D.i) : ℝ)
          + D.m D.j * (inner ℝ D.f ((X 0).2 D.j) : ℝ))))| ≤ tA * εv := by
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hM1), abs_of_nonneg hτ.1,
        inv_mul_le_iff₀ hM1]
      have c1 : |D.m D.i * (inner ℝ D.f ((X 0).2 D.i) : ℝ) + D.m D.j * (inner ℝ D.f ((X 0).2 D.j) : ℝ)|
          ≤ (D.m D.i + D.m D.j) * εv := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (D.hm D.i), abs_of_pos (D.hm D.j), add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hfV D.i) (D.hm D.i).le)
          (mul_le_mul_of_nonneg_left (hfV D.j) (D.hm D.j).le)
      calc τ * |D.m D.i * (inner ℝ D.f ((X 0).2 D.i) : ℝ) + D.m D.j * (inner ℝ D.f ((X 0).2 D.j) : ℝ)|
          ≤ tA * ((D.m D.i + D.m D.j) * εv) := mul_le_mul hτ.2 c1 (abs_nonneg _) htA0.le
        _ = (D.m D.i + D.m D.j) * (tA * εv) := by ring
    have hT0 : 0 ≤ T := by
      by_contra hcon
      push_neg at hcon
      have : T * |D.βj| ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcon.le (abs_nonneg _)
      have : 0 ≤ D.wa * tA := mul_nonneg (by linarith [D.wa_ge]) htA0.le
      linarith
    have habs : |T * D.βj| = T * |D.βj| := by rw [abs_mul, abs_of_nonneg hT0]
    have := abs_four_ge (T * D.βj) (σ * (inner ℝ D.f D.n2 : ℝ))
      (τ * (inner ℝ D.f ((X 0).2 D.k) : ℝ))
      (-((D.m D.i + D.m D.j)⁻¹ * (τ * (D.m D.i * (inner ℝ D.f ((X 0).2 D.i) : ℝ)
          + D.m D.j * (inner ℝ D.f ((X 0).2 D.j) : ℝ)))))
    rw [← hin, habs] at this
    linarith
  have hρspec := rhoOf_spec (ζ := |D.u|) D.hμ1.le D.L1_ne
  have hwspec := wcapOf_spec (ζ := |D.u|) (ρ := D.ρa) D.hμ1.le D.ρa_pos
  have P := passage hX D.hij D.hjk D.hik D.hG D.hm (z := D.u • D.e) (μ := D.μ1) (Ls := D.L1)
    (ρ₁ := D.ρa) (wcap := D.wa) (η := η1) (t₀ := 0) (W := tA) (ρs := S1 * |D.u|)
    (rbar := S1 * |D.u| + |D.σ1|) (Dh := T * |D.βj| / 4) rfl D.ue_ne D.ρa_pos hrca
    (by rw [D.norm_ue]; exact hρspec) (by rw [D.norm_ue]; exact hwspec.1) hwspec.2
    hη0 hη1 (by rw [D.norm_ue]; exact hη2) (by rw [D.norm_ue]; exact hη3) hη4 htA
    (hδ.trans hw) (h.ang.trans hL) happ' hρs hρ hμρ hrbar (by rw [D.norm_ue]; exact hWr) hrcD
    (by rw [← D.Ms_eq]; exact hdrift) hDh hpred'
  rw [D.turn1, D.norm_ue, zero_add] at P
  obtain ⟨Psep, Pturn, Prec, Prlo, Prhi, Pvk, Pxk, Pmom, Ppos⟩ := P
  have hK1 := D.K1_nonneg
  have hmom0 : ‖pairMom D.m X D.i D.j 0 - (D.m D.i + D.m D.j) • (D.c1 • D.e)‖
      ≤ (D.m D.i + D.m D.j) * εv := by
    have e : pairMom D.m X D.i D.j 0 - (D.m D.i + D.m D.j) • (D.c1 • D.e)
        = D.m D.i • ((X 0).2 D.i - D.a D.i) + D.m D.j • ((X 0).2 D.j - D.a D.j) := by
      rw [D.com1']; unfold pairMom; module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (D.hm _).le, Real.norm_of_nonneg (D.hm _).le,
      add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hv0 D.i) (D.hm D.i).le)
      (mul_le_mul_of_nonneg_left (hv0 D.j) (D.hm D.j).le)
  have hmomA : ‖pairMom D.m X D.i D.j tA - (D.m D.i + D.m D.j) • (D.c1 • D.e)‖
      ≤ (D.m D.i + D.m D.j) * (η1 + εv) := by
    have := norm_sub_le_norm_sub_add_norm_sub (pairMom D.m X D.i D.j tA)
      (pairMom D.m X D.i D.j 0) ((D.m D.i + D.m D.j) • (D.c1 • D.e))
    rw [mul_add]; linarith
  have hηA0 : 0 ≤ ηA := by rw [hηA]; positivity
  have hvel : ‖(X tA).2 - D.b‖ ≤ ηA := by
    rw [pi_norm_le_iff_of_nonneg hηA0]
    intro l
    have hcl := pair_members_close (D.hm D.i) (D.hm D.j) hmomA Pturn
    have hK : Kturn D.μ1 |D.u| D.L1 D.wa = D.K1 := rfl
    rw [hK] at hcl
    rcases mem_three D.hij D.hjk D.hik l with rfl | rfl | rfl
    · show ‖(X tA).2 D.i - D.b D.i‖ ≤ ηA
      rw [vel_fst_eq (m := D.m) (X := X) (α := D.i) (β := D.j) hM1.ne' tA, D.b_i]
      refine hcl.1.trans ?_
      rw [hηA]; linarith
    · show ‖(X tA).2 D.j - D.b D.j‖ ≤ ηA
      rw [vel_snd_eq (m := D.m) (X := X) (α := D.i) (β := D.j) hM1.ne' tA, D.b_j]
      refine hcl.2.trans ?_
      rw [hηA]; linarith
    · show ‖(X tA).2 D.k - D.b D.k‖ ≤ ηA
      have := norm_sub_le_norm_sub_add_norm_sub ((X tA).2 D.k) ((X 0).2 D.k) (D.b D.k)
      have h2 : ‖(X 0).2 D.k - D.b D.k‖ ≤ εv := by rw [D.b_k]; exact hv0 D.k
      have h3 : 0 ≤ D.K1 * η1 := by positivity
      rw [hηA]; linarith
  have hposk : ‖(X tA).1 D.k - ((tA * D.c1) • D.e - T • D.w2 + σ • D.n2)‖ ≤ pe := by
    have e : (X tA).1 D.k - ((tA * D.c1) • D.e - T • D.w2 + σ • D.n2)
        = ((X tA).1 D.k - ((X 0).1 D.k + tA • (X 0).2 D.k))
          + tA • ((X 0).2 D.k - D.a D.k) := by
      rw [h.pos0, D.Q_k, D.a_apply]; module
    rw [e, hpe]
    refine (norm_add_le _ _).trans (add_le_add Pxk ?_)
    rw [norm_smul, Real.norm_of_nonneg htA0.le]
    exact mul_le_mul_of_nonneg_left (hv0 D.k) htA0.le
  have hcom : ‖(D.m D.i + D.m D.j)⁻¹ • pairPos D.m X D.i D.j tA - (tA * D.c1) • D.e‖ ≤ pe := by
    have e1 : (D.m D.i + D.m D.j)⁻¹ • (tA • ((D.m D.i + D.m D.j) • (D.c1 • D.e)))
        = (tA * D.c1) • D.e := by
      rw [smul_comm (D.m D.i + D.m D.j)⁻¹ tA, inv_smul_smul₀ hM1.ne', smul_smul]
    have e : (D.m D.i + D.m D.j)⁻¹ • pairPos D.m X D.i D.j tA - (tA * D.c1) • D.e
        = (D.m D.i + D.m D.j)⁻¹ • (pairPos D.m X D.i D.j tA
            - (pairPos D.m X D.i D.j 0 + tA • pairMom D.m X D.i D.j 0))
          + (D.m D.i + D.m D.j)⁻¹ • (tA • (pairMom D.m X D.i D.j 0
            - (D.m D.i + D.m D.j) • (D.c1 • D.e))) := by
      rw [hpp0, zero_add, smul_sub, smul_sub, smul_sub, e1]; abel
    rw [e, hpe]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM1.le), inv_mul_le_iff₀ hM1]
      exact Ppos
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM1.le),
        Real.norm_of_nonneg htA0.le, inv_mul_le_iff₀ hM1]
      calc tA * ‖pairMom D.m X D.i D.j 0 - (D.m D.i + D.m D.j) • (D.c1 • D.e)‖
          ≤ tA * ((D.m D.i + D.m D.j) * εv) := mul_le_mul_of_nonneg_left hmom0 htA0.le
        _ = (D.m D.i + D.m D.j) * (tA * εv) := by ring
  exact ⟨Psep, ⟨hvel, Prec, Prlo, Prhi, hposk, hcom⟩⟩

end TP

end CollinearScattering
