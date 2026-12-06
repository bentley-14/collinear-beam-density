/-
Data and kinematics of a two-passage construction: a collinear beam of three bodies, a first
pair `(i, j)` turned by `θ`, then the pair `(j, k)` turned by `φ`.
-/
import CollinearScattering.Passage
import CollinearScattering.Triangle

open Filter Topology Set

namespace CollinearScattering

/-- A straight line with non-negative radial velocity recedes at least at half speed. -/
theorem norm_add_smul_ge {r w : Pt} {τ : ℝ} (h : 0 ≤ (inner ℝ r w : ℝ)) (hτ : 0 ≤ τ) :
    (‖r‖ + τ * ‖w‖) / 2 ≤ ‖r + τ • w‖ := by
  have h1 : ‖r + τ • w‖ ^ 2 = ‖r‖ ^ 2 + 2 * τ * (inner ℝ r w : ℝ) + τ ^ 2 * ‖w‖ ^ 2 := by
    rw [@norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [h1]
  nlinarith [sq_nonneg (‖r‖ - τ * ‖w‖), mul_nonneg hτ h, norm_nonneg r, norm_nonneg w]

/-- Velocities of the pair members in terms of `pairMom` and `relVel`. -/
theorem vel_fst_eq {m : Fin 3 → ℝ} {X : ℝ → PS 3} {α β : Fin 3} (hM : m α + m β ≠ 0) (t : ℝ) :
    (X t).2 α = (m α + m β)⁻¹ • (pairMom m X α β t - m β • relVel X α β t) := by
  have : pairMom m X α β t - m β • relVel X α β t = (m α + m β) • (X t).2 α := by
    unfold pairMom relVel; module
  rw [this, smul_smul, inv_mul_cancel₀ hM, one_smul]

theorem vel_snd_eq {m : Fin 3 → ℝ} {X : ℝ → PS 3} {α β : Fin 3} (hM : m α + m β ≠ 0) (t : ℝ) :
    (X t).2 β = (m α + m β)⁻¹ • (pairMom m X α β t + m α • relVel X α β t) := by
  have : pairMom m X α β t + m α • relVel X α β t = (m α + m β) • (X t).2 β := by
    unfold pairMom relVel; module
  rw [this, smul_smul, inv_mul_cancel₀ hM, one_smul]

/-- Closeness of pair variables gives closeness of the members. -/
theorem pair_members_close {ma mb : ℝ} (ha : 0 < ma) (hb : 0 < mb) {P C w ρ : Pt} {δ1 δ2 : ℝ}
    (h1 : ‖P - (ma + mb) • C‖ ≤ (ma + mb) * δ1) (h2 : ‖w - ρ‖ ≤ δ2) :
    ‖(ma + mb)⁻¹ • (P - mb • w) - (C - (mb / (ma + mb)) • ρ)‖ ≤ δ1 + δ2 ∧
    ‖(ma + mb)⁻¹ • (P + ma • w) - (C + (ma / (ma + mb)) • ρ)‖ ≤ δ1 + δ2 := by
  have hM : 0 < ma + mb := add_pos ha hb
  have hδ2 : 0 ≤ δ2 := (norm_nonneg _).trans h2
  have e1 : (ma + mb)⁻¹ • (P - mb • w) - (C - (mb / (ma + mb)) • ρ)
      = (ma + mb)⁻¹ • (P - (ma + mb) • C) - (mb / (ma + mb)) • (w - ρ) := by
    rw [smul_sub, smul_sub, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hM.ne', one_smul,
      div_eq_inv_mul]
    module
  have e2 : (ma + mb)⁻¹ • (P + ma • w) - (C + (ma / (ma + mb)) • ρ)
      = (ma + mb)⁻¹ • (P - (ma + mb) • C) + (ma / (ma + mb)) • (w - ρ) := by
    rw [smul_sub, smul_sub, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hM.ne', one_smul,
      div_eq_inv_mul]
    module
  have n1 : ‖(ma + mb)⁻¹ • (P - (ma + mb) • C)‖ ≤ δ1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le), inv_mul_le_iff₀ hM]
    exact h1
  have fb : mb / (ma + mb) ≤ 1 := by rw [div_le_one hM]; linarith
  have fa : ma / (ma + mb) ≤ 1 := by rw [div_le_one hM]; linarith
  have n2 : ‖(mb / (ma + mb)) • (w - ρ)‖ ≤ δ2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc mb / (ma + mb) * ‖w - ρ‖ ≤ 1 * δ2 := mul_le_mul fb h2 (norm_nonneg _) zero_le_one
      _ = δ2 := one_mul _
  have n3 : ‖(ma / (ma + mb)) • (w - ρ)‖ ≤ δ2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ma / (ma + mb) * ‖w - ρ‖ ≤ 1 * δ2 := mul_le_mul fa h2 (norm_nonneg _) zero_le_one
      _ = δ2 := one_mul _
  constructor
  · rw [e1]; exact (norm_sub_le _ _).trans (add_le_add n1 n2)
  · rw [e2]; exact (norm_add_le _ _).trans (add_le_add n1 n3)

/-- Data of a two-passage construction. -/
structure TP where
  G : ℝ
  m : Fin 3 → ℝ
  e : Pt
  v : Fin 3 → ℝ
  i : Fin 3
  j : Fin 3
  k : Fin 3
  θ : ℝ
  φ : ℝ
  hG : 0 < G
  hm : ∀ l, 0 < m l
  he : ‖e‖ = 1
  hij : i ≠ j
  hjk : j ≠ k
  hik : i ≠ k
  hvij : v i ≠ v j
  hvik : v i ≠ v k
  hvjk : v j ≠ v k
  hθ : Real.sin θ ≠ 0
  hφ : Real.sin φ ≠ 0

namespace TP

variable (D : TP)

noncomputable def a : Fin 3 → Pt := beam D.e D.v
noncomputable def f : Pt := perp D.e
noncomputable def u : ℝ := D.v D.j - D.v D.i
noncomputable def M1 : ℝ := D.m D.i + D.m D.j
noncomputable def M2 : ℝ := D.m D.j + D.m D.k
noncomputable def μ1 : ℝ := D.G * D.M1
noncomputable def μ2 : ℝ := D.G * D.M2
noncomputable def b : Fin 3 → Pt := pairTurn D.m D.i D.j D.θ D.a
noncomputable def cs : Fin 3 → Pt := pairTurn D.m D.j D.k D.φ D.b
noncomputable def x0 : Pt := rot D.θ (D.u • D.e)
noncomputable def c1 : ℝ := (D.m D.i * D.v D.i + D.m D.j * D.v D.j) / D.M1
noncomputable def w2 : Pt := D.b D.k - D.b D.j
noncomputable def n2 : Pt := perp (unitVec D.w2)
noncomputable def βj : ℝ := D.m D.i / D.M1 * (D.u * Real.sin D.θ)
noncomputable def βi : ℝ := -(D.m D.j / D.M1 * (D.u * Real.sin D.θ))
noncomputable def L1 : ℝ := D.μ1 / |D.u| * Real.sin D.θ / (1 - Real.cos D.θ)
noncomputable def L2 : ℝ := D.μ2 / ‖D.w2‖ * Real.sin D.φ / (1 - Real.cos D.φ)
noncomputable def σ1 : ℝ := -D.L1 / D.u
noncomputable def C2 : Pt := D.M2⁻¹ • (D.m D.j • D.b D.j + D.m D.k • D.b D.k)

theorem hM1 : 0 < D.M1 := add_pos (D.hm _) (D.hm _)
theorem hM2 : 0 < D.M2 := add_pos (D.hm _) (D.hm _)
theorem hμ1 : 0 < D.μ1 := mul_pos D.hG D.hM1
theorem hμ2 : 0 < D.μ2 := mul_pos D.hG D.hM2
theorem hu : D.u ≠ 0 := sub_ne_zero.mpr (Ne.symm D.hvij)
theorem a_apply (l : Fin 3) : D.a l = D.v l • D.e := rfl
theorem norm_f : ‖D.f‖ = 1 := by unfold f; rw [norm_perp, D.he]
theorem inner_f_e : (inner ℝ D.f D.e : ℝ) = 0 := inner_perp_self D.e
theorem inner_e_f : (inner ℝ D.e D.f : ℝ) = 0 := by rw [real_inner_comm]; exact D.inner_f_e
theorem inner_f_f : (inner ℝ D.f D.f : ℝ) = 1 := by
  rw [real_inner_self_eq_norm_sq, D.norm_f]; norm_num
theorem inner_e_e : (inner ℝ D.e D.e : ℝ) = 1 := by
  rw [real_inner_self_eq_norm_sq, D.he]; norm_num

theorem x0_eq : D.x0 = (D.u * Real.cos D.θ) • D.e + (D.u * Real.sin D.θ) • D.f := by
  unfold x0 rot f; rw [perp_smul]; module

theorem norm_x0 : ‖D.x0‖ = |D.u| := by
  unfold x0; rw [norm_rot, norm_smul, D.he, mul_one, Real.norm_eq_abs]

theorem inner_f_x0 : (inner ℝ D.f D.x0 : ℝ) = D.u * Real.sin D.θ := by
  rw [D.x0_eq, inner_add_right, inner_smul_right, inner_smul_right, D.inner_f_e, D.inner_f_f]
  ring

theorem aj_sub_ai : D.a D.j - D.a D.i = D.u • D.e := by
  simp only [a_apply, u]; rw [sub_smul]

theorem com1 : (D.m D.i + D.m D.j)⁻¹ • (D.m D.i • D.a D.i + D.m D.j • D.a D.j) = D.c1 • D.e := by
  have h := D.hM1.ne'
  unfold M1 at h
  simp only [a_apply, c1, M1]
  rw [smul_smul, smul_smul, ← add_smul, smul_smul]
  congr 1
  field_simp

theorem b_i : D.b D.i = D.c1 • D.e - (D.m D.j / D.M1) • D.x0 := by
  unfold b
  simp only [pairTurn, if_true]
  rw [D.aj_sub_ai, D.com1]
  rfl

theorem b_j : D.b D.j = D.c1 • D.e + (D.m D.i / D.M1) • D.x0 := by
  unfold b
  simp only [pairTurn, if_neg (Ne.symm D.hij), if_true]
  rw [D.aj_sub_ai, D.com1]
  rfl

theorem b_k : D.b D.k = D.v D.k • D.e := by
  unfold b
  simp only [pairTurn, if_neg (Ne.symm D.hik), if_neg (Ne.symm D.hjk)]
  rfl

theorem bj_sub_bi : D.b D.j - D.b D.i = D.x0 := by
  rw [D.b_i, D.b_j]
  have h := D.hM1.ne'
  have e : D.m D.i / D.M1 + D.m D.j / D.M1 = 1 := by
    rw [← add_div]; exact div_self h
  have : D.c1 • D.e + (D.m D.i / D.M1) • D.x0 - (D.c1 • D.e - (D.m D.j / D.M1) • D.x0)
      = (D.m D.i / D.M1 + D.m D.j / D.M1) • D.x0 := by module
  rw [this, e, one_smul]

theorem inner_f_bj : (inner ℝ D.f (D.b D.j) : ℝ) = D.βj := by
  rw [D.b_j, inner_add_right, inner_smul_right, inner_smul_right, D.inner_f_e, D.inner_f_x0]
  unfold βj; ring

theorem inner_f_bi : (inner ℝ D.f (D.b D.i) : ℝ) = D.βi := by
  rw [D.b_i, inner_sub_right, inner_smul_right, inner_smul_right, D.inner_f_e, D.inner_f_x0]
  unfold βi; ring

theorem βj_ne : D.βj ≠ 0 := by
  unfold βj
  have h1 := (D.hm D.i).ne'
  have h2 := D.hM1.ne'
  exact mul_ne_zero (div_ne_zero h1 h2) (mul_ne_zero D.hu D.hθ)

/-- `βi` is a negative multiple of `βj`. -/
theorem βi_eq : D.βi = -(D.m D.j / D.m D.i) * D.βj := by
  unfold βi βj
  have h1 := (D.hm D.i).ne'
  have h2 := D.hM1.ne'
  field_simp

theorem inner_f_w2 : (inner ℝ D.f D.w2 : ℝ) = -D.βj := by
  unfold w2
  rw [inner_sub_right, D.inner_f_bj, D.b_k, inner_smul_right, D.inner_f_e]; ring

theorem w2_ne : D.w2 ≠ 0 := by
  intro h
  have := D.inner_f_w2
  rw [h, inner_zero_right] at this
  exact D.βj_ne (by linarith)

theorem norm_w2_pos : 0 < ‖D.w2‖ := norm_pos_iff.mpr D.w2_ne

theorem norm_n2 : ‖D.n2‖ = 1 := norm_perp_unit D.w2_ne

theorem n2_eq : D.n2 = ‖D.w2‖⁻¹ • perp D.w2 := by
  unfold n2 unitVec; rw [perp_smul]

theorem inner_n2_w2 : (inner ℝ D.n2 D.w2 : ℝ) = 0 := by
  rw [D.n2_eq, inner_smul_left, inner_perp_self]; simp

theorem kAng_n2_w2 : kAng D.n2 D.w2 = -‖D.w2‖ := by
  unfold kAng
  rw [D.n2_eq, perp_smul, perp_perp, inner_smul_left, inner_neg_left,
    real_inner_self_eq_norm_sq]
  have := D.norm_w2_pos.ne'
  simp only [conj_trivial]
  field_simp

theorem cs_i : D.cs D.i = D.b D.i := by
  unfold cs
  simp only [pairTurn, if_neg D.hij, if_neg D.hik]

theorem cs_j : D.cs D.j = D.C2 - (D.m D.k / D.M2) • rot D.φ D.w2 := by
  unfold cs
  simp only [pairTurn, if_true]
  rfl

theorem cs_k : D.cs D.k = D.C2 + (D.m D.j / D.M2) • rot D.φ D.w2 := by
  unfold cs
  simp only [pairTurn, if_neg (Ne.symm D.hjk), if_true]
  rfl

theorem cosθ_ne : Real.cos D.θ ≠ 1 := by
  intro h
  have := Real.sin_sq_add_cos_sq D.θ
  rw [h] at this
  have h0 : Real.sin D.θ ^ 2 = 0 := by linarith
  exact D.hθ (pow_eq_zero_iff two_ne_zero |>.mp h0)

theorem cosφ_ne : Real.cos D.φ ≠ 1 := by
  intro h
  have := Real.sin_sq_add_cos_sq D.φ
  rw [h] at this
  have h0 : Real.sin D.φ ^ 2 = 0 := by linarith
  exact D.hφ (pow_eq_zero_iff two_ne_zero |>.mp h0)

theorem L1_ne : D.L1 ≠ 0 := by
  unfold L1
  have h1 := D.hμ1.ne'
  have h2 : |D.u| ≠ 0 := abs_ne_zero.mpr D.hu
  have h3 : 1 - Real.cos D.θ ≠ 0 := sub_ne_zero.mpr (Ne.symm D.cosθ_ne)
  exact div_ne_zero (mul_ne_zero (div_ne_zero h1 h2) D.hθ) h3

theorem L2_ne : D.L2 ≠ 0 := by
  unfold L2
  have h1 := D.hμ2.ne'
  have h2 := D.norm_w2_pos.ne'
  have h3 : 1 - Real.cos D.φ ≠ 0 := sub_ne_zero.mpr (Ne.symm D.cosφ_ne)
  exact div_ne_zero (mul_ne_zero (div_ne_zero h1 h2) D.hφ) h3

theorem norm_ue : ‖D.u • D.e‖ = |D.u| := by rw [norm_smul, D.he, mul_one, Real.norm_eq_abs]

theorem ue_ne : D.u • D.e ≠ 0 := by
  rw [← norm_pos_iff, D.norm_ue]; exact abs_pos.mpr D.hu

theorem turn1 : turnMap D.L1 (D.μ1 / ‖D.u • D.e‖) (D.u • D.e) = D.x0 := by
  rw [D.norm_ue]
  have h2 : |D.u| ≠ 0 := abs_ne_zero.mpr D.hu
  exact turnMap_rot (div_ne_zero D.hμ1.ne' h2) D.cosθ_ne _

theorem turn2 : turnMap D.L2 (D.μ2 / ‖D.w2‖) D.w2 = rot D.φ D.w2 :=
  turnMap_rot (div_ne_zero D.hμ2.ne' D.norm_w2_pos.ne') D.cosφ_ne _

end TP

end CollinearScattering
