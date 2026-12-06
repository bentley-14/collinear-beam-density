/-
Stage 1 of the two-passage construction: the configuration at time 0, its free-flight
separations in the past, the exact-incoming solution through it, and the angular momentum of
the first pair at time 0.
-/
import CollinearScattering.TPData
import CollinearScattering.PastEstimates

open Filter Topology Set

namespace CollinearScattering

theorem abs_add_sub_ge (a b c : ℝ) : |a| - |b| - |c| ≤ |a + b - c| := by
  have h1 : |a| ≤ |a + b - c| + |b| + |c| := by
    calc |a| = |(a + b - c) - b + c| := by ring_nf
      _ ≤ |(a + b - c) - b| + |c| := abs_add_le _ _
      _ ≤ |a + b - c| + |b| + |c| := by gcongr; exact abs_sub _ _
  linarith

namespace TP

variable (D : TP)

noncomputable def B0 : ℝ :=
  |D.c1| + |D.v D.k| + ‖D.w2‖ + 1 + |D.u| + |D.σ1| + |D.v D.k - D.v D.i| + |D.v D.k - D.v D.j|
noncomputable def gmin : ℝ := min |D.v D.k - D.v D.i| |D.v D.k - D.v D.j|
noncomputable def κ3 : ℝ := D.gmin * |D.βj| / (2 * |D.βj| + 8 * D.B0)
noncomputable def κ0 : ℝ := min |D.u| D.κ3
noncomputable def c₂ : ℝ := |D.u| + |D.σ1| + 1
noncomputable def Fc : ℝ := forceConst D.G (D.κ0 / 2) D.m
noncomputable def KL : ℝ :=
  D.μ1 * (|D.u| * |D.σ1| + 4 * D.Fc * D.c₂) / (D.κ0 / 2) ^ 3
    + D.c₂ * (D.G * D.m D.k) * (4 * D.c₂ / (D.κ3 / 2) ^ 3)
noncomputable def r1 (S1 : ℝ) : Pt := -(S1 * D.u) • D.e + D.σ1 • D.f
noncomputable def Q (S1 tA T σ : ℝ) : Fin 3 → Pt := fun l =>
  if l = D.i then -(D.m D.j / D.M1) • D.r1 S1
  else if l = D.j then (D.m D.i / D.M1) • D.r1 S1
  else (tA * (D.c1 - D.v D.k)) • D.e - T • D.w2 + σ • D.n2

theorem gmin_pos : 0 < D.gmin := by
  unfold gmin
  exact lt_min (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm D.hvik)))
    (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm D.hvjk)))

theorem gmin_le_B0 : D.gmin ≤ D.B0 := by
  unfold gmin B0
  have := min_le_left |D.v D.k - D.v D.i| |D.v D.k - D.v D.j|
  have h1 := abs_nonneg D.c1
  have h2 := abs_nonneg (D.v D.k)
  have h3 := norm_nonneg D.w2
  have h4 := abs_nonneg D.u
  have h5 := abs_nonneg D.σ1
  have h6 := abs_nonneg (D.v D.k - D.v D.j)
  linarith

theorem B0_pos : 0 < D.B0 := lt_of_lt_of_le D.gmin_pos D.gmin_le_B0

theorem κ3_pos : 0 < D.κ3 := by
  unfold κ3
  have h1 := D.gmin_pos
  have h2 : 0 < |D.βj| := abs_pos.mpr D.βj_ne
  have h3 := D.B0_pos
  positivity

theorem κ0_pos : 0 < D.κ0 := lt_min (abs_pos.mpr D.hu) D.κ3_pos
theorem κ0_le_u : D.κ0 ≤ |D.u| := min_le_left _ _
theorem κ0_le_κ3 : D.κ0 ≤ D.κ3 := min_le_right _ _
theorem c₂_pos : 0 < D.c₂ := by
  unfold c₂; have := abs_nonneg D.u; have := abs_nonneg D.σ1; linarith
theorem Fc_nonneg : 0 ≤ D.Fc :=
  forceConst_nonneg D.hG.le (fun l => (D.hm l).le) (half_pos D.κ0_pos)

theorem Q_i (S1 tA T σ : ℝ) : D.Q S1 tA T σ D.i = -(D.m D.j / D.M1) • D.r1 S1 := by
  simp only [Q, if_true]

theorem Q_j (S1 tA T σ : ℝ) : D.Q S1 tA T σ D.j = (D.m D.i / D.M1) • D.r1 S1 := by
  simp only [Q, if_neg (Ne.symm D.hij), if_true]

theorem Q_k (S1 tA T σ : ℝ) :
    D.Q S1 tA T σ D.k = (tA * (D.c1 - D.v D.k)) • D.e - T • D.w2 + σ • D.n2 := by
  simp only [Q, if_neg (Ne.symm D.hik), if_neg (Ne.symm D.hjk)]

theorem Qj_sub_Qi (S1 tA T σ : ℝ) : D.Q S1 tA T σ D.j - D.Q S1 tA T σ D.i = D.r1 S1 := by
  rw [D.Q_i, D.Q_j]
  have h := D.hM1.ne'
  have e : D.m D.i / D.M1 + D.m D.j / D.M1 = 1 := by
    rw [← add_div]; exact div_self h
  have : (D.m D.i / D.M1) • D.r1 S1 - -(D.m D.j / D.M1) • D.r1 S1
      = (D.m D.i / D.M1 + D.m D.j / D.M1) • D.r1 S1 := by module
  rw [this, e, one_smul]

theorem norm_r1_le {S1 : ℝ} (hS1 : 0 ≤ S1) : ‖D.r1 S1‖ ≤ S1 * |D.u| + |D.σ1| := by
  unfold r1
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, D.he, D.norm_f, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
    abs_mul, abs_of_nonneg hS1]
  linarith

theorem inner_f_r1 (S1 : ℝ) : (inner ℝ D.f (D.r1 S1) : ℝ) = D.σ1 := by
  unfold r1
  rw [inner_add_right, inner_smul_right, inner_smul_right, D.inner_f_e, D.inner_f_f]; ring

theorem inner_e_r1 (S1 : ℝ) : (inner ℝ D.e (D.r1 S1) : ℝ) = -(S1 * D.u) := by
  unfold r1
  rw [inner_add_right, inner_smul_right, inner_smul_right, D.inner_e_e, D.inner_e_f]; ring

theorem inner_perp_r1_e (S1 : ℝ) : (inner ℝ (perp (D.r1 S1)) D.e : ℝ) = -D.σ1 := by
  rw [inner_perp_left]
  have : (inner ℝ (perp D.e) (D.r1 S1) : ℝ) = D.σ1 := D.inner_f_r1 S1
  rw [this]

theorem frac_j_le : D.m D.j / D.M1 ≤ 1 := by
  rw [div_le_one D.hM1]; unfold M1; linarith [D.hm D.i]

theorem frac_i_le : D.m D.i / D.M1 ≤ 1 := by
  rw [div_le_one D.hM1]; unfold M1; linarith [D.hm D.j]

theorem frac_j_nonneg : 0 ≤ D.m D.j / D.M1 := div_nonneg (D.hm _).le D.hM1.le
theorem frac_i_nonneg : 0 ≤ D.m D.i / D.M1 := div_nonneg (D.hm _).le D.hM1.le

set_option maxHeartbeats 800000 in
/-- Free-flight separation of the third body from a point `Ql` moving with a different speed. -/
theorem far_pair {S1 tA T Sg σ : ℝ} (hT : 1 ≤ T) (htA0 : 0 ≤ tA) (htA : tA ≤ T)
    (hσ : |σ| ≤ Sg) (hSg : Sg + |D.σ1| ≤ T * |D.βj| / 2) (hSgT : Sg ≤ T)
    {Ql : Pt} {g' t : ℝ} (hQl : ‖Ql‖ ≤ T * (|D.u| + |D.σ1|))
    (hfQ : |(inner ℝ D.f Ql : ℝ)| ≤ |D.σ1|) (hg : D.gmin ≤ |g'|) :
    D.κ3 * (T + |t|) ≤ ‖(D.Q S1 tA T σ D.k - Ql) + t • (g' • D.e)‖ := by
  have hT0 : 0 < T := by linarith
  obtain ⟨y, hy⟩ : ∃ y : Pt, y = (D.Q S1 tA T σ D.k - Ql) + t • (g' • D.e) := ⟨_, rfl⟩
  rw [← hy]
  have hβ : 0 < |D.βj| := abs_pos.mpr D.βj_ne
  have hfk : (inner ℝ D.f (D.Q S1 tA T σ D.k) : ℝ) = T * D.βj + σ * (inner ℝ D.f D.n2 : ℝ) := by
    rw [D.Q_k, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_smul_right, D.inner_f_e, D.inner_f_w2]
    ring
  have hfn : |(inner ℝ D.f D.n2 : ℝ)| ≤ 1 := by
    have := abs_real_inner_le_norm D.f D.n2
    rw [D.norm_f, D.norm_n2] at this; linarith
  have h1 : T * |D.βj| / 2 ≤ ‖y‖ := by
    have hin : (inner ℝ D.f y : ℝ) = T * D.βj + σ * (inner ℝ D.f D.n2 : ℝ) - (inner ℝ D.f Ql : ℝ) := by
      rw [hy, inner_add_right, inner_sub_right, hfk, inner_smul_right, inner_smul_right,
        D.inner_f_e]
      ring
    have hle : |(inner ℝ D.f y : ℝ)| ≤ ‖y‖ := by
      have := abs_real_inner_le_norm D.f y
      rw [D.norm_f, one_mul] at this; exact this
    rw [hin] at hle
    have hσn : |σ * (inner ℝ D.f D.n2 : ℝ)| ≤ Sg := by
      rw [abs_mul]
      calc |σ| * |(inner ℝ D.f D.n2 : ℝ)| ≤ Sg * 1 :=
            mul_le_mul hσ hfn (abs_nonneg _) ((abs_nonneg _).trans hσ)
        _ = Sg := mul_one _
    have habs : |T * D.βj| = T * |D.βj| := by rw [abs_mul, abs_of_pos hT0]
    have := abs_add_sub_ge (T * D.βj) (σ * (inner ℝ D.f D.n2 : ℝ)) (inner ℝ D.f Ql : ℝ)
    rw [habs] at this
    linarith
  have h2 : D.gmin * |t| - T * D.B0 ≤ ‖y‖ := by
    have hn1 : ‖t • (g' • D.e)‖ = |t| * |g'| := by
      rw [norm_smul, norm_smul, D.he, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    have hn2 : ‖t • (g' • D.e)‖ ≤ ‖y‖ + ‖D.Q S1 tA T σ D.k - Ql‖ := by
      have := norm_sub_le y (D.Q S1 tA T σ D.k - Ql)
      rw [hy, add_sub_cancel_left] at this
      rw [hy]; exact this
    have hQk : ‖D.Q S1 tA T σ D.k‖ ≤ T * (|D.c1| + |D.v D.k|) + T * ‖D.w2‖ + Sg := by
      rw [D.Q_k]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_smul, D.he, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg htA0]
        exact mul_le_mul htA (abs_sub _ _) (abs_nonneg _) hT0.le
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hT0]
      · rw [norm_smul, D.norm_n2, mul_one, Real.norm_eq_abs]; exact hσ
    have hQkl : ‖D.Q S1 tA T σ D.k - Ql‖
        ≤ T * (|D.c1| + |D.v D.k|) + T * ‖D.w2‖ + Sg + T * (|D.u| + |D.σ1|) :=
      (norm_sub_le _ _).trans (add_le_add hQk hQl)
    have hgt : D.gmin * |t| ≤ |t| * |g'| := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hg (abs_nonneg _)
    have hB : T * (|D.c1| + |D.v D.k|) + T * ‖D.w2‖ + Sg + T * (|D.u| + |D.σ1|) ≤ T * D.B0 := by
      have e : T * D.B0 = T * (|D.c1| + |D.v D.k|) + T * ‖D.w2‖ + T + T * (|D.u| + |D.σ1|)
          + T * (|D.v D.k - D.v D.i| + |D.v D.k - D.v D.j|) := by unfold B0; ring
      have : 0 ≤ T * (|D.v D.k - D.v D.i| + |D.v D.k - D.v D.j|) := by positivity
      linarith
    linarith
  have hB0 := D.B0_pos
  have hgm := D.gmin_pos
  have key := linear_lower_of_far (A := T * |D.βj| / 2) (g := D.gmin) (B := T * D.B0)
    (τ := |t|) (by positivity) hgm (by positivity) (abs_nonneg _) h1 h2
  have e1 : D.gmin * (T * |D.βj| / 2) / (2 * (T * |D.βj| / 2 + 2 * (T * D.B0))) = D.κ3 := by
    unfold κ3; field_simp; ring
  have e2 : T ≤ (T * |D.βj| / 2 + 2 * (T * D.B0)) / D.gmin := by
    rw [le_div_iff₀ hgm]
    have h3 : T * D.gmin ≤ T * D.B0 := mul_le_mul_of_nonneg_left D.gmin_le_B0 hT0.le
    have h4 : 0 ≤ T * |D.βj| := by positivity
    have h5 : 0 ≤ T * D.B0 := by positivity
    linarith
  rw [e1] at key
  refine le_trans ?_ key
  exact mul_le_mul_of_nonneg_left (by linarith) D.κ3_pos.le

/-- Free-flight separations in the past. -/
theorem free_sep {S1 tA T Sg σ : ℝ} (hS1 : 1 ≤ S1) (hS1T : S1 ≤ T) (htA0 : 0 ≤ tA)
    (htA : tA ≤ T) (hσ : |σ| ≤ Sg) (hSg : Sg + |D.σ1| ≤ T * |D.βj| / 2) (hSgT : Sg ≤ T)
    {t : ℝ} (ht : t ≤ 0) :
    Sep3 (D.Q S1 tA T σ + t • D.a) (|D.u| * (S1 + |t|)) (D.κ3 * (T + |t|)) D.i D.j D.k := by
  have hT : 1 ≤ T := hS1.trans hS1T
  have hS0 : 0 ≤ S1 := by linarith
  have hr1 : ‖D.r1 S1‖ ≤ T * (|D.u| + |D.σ1|) := by
    refine (D.norm_r1_le hS0).trans ?_
    have h1 : S1 * |D.u| ≤ T * |D.u| := mul_le_mul_of_nonneg_right hS1T (abs_nonneg _)
    have h2 : |D.σ1| ≤ T * |D.σ1| := le_mul_of_one_le_left (abs_nonneg _) hT
    linarith
  refine ⟨?_, ?_, ?_⟩
  · -- the pair (i, j)
    have e : (D.Q S1 tA T σ + t • D.a) D.j - (D.Q S1 tA T σ + t • D.a) D.i
        = D.r1 S1 + t • (D.u • D.e) := by
      simp only [Pi.add_apply, Pi.smul_apply]
      rw [← D.Qj_sub_Qi S1 tA T σ, ← D.aj_sub_ai, smul_sub]; abel
    rw [e]
    have hin : (inner ℝ D.e (D.r1 S1 + t • (D.u • D.e)) : ℝ) = -((S1 + |t|) * D.u) := by
      rw [inner_add_right, D.inner_e_r1, inner_smul_right, inner_smul_right, D.inner_e_e,
        abs_of_nonpos ht]
      ring
    have hle := abs_real_inner_le_norm D.e (D.r1 S1 + t • (D.u • D.e))
    rw [D.he, one_mul, hin, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ S1 + |t|)] at hle
    linarith
  · -- the pair (i, k)
    have e : (D.Q S1 tA T σ + t • D.a) D.k - (D.Q S1 tA T σ + t • D.a) D.i
        = (D.Q S1 tA T σ D.k - D.Q S1 tA T σ D.i) + t • ((D.v D.k - D.v D.i) • D.e) := by
      simp only [Pi.add_apply, Pi.smul_apply, a_apply]
      rw [sub_smul, smul_sub]; abel
    rw [e]
    refine D.far_pair hT htA0 htA hσ hSg hSgT ?_ ?_ (min_le_left _ _)
    · rw [D.Q_i, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg D.frac_j_nonneg]
      calc D.m D.j / D.M1 * ‖D.r1 S1‖ ≤ 1 * ‖D.r1 S1‖ :=
            mul_le_mul_of_nonneg_right D.frac_j_le (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hr1
    · rw [D.Q_i, inner_smul_right, D.inner_f_r1, abs_mul, abs_neg, abs_of_nonneg D.frac_j_nonneg]
      calc D.m D.j / D.M1 * |D.σ1| ≤ 1 * |D.σ1| :=
            mul_le_mul_of_nonneg_right D.frac_j_le (abs_nonneg _)
        _ = _ := one_mul _
  · -- the pair (j, k)
    have e : (D.Q S1 tA T σ + t • D.a) D.k - (D.Q S1 tA T σ + t • D.a) D.j
        = (D.Q S1 tA T σ D.k - D.Q S1 tA T σ D.j) + t • ((D.v D.k - D.v D.j) • D.e) := by
      simp only [Pi.add_apply, Pi.smul_apply, a_apply]
      rw [sub_smul, smul_sub]; abel
    rw [e]
    refine D.far_pair hT htA0 htA hσ hSg hSgT ?_ ?_ (min_le_right _ _)
    · rw [D.Q_j, norm_smul, Real.norm_eq_abs, abs_of_nonneg D.frac_i_nonneg]
      calc D.m D.i / D.M1 * ‖D.r1 S1‖ ≤ 1 * ‖D.r1 S1‖ :=
            mul_le_mul_of_nonneg_right D.frac_i_le (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hr1
    · rw [D.Q_j, inner_smul_right, D.inner_f_r1, abs_mul, abs_of_nonneg D.frac_i_nonneg]
      calc D.m D.i / D.M1 * |D.σ1| ≤ 1 * |D.σ1| :=
            mul_le_mul_of_nonneg_right D.frac_i_le (abs_nonneg _)
        _ = _ := one_mul _

/-- The exact-incoming solution through the configuration `Q`, with what stage 1 knows of it. -/
structure Start (D : TP) (rc S1 tA T σ : ℝ) (X : ℝ → PS 3) : Prop where
  sol : IsCutSolution D.G D.m rc X
  pos0 : (X 0).1 = D.Q S1 tA T σ
  vel0 : ‖(X 0).2 - D.a‖ ≤ 2 * D.Fc / S1
  lim : ∀ l, Tendsto (fun t => (X t).2 l) atBot (𝓝 (D.a l))
  sep : ∀ t, t ≤ 0 → ∀ p q, p ≠ q → D.κ0 / 2 * (S1 + |t|) ≤ ‖(X t).1 q - (X t).1 p‖
  vel : ∀ t, t ≤ 0 → ‖(X t).2 - D.a‖ ≤ 2 * D.Fc / S1
  ang : |kAng (relPos X D.i D.j 0) (relVel X D.i D.j 0) - D.L1| ≤ D.KL * (1 / S1 + S1 / T)
  scat : ∀ c : Fin 3 → Pt, (∀ t, 0 ≤ t → ∀ p q, p ≠ q → rc ≤ ‖(X t).1 q - (X t).1 p‖) →
    (∀ l, Tendsto (fun t => (X t).2 l) atTop (𝓝 (c l))) → Scatters D.G D.m D.a c

set_option maxHeartbeats 1600000 in
theorem exists_start {S1 tA T Sg σ rc : ℝ} (hS1 : 1 ≤ S1) (hS1T : S1 ≤ T) (htA0 : 0 ≤ tA)
    (htA : tA ≤ T) (hσ : |σ| ≤ Sg) (hSg : Sg + |D.σ1| ≤ T * |D.βj| / 2) (hSgT : Sg ≤ T)
    (hR1 : 8 * D.Fc ≤ D.κ0 * S1) (hR2 : 4 * lipConst D.G D.κ0 D.m ≤ S1)
    (hrc0 : 0 < rc) (hrc : rc ≤ D.κ0 / 2 * S1)
    (hεκ : 8 * D.Fc ≤ D.κ3 * S1) (hε1 : 4 * D.Fc ≤ S1) :
    ∃ X, D.Start rc S1 tA T σ X := by
  have hS0 : 0 < S1 := by linarith
  have hT0 : 0 < T := by linarith
  have S : SetupH D.G D.κ0 S1 D.m (D.Q S1 tA T σ) D.a :=
    { hG := D.hG.le, hm := fun l => (D.hm l).le, hκ := D.κ0_pos, hR := hS1,
      hfree := by
        intro t ht p q hpq
        have hs := D.free_sep hS1 hS1T htA0 htA hσ hSg hSgT ht
        have h1 : D.κ0 * (S1 + |t|) ≤ |D.u| * (S1 + |t|) :=
          mul_le_mul_of_nonneg_right D.κ0_le_u (by positivity)
        have h2 : D.κ0 * (S1 + |t|) ≤ D.κ3 * (T + |t|) :=
          mul_le_mul D.κ0_le_κ3 (by linarith) (by positivity) D.κ3_pos.le
        have := hs.all D.hij D.hjk D.hik h1 h2 p q hpq
        have e : (D.Q S1 tA T σ + t • D.a) q - (D.Q S1 tA T σ + t • D.a) p
            = (D.Q S1 tA T σ q - D.Q S1 tA T σ p) + t • (D.a q - D.a p) := by
          simp only [Pi.add_apply, Pi.smul_apply]; rw [smul_sub]; abel
        rw [e] at this; exact this
      hR1 := hR1, hR2 := hR2 }
  obtain ⟨X, hX, hpos0, hvel0, hlim, hsep, hvel, hscat⟩ := exists_cut_of_setupH S hrc0 hrc
  refine ⟨X, hX, hpos0, hvel0, hlim, hsep, hvel, ?_, hscat⟩
  have hFc := D.Fc_nonneg
  have hεv : 2 * (2 * D.Fc / S1) ≤ D.κ3 / 2 := by
    have : 2 * (2 * D.Fc / S1) = 4 * D.Fc / S1 := by ring
    rw [this, div_le_iff₀ hS0]; linarith
  have hεv1 : 2 * (2 * D.Fc / S1) ≤ 1 := by
    have : 2 * (2 * D.Fc / S1) = 4 * D.Fc / S1 := by ring
    rw [this, div_le_iff₀ hS0]; linarith
  have hεv0 : 0 ≤ 2 * D.Fc / S1 := by positivity
  have hsep3 : ∀ t, t ≤ 0 →
      Sep3 (X t).1 (D.κ0 / 2 * (S1 + |t|)) (D.κ3 / 2 * (T + |t|)) D.i D.j D.k := by
    intro t ht
    have hs := D.free_sep hS1 hS1T htA0 htA hσ hSg hSgT ht
    have hdev := past_pos_dev hX hvel ht
    rw [hpos0] at hdev
    have hd : ∀ l, ‖(X t).1 l - (D.Q S1 tA T σ + t • D.a) l‖ ≤ 2 * D.Fc / S1 * |t| :=
      fun l => (norm_le_pi_norm ((X t).1 - (D.Q S1 tA T σ + t • D.a)) l).trans hdev
    have hfar : ∀ l, D.κ3 * (T + |t|)
        ≤ ‖(D.Q S1 tA T σ + t • D.a) D.k - (D.Q S1 tA T σ + t • D.a) l‖ →
        D.κ3 / 2 * (T + |t|) ≤ ‖(X t).1 D.k - (X t).1 l‖ := by
      intro l hl
      have h3 := norm_le_insert' ((D.Q S1 tA T σ + t • D.a) D.k - (D.Q S1 tA T σ + t • D.a) l)
        ((X t).1 D.k - (X t).1 l)
      have e : (D.Q S1 tA T σ + t • D.a) D.k - (D.Q S1 tA T σ + t • D.a) l
          - ((X t).1 D.k - (X t).1 l)
          = ((X t).1 l - (D.Q S1 tA T σ + t • D.a) l)
            - ((X t).1 D.k - (D.Q S1 tA T σ + t • D.a) D.k) := by abel
      rw [e] at h3
      have h4 := norm_sub_le ((X t).1 l - (D.Q S1 tA T σ + t • D.a) l)
        ((X t).1 D.k - (D.Q S1 tA T σ + t • D.a) D.k)
      have h5 := hd l
      have h6 := hd D.k
      have h7 : 2 * (2 * D.Fc / S1) * |t| ≤ D.κ3 / 2 * |t| :=
        mul_le_mul_of_nonneg_right hεv (abs_nonneg _)
      have h8 : 0 ≤ D.κ3 * T := mul_nonneg D.κ3_pos.le hT0.le
      linarith
    exact ⟨hsep t ht D.i D.j D.hij, hfar D.i hs.2.1, hfar D.j hs.2.2⟩
  have hr0eq : D.r1 S1 = relPos X D.i D.j 0 := by
    unfold relPos; rw [hpos0, D.Qj_sub_Qi]
  have hr1c : ‖D.r1 S1‖ ≤ D.c₂ * S1 := by
    refine (D.norm_r1_le hS0.le).trans ?_
    unfold c₂
    have : |D.σ1| ≤ |D.σ1| * S1 := le_mul_of_one_le_right (abs_nonneg _) hS1
    linarith
  have hc2 : |D.u| + 2 * (2 * D.Fc / S1) ≤ D.c₂ := by
    unfold c₂; linarith [abs_nonneg D.σ1]
  have hrc3 : rc ≤ D.κ3 / 2 * T :=
    hrc.trans (mul_le_mul (by linarith [D.κ0_le_κ3]) hS1T hS0.le (by linarith [D.κ3_pos]))
  have hang := past_angular hX D.hij D.hjk D.hik D.hG.le (fun l => (D.hm l).le) D.he (v := D.v)
    (κ₁ := D.κ0 / 2) (κ₃ := D.κ3 / 2) (S := S1) (T := T) (εv := 2 * D.Fc / S1) (c₂ := D.c₂)
    (half_pos D.κ0_pos) (half_pos D.κ3_pos) hS0 hS1T hrc hrc3 hsep3 hvel hlim (r₀ := D.r1 S1)
    (u := D.u) (μ := D.μ1) hr0eq rfl rfl hr1c hc2
  rw [D.inner_perp_r1_e] at hang
  have eL : D.u * -D.σ1 = D.L1 := by
    unfold σ1; have := D.hu; field_simp
  rw [eL, abs_neg] at hang
  rw [← hr0eq]
  refine hang.trans ?_
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ,
      K1 = D.μ1 * (|D.u| * |D.σ1| + 4 * D.Fc * D.c₂) / (D.κ0 / 2) ^ 3 := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2 : ℝ,
      K2 = D.c₂ * (D.G * D.m D.k) * (4 * D.c₂ / (D.κ3 / 2) ^ 3) := ⟨_, rfl⟩
  have hκ0 := D.κ0_pos
  have hκ3 := D.κ3_pos
  have hc₂ := D.c₂_pos
  have hμ1 := D.hμ1
  have hG := D.hG
  have hmk := D.hm D.k
  have hK1n : 0 ≤ K1 := by rw [hK1]; positivity
  have hK2n : 0 ≤ K2 := by rw [hK2]; positivity
  have eKL : D.KL = K1 + K2 := by unfold KL; rw [hK1, hK2]
  have hn : 2 * (2 * D.Fc / S1) * ‖D.r1 S1‖ ≤ 4 * D.Fc * D.c₂ := by
    have h1 : 2 * (2 * D.Fc / S1) * ‖D.r1 S1‖ ≤ 2 * (2 * D.Fc / S1) * (D.c₂ * S1) :=
      mul_le_mul_of_nonneg_left hr1c (by positivity)
    have e : 2 * (2 * D.Fc / S1) * (D.c₂ * S1) = 4 * D.Fc * D.c₂ := by field_simp; ring
    linarith
  have t1 : D.μ1 * (|D.u| * |D.σ1| + 2 * (2 * D.Fc / S1) * ‖D.r1 S1‖) / (D.κ0 / 2) ^ 3
      * (1 / (2 * S1)) ≤ K1 * (1 / S1) := by
    rw [hK1]
    refine mul_le_mul ?_ (one_div_le_one_div_of_le hS0 (by linarith)) (by positivity)
      (by positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hμ1.le)
      (by positivity)
  have t2 : ‖D.r1 S1‖ * (D.G * D.m D.k) * (4 * D.c₂ / (D.κ3 / 2) ^ 3) * T⁻¹
      ≤ K2 * (S1 / T) := by
    have e : K2 * (S1 / T) = D.c₂ * S1 * (D.G * D.m D.k) * (4 * D.c₂ / (D.κ3 / 2) ^ 3) * T⁻¹ := by
      rw [hK2, div_eq_mul_inv]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hT0.le)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right hr1c (by positivity)
  rw [eKL]
  have h3 : 0 ≤ K1 * (S1 / T) := by positivity
  have h4 : 0 ≤ K2 * (1 / S1) := by positivity
  have e : (K1 + K2) * (1 / S1 + S1 / T)
      = K1 * (1 / S1) + K2 * (S1 / T) + K1 * (S1 / T) + K2 * (1 / S1) := by ring
  rw [e]
  linarith

theorem norm_Q_sub (S1 tA T σ σ' : ℝ) : ‖D.Q S1 tA T σ - D.Q S1 tA T σ'‖ ≤ |σ - σ'| := by
  rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
  intro l
  simp only [Pi.sub_apply, Q]
  split_ifs
  · simp
  · simp
  · have : (tA * (D.c1 - D.v D.k)) • D.e - T • D.w2 + σ • D.n2
        - ((tA * (D.c1 - D.v D.k)) • D.e - T • D.w2 + σ' • D.n2) = (σ - σ') • D.n2 := by module
    rw [this, norm_smul, D.norm_n2, mul_one, Real.norm_eq_abs]

/-- The state at time 0 depends Lipschitz continuously on the transverse offset `σ`. -/
theorem Start.lip {rc S1 tA T σ σ' : ℝ} {X X' : ℝ → PS 3} (h : D.Start rc S1 tA T σ X)
    (h' : D.Start rc S1 tA T σ' X') (hS1 : 1 ≤ S1) (hrc : rc ≤ D.κ0 / 2 * S1)
    (hL : 4 * lipK D.G (D.κ0 / 2) D.m ≤ S1) :
    ‖X 0 - X' 0‖ ≤ (1 + 2 * lipK D.G (D.κ0 / 2) D.m / S1) * |σ - σ'| := by
  have hS0 : 0 < S1 := by linarith
  have hK : 0 ≤ lipK D.G (D.κ0 / 2) D.m :=
    lipK_nonneg D.hG.le (fun l => (D.hm l).le) (half_pos D.κ0_pos)
  have hrcsep : ∀ {Y : ℝ → PS 3} {s : ℝ},
      (∀ t, t ≤ 0 → ∀ p q, p ≠ q → D.κ0 / 2 * (S1 + |t|) ≤ ‖(Y t).1 q - (Y t).1 p‖) →
      ∀ t, t ≤ 0 → ∀ p q : Fin 3, p ≠ q → rc ≤ ‖(Y t).1 q - (Y t).1 p‖ := by
    intro Y _ hY t ht p q hpq
    refine le_trans (hrc.trans ?_) (hY t ht p q hpq)
    exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg t]) (half_pos D.κ0_pos).le
  have hpd := past_diff (q := fun t => (X t).1) (p := fun t => (X t).2)
    (q' := fun t => (X' t).1) (p' := fun t => (X' t).2) (a := D.a) (G := D.G) (m := D.m)
    (fun t _ => h.sol.hasDerivAt_fst t)
    (fun t ht => by
      have := h.sol.hasDerivAt_snd t
      rwa [accelCut_eq (hrcsep (s := 0) h.sep t ht)] at this)
    (fun t _ => h'.sol.hasDerivAt_fst t)
    (fun t ht => by
      have := h'.sol.hasDerivAt_snd t
      rwa [accelCut_eq (hrcsep (s := 0) h'.sep t ht)] at this)
    D.hG.le (fun l => (D.hm l).le) (half_pos D.κ0_pos) hS1 h.sep h'.sep
    (tendsto_pi_nhds.mpr h.lim) (tendsto_pi_nhds.mpr h'.lim) h.vel h'.vel hL
  beta_reduce at hpd
  have hq : ‖(X 0).1 - (X' 0).1‖ ≤ |σ - σ'| := by
    rw [h.pos0, h'.pos0]; exact D.norm_Q_sub S1 tA T σ σ'
  have hp : ‖(X 0).2 - (X' 0).2‖ ≤ 2 * lipK D.G (D.κ0 / 2) D.m / S1 * |σ - σ'| := by
    refine hpd.trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by positivity)) hS0.le
  have hd0 : 0 ≤ 2 * lipK D.G (D.κ0 / 2) D.m / S1 * |σ - σ'| := by positivity
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · change ‖(X 0).1 - (X' 0).1‖ ≤ _
    linarith
  · change ‖(X 0).2 - (X' 0).2‖ ≤ _
    have : 0 ≤ |σ - σ'| := abs_nonneg _
    linarith

end TP

end CollinearScattering
