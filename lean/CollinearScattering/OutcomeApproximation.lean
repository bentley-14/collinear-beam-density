/-
The scaled outcome map of the family approximates the block-diagonal linear map.
-/
import CollinearScattering.OutcomeLinearMap

open Filter Topology Set

namespace CollinearScattering

variable {n : ℕ}

/-- Scaled coordinates of an outcome `c`, with the pinned slots filled from `θ`. -/
noncomputable def PhiC (g ω : ℝ) (e : Pt) (v : Fin n → ℝ) (i0 i1 : Fin n) (θ : PE n)
    (c : Fin n → Pt) : PE n :=
  (fun k => if k = i0 then θ.1 k else (inner ℝ (perp e) (c k - beam e v k) : ℝ) / g,
   fun k => if k = i0 ∨ k = i1 then θ.2 k
     else ω⁻¹ * ((inner ℝ e (c k - beam e v k) : ℝ) / g ^ 2))

set_option maxHeartbeats 1600000 in
theorem approx_core {g umin umax ω ε cr : ℝ} {m v : Fin n → ℝ} {e : Pt} {i0 i1 : Fin n}
    (he : ‖e‖ = 1) (hg : 0 < g) (hm : ∀ j, 0 ≤ m j) (hu : 0 < umin)
    (hvmin : ∀ i l, l ≠ i → umin ≤ |v l - v i|) (hvmax : ∀ i l, |v l - v i| ≤ umax)
    (hω : 1 ≤ ω) (hε : 0 < ε) (hεω : 512 * ω * ε ≤ umin)
    (hL : 4 * lipK g (umin / 16) m ≤ 1) (hC16 : 16 * forceConst g (umin / 16) m ≤ umin / 16)
    (hT : (∑ l, m l) * (48 * ε / umin ^ 4) + g * remConst 1 (umin / 16) 1 m * (2 * ω) ≤ cr)
    (hLL : (∑ k, Mk m v k) * (2 * (∑ l, m l) * (twoPtC umin umax * ((1 + ω) * ε)))
        + ω⁻¹ * (2 * ((∑ k, Mk m v k) * (32 * forceConst 1 (umin / 8) m / (umin / 8) ^ 3
          + 4 * lipK 1 (umin / 8) m / (umin / 8) ^ 2)))
        + 4 * g * (∑ k, cH 1 (umin / 16) m v k) ≤ cr)
    {θ θ' : PE n} (hθ : ‖θ‖ < ε) (hθ' : ‖θ'‖ < ε) {c c' : Fin n → Pt}
    (h : Sol g m e v umin (ω • mX i0 i1 θ.2) (v + mY i0 θ.1) c)
    (h' : Sol g m e v umin (ω • mX i0 i1 θ'.2) (v + mY i0 θ'.1) c') :
    ‖PhiC g ω e v i0 i1 θ c - PhiC g ω e v i0 i1 θ' c' - Afun m v e i0 i1 (θ - θ')‖
      ≤ cr * ‖θ - θ'‖ := by
  have hω0 : 0 < ω := lt_of_lt_of_le one_pos hω
  have hM : 0 ≤ ∑ l, m l := Finset.sum_nonneg fun l _ => hm l
  have hMK : 0 ≤ ∑ k, Mk m v k := Finset.sum_nonneg fun k _ => Mk_nonneg m v k
  have hκ16 : 0 < umin / 16 := by positivity
  have hCH : 0 ≤ ∑ k, cH 1 (umin / 16) m v k :=
    Finset.sum_nonneg fun k _ => cH_one_nonneg hκ16 hm v k
  have hR1 : 0 ≤ remConst 1 (umin / 16) 1 m := by
    have hC := forceConst_nonneg (G := 1) (m := m) zero_le_one hm hκ16
    have hLk := lipK_nonneg (G := 1) (m := m) zero_le_one hm hκ16
    unfold remConst; positivity
  have humax : 0 ≤ umax := (abs_nonneg _).trans (hvmax i0 i0)
  have h2C : 0 ≤ twoPtC umin umax := by unfold twoPtC; positivity
  have hF8 := forceConst_nonneg (G := 1) (m := m) zero_le_one hm (by positivity : 0 < umin / 8)
  have hL8 := lipK_nonneg (G := 1) (m := m) zero_le_one hm (by positivity : 0 < umin / 8)
  have hcr : 0 ≤ cr := le_trans (by positivity) hT
  obtain ⟨D, hD⟩ : ∃ D, D = ‖θ - θ'‖ := ⟨_, rfl⟩
  rw [← hD]
  have hD0 : 0 ≤ D := by rw [hD]; exact norm_nonneg _
  have hD2ε : D ≤ 2 * ε := by
    rw [hD]; exact (norm_sub_le _ _).trans (by linarith)
  have hεs : ε ≤ umin / 512 := by nlinarith
  have hωε : ω * ε ≤ umin / 512 := by linarith
  -- offsets
  obtain ⟨y, hy⟩ : ∃ y, y = v + mY i0 θ.1 := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y', y' = v + mY i0 θ'.1 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = ω • mX i0 i1 θ.2 := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = ω • mX i0 i1 θ'.2 := ⟨_, rfl⟩
  rw [← hx, ← hy] at h
  rw [← hx', ← hy'] at h'
  have hyv : ‖y - v‖ ≤ ε := by
    rw [hy, add_sub_cancel_left]
    exact (norm_mY_le i0 θ.1).trans ((norm_fst_le θ).trans hθ.le)
  have hyv' : ‖y' - v‖ ≤ ε := by
    rw [hy', add_sub_cancel_left]
    exact (norm_mY_le i0 θ'.1).trans ((norm_fst_le θ').trans hθ'.le)
  have hxn : ‖x‖ ≤ ω * ε := by
    rw [hx, norm_smul, Real.norm_of_nonneg hω0.le]
    exact mul_le_mul_of_nonneg_left
      ((norm_mX_le i0 i1 θ.2).trans ((norm_snd_le θ).trans hθ.le)) hω0.le
  have hxn' : ‖x'‖ ≤ ω * ε := by
    rw [hx', norm_smul, Real.norm_of_nonneg hω0.le]
    exact mul_le_mul_of_nonneg_left
      ((norm_mX_le i0 i1 θ'.2).trans ((norm_snd_le θ').trans hθ'.le)) hω0.le
  have hyy : y - y' = mY i0 (θ - θ').1 := by
    have e0 : (θ - θ').1 = θ.1 - θ'.1 := rfl
    rw [hy, hy', e0, mY_sub, add_sub_add_left_eq_sub]
  have hxx : x - x' = ω • mX i0 i1 (θ - θ').2 := by
    have e0 : (θ - θ').2 = θ.2 - θ'.2 := rfl
    rw [hx, hx', e0, mX_sub, smul_sub]
  have hyyn : ‖y - y'‖ ≤ D := by
    rw [hyy, hD]; exact (norm_mY_le i0 _).trans (norm_fst_le _)
  have hxxn : ‖x - x'‖ ≤ ω * D := by
    rw [hxx, norm_smul, Real.norm_of_nonneg hω0.le, hD]
    exact mul_le_mul_of_nonneg_left ((norm_mX_le i0 i1 _).trans (norm_snd_le _)) hω0.le
  obtain ⟨β, hβdef⟩ : ∃ β, β = ‖conf e x y - conf e x' y'‖ := ⟨_, rfl⟩
  have hβ1 : β ≤ 2 * ω * D := by
    rw [hβdef]
    refine (norm_conf_sub_le he x y x' y').trans ?_
    nlinarith
  have hβ0 : 0 ≤ β := by rw [hβdef]; exact norm_nonneg _
  have hβ2 : ‖conf e x y - conf e x' y'‖ ≤ umin / 16 / 8 := by
    rw [← hβdef]; nlinarith
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · -- transverse block
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    by_cases hk : k = i0
    · simp [PhiC, Afun, hk]; positivity
    · have key := T_est he hg hm hu hvmin (ρ := ε) (by linarith) hyv (by linarith) hyv'
        (by linarith) hL hC16 hβ2 h h' k
      rw [hyy, ← hβdef] at key
      have e1 : (PhiC g ω e v i0 i1 θ c - PhiC g ω e v i0 i1 θ' c'
          - Afun m v e i0 i1 (θ - θ')).1 k
          = (inner ℝ (perp e) (c k - beam e v k) : ℝ) / g
            - (inner ℝ (perp e) (c' k - beam e v k) : ℝ) / g
            - Dlin m v (mY i0 (θ - θ').1) k := by
        simp [PhiC, Afun, hk]
      rw [e1, Real.norm_eq_abs]
      refine key.trans ?_
      rw [← hyy]
      calc (∑ l, m l) * (48 * ε / umin ^ 4 * ‖y - y'‖)
            + g * remConst 1 (umin / 16) 1 m * β
          ≤ (∑ l, m l) * (48 * ε / umin ^ 4 * D)
            + g * remConst 1 (umin / 16) 1 m * (2 * ω * D) := by gcongr
        _ = ((∑ l, m l) * (48 * ε / umin ^ 4)
            + g * remConst 1 (umin / 16) 1 m * (2 * ω)) * D := by ring
        _ ≤ cr * D := mul_le_mul_of_nonneg_right hT hD0
  · -- longitudinal block
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    by_cases hk : k = i0 ∨ k = i1
    · simp [PhiC, Afun, hk]; positivity
    · have key := L_est he hg hm hu hvmin (ρ := ω * ε) hvmax (by linarith)
        (hyv.trans (by linarith)) hxn (hyv'.trans (by linarith)) hxn' hL hC16 hβ2 h h' k
      rw [← hβdef] at key
      have hN : Nlin m v (x - x') k = ω * Nlin m v (mX i0 i1 (θ - θ').2) k := by
        rw [hxx, Nlin_smul]
      have e1 : (PhiC g ω e v i0 i1 θ c - PhiC g ω e v i0 i1 θ' c'
          - Afun m v e i0 i1 (θ - θ')).2 k
          = ω⁻¹ * (((inner ℝ e (c k - beam e v k) : ℝ) - inner ℝ e (c' k - beam e v k)) / g ^ 2
            - J0 e * Nlin m v (x - x') k) := by
        rw [hN]
        simp [PhiC, Afun, hk]
        field_simp
      rw [e1, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < ω⁻¹)]
      have hMk : Mk m v k ≤ ∑ k, Mk m v k :=
        Finset.single_le_sum (fun k _ => Mk_nonneg m v k) (Finset.mem_univ k)
      have hcHk : cH 1 (umin / 16) m v k ≤ ∑ k, cH 1 (umin / 16) m v k :=
        Finset.single_le_sum (fun k _ => cH_one_nonneg hκ16 hm v k) (Finset.mem_univ k)
      have hMk0 := Mk_nonneg m v k
      have hcH0 := cH_one_nonneg hκ16 hm v k
      have hstep : Mk m v k * (2 * (∑ l, m l) * (twoPtC umin umax * (‖y - v‖ + ω * ε) * ‖x - x'‖))
          + 2 * (Mk m v k * (32 * forceConst 1 (umin / 8) m / (umin / 8) ^ 3
            + 4 * lipK 1 (umin / 8) m / (umin / 8) ^ 2) * ‖y - y'‖)
          + 2 * g * cH 1 (umin / 16) m v k * β
          ≤ (∑ k, Mk m v k) * (2 * (∑ l, m l) * (twoPtC umin umax * ((1 + ω) * ε) * (ω * D)))
          + 2 * ((∑ k, Mk m v k) * (32 * forceConst 1 (umin / 8) m / (umin / 8) ^ 3
            + 4 * lipK 1 (umin / 8) m / (umin / 8) ^ 2) * D)
          + 2 * g * (∑ k, cH 1 (umin / 16) m v k) * (2 * ω * D) := by
        have hsum : ‖y - v‖ + ω * ε ≤ (1 + ω) * ε := by linarith
        gcongr
      have hfin : ω⁻¹ * ((∑ k, Mk m v k) * (2 * (∑ l, m l)
            * (twoPtC umin umax * ((1 + ω) * ε) * (ω * D)))
          + 2 * ((∑ k, Mk m v k) * (32 * forceConst 1 (umin / 8) m / (umin / 8) ^ 3
            + 4 * lipK 1 (umin / 8) m / (umin / 8) ^ 2) * D)
          + 2 * g * (∑ k, cH 1 (umin / 16) m v k) * (2 * ω * D))
          = ((∑ k, Mk m v k) * (2 * (∑ l, m l) * (twoPtC umin umax * ((1 + ω) * ε)))
            + ω⁻¹ * (2 * ((∑ k, Mk m v k) * (32 * forceConst 1 (umin / 8) m / (umin / 8) ^ 3
              + 4 * lipK 1 (umin / 8) m / (umin / 8) ^ 2)))
            + 4 * g * (∑ k, cH 1 (umin / 16) m v k)) * D := by
        have : ω ≠ 0 := hω0.ne'
        field_simp
        ring
      calc ω⁻¹ * |((inner ℝ e (c k - beam e v k) : ℝ) - inner ℝ e (c' k - beam e v k)) / g ^ 2
              - J0 e * Nlin m v (x - x') k|
          ≤ ω⁻¹ * _ := mul_le_mul_of_nonneg_left (key.trans hstep) (by positivity)
        _ = _ := hfin
        _ ≤ cr * D := mul_le_mul_of_nonneg_right hLL hD0

end CollinearScattering
