/-
The open-image theorem for a parallel beam with unit direction and strictly increasing speeds.
-/
import CollinearScattering.OutcomeApproximation
import CollinearScattering.Symmetry
import CollinearScattering.Rescale

open Filter Topology Set
open scoped NNReal

namespace CollinearScattering

variable {n : ℕ}

theorem continuous_PhiC (g ω : ℝ) (e : Pt) (v : Fin n → ℝ) (i0 i1 : Fin n) (θ : PE n) :
    Continuous fun c : Fin n → Pt => PhiC g ω e v i0 i1 θ c := by
  have hin : ∀ (w : Pt) (k : Fin n),
      Continuous fun c : Fin n → Pt => (inner ℝ w (c k - beam e v k) : ℝ) := fun w k =>
    continuous_const.inner
      ((continuous_apply k : Continuous fun c : Fin n → Pt => c k).sub continuous_const)
  unfold PhiC
  refine Continuous.prodMk (continuous_pi fun k => ?_) (continuous_pi fun k => ?_)
  · by_cases hk : k = i0
    · simp only [if_pos hk]; exact continuous_const
    · simp only [if_neg hk]
      exact (hin (perp e) k).div_const _
  · by_cases hk : k = i0 ∨ k = i1
    · simp only [if_pos hk]; exact continuous_const
    · simp only [if_neg hk]
      exact continuous_const.mul ((hin e k).div_const _)

theorem inner_beam {e : Pt} (he : ‖e‖ = 1) (v : Fin n → ℝ) (i : Fin n) :
    (inner ℝ e (beam e v i) : ℝ) = v i := by
  unfold beam
  rw [inner_smul_right, real_inner_self_eq_norm_sq, he]; ring

theorem abs_inner_sub_beam_le {e : Pt} (he : ‖e‖ = 1) (v : Fin n → ℝ) (c : Fin n → Pt)
    (i : Fin n) : |(inner ℝ e (c i) : ℝ) - v i| ≤ ‖c - beam e v‖ := by
  have h1 : (inner ℝ e (c i) : ℝ) - v i = inner ℝ e ((c - beam e v) i) := by
    rw [Pi.sub_apply, inner_sub_right, inner_beam he]
  rw [h1]
  have := abs_real_inner_le_norm e ((c - beam e v) i)
  rw [he, one_mul] at this
  exact this.trans (norm_le_pi_norm _ i)

set_option maxHeartbeats 1600000 in
/-- **Open image for an ordered parallel beam.** -/
theorem open_image_ordered (hn : 3 ≤ n) {G : ℝ} (hG : 0 < G) {m v : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) {e : Pt} (he : ‖e‖ = 1) (hv : StrictMono v)
    (hmom : ∑ i, m i • beam e v i = 0) :
    ∃ U : Set (Fin n → Pt), IsOpen U ∧ (U ∩ EnergySphere m (beam e v)).Nonempty ∧
      U ∩ EnergySphere m (beam e v) ⊆ {b | Scatters G m (beam e v) b} := by
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, i0 = ⟨0, by omega⟩ := ⟨_, rfl⟩
  obtain ⟨i1, hi1⟩ : ∃ i1 : Fin n, i1 = ⟨1, by omega⟩ := ⟨_, rfl⟩
  have h01 : i0 < i1 := by rw [hi0, hi1]; exact Fin.mk_lt_mk.mpr (by norm_num)
  have hm0 : ∀ j, 0 ≤ m j := fun j => (hm j).le
  haveI : Nonempty (Fin n) := ⟨i0⟩
  -- gaps
  obtain ⟨umin, hu, hmin⟩ := exists_pos_le_of_finite (fun k : Fin n × Fin n => k.1 ≠ k.2)
    (fun k => |v k.2 - v k.1|)
    (fun k hk => abs_pos.mpr (sub_ne_zero.mpr fun h => hk (hv.injective h).symm))
  have hvmin : ∀ i l, l ≠ i → umin ≤ |v l - v i| := fun i l hli => hmin (i, l) (Ne.symm hli)
  have hvmax : ∀ i l, |v l - v i| ≤ 2 * ‖v‖ := by
    intro i l
    have a := norm_le_pi_norm v l
    have b := norm_le_pi_norm v i
    rw [Real.norm_eq_abs] at a b
    exact (abs_sub _ _).trans (by linarith)
  -- the linear equivalence and the admissible Lipschitz constant
  obtain ⟨AL, hAL⟩ := exists_Aequiv (e := e) he hm hv h01
  have hN : 0 < ‖(AL.symm : PE n →L[ℝ] PE n)‖₊ := AL.nnnorm_symm_pos
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ≥0, c₀ = ‖(AL.symm : PE n →L[ℝ] PE n)‖₊⁻¹ / 2 := ⟨_, rfl⟩
  have hc₀pos : 0 < c₀ := by rw [hc₀]; positivity
  have hc₀lt : c₀ < ‖(AL.symm : PE n →L[ℝ] PE n)‖₊⁻¹ := by
    rw [hc₀]; exact NNReal.half_lt_self (inv_pos.mpr hN).ne'
  obtain ⟨cr, hcr⟩ : ∃ cr : ℝ, cr = (c₀ : ℝ) := ⟨_, rfl⟩
  have hcr0 : 0 < cr := by rw [hcr]; exact_mod_cast hc₀pos
  -- constants
  have hκ16 : 0 < umin / 16 := by positivity
  have hκ8 : 0 < umin / 8 := by positivity
  have hM : 0 ≤ ∑ l, m l := Finset.sum_nonneg fun l _ => hm0 l
  have hMK : 0 ≤ ∑ k, Mk m v k := Finset.sum_nonneg fun k _ => Mk_nonneg m v k
  have hCH : 0 ≤ ∑ k, cH 1 (umin / 16) m v k :=
    Finset.sum_nonneg fun k _ => cH_one_nonneg hκ16 hm0 v k
  have hF16 := forceConst_nonneg (G := 1) (m := m) zero_le_one hm0 hκ16
  have hL16 := lipK_nonneg (G := 1) (m := m) zero_le_one hm0 hκ16
  have hF8 := forceConst_nonneg (G := 1) (m := m) zero_le_one hm0 hκ8
  have hL8 := lipK_nonneg (G := 1) (m := m) zero_le_one hm0 hκ8
  have hR1 : 0 ≤ remConst 1 (umin / 16) 1 m := by unfold remConst; positivity
  have hLc : 0 ≤ lipConst 1 (umin / 8) m := by unfold lipConst; positivity
  have humax : 0 ≤ 2 * ‖v‖ := by positivity
  have h2C : 0 ≤ twoPtC umin (2 * ‖v‖) := by unfold twoPtC; positivity
  obtain ⟨KL2, hKL2⟩ : ∃ KL2 : ℝ, KL2 = 2 * ((∑ k, Mk m v k)
      * (32 * forceConst 1 (umin / 8) m / (umin / 8) ^ 3
        + 4 * lipK 1 (umin / 8) m / (umin / 8) ^ 2)) := ⟨_, rfl⟩
  have hKL2n : 0 ≤ KL2 := by rw [hKL2]; positivity
  obtain ⟨ω, hωdef⟩ : ∃ ω : ℝ, ω = 1 + 3 * KL2 / cr := ⟨_, rfl⟩
  have hω : 1 ≤ ω := by
    rw [hωdef]
    have : 0 ≤ 3 * KL2 / cr := by positivity
    linarith
  have hω0 : 0 < ω := lt_of_lt_of_le one_pos hω
  have hωK : ω⁻¹ * KL2 ≤ cr / 3 := by
    rw [inv_mul_le_iff₀ hω0, hωdef]
    have hne : cr ≠ 0 := hcr0.ne'
    have e1 : (1 + 3 * KL2 / cr) * (cr / 3) = cr / 3 + KL2 := by
      field_simp
    rw [e1]
    linarith
  -- ε
  obtain ⟨ε, hε, hεc⟩ := exists_pos_mul_le_list
    [(512 * ω / umin, 1), ((∑ l, m l) * (48 / umin ^ 4), cr / 2),
      ((∑ k, Mk m v k) * (2 * (∑ l, m l) * (twoPtC umin (2 * ‖v‖) * (1 + ω))), cr / 3)]
    (by
      intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨by positivity, one_pos⟩
      · exact ⟨by positivity, by positivity⟩
      · exact ⟨by positivity, by positivity⟩)
  have hε1 := hεc (512 * ω / umin, 1) (by simp)
  have hε2 := hεc ((∑ l, m l) * (48 / umin ^ 4), cr / 2) (by simp)
  have hε3 := hεc ((∑ k, Mk m v k) * (2 * (∑ l, m l) * (twoPtC umin (2 * ‖v‖) * (1 + ω))),
    cr / 3) (by simp)
  simp only at hε1 hε2 hε3
  have hεω : 512 * ω * ε ≤ umin := by
    have := mul_le_mul_of_nonneg_right hε1 hu.le
    have e1 : 512 * ω / umin * ε * umin = 512 * ω * ε := by field_simp
    linarith
  -- g
  obtain ⟨g, hg, hgc⟩ := exists_pos_mul_le_list
    [(8 * forceConst 1 (umin / 16) m, umin / 8), (4 * lipConst 1 (umin / 8) m, 1),
      (4 * lipK 1 (umin / 16) m, 1), (16 * forceConst 1 (umin / 16) m, umin / 16),
      (2 * forceConst 1 (umin / 16) m, umin / 4),
      (remConst 1 (umin / 16) 1 m * (2 * ω), cr / 2),
      (4 * (∑ k, cH 1 (umin / 16) m v k), cr / 3)]
    (by
      intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by positivity, by positivity⟩
      · exact ⟨by positivity, one_pos⟩
      · exact ⟨by positivity, one_pos⟩
      · exact ⟨by positivity, by positivity⟩
      · exact ⟨by positivity, by positivity⟩
      · exact ⟨by positivity, by positivity⟩
      · exact ⟨by positivity, by positivity⟩)
  have hg1 := hgc (8 * forceConst 1 (umin / 16) m, umin / 8) (by simp)
  have hg2 := hgc (4 * lipConst 1 (umin / 8) m, 1) (by simp)
  have hg3 := hgc (4 * lipK 1 (umin / 16) m, 1) (by simp)
  have hg4 := hgc (16 * forceConst 1 (umin / 16) m, umin / 16) (by simp)
  have hg5 := hgc (2 * forceConst 1 (umin / 16) m, umin / 4) (by simp)
  have hg6 := hgc (remConst 1 (umin / 16) 1 m * (2 * ω), cr / 2) (by simp)
  have hg7 := hgc (4 * (∑ k, cH 1 (umin / 16) m v k), cr / 3) (by simp)
  simp only at hg1 hg2 hg3 hg4 hg5 hg6 hg7
  have hS1 : 8 * forceConst g (umin / 16) m ≤ umin / 8 := by rw [forceConst_hom]; linarith
  have hS2 : 4 * lipConst g (umin / 8) m ≤ 1 := by rw [lipConst_hom]; linarith
  have hL : 4 * lipK g (umin / 16) m ≤ 1 := by rw [lipK_hom]; linarith
  have hC16 : 16 * forceConst g (umin / 16) m ≤ umin / 16 := by rw [forceConst_hom]; linarith
  have hnearc : 2 * forceConst g (umin / 16) m < umin / 2 := by rw [forceConst_hom]; linarith
  have hT : (∑ l, m l) * (48 * ε / umin ^ 4) + g * remConst 1 (umin / 16) 1 m * (2 * ω) ≤ cr := by
    have e1 : (∑ l, m l) * (48 * ε / umin ^ 4) = (∑ l, m l) * (48 / umin ^ 4) * ε := by ring
    rw [e1]; linarith
  have hLL : (∑ k, Mk m v k) * (2 * (∑ l, m l) * (twoPtC umin (2 * ‖v‖) * ((1 + ω) * ε)))
      + ω⁻¹ * (2 * ((∑ k, Mk m v k) * (32 * forceConst 1 (umin / 8) m / (umin / 8) ^ 3
        + 4 * lipK 1 (umin / 8) m / (umin / 8) ^ 2)))
      + 4 * g * (∑ k, cH 1 (umin / 16) m v k) ≤ cr := by
    rw [← hKL2]
    have e1 : (∑ k, Mk m v k) * (2 * (∑ l, m l) * (twoPtC umin (2 * ‖v‖) * ((1 + ω) * ε)))
        = (∑ k, Mk m v k) * (2 * (∑ l, m l) * (twoPtC umin (2 * ‖v‖) * (1 + ω))) * ε := by ring
    rw [e1]; linarith
  have hεs : ε ≤ umin / 512 := by nlinarith
  -- the family
  have hex : ∀ θ : PE n, ∃ c : Fin n → Pt,
      ‖θ‖ < ε → Sol g m e v umin (ω • mX i0 i1 θ.2) (v + mY i0 θ.1) c := by
    intro θ
    by_cases hθ : ‖θ‖ < ε
    · have hy : ‖(v + mY i0 θ.1) - v‖ ≤ umin / 4 := by
        rw [add_sub_cancel_left]
        exact ((norm_mY_le i0 θ.1).trans ((norm_fst_le θ).trans hθ.le)).trans (by linarith)
      have hx : ‖ω • mX i0 i1 θ.2‖ ≤ umin / 4 := by
        rw [norm_smul, Real.norm_of_nonneg hω0.le]
        have := mul_le_mul_of_nonneg_left
          ((norm_mX_le i0 i1 θ.2).trans ((norm_snd_le θ).trans hθ.le)) hω0.le
        nlinarith
      obtain ⟨c, hc⟩ := exists_Sol he hg.le hm0 hu hvmin hy hx hS1 hS2
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hθ⟩
  choose cF hcF using hex
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : PE n → PE n, ∀ θ, Φ θ = PhiC g ω e v i0 i1 θ (cF θ) := ⟨_, fun _ => rfl⟩
  have happ : ApproximatesLinearOn Φ (AL : PE n →L[ℝ] PE n) (Metric.ball 0 ε) c₀ := by
    intro θ hθ θ' hθ'
    rw [mem_ball_zero_iff] at hθ hθ'
    rw [ContinuousLinearEquiv.coe_coe, hAL, hΦ, hΦ, ← hcr]
    exact approx_core he hg hm0 hu hvmin hvmax hω hε hεω hL hC16 hT hLL hθ hθ'
      (hcF θ hθ) (hcF θ' hθ')
  have hopen : IsOpen (Φ '' Metric.ball 0 ε) :=
    happ.open_image AL.toNonlinearRightInverse Metric.isOpen_ball (Or.inr hc₀lt)
  -- facts about outcomes of the family
  have hnear : ∀ θ, ‖θ‖ < ε → ‖cF θ - beam e v‖ < umin / 2 := fun θ hθ =>
    lt_of_le_of_lt ((hcF θ hθ).near hg.le hm0 hu) hnearc
  have hscat : ∀ θ, ‖θ‖ < ε → Scatters G m (beam e v) (cF θ) := by
    intro θ hθ
    have h := (hcF θ hθ).scatters
    refine Scatters.rescale (lam := g / G) (by positivity) ?_
    have e1 : g / G * G = g := by field_simp
    rwa [e1]
  have hgap : umin ≤ |v i0 - v i1| := hvmin i1 i0 h01.ne
  refine ⟨{c | ‖c - beam e v‖ < umin / 2} ∩ (fun c => PhiC g ω e v i0 i1 0 c) ⁻¹' (Φ '' Metric.ball 0 ε),
    ?_, ?_, ?_⟩
  · refine IsOpen.inter ?_ (hopen.preimage (continuous_PhiC g ω e v i0 i1 0))
    exact isOpen_lt ((continuous_id.sub continuous_const).norm) continuous_const
  · -- nonempty
    have h0 : ‖(0 : PE n)‖ < ε := by rw [norm_zero]; exact hε
    refine ⟨cF 0, ⟨hnear 0 h0, ⟨0, by rw [mem_ball_zero_iff]; exact h0, hΦ 0⟩⟩, ?_, ?_, ?_⟩
    · rw [(hcF 0 h0).momentum, hmom]
    · exact (hcF 0 h0).energy hu
    · intro i j hij heq
      have a := abs_inner_sub_beam_le he v (cF 0) i
      have b := abs_inner_sub_beam_le he v (cF 0) j
      have hh := hnear 0 h0
      rw [heq] at a
      have hvij := hvmin j i hij
      have : |v i - v j| ≤ |(inner ℝ e (cF 0 j) : ℝ) - v j| + |(inner ℝ e (cF 0 j) : ℝ) - v i| := by
        have e1 : v i - v j = ((inner ℝ e (cF 0 j) : ℝ) - v j) - ((inner ℝ e (cF 0 j) : ℝ) - v i) := by
          ring
        rw [e1]; exact abs_sub _ _
      linarith
  · -- every point of the open set on the sphere is an outcome
    rintro c' ⟨⟨hc'near, θ, hθ, hθeq⟩, hc'mom, hc'en, -⟩
    rw [mem_ball_zero_iff] at hθ
    rw [mem_setOf_eq] at hc'near
    have hs := hcF θ hθ
    have heq : cF θ = c' := by
      refine sphere_injective (v := v) (i2 := i0) he hm h01.ne ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hs.momentum, hmom, hc'mom]
      · rw [hs.energy hu, hc'en]
      · intro k hk
        have h1 := congrFun (congrArg Prod.fst hθeq) k
        rw [hΦ] at h1
        simp only [PhiC, if_neg hk] at h1
        have h2 := (div_left_inj' hg.ne').mp h1
        rw [inner_sub_right, inner_sub_right] at h2
        linarith
      · intro k hk0 hk1
        have hk : ¬(k = i0 ∨ k = i1) := by
          push_neg; exact ⟨hk0, hk1⟩
        have h1 := congrFun (congrArg Prod.snd hθeq) k
        rw [hΦ] at h1
        simp only [PhiC, if_neg hk] at h1
        have h2 := mul_left_cancel₀ (inv_ne_zero hω0.ne') h1
        have h3 := (div_left_inj' (pow_ne_zero 2 hg.ne')).mp h2
        rw [inner_sub_right, inner_sub_right] at h3
        linarith
      · intro i
        exact lt_of_le_of_lt (abs_inner_sub_beam_le he v (cF θ) i)
          (lt_of_lt_of_le (hnear θ hθ) (by linarith))
      · intro i
        exact lt_of_le_of_lt (abs_inner_sub_beam_le he v c' i)
          (lt_of_lt_of_le hc'near (by linarith))
    rw [mem_setOf_eq, ← heq]
    exact hscat θ hθ

end CollinearScattering
