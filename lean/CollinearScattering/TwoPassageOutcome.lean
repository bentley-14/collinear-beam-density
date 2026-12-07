/-
Stage 5 of the two-passage construction: after the second passage all three bodies separate
linearly, the velocities converge, and the limit is close to the two-turn outcome.
-/
import CollinearScattering.TwoPassageSecond

open Filter Topology Set

namespace CollinearScattering

namespace TP

variable (D : TP)

noncomputable def gj : ℝ :=
  |(inner ℝ (perp (D.cs D.j - D.b D.i)) D.x0 : ℝ)| / (‖D.x0‖ + ‖D.cs D.j - D.b D.i‖)
noncomputable def gk : ℝ :=
  |(inner ℝ (perp (D.cs D.k - D.b D.i)) D.x0 : ℝ)| / (‖D.x0‖ + ‖D.cs D.k - D.b D.i‖)
noncomputable def gm : ℝ := min D.gj D.gk
noncomputable def κ6 : ℝ := min (‖D.w2‖ / 4) (D.gm / 2)
noncomputable def Fc6 : ℝ := forceConst D.G (D.κ6 / 2) D.m

theorem norm_x0_pos : 0 < ‖D.x0‖ := by rw [D.norm_x0]; exact abs_pos.mpr D.hu

/-- The two transversality conditions on the outcome: after the second passage, neither member
of the second pair moves along the line through it and body `i`. -/
def Good : Prop :=
  (inner ℝ (perp (D.cs D.j - D.b D.i)) D.x0 : ℝ) ≠ 0 ∧
    (inner ℝ (perp (D.cs D.k - D.b D.i)) D.x0 : ℝ) ≠ 0

theorem gj_pos (h : D.Good) : 0 < D.gj := by
  have := D.norm_x0_pos
  unfold gj
  exact div_pos (abs_pos.mpr h.1) (by positivity)

theorem gk_pos (h : D.Good) : 0 < D.gk := by
  have := D.norm_x0_pos
  unfold gk
  exact div_pos (abs_pos.mpr h.2) (by positivity)

theorem gm_pos (h : D.Good) : 0 < D.gm := lt_min (D.gj_pos h) (D.gk_pos h)
theorem κ6_pos (h : D.Good) : 0 < D.κ6 :=
  lt_min (div_pos D.norm_w2_pos (by norm_num)) (half_pos (D.gm_pos h))
theorem Fc6_nonneg (h : D.Good) : 0 ≤ D.Fc6 :=
  forceConst_nonneg D.hG.le (fun l => (D.hm l).le) (half_pos (D.κ6_pos h))

theorem csk_sub_csj : D.cs D.k - D.cs D.j = rot D.φ D.w2 := by
  rw [D.cs_j, D.cs_k]
  have h := D.hM2.ne'
  have e : D.m D.j / D.M2 + D.m D.k / D.M2 = 1 := by
    rw [← add_div]; exact div_self h
  have : D.C2 + (D.m D.j / D.M2) • rot D.φ D.w2 - (D.C2 - (D.m D.k / D.M2) • rot D.φ D.w2)
      = (D.m D.j / D.M2 + D.m D.k / D.M2) • rot D.φ D.w2 := by module
  rw [this, e, one_smul]

/-- Linear growth of the distance from body `i` to a body moving with velocity `y`. -/
theorem far_growth {T τ EC ηC g : ℝ} {x0 y E δ : Pt} (hT : 0 ≤ T) (hτ : 0 ≤ τ)
    (hg : g ≤ |(inner ℝ (perp y) x0 : ℝ)| / (‖x0‖ + ‖y‖)) (hden : 0 < ‖x0‖ + ‖y‖)
    (hE : ‖E‖ ≤ EC) (hδ : ‖δ‖ ≤ 2 * ηC) (hηg : 4 * ηC ≤ g) (hEC : EC ≤ g * T / 2) :
    g / 2 * (T + τ) ≤ ‖(T • x0 + E) + τ • (y + δ)‖ := by
  have h1 := two_vec_lower x0 y T τ
  rw [abs_of_nonneg hT, abs_of_nonneg hτ] at h1
  have h2 : g * (T + τ) ≤ ‖T • x0 + τ • y‖ := by
    have : |(inner ℝ (perp y) x0 : ℝ)| / (‖x0‖ + ‖y‖) * (T + τ) ≤ ‖T • x0 + τ • y‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]; exact h1
    exact (mul_le_mul_of_nonneg_right hg (by linarith)).trans this
  have e : (T • x0 + E) + τ • (y + δ) = (T • x0 + τ • y) + (E + τ • δ) := by
    rw [smul_add]; abel
  rw [e]
  have h3 := norm_le_insert' (T • x0 + τ • y) ((T • x0 + τ • y) + (E + τ • δ))
  have e2 : T • x0 + τ • y - ((T • x0 + τ • y) + (E + τ • δ)) = -(E + τ • δ) := by abel
  rw [e2, norm_neg] at h3
  have h4 : ‖E + τ • δ‖ ≤ EC + τ * (2 * ηC) := by
    refine (norm_add_le _ _).trans (add_le_add hE ?_)
    rw [norm_smul, Real.norm_of_nonneg hτ]
    exact mul_le_mul_of_nonneg_left hδ hτ
  have h5 : τ * (4 * ηC) ≤ τ * g := mul_le_mul_of_nonneg_left hηg hτ
  nlinarith

set_option maxHeartbeats 3200000 in
theorem final {rc tC T S2 ηC EC : ℝ} {X : ℝ → PS 3}
    (hgood : D.Good) (hX : IsCutSolution D.G D.m rc X) (h : D.AtC tC T S2 ηC EC X)
    (hrc0 : 0 < rc) (hS2 : 1 ≤ S2) (hS2T : S2 ≤ T)
    (hη : 4 * ηC ≤ ‖D.w2‖) (hηg : 4 * ηC ≤ D.gm) (hEC : EC ≤ D.gm * T / 2)
    (hsmall : 4 * D.Fc6 ≤ D.κ6 * S2) (hrcκ : rc ≤ D.κ6 / 2 * S2) :
    (∀ t, tC ≤ t → ∀ p q, p ≠ q → rc ≤ ‖(X t).1 q - (X t).1 p‖) ∧
    ∃ c : Fin 3 → Pt, Tendsto (fun t => (X t).2) atTop (𝓝 c) ∧ ‖c - D.cs‖ ≤ ηC + D.Fc6 / S2 := by
  have hS20 : 0 < S2 := by linarith
  have hT0 : 0 < T := by linarith
  have hw20 := D.norm_w2_pos
  have hgm := D.gm_pos hgood
  have hκ6 := D.κ6_pos hgood
  obtain ⟨dv, hdv⟩ : ∃ dv : Fin 3 → Pt, dv = (X tC).2 - D.cs := ⟨_, rfl⟩
  have hV : ∀ l, (X tC).2 l = D.cs l + dv l := fun l => by rw [hdv]; simp
  have hdvn : ∀ l, ‖dv l‖ ≤ ηC := fun l => (norm_le_pi_norm dv l).trans (by rw [hdv]; exact h.vel)
  have hdd : ∀ l l', ‖dv l - dv l'‖ ≤ 2 * ηC := fun l l' =>
    (norm_sub_le _ _).trans (by linarith [hdvn l, hdvn l'])
  obtain ⟨rC, hrC⟩ : ∃ rC : Pt, rC = relPos X D.j D.k tC := ⟨_, rfl⟩
  obtain ⟨wC, hwC⟩ : ∃ wC : Pt, wC = relVel X D.j D.k tC := ⟨_, rfl⟩
  have hout := h.out
  have hrlo := h.rlo
  rw [← hrC] at hout hrlo
  rw [← hwC] at hout
  have hwx : wC - rot D.φ D.w2 = dv D.k - dv D.j := by
    rw [hwC, ← D.csk_sub_csj]; unfold relVel; rw [hV D.k, hV D.j]; abel
  have hwlo : ‖D.w2‖ / 2 ≤ ‖wC‖ := by
    have h1 := norm_le_insert' (rot D.φ D.w2) wC
    rw [norm_rot, norm_sub_rev, hwx] at h1
    linarith [hdd D.k D.j]
  have hFL : ∀ (t : ℝ) (l : Fin 3),
      freeLine X tC t l = (X tC).1 l + (t - tC) • (X tC).2 l := by
    intro t l; unfold freeLine; simp
  have hfree : ∀ t, tC ≤ t → ∀ p q, p ≠ q →
      D.κ6 * (S2 + (t - tC)) ≤ ‖freeLine X tC t q - freeLine X tC t p‖ := by
    intro t ht
    have hτ : 0 ≤ t - tC := by linarith
    obtain ⟨τ, hτd⟩ : ∃ τ : ℝ, τ = t - tC := ⟨_, rfl⟩
    rw [← hτd] at hτ ⊢
    have hFL' : ∀ l : Fin 3, freeLine X tC t l = (X tC).1 l + τ • (X tC).2 l := by
      intro l; rw [hFL, hτd]
    have hsep : Sep3 (freeLine X tC t) (‖D.w2‖ / 4 * (S2 + τ)) (D.gm / 2 * (T + τ))
        D.j D.k D.i := by
      refine ⟨?_, ?_, ?_⟩
      · have e : freeLine X tC t D.k - freeLine X tC t D.j = rC + τ • wC := by
          rw [hFL', hFL', hrC, hwC]; unfold relPos relVel; module
        rw [e]
        have h1 := norm_add_smul_ge hout hτ
        have h2 : τ * (‖D.w2‖ / 2) ≤ τ * ‖wC‖ := mul_le_mul_of_nonneg_left hwlo hτ
        have h3 : 0 ≤ S2 * ‖D.w2‖ := by positivity
        have h4 : 0 ≤ τ * ‖D.w2‖ := by positivity
        linarith
      · rw [← norm_sub_rev]
        have e : freeLine X tC t D.j - freeLine X tC t D.i
            = (T • D.x0 + ((X tC).1 D.j - (X tC).1 D.i - T • D.x0))
              + τ • ((D.cs D.j - D.b D.i) + (dv D.j - dv D.i)) := by
          rw [hFL', hFL', hV D.j, hV D.i, D.cs_i]; module
        rw [e]
        exact far_growth hT0.le hτ (min_le_left _ _)
          (by have := D.norm_x0_pos; positivity) h.farj (hdd D.j D.i) hηg hEC
      · rw [← norm_sub_rev]
        have e : freeLine X tC t D.k - freeLine X tC t D.i
            = (T • D.x0 + ((X tC).1 D.k - (X tC).1 D.i - T • D.x0))
              + τ • ((D.cs D.k - D.b D.i) + (dv D.k - dv D.i)) := by
          rw [hFL', hFL', hV D.k, hV D.i, D.cs_i]; module
        rw [e]
        exact far_growth hT0.le hτ (min_le_right _ _)
          (by have := D.norm_x0_pos; positivity) h.fark (hdd D.k D.i) hηg hEC
    refine hsep.all D.hjk (Ne.symm D.hik) (Ne.symm D.hij) ?_ ?_
    · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
    · exact mul_le_mul (min_le_right _ _) (by linarith) (by linarith) (by linarith)
  constructor
  · intro t ht p q hpq
    have := (weak_forward D.hG.le (fun l => (D.hm l).le) hκ6 hS20 hX hfree hsmall hrcκ ht).1
      p q hpq
    refine le_trans (hrcκ.trans ?_) this.le
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  · obtain ⟨c, hc1, hc2⟩ := weak_forward_limit D.hG.le (fun l => (D.hm l).le) hrc0 hκ6 hS2 hX
      hfree hsmall hrcκ
    refine ⟨c, hc1, ?_⟩
    have := norm_sub_le_norm_sub_add_norm_sub c (X tC).2 D.cs
    have h2 : ‖c - (X tC).2‖ ≤ D.Fc6 / S2 := hc2
    linarith [h.vel]

end TP

end CollinearScattering
