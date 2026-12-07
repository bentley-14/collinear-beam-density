/-
Stage 4 of the two-passage construction: the angular momentum of the second pair at the start
of its passage as a function of the transverse offset, and the second passage itself.
-/
import CollinearScattering.TwoPassageFlight

open Filter Topology Set

namespace CollinearScattering

theorem kAng_add_left (a b w : Pt) : kAng (a + b) w = kAng a w + kAng b w := by
  unfold kAng; rw [perp_add, inner_add_left]

theorem kAng_add_right (r a b : Pt) : kAng r (a + b) = kAng r a + kAng r b := by
  unfold kAng; rw [inner_add_right]

theorem kAng_smul_left (c : ℝ) (a w : Pt) : kAng (c • a) w = c * kAng a w := by
  unfold kAng; rw [perp_smul, inner_smul_left]; simp

theorem kAng_self (w : Pt) : kAng w w = 0 := inner_perp_self w

theorem abs_kAng_le (r w : Pt) : |kAng r w| ≤ ‖r‖ * ‖w‖ := by
  unfold kAng
  have := abs_real_inner_le_norm (perp r) w
  rwa [norm_perp] at this

namespace TP

variable (D : TP)

/-- Basic consequences of the mid-flight state. -/
theorem Mid.basic {tB T Sg S2 σ ηB EB EB' : ℝ} {X : ℝ → PS 3}
    (h : D.Mid tB T S2 σ ηB EB EB' X) (hσ : |σ| ≤ Sg) (hS2 : 0 < S2)
    (hE : Sg + EB ≤ S2 * ‖D.w2‖ / 2) :
    S2 * ‖D.w2‖ / 2 ≤ ‖relPos X D.j D.k tB‖ ∧ ‖relPos X D.j D.k tB‖ ≤ 2 * S2 * ‖D.w2‖ ∧
    ‖relVel X D.j D.k tB - D.w2‖ ≤ 2 * ηB := by
  have hw20 := D.norm_w2_pos
  obtain ⟨r, hr⟩ : ∃ r : Pt, r = relPos X D.j D.k tB := ⟨_, rfl⟩
  rw [← hr]
  have hrel := h.rel
  rw [← hr] at hrel
  have hσn : ‖σ • D.n2‖ ≤ Sg := by
    rw [norm_smul, D.norm_n2, mul_one, Real.norm_eq_abs]; exact hσ
  have hS : ‖-S2 • D.w2‖ = S2 * ‖D.w2‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hS2]
  have hP1 : ‖-S2 • D.w2 + σ • D.n2‖ ≤ S2 * ‖D.w2‖ + Sg := by
    have := norm_add_le (-S2 • D.w2) (σ • D.n2)
    linarith
  have hP2 : S2 * ‖D.w2‖ - Sg ≤ ‖-S2 • D.w2 + σ • D.n2‖ := by
    have := norm_le_insert' (-S2 • D.w2) (-S2 • D.w2 + σ • D.n2)
    have e : -S2 • D.w2 - (-S2 • D.w2 + σ • D.n2) = -(σ • D.n2) := by abel
    rw [e, norm_neg] at this
    linarith
  have h1 := norm_le_insert' r (-S2 • D.w2 + σ • D.n2)
  have h2 := norm_le_insert' (-S2 • D.w2 + σ • D.n2) r
  rw [norm_sub_rev] at h2
  have hw2S : 0 ≤ S2 * ‖D.w2‖ := by positivity
  refine ⟨by linarith, by linarith, ?_⟩
  have e : relVel X D.j D.k tB - D.w2
      = ((X tB).2 D.k - D.b D.k) - ((X tB).2 D.j - D.b D.j) := by
    unfold relVel w2; abel
  rw [e]
  have a1 := (norm_le_pi_norm ((X tB).2 - D.b) D.k).trans h.vel
  have a2 := (norm_le_pi_norm ((X tB).2 - D.b) D.j).trans h.vel
  have a3 := norm_sub_le ((X tB).2 D.k - D.b D.k) ((X tB).2 D.j - D.b D.j)
  simp only [Pi.sub_apply] at a1 a2
  linarith

/-- The angular momentum of the second pair is the transverse offset up to a bounded error. -/
theorem Mid.ang {tB T Sg S2 σ ηB EB EB' : ℝ} {X : ℝ → PS 3}
    (h : D.Mid tB T S2 σ ηB EB EB' X) (hσ : |σ| ≤ Sg) (hS2 : 0 < S2)
    (hE : Sg + EB ≤ S2 * ‖D.w2‖ / 2) :
    |kAng (relPos X D.j D.k tB) (relVel X D.j D.k tB) + σ * ‖D.w2‖|
      ≤ EB * ‖D.w2‖ + 2 * S2 * ‖D.w2‖ * (2 * ηB) := by
  obtain ⟨-, hrhi, hwδ⟩ := h.basic D hσ hS2 hE
  obtain ⟨r, hr⟩ : ∃ r : Pt, r = relPos X D.j D.k tB := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Pt, δ = relVel X D.j D.k tB - D.w2 := ⟨_, rfl⟩
  obtain ⟨E, hE'⟩ : ∃ E : Pt, E = r - (-S2 • D.w2 + σ • D.n2) := ⟨_, rfl⟩
  have hrel := h.rel
  rw [← hr] at hrel hrhi ⊢
  have hEn : ‖E‖ ≤ EB := by rw [hE']; exact hrel
  have ew : relVel X D.j D.k tB = D.w2 + δ := by rw [hδ]; abel
  have key : kAng r (D.w2 + δ) + σ * ‖D.w2‖ = kAng E D.w2 + kAng r δ := by
    have hrE : r = -S2 • D.w2 + σ • D.n2 + E := by rw [hE']; abel
    rw [kAng_add_right]
    have : kAng r D.w2 = -(σ * ‖D.w2‖) + kAng E D.w2 := by
      rw [hrE, kAng_add_left, kAng_add_left, kAng_smul_left, kAng_smul_left, kAng_self,
        D.kAng_n2_w2]
      ring
    rw [this]; ring
  rw [ew, key]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_kAng_le _ _).trans (mul_le_mul_of_nonneg_right hEn (norm_nonneg _))
  · refine (abs_kAng_le _ _).trans ?_
    rw [← hδ] at hwδ
    exact mul_le_mul hrhi hwδ (norm_nonneg _) (by have := D.norm_w2_pos; positivity)

/-- The state at the end of the second passage. -/
structure AtC (D : TP) (tC T S2 ηC EC : ℝ) (X : ℝ → PS 3) : Prop where
  vel : ‖(X tC).2 - D.cs‖ ≤ ηC
  out : 0 ≤ (inner ℝ (relPos X D.j D.k tC) (relVel X D.j D.k tC) : ℝ)
  rlo : 4 * S2 * ‖D.w2‖ ≤ ‖relPos X D.j D.k tC‖
  farj : ‖(X tC).1 D.j - (X tC).1 D.i - T • D.x0‖ ≤ EC
  fark : ‖(X tC).1 D.k - (X tC).1 D.i - T • D.x0‖ ≤ EC

theorem com2' :
    (D.m D.j + D.m D.k) • D.C2 = D.m D.j • D.b D.j + D.m D.k • D.b D.k := by
  have h : D.m D.j + D.m D.k ≠ 0 := D.hM2.ne'
  unfold C2 M2
  rw [smul_smul, mul_inv_cancel₀ h, one_smul]

set_option maxHeartbeats 6400000 in
theorem stageB {rc tB T Sg S2 σ ηB EB EB' η2 ηC EC : ℝ} {X : ℝ → PS 3}
    (hX : IsCutSolution D.G D.m rc X) (h : D.Mid tB T S2 σ ηB EB EB' X)
    (hσ : |σ| ≤ Sg) (hS2 : 1 ≤ S2) (hT : 0 < T)
    (hang : kAng (relPos X D.j D.k tB) (relVel X D.j D.k tB) = D.L2)
    (hrcb : rc ≤ D.ρb)
    (hη0 : 0 < η2) (hη1 : η2 ≤ 1) (hη2 : η2 ≤ ‖D.w2‖ / 4) (hη3 : η2 ≤ ‖D.w2‖ ^ 2 / 64)
    (hη4 : η2 ≤ |D.L2| / 4)
    (hw : 2 * ηB ≤ η2) (hηB : 8 * ηB ≤ ‖D.w2‖)
    (hE : Sg + EB ≤ S2 * ‖D.w2‖ / 2)
    (hρ : D.ρb < S2 * ‖D.w2‖ / 2) (hμρ : D.μ2 ≤ η2 * (S2 * ‖D.w2‖ / 2))
    (hrcD : rc ≤ T * |D.u| / 4)
    (hdrift : 4 * D.G * D.Ms * D.wb ^ 2 * (16 * S2) ^ 2 ≤ η2 * (T * |D.u| / 4) ^ 2)
    (hDh : 2 + 2 * D.wb * (16 * S2) ≤ T * |D.u| / 4)
    (hpred : EB' + 2 * S2 * ‖D.w2‖ + 32 * S2 * (‖D.b‖ + ηB) ≤ T * |D.u| / 2)
    (hηC : ηC = ηB + (1 + D.K2) * η2)
    (hEC : EC = EB' + 2 * S2 * ‖D.w2‖ + 32 * S2 * (‖D.b‖ + ηB) + 2 * η2 + 32 * D.wb * S2) :
    (∀ t ∈ Icc tB (tB + 16 * S2), ∀ p q, p ≠ q → rc ≤ ‖(X t).1 q - (X t).1 p‖) ∧
      D.AtC (tB + 16 * S2) T S2 ηC EC X := by
  have hM2 : (0 : ℝ) < D.m D.j + D.m D.k := D.hM2
  have hw20 := D.norm_w2_pos
  have hS20 : 0 < S2 := by linarith
  have hηB0 : 0 ≤ ηB := (norm_nonneg _).trans h.vel
  have hSg0 : 0 ≤ Sg := (abs_nonneg _).trans hσ
  obtain ⟨hrlo, hrhi, hwδ⟩ := h.basic D hσ hS20 hE
  obtain ⟨dv, hdv⟩ : ∃ dv : Fin 3 → Pt, dv = (X tB).2 - D.b := ⟨_, rfl⟩
  have hV : ∀ l, (X tB).2 l = D.b l + dv l := fun l => by rw [hdv]; simp
  have hdvn : ∀ l, ‖dv l‖ ≤ ηB := fun l => (norm_le_pi_norm dv l).trans (by rw [hdv]; exact h.vel)
  have hVn : ∀ l, ‖(X tB).2 l‖ ≤ ‖D.b‖ + ηB := fun l => by
    rw [hV]; exact (norm_add_le _ _).trans (add_le_add (norm_le_pi_norm D.b l) (hdvn l))
  obtain ⟨r, hr⟩ : ∃ r : Pt, r = relPos X D.j D.k tB := ⟨_, rfl⟩
  obtain ⟨E', hE'd⟩ : ∃ E' : Pt, E' = relPos X D.i D.j tB - T • D.x0 := ⟨_, rfl⟩
  have hE'n : ‖E'‖ ≤ EB' := by rw [hE'd]; exact h.far
  rw [← hr] at hrlo hrhi
  have hfk : |(D.m D.j + D.m D.k)⁻¹ * D.m D.k| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hM2.le) (D.hm D.k).le), inv_mul_le_iff₀ hM2]
    linarith [D.hm D.j]
  have hfj : |(D.m D.j + D.m D.k)⁻¹ * D.m D.j| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hM2.le) (D.hm D.j).le), inv_mul_le_iff₀ hM2]
    linarith [D.hm D.k]
  -- approach
  have happ : (inner ℝ (relPos X D.j D.k tB) (relVel X D.j D.k tB) : ℝ) ≤ 0 := by
    rw [← hr]
    obtain ⟨δ, hδ⟩ : ∃ δ : Pt, δ = relVel X D.j D.k tB - D.w2 := ⟨_, rfl⟩
    obtain ⟨E, hEd⟩ : ∃ E : Pt, E = r - (-S2 • D.w2 + σ • D.n2) := ⟨_, rfl⟩
    have hEn : ‖E‖ ≤ EB := by rw [hEd, hr]; exact h.rel
    have ew : relVel X D.j D.k tB = D.w2 + δ := by rw [hδ]; abel
    have hrE : r = -S2 • D.w2 + σ • D.n2 + E := by rw [hEd]; abel
    rw [ew, inner_add_right]
    have h1 : (inner ℝ r D.w2 : ℝ) = -(S2 * ‖D.w2‖ ^ 2) + (inner ℝ E D.w2 : ℝ) := by
      rw [hrE, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
        D.inner_n2_w2, real_inner_self_eq_norm_sq]
      simp
    have h2 : (inner ℝ E D.w2 : ℝ) ≤ EB * ‖D.w2‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hEn (norm_nonneg _))
    have h3 : (inner ℝ r δ : ℝ) ≤ 2 * S2 * ‖D.w2‖ * (2 * ηB) :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul hrhi (by rw [hδ]; exact hwδ) (norm_nonneg _) (by positivity))
    have a1 : EB * ‖D.w2‖ ≤ S2 * ‖D.w2‖ / 2 * ‖D.w2‖ :=
      mul_le_mul_of_nonneg_right (by linarith) hw20.le
    have a2 : S2 * ‖D.w2‖ / 2 * (8 * ηB) ≤ S2 * ‖D.w2‖ / 2 * ‖D.w2‖ :=
      mul_le_mul_of_nonneg_left hηB (by positivity)
    rw [h1]
    nlinarith
  -- the centre of mass of the pair (j, k) at tB
  have hcomB : (D.m D.j + D.m D.k)⁻¹ • pairPos D.m X D.j D.k tB
      = (X tB).1 D.j + ((D.m D.j + D.m D.k)⁻¹ * D.m D.k) • r := by
    have := pos_fst_eq (m := D.m) (X := X) (α := D.j) (β := D.k) hM2.ne' tB
    rw [this, hr, smul_sub, smul_smul]; abel
  have hXi : (X tB).1 D.i = (X tB).1 D.j - (T • D.x0 + E') := by
    rw [hE'd]; unfold relPos; abel
  have hoff : (D.m D.j + D.m D.k)⁻¹ • pairPos D.m X D.j D.k tB - (X tB).1 D.i - T • D.x0
      = E' + ((D.m D.j + D.m D.k)⁻¹ * D.m D.k) • r := by
    rw [hcomB, hXi]; abel
  have hoffn : ‖E' + ((D.m D.j + D.m D.k)⁻¹ * D.m D.k) • r‖ ≤ EB' + 2 * S2 * ‖D.w2‖ := by
    refine (norm_add_le _ _).trans (add_le_add hE'n ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc |(D.m D.j + D.m D.k)⁻¹ * D.m D.k| * ‖r‖ ≤ 1 * ‖r‖ :=
          mul_le_mul_of_nonneg_right hfk (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hrhi
  have hvoff : ‖(D.m D.j + D.m D.k)⁻¹ • pairMom D.m X D.j D.k tB - (X tB).2 D.i‖
      ≤ 2 * (‖D.b‖ + ηB) := by
    refine (norm_sub_le _ _).trans ?_
    have a1 : ‖(D.m D.j + D.m D.k)⁻¹ • pairMom D.m X D.j D.k tB‖ ≤ ‖D.b‖ + ηB := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM2.le), inv_mul_le_iff₀ hM2]
      unfold pairMom
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (D.hm _).le,
        Real.norm_of_nonneg (D.hm _).le, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hVn D.j) (D.hm D.j).le)
        (mul_le_mul_of_nonneg_left (hVn D.k) (D.hm D.k).le)
    linarith [hVn D.i]
  have hx0T : ‖T • D.x0‖ = T * |D.u| := by
    rw [norm_smul, Real.norm_of_nonneg hT.le, D.norm_x0]
  have hpred' : ∀ τ ∈ Icc tB (tB + 16 * S2), 2 * (T * |D.u| / 4)
      ≤ ‖((X tB).1 D.i + (τ - tB) • (X tB).2 D.i) - (D.m D.j + D.m D.k)⁻¹ •
        (pairPos D.m X D.j D.k tB + (τ - tB) • pairMom D.m X D.j D.k tB)‖ := by
    intro τ hτ
    have hs0 : 0 ≤ τ - tB := by linarith [hτ.1]
    have hs1 : τ - tB ≤ 16 * S2 := by linarith [hτ.2]
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = τ - tB := ⟨_, rfl⟩
    rw [← hs] at hs0 hs1 ⊢
    have e : ((X tB).1 D.i + s • (X tB).2 D.i) - (D.m D.j + D.m D.k)⁻¹ •
        (pairPos D.m X D.j D.k tB + s • pairMom D.m X D.j D.k tB)
        = -(T • D.x0) - (E' + ((D.m D.j + D.m D.k)⁻¹ * D.m D.k) • r)
          - s • ((D.m D.j + D.m D.k)⁻¹ • pairMom D.m X D.j D.k tB - (X tB).2 D.i) := by
      rw [← hoff, smul_add, smul_sub, smul_comm (D.m D.j + D.m D.k)⁻¹ s]; abel
    rw [e]
    have n1 : ‖s • ((D.m D.j + D.m D.k)⁻¹ • pairMom D.m X D.j D.k tB - (X tB).2 D.i)‖
        ≤ 32 * S2 * (‖D.b‖ + ηB) := by
      rw [norm_smul, Real.norm_of_nonneg hs0]
      calc s * ‖(D.m D.j + D.m D.k)⁻¹ • pairMom D.m X D.j D.k tB - (X tB).2 D.i‖
          ≤ 16 * S2 * (2 * (‖D.b‖ + ηB)) := mul_le_mul hs1 hvoff (norm_nonneg _) (by positivity)
        _ = 32 * S2 * (‖D.b‖ + ηB) := by ring
    have n2 := norm_le_insert' (-(T • D.x0))
      (-(T • D.x0) - (E' + ((D.m D.j + D.m D.k)⁻¹ * D.m D.k) • r)
          - s • ((D.m D.j + D.m D.k)⁻¹ • pairMom D.m X D.j D.k tB - (X tB).2 D.i))
    have e2 : -(T • D.x0) - (-(T • D.x0) - (E' + ((D.m D.j + D.m D.k)⁻¹ * D.m D.k) • r)
          - s • ((D.m D.j + D.m D.k)⁻¹ • pairMom D.m X D.j D.k tB - (X tB).2 D.i))
        = (E' + ((D.m D.j + D.m D.k)⁻¹ * D.m D.k) • r)
          + s • ((D.m D.j + D.m D.k)⁻¹ • pairMom D.m X D.j D.k tB - (X tB).2 D.i) := by abel
    rw [e2, norm_neg, hx0T] at n2
    have n3 := norm_add_le (E' + ((D.m D.j + D.m D.k)⁻¹ * D.m D.k) • r)
      (s • ((D.m D.j + D.m D.k)⁻¹ • pairMom D.m X D.j D.k tB - (X tB).2 D.i))
    linarith
  have hρspec := rhoOf_spec (ζ := ‖D.w2‖) D.hμ2.le D.L2_ne
  have hwspec := wcapOf_spec (ζ := ‖D.w2‖) (ρ := D.ρb) D.hμ2.le D.ρb_pos
  have hMs : D.m D.j + D.m D.k + D.m D.i = D.Ms := by rw [D.Ms_eq]; ring
  have P := passage hX D.hjk (Ne.symm D.hik) (Ne.symm D.hij) D.hG D.hm (z := D.w2) (μ := D.μ2)
    (Ls := D.L2) (ρ₁ := D.ρb) (wcap := D.wb) (η := η2) (t₀ := tB) (W := 16 * S2)
    (ρs := S2 * ‖D.w2‖ / 2) (rbar := 2 * S2 * ‖D.w2‖) (Dh := T * |D.u| / 4) rfl D.w2_ne
    D.ρb_pos hrcb hρspec hwspec.1 hwspec.2 hη0 hη1 hη2 hη3 hη4 (by linarith)
    (hwδ.trans hw) (by rw [hang, sub_self, abs_zero]; exact hη0.le) happ
    (by rw [← hr]; exact hrlo) hρ hμρ (by rw [← hr]; exact hrhi) (le_of_eq (by ring)) hrcD
    (by rw [hMs]; exact hdrift) hDh hpred'
  rw [D.turn2] at P
  obtain ⟨Psep, Pturn, Prec, Prlo, Prhi, Pvi, Pxi, Pmom, Ppos⟩ := P
  have hK2 := D.K2_nonneg
  have hmomB : ‖pairMom D.m X D.j D.k tB - (D.m D.j + D.m D.k) • D.C2‖
      ≤ (D.m D.j + D.m D.k) * ηB := by
    have e : pairMom D.m X D.j D.k tB - (D.m D.j + D.m D.k) • D.C2
        = D.m D.j • dv D.j + D.m D.k • dv D.k := by
      rw [D.com2']; unfold pairMom; rw [hV D.j, hV D.k]; module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (D.hm _).le, Real.norm_of_nonneg (D.hm _).le,
      add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hdvn D.j) (D.hm D.j).le)
      (mul_le_mul_of_nonneg_left (hdvn D.k) (D.hm D.k).le)
  have hmomC : ‖pairMom D.m X D.j D.k (tB + 16 * S2) - (D.m D.j + D.m D.k) • D.C2‖
      ≤ (D.m D.j + D.m D.k) * (η2 + ηB) := by
    have := norm_sub_le_norm_sub_add_norm_sub (pairMom D.m X D.j D.k (tB + 16 * S2))
      (pairMom D.m X D.j D.k tB) ((D.m D.j + D.m D.k) • D.C2)
    rw [mul_add]; linarith
  have hηC0 : 0 ≤ ηC := by rw [hηC]; positivity
  have hvel : ‖(X (tB + 16 * S2)).2 - D.cs‖ ≤ ηC := by
    rw [pi_norm_le_iff_of_nonneg hηC0]
    intro l
    have hcl := pair_members_close (D.hm D.j) (D.hm D.k) hmomC Pturn
    have hK : Kturn D.μ2 ‖D.w2‖ D.L2 D.wb = D.K2 := rfl
    rw [hK] at hcl
    rcases mem_three D.hij D.hjk D.hik l with rfl | rfl | rfl
    · show ‖(X (tB + 16 * S2)).2 D.i - D.cs D.i‖ ≤ ηC
      rw [D.cs_i]
      have := norm_sub_le_norm_sub_add_norm_sub ((X (tB + 16 * S2)).2 D.i) ((X tB).2 D.i)
        (D.b D.i)
      have h2 : ‖(X tB).2 D.i - D.b D.i‖ ≤ ηB := by
        have := hdvn D.i; rw [hdv] at this; exact this
      have h3 : 0 ≤ D.K2 * η2 := by positivity
      rw [hηC]; linarith
    · show ‖(X (tB + 16 * S2)).2 D.j - D.cs D.j‖ ≤ ηC
      rw [vel_fst_eq (m := D.m) (X := X) (α := D.j) (β := D.k) hM2.ne' (tB + 16 * S2), D.cs_j]
      refine hcl.1.trans ?_
      rw [hηC]; linarith
    · show ‖(X (tB + 16 * S2)).2 D.k - D.cs D.k‖ ≤ ηC
      rw [vel_snd_eq (m := D.m) (X := X) (α := D.j) (β := D.k) hM2.ne' (tB + 16 * S2), D.cs_k]
      refine hcl.2.trans ?_
      rw [hηC]; linarith
  -- positions at the end
  obtain ⟨rC, hrC⟩ : ∃ rC : Pt, rC = relPos X D.j D.k (tB + 16 * S2) := ⟨_, rfl⟩
  rw [← hrC] at Prhi Prlo
  obtain ⟨Zc, hZc⟩ : ∃ Zc : Pt, Zc = (D.m D.j + D.m D.k)⁻¹ • pairPos D.m X D.j D.k (tB + 16 * S2)
      - (X (tB + 16 * S2)).1 D.i - T • D.x0 := ⟨_, rfl⟩
  have hZn : ‖Zc‖ ≤ EB' + 2 * S2 * ‖D.w2‖ + 32 * S2 * (‖D.b‖ + ηB) + 2 * η2 := by
    have e : Zc = (E' + ((D.m D.j + D.m D.k)⁻¹ * D.m D.k) • r)
        + (16 * S2) • ((D.m D.j + D.m D.k)⁻¹ • pairMom D.m X D.j D.k tB - (X tB).2 D.i)
        + (D.m D.j + D.m D.k)⁻¹ • (pairPos D.m X D.j D.k (tB + 16 * S2)
            - (pairPos D.m X D.j D.k tB + (16 * S2) • pairMom D.m X D.j D.k tB))
        - ((X (tB + 16 * S2)).1 D.i - ((X tB).1 D.i + (16 * S2) • (X tB).2 D.i)) := by
      rw [hZc, ← hoff, smul_sub, smul_sub, smul_add,
        smul_comm (D.m D.j + D.m D.k)⁻¹ (16 * S2)]
      abel
    rw [e]
    have n1 : ‖(16 * S2) • ((D.m D.j + D.m D.k)⁻¹ • pairMom D.m X D.j D.k tB - (X tB).2 D.i)‖
        ≤ 32 * S2 * (‖D.b‖ + ηB) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc 16 * S2 * ‖(D.m D.j + D.m D.k)⁻¹ • pairMom D.m X D.j D.k tB - (X tB).2 D.i‖
          ≤ 16 * S2 * (2 * (‖D.b‖ + ηB)) := mul_le_mul_of_nonneg_left hvoff (by positivity)
        _ = 32 * S2 * (‖D.b‖ + ηB) := by ring
    have n2 : ‖(D.m D.j + D.m D.k)⁻¹ • (pairPos D.m X D.j D.k (tB + 16 * S2)
            - (pairPos D.m X D.j D.k tB + (16 * S2) • pairMom D.m X D.j D.k tB))‖ ≤ η2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM2.le), inv_mul_le_iff₀ hM2]
      exact Ppos
    refine (norm_sub_le _ _).trans ?_
    have n3 := norm_add_le ((E' + ((D.m D.j + D.m D.k)⁻¹ * D.m D.k) • r)
        + (16 * S2) • ((D.m D.j + D.m D.k)⁻¹ • pairMom D.m X D.j D.k tB - (X tB).2 D.i))
      ((D.m D.j + D.m D.k)⁻¹ • (pairPos D.m X D.j D.k (tB + 16 * S2)
            - (pairPos D.m X D.j D.k tB + (16 * S2) • pairMom D.m X D.j D.k tB)))
    have n4 := norm_add_le (E' + ((D.m D.j + D.m D.k)⁻¹ * D.m D.k) • r)
      ((16 * S2) • ((D.m D.j + D.m D.k)⁻¹ • pairMom D.m X D.j D.k tB - (X tB).2 D.i))
    linarith
  have hrCn : ∀ c : ℝ, |c| ≤ 1 → ‖c • rC‖ ≤ 32 * D.wb * S2 := by
    intro c hc
    rw [norm_smul, Real.norm_eq_abs]
    calc |c| * ‖rC‖ ≤ 1 * ‖rC‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ ≤ 32 * D.wb * S2 := by rw [one_mul]; linarith
  have hfarj : ‖(X (tB + 16 * S2)).1 D.j - (X (tB + 16 * S2)).1 D.i - T • D.x0‖ ≤ EC := by
    have e : (X (tB + 16 * S2)).1 D.j - (X (tB + 16 * S2)).1 D.i - T • D.x0
        = Zc - ((D.m D.j + D.m D.k)⁻¹ * D.m D.k) • rC := by
      have := pos_fst_eq (m := D.m) (X := X) (α := D.j) (β := D.k) hM2.ne' (tB + 16 * S2)
      rw [this, hZc, hrC, smul_sub, smul_smul]; abel
    rw [e, hEC]
    refine (norm_sub_le _ _).trans ?_
    linarith [hrCn _ hfk]
  have hfark : ‖(X (tB + 16 * S2)).1 D.k - (X (tB + 16 * S2)).1 D.i - T • D.x0‖ ≤ EC := by
    have e : (X (tB + 16 * S2)).1 D.k - (X (tB + 16 * S2)).1 D.i - T • D.x0
        = Zc + ((D.m D.j + D.m D.k)⁻¹ * D.m D.j) • rC := by
      have := pos_snd_eq (m := D.m) (X := X) (α := D.j) (β := D.k) hM2.ne' (tB + 16 * S2)
      rw [this, hZc, hrC, smul_add, smul_smul]; abel
    rw [e, hEC]
    refine (norm_add_le _ _).trans ?_
    linarith [hrCn _ hfj]
  refine ⟨Psep, ⟨hvel, Prec, ?_, hfarj, hfark⟩⟩
  rw [← hrC]; linarith

end TP

end CollinearScattering
