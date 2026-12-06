/-
The forward orbits of the box at the Lagrange collision point.

For an admissible stable coordinate `s` the box gives a forward orbit in the ball from the box
point (`bOrbit`, chosen); `borb s τ` is the corresponding reduced vector. This file proves:

* `regular_of_continuousAt`: the reduced field is discontinuous at every state that is not
  regular (one of the two binary collision distances vanishes, and the force blows up along the
  `x` direction). Hence (`ball_regular`) every point of the ball of a box is regular, since the
  field is differentiable there.
* `borb_zero`, `borb_hasDerivAt`, `borb_regular`: `borb s` starts at the box point, solves the
  reduced equation for `τ ≥ 0` and is regular.
* `borb_near`, `borb_sub`: exponential approach to `Lminus`, and the Lipschitz dependence on `s`
  at the same exponential rate (`TailContinuity.forward_orbits_diff`).
* `borb_extend`: the orbit extends a little to negative times (local existence and uniqueness
  for the reduced field).
-/
import CollinearScattering.TangentSpine
import CollinearScattering.TailContinuity
import CollinearScattering.FlowDeriv

open Set Filter Topology Metric

namespace CollinearScattering.CollisionOrbit

open Reduced EjectionFamily FullImage FlowDeriv

/-! ## The field blows up at states that are not regular -/

lemma no_blowup {g : ℝ → ℝ} {K c ε₀ : ℝ} (hc : 0 < c) (hε₀ : 0 < ε₀) (hg : ContinuousAt g 0)
    (hb : ∀ ε, 0 < ε → ε ≤ ε₀ → g ε ≤ K - c / ε ^ 2) : False := by
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1 hg 1 one_pos
  set X : ℝ := |K| + |g 0| + 1 with hX
  have hXpos : 0 < X := by positivity
  set ε : ℝ := min (min ε₀ (δ / 2)) (√(c / X)) with hεdef
  have hε : 0 < ε := lt_min (lt_min hε₀ (by linarith)) (Real.sqrt_pos.2 (by positivity))
  have hε1 : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε < δ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hε3 : ε ^ 2 ≤ c / X := by
    have h := min_le_right (min ε₀ (δ / 2)) (√(c / X))
    calc ε ^ 2 ≤ (√(c / X)) ^ 2 := pow_le_pow_left₀ hε.le h 2
      _ = c / X := Real.sq_sqrt (by positivity)
  have hcX : X ≤ c / ε ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hXpos] at hε3
    linarith
  have h1 := hb ε hε hε1
  have h2 := hcont (show dist ε 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_pos hε]; exact hε2)
  rw [Real.dist_eq] at h2
  have h3 := neg_abs_le (g 0)
  have h4 := le_abs_self K
  have h5 := (abs_lt.1 h2).1
  linarith

lemma rN_le {s : State} (h : 1 ≤ s.N) : 1 ≤ s.rN ∧ s.rN ≤ s.N := by
  refine ⟨by rw [State.rN, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt h, ?_⟩
  rw [State.rN, Real.sqrt_le_left (by linarith)]
  nlinarith

lemma abs_v_le {x a c d ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1) :
    |(State.mk (x + ε) 0 a 0 c d).v| ≤ |a| + (|x| + 1) * |c| := by
  set s : State := ⟨x + ε, 0, a, 0, c, d⟩ with hs
  have hN : 1 ≤ s.N := by simp only [State.N, s]; nlinarith [sq_nonneg (x + ε)]
  have hx : |x + ε| ≤ |x| + 1 := (abs_add_le x ε).trans (by rw [abs_of_pos hε]; linarith)
  have hnum : |s.a + s.x * s.c + s.y * s.d| ≤ |a| + (|x| + 1) * |c| := by
    show |a + (x + ε) * c + 0 * d| ≤ _
    rw [zero_mul, add_zero]
    calc _ ≤ |a| + |(x + ε) * c| := abs_add_le _ _
      _ = |a| + |x + ε| * |c| := by rw [abs_mul]
      _ ≤ _ := by gcongr
  show |(s.a + s.x * s.c + s.y * s.d) / s.N| ≤ _
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < s.N)]
  exact (div_le_self (abs_nonneg _) hN).trans hnum

/-- At a state with `P = 0` the coordinate `a` of the field tends to `-∞` along `x`. -/
lemma field_a_le {x a b c d ε : ℝ} (hx : a0 * x + b0 = 0) (hε : 0 < ε) (hε1 : a0 * ε ≤ b0)
    (hε2 : ε ≤ 1) :
    (State.mk (x + ε) 0 a b c d).field.a
      ≤ 3 / 2 * ((|a| + (|x| + 1) * |c|) * |a|) + b ^ 2 - b0 / (a0 * ε) ^ 2 := by
  set s : State := ⟨x + ε, 0, a, b, c, d⟩ with hs
  have hN1 : 1 ≤ s.N := by simp only [State.N, s]; nlinarith [sq_nonneg (x + ε)]
  obtain ⟨hr1, -⟩ := rN_le hN1
  have e1 : a0 * (x + ε) + b0 = a0 * ε := by linear_combination hx
  have ha0ε : 0 < a0 * ε := mul_pos a0_pos hε
  have hP : s.P = (a0 * ε) ^ 2 := by simp only [State.P, s]; rw [e1]; ring
  have hiP : s.iP = (a0 * ε)⁻¹ := by unfold State.iP; rw [hP, Real.sqrt_sq ha0ε.le]
  have hneg : a0 * (x + ε) - b0 ≤ 0 := by linarith [b0_pos]
  have hiM : 0 ≤ s.iM := by unfold State.iM; exact inv_nonneg.2 (Real.sqrt_nonneg _)
  have hF : s.F1r ≤ -(b0 / (a0 * ε) ^ 2) := by
    have e2 : (a0 * (x + ε) + b0) * (a0 * ε)⁻¹ ^ 3 = 1 / (a0 * ε) ^ 2 := by
      rw [e1]; field_simp
    have h3 : (a0 * (x + ε) - b0) * s.iM ^ 3 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (pow_nonneg hiM 3)
    show -b0 - b0 * ((a0 * (x + ε) + b0) * s.iP ^ 3 - (a0 * (x + ε) - b0) * s.iM ^ 3) ≤ _
    rw [hiP, e2]
    have h4 := mul_nonpos_of_nonneg_of_nonpos b0_pos.le h3
    have h5 : b0 * (1 / (a0 * ε) ^ 2) = b0 / (a0 * ε) ^ 2 := by ring
    rw [mul_sub, h5]
    linarith [b0_pos]
  have hFneg : s.F1r ≤ 0 := hF.trans (neg_nonpos.2 (div_nonneg b0_pos.le (sq_nonneg _)))
  have hNrN : s.N * s.rN * s.F1r ≤ s.F1r := by
    have h1 : 1 ≤ s.N * s.rN := by nlinarith
    have := mul_le_mul_of_nonpos_right h1 hFneg
    linarith
  have hv := abs_v_le (x := x) (a := a) (c := c) (d := d) hε hε2
  have hv' : |s.v| ≤ |a| + (|x| + 1) * |c| := by
    have e : s.v = (State.mk (x + ε) 0 a 0 c d).v := by simp [State.v, State.N, s]
    rw [e]; exact hv
  have hva : 3 / 2 * s.v * a ≤ 3 / 2 * ((|a| + (|x| + 1) * |c|) * |a|) := by
    have h1 : s.v * a ≤ |s.v| * |a| := by rw [← abs_mul]; exact le_abs_self _
    have h2 : |s.v| * |a| ≤ (|a| + (|x| + 1) * |c|) * |a| :=
      mul_le_mul_of_nonneg_right hv' (abs_nonneg _)
    nlinarith
  show s.N * s.rN * s.F1r + 3 / 2 * s.v * a - (a ^ 2 - b ^ 2) ≤ _
  linarith [sq_nonneg a]

/-- At a state with `M = 0` the coordinate `a` of the field tends to `+∞` along `x`. -/
lemma field_a_ge {x a b c d ε : ℝ} (hx : a0 * x - b0 = 0) (hε : 0 < ε) (hε2 : ε ≤ 1) :
    b0 / (a0 * ε) ^ 2 - ((1 + (|x| + 1) ^ 2) ^ 2 * (b0 + 1 / b0)
      + 3 / 2 * ((|a| + (|x| + 1) * |c|) * |a|) + a ^ 2)
      ≤ (State.mk (x + ε) 0 a b c d).field.a := by
  set s : State := ⟨x + ε, 0, a, b, c, d⟩ with hs
  have hN1 : 1 ≤ s.N := by simp only [State.N, s]; nlinarith [sq_nonneg (x + ε)]
  obtain ⟨hr1, hr2⟩ := rN_le hN1
  have hxe : |x + ε| ≤ |x| + 1 := (abs_add_le x ε).trans (by rw [abs_of_pos hε]; linarith)
  have hNmax : s.N ≤ 1 + (|x| + 1) ^ 2 := by
    simp only [State.N, s]
    have : (x + ε) ^ 2 ≤ (|x| + 1) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hxe 2
    nlinarith
  have e1 : a0 * (x + ε) - b0 = a0 * ε := by linear_combination hx
  have ha0ε : 0 < a0 * ε := mul_pos a0_pos hε
  have hM : s.M = (a0 * ε) ^ 2 := by simp only [State.M, s]; rw [e1]; ring
  have hiM : s.iM = (a0 * ε)⁻¹ := by unfold State.iM; rw [hM, Real.sqrt_sq ha0ε.le]
  have e3 : a0 * (x + ε) + b0 = a0 * ε + 2 * b0 := by linear_combination hx
  have hpos : 0 < a0 * ε + 2 * b0 := by linarith [b0_pos]
  have hP : s.P = (a0 * ε + 2 * b0) ^ 2 := by simp only [State.P, s]; rw [e3]; ring
  have hiP : s.iP = (a0 * ε + 2 * b0)⁻¹ := by unfold State.iP; rw [hP, Real.sqrt_sq hpos.le]
  have hX0 : 0 ≤ (a0 * (x + ε) + b0) * s.iP ^ 3 := by
    rw [hiP, e3]; exact mul_nonneg hpos.le (pow_nonneg (inv_nonneg.2 hpos.le) 3)
  have hX1 : (a0 * (x + ε) + b0) * s.iP ^ 3 ≤ 1 / b0 ^ 2 := by
    rw [hiP, e3]
    have e : (a0 * ε + 2 * b0) * (a0 * ε + 2 * b0)⁻¹ ^ 3 = 1 / (a0 * ε + 2 * b0) ^ 2 := by
      field_simp
    rw [e]
    apply one_div_le_one_div_of_le (pow_pos b0_pos 2)
    nlinarith [b0_pos]
  have hF : b0 / (a0 * ε) ^ 2 - (b0 + 1 / b0) ≤ s.F1r := by
    have e2 : (a0 * (x + ε) - b0) * (a0 * ε)⁻¹ ^ 3 = 1 / (a0 * ε) ^ 2 := by
      rw [e1]; field_simp
    show _ ≤ -b0 - b0 * ((a0 * (x + ε) + b0) * s.iP ^ 3 - (a0 * (x + ε) - b0) * s.iM ^ 3)
    rw [hiM, e2]
    have h5 : b0 * (1 / b0 ^ 2) = 1 / b0 := by have := b0_pos.ne'; field_simp
    have h6 : b0 * (1 / (a0 * ε) ^ 2) = b0 / (a0 * ε) ^ 2 := by ring
    have h7 : b0 * ((a0 * (x + ε) + b0) * s.iP ^ 3) ≤ b0 * (1 / b0 ^ 2) :=
      mul_le_mul_of_nonneg_left hX1 b0_pos.le
    rw [mul_sub, h6]
    linarith
  have hNrN : b0 / (a0 * ε) ^ 2 - (1 + (|x| + 1) ^ 2) ^ 2 * (b0 + 1 / b0)
      ≤ s.N * s.rN * s.F1r := by
    have hB : 0 ≤ b0 / (a0 * ε) ^ 2 := div_nonneg b0_pos.le (sq_nonneg _)
    have hc : 0 < b0 + 1 / b0 := by
      have := b0_pos; have : 0 < 1 / b0 := one_div_pos.2 b0_pos; linarith
    have h1 : 1 ≤ s.N * s.rN := by nlinarith
    have h2 : s.N * s.rN ≤ (1 + (|x| + 1) ^ 2) ^ 2 := by
      calc s.N * s.rN ≤ s.N * s.N := mul_le_mul_of_nonneg_left hr2 (by linarith)
        _ ≤ (1 + (|x| + 1) ^ 2) * (1 + (|x| + 1) ^ 2) := by nlinarith
        _ = _ := by ring
    have h3 : s.N * s.rN * (b0 / (a0 * ε) ^ 2 - (b0 + 1 / b0)) ≤ s.N * s.rN * s.F1r :=
      mul_le_mul_of_nonneg_left hF (by linarith)
    rw [mul_sub] at h3
    have h4 : b0 / (a0 * ε) ^ 2 ≤ s.N * s.rN * (b0 / (a0 * ε) ^ 2) := le_mul_of_one_le_left hB h1
    have h5 : s.N * s.rN * (b0 + 1 / b0) ≤ (1 + (|x| + 1) ^ 2) ^ 2 * (b0 + 1 / b0) :=
      mul_le_mul_of_nonneg_right h2 hc.le
    linarith
  have hv := abs_v_le (x := x) (a := a) (c := c) (d := d) hε hε2
  have hv' : |s.v| ≤ |a| + (|x| + 1) * |c| := by
    have e : s.v = (State.mk (x + ε) 0 a 0 c d).v := by simp [State.v, State.N, s]
    rw [e]; exact hv
  have hva : -(3 / 2 * ((|a| + (|x| + 1) * |c|) * |a|)) ≤ 3 / 2 * s.v * a := by
    have h1 : -(|s.v| * |a|) ≤ s.v * a := by rw [← abs_mul]; exact neg_abs_le _
    have h2 : |s.v| * |a| ≤ (|a| + (|x| + 1) * |c|) * |a| :=
      mul_le_mul_of_nonneg_right hv' (abs_nonneg _)
    nlinarith
  show _ ≤ s.N * s.rN * s.F1r + 3 / 2 * s.v * a - (a ^ 2 - b ^ 2)
  linarith [sq_nonneg b]

lemma ofVec_update (w : Fin 6 → ℝ) (ε : ℝ) :
    State.ofVec (Function.update w 0 (w 0 + ε)) = ⟨w 0 + ε, w 1, w 2, w 3, w 4, w 5⟩ := by
  simp [State.ofVec, Function.update]

/-- **The reduced field is discontinuous at every state that is not regular.** -/
theorem regular_of_continuousAt {w : Fin 6 → ℝ} (h : ContinuousAt fieldVec w) :
    (State.ofVec w).Regular := by
  by_contra hreg
  set u : ℝ → Fin 6 → ℝ := fun ε => Function.update w 0 (w 0 + ε) with hu
  have hu0 : u 0 = w := by simp [hu]
  have huc : Continuous u := continuous_const.update 0 (continuous_const.add continuous_id)
  set g : ℝ → ℝ := fun ε => fieldVec (u ε) 2 with hg
  have hgc : ContinuousAt g 0 :=
    (continuous_apply 2).continuousAt.comp (ContinuousAt.comp_of_eq h huc.continuousAt hu0)
  have hgε : ∀ ε, g ε = (State.mk (w 0 + ε) (w 1) (w 2) (w 3) (w 4) (w 5)).field.a := by
    intro ε
    show (State.ofVec (u ε)).field.toVec 2 = _
    rw [hu, ofVec_update]
    rfl
  have hP0 : 0 ≤ (State.ofVec w).P := by simp only [State.P]; positivity
  have hM0 : 0 ≤ (State.ofVec w).M := by simp only [State.M]; positivity
  have hPM : (State.ofVec w).P = 0 ∨ (State.ofVec w).M = 0 := by
    by_contra hne
    push Not at hne
    exact hreg ⟨lt_of_le_of_ne hP0 (Ne.symm hne.1), lt_of_le_of_ne hM0 (Ne.symm hne.2)⟩
  have ha0 := a0_pos
  have hb0 := b0_pos
  rcases hPM with hP | hM
  · simp only [State.P, State.ofVec] at hP
    have h1 : (a0 * w 0 + b0) ^ 2 = 0 := by nlinarith [sq_nonneg (a0 * w 0 + b0), sq_nonneg (a0 * w 1)]
    have h2 : (a0 * w 1) ^ 2 = 0 := by nlinarith [sq_nonneg (a0 * w 0 + b0), sq_nonneg (a0 * w 1)]
    have hx : a0 * w 0 + b0 = 0 := pow_eq_zero_iff (by norm_num) |>.1 h1
    have hy : w 1 = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    refine no_blowup (g := g) (K := 3 / 2 * ((|w 2| + (|w 0| + 1) * |w 4|) * |w 2|) + w 3 ^ 2)
      (c := b0 / a0 ^ 2) (ε₀ := min 1 (b0 / a0)) (div_pos hb0 (pow_pos ha0 2))
      (lt_min one_pos (div_pos hb0 ha0)) hgc ?_
    intro ε hε hεle
    rw [hgε, hy]
    have hε1 : a0 * ε ≤ b0 := by
      have := (min_le_right _ _).trans' hεle
      rw [le_div_iff₀ ha0] at this; linarith
    have := field_a_le (a := w 2) (b := w 3) (c := w 4) (d := w 5) hx hε hε1
      ((min_le_left _ _).trans' hεle)
    have e : b0 / (a0 * ε) ^ 2 = b0 / a0 ^ 2 / ε ^ 2 := by field_simp
    rw [e] at this
    exact this
  · simp only [State.M, State.ofVec] at hM
    have h1 : (a0 * w 0 - b0) ^ 2 = 0 := by nlinarith [sq_nonneg (a0 * w 0 - b0), sq_nonneg (a0 * w 1)]
    have h2 : (a0 * w 1) ^ 2 = 0 := by nlinarith [sq_nonneg (a0 * w 0 - b0), sq_nonneg (a0 * w 1)]
    have hx : a0 * w 0 - b0 = 0 := pow_eq_zero_iff (by norm_num) |>.1 h1
    have hy : w 1 = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    refine no_blowup (g := fun ε => -g ε)
      (K := (1 + (|w 0| + 1) ^ 2) ^ 2 * (b0 + 1 / b0)
        + 3 / 2 * ((|w 2| + (|w 0| + 1) * |w 4|) * |w 2|) + w 2 ^ 2)
      (c := b0 / a0 ^ 2) (ε₀ := 1) (div_pos hb0 (pow_pos ha0 2)) one_pos hgc.neg ?_
    intro ε hε hεle
    show -g ε ≤ _
    rw [hgε, hy]
    have := field_a_ge (a := w 2) (b := w 3) (c := w 4) (d := w 5) hx hε hεle
    have e : b0 / (a0 * ε) ^ 2 = b0 / a0 ^ 2 / ε ^ 2 := by field_simp
    rw [e] at this
    linarith

/-! ## The box orbits -/

/-- The frame at `Lminus`. -/
noncomputable abbrev fr := LagrangeFrame.frame

/-- The two components of the field in the frame. -/
noncomputable abbrev gU := adaptedU fieldVec Lminus.toVec LagrangeFrame.frame
noncomputable abbrev gS := adaptedS fieldVec Lminus.toVec LagrangeFrame.frame

open Classical in
/-- The forward orbit of the box from `(ΨL s, s)` (chosen). -/
noncomputable def bOrbit (ρL : ℝ) (ΨL : LagrangeFrame.E3 → LagrangeFrame.E3)
    (s : LagrangeFrame.E3) : (ℝ → LagrangeFrame.E3) × (ℝ → LagrangeFrame.E3) :=
  if h : ∃ x : (ℝ → LagrangeFrame.E3) × (ℝ → LagrangeFrame.E3),
      Cone.ForwardOrbit gU gS (closedBall 0 ρL) x.1 x.2 0 ∧ x.2 0 = s ∧ x.1 0 = ΨL s
  then h.choose else 0

/-- The reduced vector along the forward orbit of the box from the box point of `s`. -/
noncomputable def borb (ρL : ℝ) (ΨL : LagrangeFrame.E3 → LagrangeFrame.E3)
    (s : LagrangeFrame.E3) (τ : ℝ) : Fin 6 → ℝ :=
  Lminus.toVec + fr.symm ((bOrbit ρL ΨL s).1 τ, (bOrbit ρL ΨL s).2 τ)

/-- The rate of approach. -/
noncomputable def kap (ℓL LL : ℝ) : ℝ := LagrangeFrame.bL - ℓL - ℓL * LL

/-- The norm of the inverse frame. -/
noncomputable def Cw : ℝ :=
  ‖(fr.symm : LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ))‖

section Box

variable {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}

lemma norm_frsymm_le (z : LagrangeFrame.E3 × LagrangeFrame.E3) : ‖fr.symm z‖ ≤ Cw * ‖z‖ :=
  (fr.symm : LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ)).le_opNorm z

lemma Cw_nonneg : 0 ≤ Cw := norm_nonneg _

lemma kap_pos (hBL : LBox ℓL LL ρL ΦL ΨL) : 0 < kap ℓL LL := by
  have := hBL.hLs2; unfold kap; linarith

lemma fr_field (z : LagrangeFrame.E3 × LagrangeFrame.E3) :
    fr.symm (gU z, gS z) = fieldVec (Lminus.toVec + fr.symm z) := by
  show fr.symm ((fr (fieldVec (Lminus.toVec + fr.symm z))).1,
    (fr (fieldVec (Lminus.toVec + fr.symm z))).2) = _
  rw [Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]

theorem bOrbit_spec (hBL : LBox ℓL LL ρL ΦL ΨL) {s : LagrangeFrame.E3}
    (hs : ‖s‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL) :
    Cone.ForwardOrbit gU gS (closedBall 0 ρL) (bOrbit ρL ΨL s).1 (bOrbit ρL ΨL s).2 0 ∧
      (bOrbit ρL ΨL s).2 0 = s ∧ (bOrbit ρL ΨL s).1 0 = ΨL s := by
  have hex : ∃ x : (ℝ → LagrangeFrame.E3) × (ℝ → LagrangeFrame.E3),
      Cone.ForwardOrbit gU gS (closedBall 0 ρL) x.1 x.2 0 ∧ x.2 0 = s ∧ x.1 0 = ΨL s := by
    obtain ⟨u, σ, ho, hσ, hu⟩ := hBL.Ψex s hs
    exact ⟨(u, σ), ho, hσ, hu⟩
  have e : bOrbit ρL ΨL s = hex.choose := by unfold bOrbit; rw [dif_pos hex]
  rw [e]
  exact hex.choose_spec

theorem zero_orbit (hBL : LBox ℓL LL ρL ΦL ΨL) :
    Cone.ForwardOrbit gU gS (closedBall 0 ρL) (fun _ => (0 : LagrangeFrame.E3))
      (fun _ => (0 : LagrangeFrame.E3)) 0 := by
  have h0u : gU ((0 : LagrangeFrame.E3), (0 : LagrangeFrame.E3)) = 0 := hBL.rest.h0u
  have h0s : gS ((0 : LagrangeFrame.E3), (0 : LagrangeFrame.E3)) = 0 := hBL.rest.h0s
  refine ⟨fun t _ => ?_, fun t _ => ?_, fun t _ => ?_⟩
  · rw [h0u]; exact hasDerivAt_const t _
  · rw [h0s]; exact hasDerivAt_const t _
  · simp [hBL.hρ.le]

theorem borb_zero (hBL : LBox ℓL LL ρL ΦL ΨL) {s : LagrangeFrame.E3}
    (hs : ‖s‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL) : borb ρL ΨL s 0 = boxPt ΨL s := by
  obtain ⟨-, h2, h1⟩ := bOrbit_spec hBL hs
  unfold borb boxPt
  rw [h1, h2]

theorem borb_hasDerivAt (hBL : LBox ℓL LL ρL ΦL ΨL) {s : LagrangeFrame.E3}
    (hs : ‖s‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivAt (borb ρL ΨL s) (fieldVec (borb ρL ΨL s τ)) τ := by
  obtain ⟨ho, -, -⟩ := bOrbit_spec hBL hs
  have h1 := (ho.du τ hτ).prodMk (ho.ds τ hτ)
  have h2 := (fr.symm.hasFDerivAt.comp_hasDerivAt τ h1).const_add Lminus.toVec
  have h3 : (fr.symm : LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ))
      (gU ((bOrbit ρL ΨL s).1 τ, (bOrbit ρL ΨL s).2 τ),
        gS ((bOrbit ρL ΨL s).1 τ, (bOrbit ρL ΨL s).2 τ)) = fieldVec (borb ρL ΨL s τ) :=
    fr_field _
  rw [h3] at h2
  exact h2

theorem borb_mem (hBL : LBox ℓL LL ρL ΦL ΨL) {s : LagrangeFrame.E3}
    (hs : ‖s‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL) {τ : ℝ} (hτ : 0 ≤ τ) :
    borb ρL ΨL s τ = Lminus.toVec + fr.symm ((bOrbit ρL ΨL s).1 τ, (bOrbit ρL ΨL s).2 τ) ∧
      ((bOrbit ρL ΨL s).1 τ, (bOrbit ρL ΨL s).2 τ) ∈ closedBall 0 ρL :=
  ⟨rfl, (bOrbit_spec hBL hs).1.mem τ hτ⟩

theorem borb_sub (hBL : LBox ℓL LL ρL ΦL ΨL) {s s' : LagrangeFrame.E3}
    (hs : ‖s‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL)
    (hs' : ‖s'‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖borb ρL ΨL s τ - borb ρL ΨL s' τ‖
      ≤ Cw * (1 + LL) * ‖s - s'‖ * Real.exp (-kap ℓL LL * τ) := by
  obtain ⟨o₁, h₁, -⟩ := bOrbit_spec hBL hs
  obtain ⟨o₂, h₂, -⟩ := bOrbit_spec hBL hs'
  have hd := forward_orbits_diff hBL.rest.hyp hBL.hL hBL.hLs1 hBL.hLs2 o₁ o₂ τ hτ
  rw [h₁, h₂] at hd
  have e : borb ρL ΨL s τ - borb ρL ΨL s' τ
      = fr.symm (((bOrbit ρL ΨL s).1 τ, (bOrbit ρL ΨL s).2 τ)
        - ((bOrbit ρL ΨL s').1 τ, (bOrbit ρL ΨL s').2 τ)) := by
    unfold borb; rw [map_sub]; abel
  rw [e]
  calc _ ≤ Cw * ‖((bOrbit ρL ΨL s).1 τ, (bOrbit ρL ΨL s).2 τ)
        - ((bOrbit ρL ΨL s').1 τ, (bOrbit ρL ΨL s').2 τ)‖ := norm_frsymm_le _
    _ ≤ Cw * ((1 + LL) * ‖s - s'‖ * Real.exp (-(LagrangeFrame.bL - ℓL - ℓL * LL) * τ)) :=
        mul_le_mul_of_nonneg_left hd Cw_nonneg
    _ = _ := by unfold kap; ring

theorem borb_near (hBL : LBox ℓL LL ρL ΦL ΨL) {s : LagrangeFrame.E3}
    (hs : ‖s‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖borb ρL ΨL s τ - Lminus.toVec‖ ≤ Cw * (1 + LL) * ‖s‖ * Real.exp (-kap ℓL LL * τ) := by
  obtain ⟨o₁, h₁, -⟩ := bOrbit_spec hBL hs
  have hd := forward_orbits_diff hBL.rest.hyp hBL.hL hBL.hLs1 hBL.hLs2 o₁ (zero_orbit hBL) τ hτ
  rw [h₁] at hd
  simp only [sub_zero] at hd
  have e : borb ρL ΨL s τ - Lminus.toVec
      = fr.symm ((bOrbit ρL ΨL s).1 τ, (bOrbit ρL ΨL s).2 τ) := by
    unfold borb; abel
  rw [e]
  have h0 : ((bOrbit ρL ΨL s).1 τ, (bOrbit ρL ΨL s).2 τ)
      - ((0 : LagrangeFrame.E3), (0 : LagrangeFrame.E3))
      = ((bOrbit ρL ΨL s).1 τ, (bOrbit ρL ΨL s).2 τ) := by simp
  rw [h0] at hd
  calc _ ≤ Cw * ‖((bOrbit ρL ΨL s).1 τ, (bOrbit ρL ΨL s).2 τ)‖ := norm_frsymm_le _
    _ ≤ Cw * ((1 + LL) * ‖s‖ * Real.exp (-(LagrangeFrame.bL - ℓL - ℓL * LL) * τ)) :=
        mul_le_mul_of_nonneg_left hd Cw_nonneg
    _ = _ := by unfold kap; ring

/-- **Every point of the ball of the box is regular.** -/
theorem ball_regular (hBL : LBox ℓL LL ρL ΦL ΨL) {z : LagrangeFrame.E3 × LagrangeFrame.E3}
    (hz : z ∈ closedBall 0 ρL) : (State.ofVec (Lminus.toVec + fr.symm z)).Regular := by
  apply regular_of_continuousAt
  have hu := (hBL.rest.hgu z hz).continuousAt
  have hs := (hBL.rest.hgs z hz).continuousAt
  have hpair : ContinuousAt (fun z' => fr.symm (gU z', gS z')) z :=
    fr.symm.continuous.continuousAt.comp (hu.prodMk hs)
  have e : fieldVec = fun w => fr.symm (gU (fr (w - Lminus.toVec)), gS (fr (w - Lminus.toVec))) := by
    funext w
    rw [fr_field, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]
  rw [e]
  have hin : ContinuousAt (fun w : Fin 6 → ℝ => fr (w - Lminus.toVec)) (Lminus.toVec + fr.symm z) :=
    (fr.continuous.comp (continuous_id.sub continuous_const)).continuousAt
  have hval : fr (Lminus.toVec + fr.symm z - Lminus.toVec) = z := by
    rw [add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply]
  exact ContinuousAt.comp_of_eq (g := fun z' => fr.symm (gU z', gS z')) hpair hin hval

theorem borb_regular (hBL : LBox ℓL LL ρL ΦL ΨL) {s : LagrangeFrame.E3}
    (hs : ‖s‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL) {τ : ℝ} (hτ : 0 ≤ τ) :
    (State.ofVec (borb ρL ΨL s τ)).Regular :=
  ball_regular hBL ((bOrbit_spec hBL hs).1.mem τ hτ)

/-- **The orbit extends to a little before `0`.** -/
theorem borb_extend (hBL : LBox ℓL LL ρL ΦL ΨL) {s : LagrangeFrame.E3}
    (hs : ‖s‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL) :
    ∃ η > 0, ∃ y : ℝ → Fin 6 → ℝ, (∀ τ, 0 ≤ τ → y τ = borb ρL ΨL s τ) ∧
      ∀ τ, -η < τ → HasDerivAt y (fieldVec (y τ)) τ ∧ (State.ofVec (y τ)).Regular := by
  have hw := borb_regular hBL hs le_rfl
  have hC : ContDiffAt ℝ 1 fieldVec (borb ρL ΨL s 0) :=
    (FlowTaylor.contDiffAt_two_fieldVec hw).of_le (by norm_num)
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
    hC.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ (0 : ℝ)
  have hαc : ContinuousAt α 0 := (hα 0 ⟨by linarith, by linarith⟩).continuousAt
  have hreg : ∀ᶠ τ in 𝓝 (0 : ℝ), α τ ∈ {w : Fin 6 → ℝ | (State.ofVec w).Regular} :=
    hαc.preimage_mem_nhds (FlowTaylor.isOpen_regular.mem_nhds (by rw [hα0]; exact hw))
  obtain ⟨ε', hε', hball⟩ := Metric.eventually_nhds_iff.1 hreg
  set η := min (ε / 2) (ε' / 2) with hηdef
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hηε : η ≤ ε / 2 := min_le_left _ _
  have hηε' : η ≤ ε' / 2 := min_le_right _ _
  have hαreg : ∀ τ, |τ| < ε' → (State.ofVec (α τ)).Regular := fun τ hτ =>
    hball (by rw [Real.dist_eq, sub_zero]; exact hτ)
  have hsolα : IsSolIn fieldVec Reg 0 η α :=
    ⟨fun t ht => hα t ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      fun t ht => hαreg t (by rw [abs_of_nonneg ht.1]; linarith [ht.2])⟩
  have hsolb : IsSolIn fieldVec Reg 0 η (borb ρL ΨL s) :=
    ⟨fun t ht => borb_hasDerivAt hBL hs ht.1, fun t ht => borb_regular hBL hs ht.1⟩
  have e1 := fsol_eqOn FlowTaylor.isOpen_regular FlowTaylor.contDiffOn_two_fieldVec hsolα hα0
  have e2 := fsol_eqOn FlowTaylor.isOpen_regular FlowTaylor.contDiffOn_two_fieldVec hsolb rfl
  have hagree : ∀ t ∈ Icc 0 η, α t = borb ρL ΨL s t := fun t ht => (e1 t ht).symm.trans (e2 t ht)
  set y : ℝ → Fin 6 → ℝ := fun τ => if τ < 0 then α τ else borb ρL ΨL s τ with hydef
  have hyα : ∀ τ', -η < τ' → τ' < η → y τ' = α τ' := by
    intro τ' h1 h2
    by_cases h : τ' < 0
    · simp [hydef, h]
    · simp only [hydef, h, if_false]
      exact (hagree τ' ⟨not_lt.1 h, h2.le⟩).symm
  refine ⟨η, hη, y, fun τ hτ => by simp [hydef, not_lt.2 hτ], fun τ hτ => ?_⟩
  by_cases hτη : τ < η
  · have hev : y =ᶠ[𝓝 τ] α := by
      filter_upwards [Ioo_mem_nhds hτ hτη] with τ' h using hyα τ' h.1 h.2
    have hd : HasDerivAt α (fieldVec (α τ)) τ := hα τ ⟨by linarith, by linarith⟩
    rw [hyα τ hτ hτη]
    exact ⟨hd.congr_of_eventuallyEq hev,
      hαreg τ (abs_lt.2 ⟨by linarith, by linarith⟩)⟩
  · have hτ0 : 0 < τ := by linarith
    have hev : y =ᶠ[𝓝 τ] borb ρL ΨL s := by
      filter_upwards [Ioi_mem_nhds hτ0] with τ' h
      simp [hydef, not_lt.2 (mem_Ioi.1 h).le]
    rw [hev.eq_of_nhds]
    exact ⟨(borb_hasDerivAt hBL hs hτ0.le).congr_of_eventuallyEq hev,
      borb_regular hBL hs hτ0.le⟩

end Box

end CollinearScattering.CollisionOrbit
