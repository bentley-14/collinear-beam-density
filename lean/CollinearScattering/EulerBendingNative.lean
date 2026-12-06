import CollinearScattering.EulerBendingPassage
import CollinearScattering.EulerRestData

/-!
# The bending estimate at the Euler ejection point

`EulerBendingPassage.passage_of_state_tails` is the bending estimate for an orbit segment that
passes near the Euler collision point `E⁻`, where the bending pair grows. This file gives the same
estimate for an orbit segment that passes near the Euler ejection point `E⁺` in forward time,
where the bending pair decays, and its form for orbits in a small ball of the adapted coordinates
of `EulerRestData.lean`.

* `revCurve`: the reversal `t ↦ rev (y (T - t))` of a solution `y` of the reduced field on
  `[0, T]`. It satisfies the reduced equations component by component (`revCurve_hasDerivAt`),
  the angular momentum law (`revCurve_hasDerivAt_ell`), and its distance to `E⁻` is the distance
  of `y` to `E⁺` (`norm_revCurve_sub`).
* `bendP s`: the bending pair of the reversed state, `frame s.y (-s.d)`.
* `passage_bending_Eplus`: the estimate at `E⁺` from two-ended exponential tails.
* `exists_tail_bound_Eplus`: an orbit in the ball of radius `ρ` of the adapted coordinates has
  such tails, with constants proportional to `ρ` and rates `v_E/8`, `7 v_E/8`.
* `passage_bending_Eplus_ball`: for every `ε > 0`, in a small enough adapted ball the bending pair
  at the exit is the linear transport of the bending pair at the entrance up to the relative
  error `ε`, whatever the duration.
* `ell_decay`, `ell_decay_Eplus_ball`: the angular momentum decays at the rate `v_E/4` at least
  through the passage.
-/

namespace CollinearScattering.Reduced.EulerBendingNative

open Set Filter Topology

noncomputable section

/-- The bending pair in forward time at the Euler ejection point: the bending pair of
`EulerBendingError` of the state with reversed velocities. -/
def bendP (s : State) : ℂ := EulerBendingError.bending s.rev

lemma bendP_eq (s : State) : bendP s = EulerBendingError.frame s.y (-s.d) := rfl

/-- The reversal on `[0, T]` of a curve of coordinate vectors, as a curve of states. -/
def revCurve (y : ℝ → Fin 6 → ℝ) (T t : ℝ) : State := (State.ofVec (y (T - t))).rev

lemma revCurve_zero (y : ℝ → Fin 6 → ℝ) (T : ℝ) :
    revCurve y T 0 = (State.ofVec (y T)).rev := by
  unfold revCurve
  rw [sub_zero]

lemma revCurve_end (y : ℝ → Fin 6 → ℝ) (T : ℝ) :
    revCurve y T T = (State.ofVec (y 0)).rev := by
  unfold revCurve
  rw [sub_self]

lemma toVec_ofVec (w : Fin 6 → ℝ) : (State.ofVec w).toVec = w := by
  funext i
  fin_cases i <;> rfl

/-- The scaled angular momentum changes sign under reversal of the velocities. -/
lemma rev_ell (s : State) : s.rev.ell = -s.ell := by
  simp only [State.ell, State.rev_N]
  simp only [State.rev]
  ring

/-! ## Reversal of an orbit segment -/

/-- The distance of the reversed curve to the Euler collision point is the distance of the curve
to the Euler ejection point. -/
lemma norm_revCurve_sub (y : ℝ → Fin 6 → ℝ) (T t : ℝ) :
    ‖(revCurve y T t).toVec - Eminus.toVec‖ = ‖y (T - t) - Eplus.toVec‖ := by
  unfold revCurve Eminus
  rw [rev_sub_eq, norm_revLin, toVec_ofVec]

lemma hasDerivAt_comp_const_sub {y : ℝ → Fin 6 → ℝ} {y' : Fin 6 → ℝ} {T t : ℝ}
    (h : HasDerivAt y y' (T - t)) : HasDerivAt (fun t => y (T - t)) (-y') t := by
  have hd : HasDerivAt (fun x : ℝ => T - x) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub T
  have h1 : HasDerivAt (fun t => y (T - t)) ((-1 : ℝ) • y') t := h.scomp t hd
  rwa [neg_one_smul] at h1

/-- **Reversal.** If `y` solves the reduced equations at the time `T - t`, the reversed curve
solves them, component by component, at the time `t`. -/
theorem revCurve_hasDerivAt {y : ℝ → Fin 6 → ℝ} {T t : ℝ}
    (h : HasDerivAt y (fieldVec (y (T - t))) (T - t)) :
    HasDerivAt (fun t => (revCurve y T t).x) (revCurve y T t).field.x t ∧
    HasDerivAt (fun t => (revCurve y T t).y) (revCurve y T t).field.y t ∧
    HasDerivAt (fun t => (revCurve y T t).a) (revCurve y T t).field.a t ∧
    HasDerivAt (fun t => (revCurve y T t).b) (revCurve y T t).field.b t ∧
    HasDerivAt (fun t => (revCurve y T t).c) (revCurve y T t).field.c t ∧
    HasDerivAt (fun t => (revCurve y T t).d) (revCurve y T t).field.d t := by
  have h0 := hasDerivAt_comp_const_sub h
  have hc : ∀ i, HasDerivAt (fun t => y (T - t) i) (-(fieldVec (y (T - t)) i)) t :=
    fun i => hasDerivAt_pi.mp h0 i
  have e := State.field_rev (State.ofVec (y (T - t)))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show HasDerivAt (fun t => y (T - t) 0) (State.ofVec (y (T - t))).rev.field.x t
    rw [e]
    exact hc 0
  · show HasDerivAt (fun t => y (T - t) 1) (State.ofVec (y (T - t))).rev.field.y t
    rw [e]
    exact hc 1
  · show HasDerivAt (fun t => -(y (T - t) 2)) (State.ofVec (y (T - t))).rev.field.a t
    rw [e]
    have h2 := (hc 2).neg
    rw [neg_neg] at h2
    exact h2
  · show HasDerivAt (fun t => -(y (T - t) 3)) (State.ofVec (y (T - t))).rev.field.b t
    rw [e]
    have h2 := (hc 3).neg
    rw [neg_neg] at h2
    exact h2
  · show HasDerivAt (fun t => -(y (T - t) 4)) (State.ofVec (y (T - t))).rev.field.c t
    rw [e]
    have h2 := (hc 4).neg
    rw [neg_neg] at h2
    exact h2
  · show HasDerivAt (fun t => -(y (T - t) 5)) (State.ofVec (y (T - t))).rev.field.d t
    rw [e]
    have h2 := (hc 5).neg
    rw [neg_neg] at h2
    exact h2

/-- The angular momentum law along the reversed curve. -/
theorem revCurve_hasDerivAt_ell {y : ℝ → Fin 6 → ℝ} {T t : ℝ}
    (h : HasDerivAt y (fieldVec (y (T - t))) (T - t)) :
    HasDerivAt (fun t => (revCurve y T t).ell)
      (-((revCurve y T t).v / 2) * (revCurve y T t).ell) t := by
  obtain ⟨hx, hy, -, hb, hc, hd⟩ := revCurve_hasDerivAt h
  have h1 := hasDerivAt_ell_of_components hx hy hb hc hd
  rwa [State.elldot_field] at h1

/-! ## The estimate at the ejection point -/

/-- **The bending estimate at the Euler ejection point.** On a single neighbourhood of `E⁺`, a
two-ended exponential bound on the distance to `E⁺` along an orbit segment of any duration `T`
controls the difference between the bending pair at the entrance and the linear transport,
backwards, of the bending pair at the exit. The constants `K` and `r` are chosen before the
segment, the duration and the tails. -/
theorem passage_bending_Eplus :
    ∃ K r : ℝ, 0 ≤ K ∧ 0 < r ∧ ∀ {y : ℝ → Fin 6 → ℝ} {T C₁ C₂ κ₁ κ₂ : ℝ},
      0 ≤ T → 0 < κ₁ → 0 < κ₂ → 0 ≤ C₁ → 0 ≤ C₂ →
      (∀ t ∈ Icc 0 T, HasDerivAt y (fieldVec (y t)) t) →
      (∀ t ∈ Icc 0 T, ‖y t - Eplus.toVec‖ < r) →
      (∀ t ∈ Icc 0 T, ‖y t - Eplus.toVec‖ ≤
        C₁ * Real.exp (-κ₁ * t) + C₂ * Real.exp (-κ₂ * (T - t))) →
      ‖Complex.exp (EulerBendingError.lam * T) * bendP (State.ofVec (y T))
          - bendP (State.ofVec (y 0))‖ ≤
        max ‖bendP (State.ofVec (y 0))‖ |(State.ofVec (y 0)).ell| *
          (Real.exp ((K * C₁) / κ₁ + (K * C₂) / κ₂) - 1) := by
  obtain ⟨K, r, hK, hr, H⟩ := EulerBendingError.passage_of_state_tails
  refine ⟨K, r, hK, hr, ?_⟩
  intro y T C₁ C₂ κ₁ κ₂ hT h₁ h₂ hC₁ hC₂ hy hloc htail
  have hmem : ∀ t ∈ Icc 0 T, T - t ∈ Icc 0 T :=
    fun t ht => ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have key := H (q := revCurve y T) hT h₁ h₂ hC₁ hC₂
    (fun t ht => (revCurve_hasDerivAt (hy _ (hmem t ht))).2.1)
    (fun t ht => (revCurve_hasDerivAt (hy _ (hmem t ht))).2.2.2.2.2)
    (fun t ht => revCurve_hasDerivAt_ell (hy _ (hmem t ht)))
    (fun t ht => by
      rw [norm_revCurve_sub]
      exact hloc _ (hmem t ht))
    (fun s hs => by
      rw [norm_revCurve_sub, sub_sub_cancel]
      exact htail s hs)
  rw [revCurve_zero, revCurve_end, rev_ell, abs_neg] at key
  exact key

/-! ## Orbits in the adapted ball -/

section adapted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- A solution of `y' = F y`, in the coordinates `W (y - p)`, solves the adapted equations in the
form `A u + Nu (u, s)`, `D s + Ns (u, s)` of the passage theorems, for any reference linear parts
`A`, `D`. -/
lemma adapted_orbit {F : E → E} {p : E} (W : E ≃L[ℝ] X × Y) (A : X →L[ℝ] X) (D : Y →L[ℝ] Y)
    {y : ℝ → E} {t : ℝ} (hy : HasDerivAt y (F (y t)) t) :
    HasDerivAt (fun τ => (W (y τ - p)).1)
      (A (W (y t - p)).1 + (fun z : X × Y => adaptedU F p W z - A z.1)
        ((W (y t - p)).1, (W (y t - p)).2)) t ∧
    HasDerivAt (fun τ => (W (y τ - p)).2)
      (D (W (y t - p)).2 + (fun z : X × Y => adaptedS F p W z - D z.2)
        ((W (y t - p)).1, (W (y t - p)).2)) t := by
  have hz : HasDerivAt (fun τ => W (y τ - p)) (W (F (y t))) t :=
    (W : E →L[ℝ] X × Y).hasFDerivAt.comp_hasDerivAt t (hy.sub_const p)
  have hkey : W (F (y t))
      = (adaptedU F p W (W (y t - p)), adaptedS F p W (W (y t - p))) := by
    have e : p + (y t - p) = y t := by abel
    unfold adaptedU adaptedS
    rw [W.symm_apply_apply, e]
  rw [hkey] at hz
  constructor
  · have h := (ContinuousLinearMap.fst ℝ X Y).hasFDerivAt.comp_hasDerivAt t hz
    have e : A (W (y t - p)).1 + (adaptedU F p W (W (y t - p)) - A (W (y t - p)).1)
        = adaptedU F p W (W (y t - p)) := add_sub_cancel _ _
    show HasDerivAt (fun τ => (W (y τ - p)).1)
      (A (W (y t - p)).1 + (adaptedU F p W (W (y t - p)) - A (W (y t - p)).1)) t
    rw [e]
    exact h
  · have h := (ContinuousLinearMap.snd ℝ X Y).hasFDerivAt.comp_hasDerivAt t hz
    have e : D (W (y t - p)).2 + (adaptedS F p W (W (y t - p)) - D (W (y t - p)).2)
        = adaptedS F p W (W (y t - p)) := add_sub_cancel _ _
    show HasDerivAt (fun τ => (W (y τ - p)).2)
      (D (W (y t - p)).2 + (adaptedS F p W (W (y t - p)) - D (W (y t - p)).2)) t
    rw [e]
    exact h

end adapted

/-- **The distance to the ejection point along an orbit in the adapted ball.** There are a
constant `n` (the norm of the inverse of the adapted coordinates) and a radius `ρ₀` such that an
orbit segment that stays in the ball of radius `ρ ≤ ρ₀` of the adapted coordinates on `[0, T]` is
within `n ρ` of `E⁺`, and within `n ρ (exp (-(v_E/8) t) + exp (-(7 v_E/8) (T - t)))`. -/
theorem exists_tail_bound_Eplus :
    ∃ n ρ₀ : ℝ, 0 ≤ n ∧ 0 < ρ₀ ∧ ∀ ρ, ρ ≤ ρ₀ → ∀ {y : ℝ → Fin 6 → ℝ} {T : ℝ},
      (∀ t ∈ Icc 0 T, HasDerivAt y (fieldVec (y t)) t) →
      (∀ t ∈ Icc 0 T, EulerFrame.frame (y t - Eplus.toVec) ∈
        Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ) →
      ∀ t ∈ Icc 0 T, ‖y t - Eplus.toVec‖ ≤ n * ρ ∧
        ‖y t - Eplus.toVec‖ ≤ n * ρ * Real.exp (-(vE / 8) * t)
          + n * ρ * Real.exp (-(7 * vE / 8) * (T - t)) := by
  have hv := vE_pos
  obtain ⟨ρ₀, hρ₀, H⟩ := EulerFrame.exists_restData_Eplus (ℓ := vE / 16) (by positivity)
    (by linarith)
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ‖(EulerFrame.frame.symm :
      EulerFrame.E2 × EulerFrame.E4 →L[ℝ] (Fin 6 → ℝ))‖ := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := by rw [hn]; positivity
  refine ⟨n, ρ₀, hn0, hρ₀, ?_⟩
  intro ρ hρ y T hy hball t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hnorm : ∀ τ ∈ Icc 0 T, ‖EulerFrame.frame (y τ - Eplus.toVec)‖ ≤ ρ :=
    fun τ hτ => mem_closedBall_zero_iff.mp (hball τ hτ)
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hnorm t ht)
  have hyp := (H ρ hρ0 hρ).1.hyp
  have hgap : 4 * (vE / 16) ≤ vE + vE / 4 := by linarith
  have h1 := PassageBVP.passage_bound hyp hgap
    (u := fun τ => (EulerFrame.frame (y τ - Eplus.toVec)).1)
    (s := fun τ => (EulerFrame.frame (y τ - Eplus.toVec)).2)
    (fun τ hτ => (adapted_orbit (F := fieldVec) (p := Eplus.toVec) EulerFrame.frame
      EulerFrame.A EulerFrame.D (hy τ hτ)).1)
    (fun τ hτ => (adapted_orbit (F := fieldVec) (p := Eplus.toVec) EulerFrame.frame
      EulerFrame.A EulerFrame.D (hy τ hτ)).2)
    (fun τ hτ => hball τ hτ) ht
  have e1 : -(vE / 4 - 2 * (vE / 16)) * t = -(vE / 8) * t := by ring
  have e2 : -(vE - 2 * (vE / 16)) * (T - t) = -(7 * vE / 8) * (T - t) := by ring
  rw [e1, e2] at h1
  have h1' : ‖EulerFrame.frame (y t - Eplus.toVec)‖ ≤
      ‖(EulerFrame.frame (y 0 - Eplus.toVec)).2‖ * Real.exp (-(vE / 8) * t)
        + ‖(EulerFrame.frame (y T - Eplus.toVec)).1‖ * Real.exp (-(7 * vE / 8) * (T - t)) := h1
  have hs0 : ‖(EulerFrame.frame (y 0 - Eplus.toVec)).2‖ ≤ ρ :=
    (norm_snd_le _).trans (hnorm 0 ⟨le_rfl, hT⟩)
  have huT : ‖(EulerFrame.frame (y T - Eplus.toVec)).1‖ ≤ ρ :=
    (norm_fst_le _).trans (hnorm T ⟨hT, le_rfl⟩)
  have h2 : ‖y t - Eplus.toVec‖ ≤ n * ‖EulerFrame.frame (y t - Eplus.toVec)‖ := by
    have h : ‖EulerFrame.frame.symm (EulerFrame.frame (y t - Eplus.toVec))‖
        ≤ ‖(EulerFrame.frame.symm : EulerFrame.E2 × EulerFrame.E4 →L[ℝ] (Fin 6 → ℝ))‖
          * ‖EulerFrame.frame (y t - Eplus.toVec)‖ :=
      EulerFrame.frame.symm.toContinuousLinearMap.le_opNorm _
    rw [ContinuousLinearEquiv.symm_apply_apply] at h
    rw [hn]
    exact h
  have hE1 := (Real.exp_pos (-(vE / 8) * t)).le
  have hE2 := (Real.exp_pos (-(7 * vE / 8) * (T - t))).le
  constructor
  · exact h2.trans (mul_le_mul_of_nonneg_left (hnorm t ht) hn0)
  · calc ‖y t - Eplus.toVec‖ ≤ n * ‖EulerFrame.frame (y t - Eplus.toVec)‖ := h2
      _ ≤ n * (ρ * Real.exp (-(vE / 8) * t) + ρ * Real.exp (-(7 * vE / 8) * (T - t))) := by
          refine mul_le_mul_of_nonneg_left (h1'.trans (add_le_add ?_ ?_)) hn0
          · exact mul_le_mul_of_nonneg_right hs0 hE1
          · exact mul_le_mul_of_nonneg_right huT hE2
      _ = _ := by ring

/-- **The bending estimate in the adapted ball.** For every `ε > 0` there is a radius `ρ₁ > 0`
such that along every orbit segment, of any duration `T`, that stays in a ball of radius
`ρ ≤ ρ₁` of the adapted coordinates at `E⁺`, the bending pair at the entrance is the backward
linear transport of the bending pair at the exit up to `ε` times the size of the entrance data
(bending pair and angular momentum). -/
theorem passage_bending_Eplus_ball {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₁ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₁ → ∀ {y : ℝ → Fin 6 → ℝ} {T : ℝ}, 0 ≤ T →
      (∀ t ∈ Icc 0 T, HasDerivAt y (fieldVec (y t)) t) →
      (∀ t ∈ Icc 0 T, EulerFrame.frame (y t - Eplus.toVec) ∈
        Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ) →
      ‖Complex.exp (EulerBendingError.lam * T) * bendP (State.ofVec (y T))
          - bendP (State.ofVec (y 0))‖ ≤
        ε * max ‖bendP (State.ofVec (y 0))‖ |(State.ofVec (y 0)).ell| := by
  obtain ⟨K, r, hK, hr, H⟩ := passage_bending_Eplus
  obtain ⟨n, ρ₀, hn0, hρ₀, Htail⟩ := exists_tail_bound_Eplus
  have hv := vE_pos
  have hv0 : vE ≠ 0 := hv.ne'
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = K * n * (8 / vE + 8 / (7 * vE)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hlog : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  refine ⟨min ρ₀ (min (r / (n + 1)) (Real.log (1 + ε) / (c + 1))),
    lt_min hρ₀ (lt_min (by positivity) (by positivity)), ?_⟩
  intro ρ hρ hρle y T hT hy hball
  have hρ₀' : ρ ≤ ρ₀ := hρle.trans (min_le_left _ _)
  have hρr : ρ ≤ r / (n + 1) := hρle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρε : ρ ≤ Real.log (1 + ε) / (c + 1) :=
    hρle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have htail := Htail ρ hρ₀' hy hball
  have hnρ : n * ρ < r := by
    have h1 : ρ * (n + 1) ≤ r := (le_div_iff₀ (by positivity)).mp hρr
    nlinarith
  have key := H (C₁ := n * ρ) (C₂ := n * ρ) (κ₁ := vE / 8) (κ₂ := 7 * vE / 8) hT
    (by positivity) (by positivity) (mul_nonneg hn0 hρ.le) (mul_nonneg hn0 hρ.le) hy
    (fun t ht => lt_of_le_of_lt (htail t ht).1 hnρ) (fun t ht => (htail t ht).2)
  have hexp : Real.exp (K * (n * ρ) / (vE / 8) + K * (n * ρ) / (7 * vE / 8)) - 1 ≤ ε := by
    have e : K * (n * ρ) / (vE / 8) + K * (n * ρ) / (7 * vE / 8) = c * ρ := by
      rw [hc]
      field_simp
      try ring
    rw [e]
    have h1 : c * ρ ≤ Real.log (1 + ε) := by
      have h2 : ρ * (c + 1) ≤ Real.log (1 + ε) := (le_div_iff₀ (by positivity)).mp hρε
      nlinarith
    have h3 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (by linarith)] at h3
    linarith
  calc ‖Complex.exp (EulerBendingError.lam * T) * bendP (State.ofVec (y T))
          - bendP (State.ofVec (y 0))‖
      ≤ max ‖bendP (State.ofVec (y 0))‖ |(State.ofVec (y 0)).ell| *
          (Real.exp (K * (n * ρ) / (vE / 8) + K * (n * ρ) / (7 * vE / 8)) - 1) := key
    _ ≤ max ‖bendP (State.ofVec (y 0))‖ |(State.ofVec (y 0)).ell| * ε :=
        mul_le_mul_of_nonneg_left hexp (le_max_of_le_left (norm_nonneg _))
    _ = _ := mul_comm _ _

/-! ## The angular momentum through the passage -/

/-- Along an orbit segment on which the radial velocity is at least `2 d`, the scaled angular
momentum decays at the rate `d` at least. -/
theorem ell_decay {y : ℝ → Fin 6 → ℝ} {T d : ℝ} (hT : 0 ≤ T)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (fieldVec (y t)) t)
    (hv : ∀ t ∈ Icc 0 T, 2 * d ≤ (State.ofVec (y t)).v) :
    |(State.ofVec (y T)).ell| ≤ |(State.ofVec (y 0)).ell| * Real.exp (-d * T) := by
  have hmem : ∀ t ∈ Icc 0 T, T - t ∈ Icc 0 T :=
    fun t ht => ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have h1 : Real.exp (d * T) * |(revCurve y T (T - T)).ell| ≤ |(revCurve y T T).ell| :=
    ForcedBending.fast_weight (l := fun t => (revCurve y T t).ell)
      (μ := fun t => -((revCurve y T t).v / 2)) (d := d) (T := T)
      (fun t ht => revCurve_hasDerivAt_ell (hy _ (hmem t ht)))
      (fun t ht => by
        show d ≤ -((State.ofVec (y (T - t))).rev.v / 2)
        rw [State.rev_v]
        linarith [hv _ (hmem t ht)])
      (s := T) ⟨hT, le_rfl⟩
  rw [sub_self, revCurve_zero, revCurve_end] at h1
  simp only [rev_ell, abs_neg] at h1
  have hE : Real.exp (-d * T) * Real.exp (d * T) = 1 := by
    rw [← Real.exp_add]
    have e : -d * T + d * T = 0 := by ring
    rw [e, Real.exp_zero]
  calc |(State.ofVec (y T)).ell|
      = Real.exp (-d * T) * (Real.exp (d * T) * |(State.ofVec (y T)).ell|) := by
        rw [← mul_assoc, hE, one_mul]
    _ ≤ Real.exp (-d * T) * |(State.ofVec (y 0)).ell| :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = _ := mul_comm _ _

/-- **The angular momentum through the passage.** In a small enough ball of the adapted
coordinates at `E⁺` the radial velocity is at least `v_E/2`, so the scaled angular momentum at
the exit is at most the one at the entrance times `exp (-(v_E/4) T)`. -/
theorem ell_decay_Eplus_ball :
    ∃ ρ₁ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₁ → ∀ {y : ℝ → Fin 6 → ℝ} {T : ℝ}, 0 ≤ T →
      (∀ t ∈ Icc 0 T, HasDerivAt y (fieldVec (y t)) t) →
      (∀ t ∈ Icc 0 T, EulerFrame.frame (y t - Eplus.toVec) ∈
        Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ) →
      |(State.ofVec (y T)).ell| ≤ |(State.ofVec (y 0)).ell| * Real.exp (-(vE / 4) * T) := by
  obtain ⟨n, ρ₀, hn0, hρ₀, Htail⟩ := exists_tail_bound_Eplus
  have hv := vE_pos
  have hvc : ContinuousAt (fun u => (State.ofVec u).v) Eplus.toVec := by
    unfold State.v State.N State.ofVec
    fun_prop (disch := positivity)
  have hb : vE / 2 < (State.ofVec Eplus.toVec).v := by
    change vE / 2 < Eplus.v
    rw [Eplus_v]
    have h : Real.sqrt (5 * Real.sqrt 2) = vE := rfl
    rw [h]
    linarith
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (continuousAt_const.eventually_lt hvc hb)
  refine ⟨min ρ₀ (r / (n + 1)), lt_min hρ₀ (by positivity), ?_⟩
  intro ρ hρ hρle y T hT hy hball
  have htail := Htail ρ (hρle.trans (min_le_left _ _)) hy hball
  have hnρ : n * ρ < r := by
    have h1 : ρ * (n + 1) ≤ r :=
      (le_div_iff₀ (by positivity)).mp (hρle.trans (min_le_right _ _))
    nlinarith
  refine ell_decay hT hy (fun t ht => ?_)
  have hmemb : y t ∈ Metric.ball Eplus.toVec r := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt (htail t ht).1 hnρ
  have h2 : vE / 2 < (State.ofVec (y t)).v := hsub hmemb
  linarith

end

end CollinearScattering.Reduced.EulerBendingNative
