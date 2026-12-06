import CollinearScattering.ConnectingData
import CollinearScattering.EnergyTangency

/-!
# The energy quantity `G` near the two rest points, and `G` as a coordinate at `E⁺`

Along the reduced flow the energy quantity satisfies the linear law
`G' = c G` with `c = 3 v - 2 Re β₁` (`cvec`, `IsSol.hasDerivAt_G`). This file collects:

* (E1) the law along curves of `ℝ⁶` solving `y' = fieldVec y` (`hasDerivAt_Gvec_along`), the
  smoothness of `cvec` (`contDiff_cvec`), its values `cvec E⁺ = v_E`, `cvec L⁻ = -√6`
  (`cvec_Eplus`, `cvec_Lminus`), and a Lipschitz bound in adapted coordinates on every ball
  (`exists_lip_cvec`);
* (E2) the growth of `G` through a box (`passage_G_bounds`, `passage_log_G`) and its forms at
  the two rest points;
* (E3) `G = 0` on forward orbits in a box where `c ≥ c₀ > 0` and on backward orbits in a box
  where `c ≤ -c₀ < 0`, hence on the stable graph at `E⁺` and on the unstable graph at `L⁻`;
* (E4) the function `gam z = G(E⁺ + frame⁻¹ z)`, its derivative `v_E · z.1 0` at `0` (the
  transverse unstable coordinate is the first one, the `a` direction), a local injectivity
  theorem for `u ↦ (φ u, gam (u, s))`, and the statement needed by
  `MatchingScheme.unstable_agree` at the base point of `FutureEnd`.
-/

namespace CollinearScattering.EnergyCoordinate

open Set Filter Topology Module
open CollinearScattering.Reduced
open CollinearScattering.ConnectingData
open scoped RealInnerProductSpace

noncomputable section

/-! ## (E1) The law -/

/-- The factor of the energy law in explicit form. -/
lemma cvec_eq (w : Fin 6 → ℝ) :
    cvec w = 3 * ((w 2 + w 0 * w 4 + w 1 * w 5) / (1 + w 0 ^ 2 + w 1 ^ 2)) - 2 * w 2 := rfl

/-- The factor of the energy law is smooth. -/
theorem contDiff_cvec : ContDiff ℝ 1 cvec := by
  have hN : ∀ w : Fin 6 → ℝ, (1 + w 0 ^ 2 + w 1 ^ 2) ≠ 0 := fun w => by positivity
  have e : cvec = fun w : Fin 6 → ℝ =>
      3 * ((w 2 + w 0 * w 4 + w 1 * w 5) / (1 + w 0 ^ 2 + w 1 ^ 2)) - 2 * w 2 := by
    funext w; exact cvec_eq w
  rw [e]
  have c : ∀ i : Fin 6, ContDiff ℝ 1 (fun w : Fin 6 → ℝ => w i) := fun i => contDiff_apply ℝ ℝ i
  have hnum : ContDiff ℝ 1 (fun w : Fin 6 → ℝ => w 2 + w 0 * w 4 + w 1 * w 5) :=
    ((c 2).add ((c 0).mul (c 4))).add ((c 1).mul (c 5))
  have hden : ContDiff ℝ 1 (fun w : Fin 6 → ℝ => 1 + w 0 ^ 2 + w 1 ^ 2) :=
    (contDiff_const.add ((c 0).pow 2)).add ((c 1).pow 2)
  exact (contDiff_const.mul (hnum.div hden hN)).sub (contDiff_const.mul (c 2))

lemma continuous_cvec : Continuous cvec := contDiff_cvec.continuous

/-- **The law along a curve of `ℝ⁶`.** -/
theorem hasDerivAt_Gvec_along {y : ℝ → Fin 6 → ℝ} {t : ℝ}
    (hy : HasDerivAt y (fieldVec (y t)) t) (hreg : (State.ofVec (y t)).Regular) :
    HasDerivAt (fun t => Gvec (y t)) (cvec (y t) * Gvec (y t)) t := by
  have hd : HasFDerivAt Gvec (fderiv ℝ Gvec (y t)) (y t) :=
    ((contDiffAt_Gvec hreg).differentiableAt (by norm_num)).hasFDerivAt
  have h1 := hd.comp_hasDerivAt t hy
  rw [fderiv_Gvec_field hreg] at h1
  exact h1

/-- The value of the factor at the Euler ejection point. -/
theorem cvec_Eplus : cvec Eplus.toVec = vE := by
  show 3 * Eplus.v - 2 * Eplus.a = vE
  rw [Eplus_v]
  show 3 * √(5 * √2) - 2 * √(5 * √2) = vE
  unfold vE
  ring

/-- The value of the factor at the Lagrange collision point. -/
theorem cvec_Lminus : cvec Lminus.toVec = -√6 := by
  show 3 * Lminus.v - 2 * Lminus.a = -√6
  rw [Lminus_v]
  show 3 * (-√6) - 2 * (-√6) = -√6
  ring

section Adapted

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- **Lipschitz bound of the factor in adapted coordinates**, on every closed ball. -/
theorem exists_lip_cvec (p : Fin 6 → ℝ) (W : (Fin 6 → ℝ) ≃L[ℝ] X × Y) (R : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ z ∈ Metric.closedBall (0 : X × Y) R,
      |cvec (p + W.symm z) - cvec p| ≤ K * ‖z‖ := by
  have hf : ContDiff ℝ 1 (fun z : X × Y => cvec (p + W.symm z)) :=
    contDiff_cvec.comp (contDiff_const.add W.symm.contDiff)
  have hfd : Continuous (fun z : X × Y => fderiv ℝ (fun z : X × Y => cvec (p + W.symm z)) z) :=
    hf.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : X × Y) R).exists_bound_of_continuousOn
    (f := fun z : X × Y => fderiv ℝ (fun z : X × Y => cvec (p + W.symm z)) z) hfd.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun z hz => ?_⟩
  have hR : 0 ≤ R := le_trans (norm_nonneg _) (mem_closedBall_zero_iff.mp hz)
  have h0 : (0 : X × Y) ∈ Metric.closedBall (0 : X × Y) R := Metric.mem_closedBall_self hR
  have h := (convex_closedBall (0 : X × Y) R).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := fun z : X × Y => cvec (p + W.symm z))
    (fun x _ => (hf.differentiable one_ne_zero) x) (fun x hx => (hC x hx).trans (le_max_left C 0))
    h0 hz
  simpa [Real.norm_eq_abs] using h

/-- The derivative of the curve `p + W⁻¹ (u, s)` for an orbit of the adapted field. -/
theorem curve_hasDerivAt {p : Fin 6 → ℝ} {W : (Fin 6 → ℝ) ≃L[ℝ] X × Y} {u : ℝ → X} {s : ℝ → Y}
    {t : ℝ} (hu : HasDerivAt u (adaptedU fieldVec p W (u t, s t)) t)
    (hs : HasDerivAt s (adaptedS fieldVec p W (u t, s t)) t) :
    HasDerivAt (fun t => p + W.symm (u t, s t)) (fieldVec (p + W.symm (u t, s t))) t := by
  have h1 := hu.prodMk hs
  have h2 := (W.symm.hasFDerivAt.comp_hasDerivAt t h1).const_add p
  convert h2 using 1
  all_goals try rfl
  simp only [adaptedU, adaptedS, Prod.mk.eta]
  exact (W.symm_apply_apply _).symm

/-- The law in adapted coordinates along an orbit of the adapted field. -/
theorem hasDerivAt_G_adapted {p : Fin 6 → ℝ} {W : (Fin 6 → ℝ) ≃L[ℝ] X × Y} {u : ℝ → X}
    {s : ℝ → Y} {t : ℝ} (hu : HasDerivAt u (adaptedU fieldVec p W (u t, s t)) t)
    (hs : HasDerivAt s (adaptedS fieldVec p W (u t, s t)) t)
    (hreg : (State.ofVec (p + W.symm (u t, s t))).Regular) :
    HasDerivAt (fun t => Gvec (p + W.symm (u t, s t)))
      (cvec (p + W.symm (u t, s t)) * Gvec (p + W.symm (u t, s t))) t :=
  hasDerivAt_Gvec_along (y := fun t => p + W.symm (u t, s t)) (curve_hasDerivAt hu hs) hreg

/-! ## (E2) Growth through a box -/

/-- **Growth of `G` through a box.** For a passage of duration `T` in a box whose ball has no
collisions of body 2, with a Lipschitz constant `K` of the factor on the ball, and `G ≥ 0` at
the start, `G` at the exit is `G` at the entrance times `exp(c(p) T ± H)` with
`H = K ρ (1/(a - 2ℓ) + 1/(b - 2ℓ))`. -/
theorem passage_G_bounds {p : Fin 6 → ℝ} {W : (Fin 6 → ℝ) ≃L[ℝ] X × Y} {A : X →L[ℝ] X}
    {D : Y →L[ℝ] Y} {a b ℓ L ρ : ℝ} {Φ : X → Y} {Ψ : Y → X}
    (hB : ConnectingData.Box fieldVec p W A D a b ℓ L ρ Φ Ψ)
    (hreg : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, (State.ofVec (p + W.symm z)).Regular)
    {K : ℝ} (hK : 0 ≤ K)
    (hl : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, |cvec (p + W.symm z) - cvec p| ≤ K * ‖z‖)
    {T : ℝ} (hT : 0 ≤ T) {u : ℝ → X} {s : ℝ → Y}
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (A (u t) + (adaptedU fieldVec p W (u t, s t) - A (u t, s t).1)) t)
    (hs : ∀ t ∈ Icc 0 T, HasDerivAt s (D (s t) + (adaptedS fieldVec p W (u t, s t) - D (u t, s t).2)) t)
    (hm : ∀ t ∈ Icc 0 T, (u t, s t) ∈ Metric.closedBall (0 : X × Y) ρ)
    (h0 : 0 ≤ Gvec (p + W.symm (u 0, s 0))) :
    Gvec (p + W.symm (u 0, s 0)) * Real.exp (cvec p * T - K * ρ * (1 / (a - 2 * ℓ) + 1 / (b - 2 * ℓ)))
        ≤ Gvec (p + W.symm (u T, s T)) ∧
      Gvec (p + W.symm (u T, s T)) ≤
        Gvec (p + W.symm (u 0, s 0)) * Real.exp (cvec p * T + K * ρ * (1 / (a - 2 * ℓ) + 1 / (b - 2 * ℓ))) := by
  have hlc : ContinuousOn (fun z : X × Y => cvec (p + W.symm z)) (Metric.closedBall (0 : X × Y) ρ) :=
    (continuous_cvec.comp (continuous_const.add W.symm.continuous)).continuousOn
  have hg : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => Gvec (p + W.symm (u t, s t)))
      (cvec (p + W.symm (u t, s t)) * Gvec (p + W.symm (u t, s t))) t := by
    intro t ht
    have hu' : HasDerivAt u (adaptedU fieldVec p W (u t, s t)) t := by
      have := hu t ht
      simp only [add_sub_cancel] at this
      exact this
    have hs' : HasDerivAt s (adaptedS fieldVec p W (u t, s t)) t := by
      have := hs t ht
      simp only [add_sub_cancel] at this
      exact this
    exact hasDerivAt_G_adapted hu' hs' (hreg _ (hm t ht))
  obtain ⟨h1, h2⟩ := PassageBVP.growth_along_passage (g := fun t => Gvec (p + W.symm (u t, s t)))
    (lamf := fun z => cvec (p + W.symm z)) hB.hyp hB.gap4 hB.gapa hB.gapb hT hu hs hm hK hlc hl
    hg h0
  have ha : 0 < a - 2 * ℓ := by linarith [hB.gapa]
  have hb : 0 < b - 2 * ℓ := by linarith [hB.gapb]
  have hs0 : ‖s 0‖ ≤ ρ := (norm_snd_le _).trans
    (mem_closedBall_zero_iff.mp (hm 0 (left_mem_Icc.mpr hT)))
  have huT : ‖u T‖ ≤ ρ := (norm_fst_le _).trans
    (mem_closedBall_zero_iff.mp (hm T (right_mem_Icc.mpr hT)))
  have hc : K * ‖s 0‖ / (b - 2 * ℓ) + K * ‖u T‖ / (a - 2 * ℓ)
      ≤ K * ρ * (1 / (a - 2 * ℓ) + 1 / (b - 2 * ℓ)) := by
    have e1 : K * ‖s 0‖ / (b - 2 * ℓ) ≤ K * ρ / (b - 2 * ℓ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs0 hK) hb.le
    have e2 : K * ‖u T‖ / (a - 2 * ℓ) ≤ K * ρ / (a - 2 * ℓ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left huT hK) ha.le
    have e3 : K * ρ * (1 / (a - 2 * ℓ) + 1 / (b - 2 * ℓ))
        = K * ρ / (a - 2 * ℓ) + K * ρ / (b - 2 * ℓ) := by ring
    rw [e3]; linarith
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) h0) h1
    linarith
  · refine le_trans h2 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) h0)
    linarith

/-- **Growth of `G` through a box, logarithmic form.** -/
theorem passage_log_G {p : Fin 6 → ℝ} {W : (Fin 6 → ℝ) ≃L[ℝ] X × Y} {A : X →L[ℝ] X}
    {D : Y →L[ℝ] Y} {a b ℓ L ρ : ℝ} {Φ : X → Y} {Ψ : Y → X}
    (hB : ConnectingData.Box fieldVec p W A D a b ℓ L ρ Φ Ψ)
    (hreg : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, (State.ofVec (p + W.symm z)).Regular)
    {K : ℝ} (hK : 0 ≤ K)
    (hl : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, |cvec (p + W.symm z) - cvec p| ≤ K * ‖z‖)
    {T : ℝ} (hT : 0 ≤ T) {u : ℝ → X} {s : ℝ → Y}
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (A (u t) + (adaptedU fieldVec p W (u t, s t) - A (u t, s t).1)) t)
    (hs : ∀ t ∈ Icc 0 T, HasDerivAt s (D (s t) + (adaptedS fieldVec p W (u t, s t) - D (u t, s t).2)) t)
    (hm : ∀ t ∈ Icc 0 T, (u t, s t) ∈ Metric.closedBall (0 : X × Y) ρ)
    (h0 : 0 < Gvec (p + W.symm (u 0, s 0))) :
    0 < Gvec (p + W.symm (u T, s T)) ∧
      |Real.log (Gvec (p + W.symm (u T, s T))) - Real.log (Gvec (p + W.symm (u 0, s 0)))
        - cvec p * T| ≤ K * ρ * (1 / (a - 2 * ℓ) + 1 / (b - 2 * ℓ)) := by
  obtain ⟨hl1, hr1⟩ := passage_G_bounds hB hreg hK hl hT hu hs hm h0.le
  have hp : 0 < Gvec (p + W.symm (u T, s T)) :=
    lt_of_lt_of_le (mul_pos h0 (Real.exp_pos _)) hl1
  have hlo := Real.log_le_log (mul_pos h0 (Real.exp_pos _)) hl1
  have hhi := Real.log_le_log hp hr1
  rw [Real.log_mul h0.ne' (Real.exp_pos _).ne', Real.log_exp] at hlo hhi
  exact ⟨hp, abs_le.mpr ⟨by linarith, by linarith⟩⟩

end Adapted

/-- **(E2) at `E⁺`.** For a box at the Euler ejection point there is `K ≥ 0` such that every
passage of duration `T` with `G > 0` at the entrance satisfies
`|log G(exit) - log G(entrance) - v_E T| ≤ K ρ (1/(a - 2ℓ) + 1/(b - 2ℓ))`. -/
theorem passage_log_G_Eplus {ℓ L ρ : ℝ} {Φ : EulerFrame.E2 → EulerFrame.E4}
    {Ψ : EulerFrame.E4 → EulerFrame.E2}
    (hB : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D vE (vE / 4) ℓ L ρ Φ Ψ)
    (hreg : ∀ z ∈ Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ,
      (State.ofVec (Eplus.toVec + EulerFrame.frame.symm z)).Regular) :
    ∃ K, 0 ≤ K ∧ ∀ {T : ℝ}, 0 ≤ T → ∀ {u : ℝ → EulerFrame.E2} {s : ℝ → EulerFrame.E4},
      (∀ t ∈ Icc 0 T, HasDerivAt u (EulerFrame.A (u t)
        + (adaptedU fieldVec Eplus.toVec EulerFrame.frame (u t, s t) - EulerFrame.A (u t, s t).1)) t) →
      (∀ t ∈ Icc 0 T, HasDerivAt s (EulerFrame.D (s t)
        + (adaptedS fieldVec Eplus.toVec EulerFrame.frame (u t, s t) - EulerFrame.D (u t, s t).2)) t) →
      (∀ t ∈ Icc 0 T, (u t, s t) ∈ Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ) →
      0 < Gvec (Eplus.toVec + EulerFrame.frame.symm (u 0, s 0)) →
      0 < Gvec (Eplus.toVec + EulerFrame.frame.symm (u T, s T)) ∧
      |Real.log (Gvec (Eplus.toVec + EulerFrame.frame.symm (u T, s T)))
        - Real.log (Gvec (Eplus.toVec + EulerFrame.frame.symm (u 0, s 0))) - vE * T|
        ≤ K * ρ * (1 / (vE - 2 * ℓ) + 1 / (vE / 4 - 2 * ℓ)) := by
  obtain ⟨K, hK, hl⟩ := exists_lip_cvec Eplus.toVec EulerFrame.frame ρ
  refine ⟨K, hK, ?_⟩
  intro T hT u s hu hs hm h0
  have h := passage_log_G hB hreg hK hl hT hu hs hm h0
  rwa [cvec_Eplus] at h

/-- **(E2) at `L⁻`.** The same at the Lagrange collision point, where the rate is `-√6`. -/
theorem passage_log_G_Lminus {ℓ L ρ : ℝ} {Φ : LagrangeFrame.E3 → LagrangeFrame.E3}
    {Ψ : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hB : ConnectingData.Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A LagrangeFrame.D
      (√6 / 2) LagrangeFrame.bL ℓ L ρ Φ Ψ)
    (hreg : ∀ z ∈ Metric.closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρ,
      (State.ofVec (Lminus.toVec + LagrangeFrame.frame.symm z)).Regular) :
    ∃ K, 0 ≤ K ∧ ∀ {T : ℝ}, 0 ≤ T → ∀ {u : ℝ → LagrangeFrame.E3} {s : ℝ → LagrangeFrame.E3},
      (∀ t ∈ Icc 0 T, HasDerivAt u (LagrangeFrame.A (u t)
        + (adaptedU fieldVec Lminus.toVec LagrangeFrame.frame (u t, s t)
          - LagrangeFrame.A (u t, s t).1)) t) →
      (∀ t ∈ Icc 0 T, HasDerivAt s (LagrangeFrame.D (s t)
        + (adaptedS fieldVec Lminus.toVec LagrangeFrame.frame (u t, s t)
          - LagrangeFrame.D (u t, s t).2)) t) →
      (∀ t ∈ Icc 0 T, (u t, s t) ∈ Metric.closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρ) →
      0 < Gvec (Lminus.toVec + LagrangeFrame.frame.symm (u 0, s 0)) →
      0 < Gvec (Lminus.toVec + LagrangeFrame.frame.symm (u T, s T)) ∧
      |Real.log (Gvec (Lminus.toVec + LagrangeFrame.frame.symm (u T, s T)))
        - Real.log (Gvec (Lminus.toVec + LagrangeFrame.frame.symm (u 0, s 0))) - (-√6) * T|
        ≤ K * ρ * (1 / (√6 / 2 - 2 * ℓ) + 1 / (LagrangeFrame.bL - 2 * ℓ)) := by
  obtain ⟨K, hK, hl⟩ := exists_lip_cvec Lminus.toVec LagrangeFrame.frame ρ
  refine ⟨K, hK, ?_⟩
  intro T hT u s hu hs hm h0
  have h := passage_log_G hB hreg hK hl hT hu hs hm h0
  rwa [cvec_Lminus] at h

/-! ## (E3) `G` vanishes on the invariant manifolds -/

/-- A solution of `g' = μ g` on `[0, ∞)` with `μ ≥ c₀ > 0` that stays bounded is zero. -/
theorem zero_of_bounded_growth {g μ : ℝ → ℝ} {c₀ M : ℝ} (hc₀ : 0 < c₀)
    (hμ : ∀ t, 0 ≤ t → ContinuousAt μ t) (hg : ∀ t, 0 ≤ t → HasDerivAt g (μ t * g t) t)
    (hμc : ∀ t, 0 ≤ t → c₀ ≤ μ t) (hM : ∀ t, 0 ≤ t → |g t| ≤ M) :
    ∀ t, 0 ≤ t → g t = 0 := by
  have hsol : ∀ T, 0 ≤ T → g T = g 0 * Real.exp (∫ t in (0 : ℝ)..T, μ t) := fun T hT =>
    scalar_linear_ode hT (fun t ht => (hμ t ht.1).continuousWithinAt) (fun t ht => hg t ht.1)
  have hint : ∀ T, 0 ≤ T → c₀ * T ≤ ∫ t in (0 : ℝ)..T, μ t := by
    intro T hT
    have hi : IntervalIntegrable μ MeasureTheory.volume 0 T := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hT]
      exact fun t ht => (hμ t ht.1).continuousWithinAt
    have h := intervalIntegral.integral_mono_on hT intervalIntegrable_const hi
      (fun t ht => hμc t ht.1)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    linarith
  have h0 : g 0 = 0 := by
    by_contra hne
    have hpos : 0 < |g 0| := abs_pos.mpr hne
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 le_rfl)
    obtain ⟨T, hTdef⟩ : ∃ T, T = (M + 1) / (|g 0| * c₀) := ⟨_, rfl⟩
    have hT : 0 ≤ T := by rw [hTdef]; positivity
    have h1 : |g T| = |g 0| * Real.exp (∫ t in (0 : ℝ)..T, μ t) := by
      rw [hsol T hT, abs_mul, Real.abs_exp]
    have h2 : 1 + c₀ * T ≤ Real.exp (∫ t in (0 : ℝ)..T, μ t) := by
      have e1 := Real.add_one_le_exp (c₀ * T)
      have e2 := Real.exp_le_exp.mpr (hint T hT)
      linarith
    have h3 : |g 0| * (1 + c₀ * T) = |g 0| + (M + 1) := by
      rw [hTdef]
      field_simp
      try ring
    have h4 : |g 0| * (1 + c₀ * T) ≤ |g T| := by
      rw [h1]
      exact mul_le_mul_of_nonneg_left h2 hpos.le
    linarith [hM T hT]
  intro t ht
  rw [hsol t ht, h0, zero_mul]

/-- A solution of `g' = μ g` on `(-∞, 0]` with `μ ≤ -c₀ < 0` that stays bounded is zero. -/
theorem zero_of_bounded_decay {g μ : ℝ → ℝ} {c₀ M : ℝ} (hc₀ : 0 < c₀)
    (hμ : ∀ t, t ≤ 0 → ContinuousAt μ t) (hg : ∀ t, t ≤ 0 → HasDerivAt g (μ t * g t) t)
    (hμc : ∀ t, t ≤ 0 → μ t ≤ -c₀) (hM : ∀ t, t ≤ 0 → |g t| ≤ M) :
    ∀ t, t ≤ 0 → g t = 0 := by
  have key := zero_of_bounded_growth (g := fun t => g (-t)) (μ := fun t => -μ (-t)) (M := M) hc₀
    (fun t ht => ((hμ (-t) (by linarith)).comp (f := fun t : ℝ => -t)
      continuous_neg.continuousAt).neg)
    (fun t ht => by
      have h1 := (hg (-t) (by linarith)).comp t (hasDerivAt_neg t)
      convert h1 using 1
      all_goals try rfl
      ring)
    (fun t ht => by have := hμc (-t) (by linarith); show c₀ ≤ -μ (-t); linarith)
    (fun t ht => hM (-t) (by linarith))
  intro t ht
  have := key (-t) (by linarith)
  simpa using this

section Graphs

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

lemma continuousOn_G_ball {p : Fin 6 → ℝ} {W : (Fin 6 → ℝ) ≃L[ℝ] X × Y} {ρ : ℝ}
    (hreg : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, (State.ofVec (p + W.symm z)).Regular) :
    ContinuousOn (fun z => Gvec (p + W.symm z)) (Metric.closedBall (0 : X × Y) ρ) :=
  fun z hz => (ContinuousAt.comp (g := Gvec) (f := fun z => p + W.symm z)
    (contDiffAt_Gvec (hreg z hz)).continuousAt
    (continuous_const.add W.symm.continuous).continuousAt).continuousWithinAt

/-- **`G = 0` on forward orbits in a ball where the factor is at least `c₀ > 0`.** -/
theorem G_zero_forward {p : Fin 6 → ℝ} {W : (Fin 6 → ℝ) ≃L[ℝ] X × Y} {ρ c₀ : ℝ}
    (hreg : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, (State.ofVec (p + W.symm z)).Regular)
    (hc₀ : 0 < c₀) (hc : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, c₀ ≤ cvec (p + W.symm z))
    {u : ℝ → X} {s : ℝ → Y}
    (o : Cone.ForwardOrbit (adaptedU fieldVec p W) (adaptedS fieldVec p W)
      (Metric.closedBall (0 : X × Y) ρ) u s 0) :
    ∀ t, 0 ≤ t → Gvec (p + W.symm (u t, s t)) = 0 := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : X × Y) ρ).exists_bound_of_continuousOn
    (continuousOn_G_ball hreg)
  refine zero_of_bounded_growth (g := fun t => Gvec (p + W.symm (u t, s t)))
    (μ := fun t => cvec (p + W.symm (u t, s t))) (M := M) hc₀ ?_ ?_ ?_ ?_
  · intro t ht
    exact continuous_cvec.continuousAt.comp
      (curve_hasDerivAt (o.du t ht) (o.ds t ht)).continuousAt
  · intro t ht
    exact hasDerivAt_G_adapted (o.du t ht) (o.ds t ht) (hreg _ (o.mem t ht))
  · intro t ht
    exact hc _ (o.mem t ht)
  · intro t ht
    have := hM _ (o.mem t ht)
    rwa [Real.norm_eq_abs] at this

/-- **`G = 0` on backward orbits in a ball where the factor is at most `-c₀ < 0`.** -/
theorem G_zero_backward {p : Fin 6 → ℝ} {W : (Fin 6 → ℝ) ≃L[ℝ] X × Y} {ρ c₀ : ℝ}
    (hreg : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, (State.ofVec (p + W.symm z)).Regular)
    (hc₀ : 0 < c₀) (hc : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, cvec (p + W.symm z) ≤ -c₀)
    {u : ℝ → X} {s : ℝ → Y}
    (o : Cone.BackwardOrbit (adaptedU fieldVec p W) (adaptedS fieldVec p W)
      (Metric.closedBall (0 : X × Y) ρ) u s 0) :
    ∀ t, t ≤ 0 → Gvec (p + W.symm (u t, s t)) = 0 := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : X × Y) ρ).exists_bound_of_continuousOn
    (continuousOn_G_ball hreg)
  refine zero_of_bounded_decay (g := fun t => Gvec (p + W.symm (u t, s t)))
    (μ := fun t => cvec (p + W.symm (u t, s t))) (M := M) hc₀ ?_ ?_ ?_ ?_
  · intro t ht
    exact continuous_cvec.continuousAt.comp
      (curve_hasDerivAt (o.du t ht) (o.ds t ht)).continuousAt
  · intro t ht
    exact hasDerivAt_G_adapted (o.du t ht) (o.ds t ht) (hreg _ (o.mem t ht))
  · intro t ht
    exact hc _ (o.mem t ht)
  · intro t ht
    have := hM _ (o.mem t ht)
    rwa [Real.norm_eq_abs] at this

/-- **`G = 0` on the stable graph** `u = Ψ s` of a box where the factor is at least `c₀ > 0`. -/
theorem G_zero_stable_graph {p : Fin 6 → ℝ} {W : (Fin 6 → ℝ) ≃L[ℝ] X × Y} {A : X →L[ℝ] X}
    {D : Y →L[ℝ] Y} {a b ℓ L ρ c₀ : ℝ} {Φ : X → Y} {Ψ : Y → X}
    (hB : ConnectingData.Box fieldVec p W A D a b ℓ L ρ Φ Ψ)
    (hreg : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, (State.ofVec (p + W.symm z)).Regular)
    (hc₀ : 0 < c₀) (hc : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, c₀ ≤ cvec (p + W.symm z)) :
    ∀ y : Y, ‖y‖ + ℓ * ρ / b ≤ ρ → Gvec (p + W.symm (Ψ y, y)) = 0 := by
  intro y hy
  obtain ⟨u, s, o, hs0, hu0⟩ := hB.Ψex y hy
  have := G_zero_forward hreg hc₀ hc o 0 le_rfl
  rwa [hs0, hu0] at this

/-- **`G = 0` on the unstable graph** `s = Φ u` of a box where the factor is at most
`-c₀ < 0`. -/
theorem G_zero_unstable_graph {p : Fin 6 → ℝ} {W : (Fin 6 → ℝ) ≃L[ℝ] X × Y} {A : X →L[ℝ] X}
    {D : Y →L[ℝ] Y} {a b ℓ L ρ c₀ : ℝ} {Φ : X → Y} {Ψ : Y → X}
    (hB : ConnectingData.Box fieldVec p W A D a b ℓ L ρ Φ Ψ)
    (hreg : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, (State.ofVec (p + W.symm z)).Regular)
    (hc₀ : 0 < c₀) (hc : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, cvec (p + W.symm z) ≤ -c₀) :
    ∀ x : X, ‖x‖ + ℓ * ρ / a ≤ ρ → Gvec (p + W.symm (x, Φ x)) = 0 := by
  intro x hx
  obtain ⟨u, s, o, hu0, hs0⟩ := hB.Φex x hx
  have := G_zero_backward hreg hc₀ hc o 0 le_rfl
  rwa [hs0, hu0] at this

end Graphs

/-- A function continuous at `0` and larger than `c` there is at least `c` on a closed ball. -/
lemma exists_closedBall_lower {Z : Type*} [NormedAddCommGroup Z] {f : Z → ℝ} {c : ℝ}
    (hf : ContinuousAt f 0) (h : c < f 0) :
    ∃ r > 0, ∀ z ∈ Metric.closedBall (0 : Z) r, c ≤ f z := by
  obtain ⟨δ, hδ, H⟩ := Metric.continuousAt_iff.mp hf (f 0 - c) (by linarith)
  refine ⟨δ / 2, by positivity, fun z hz => ?_⟩
  have hz' : dist z 0 < δ := by rw [Metric.mem_closedBall] at hz; linarith
  have h1 := H hz'
  rw [Real.dist_eq] at h1
  linarith [(abs_lt.mp h1).1]

/-- The factor is at least `v_E / 2` on a closed ball at `E⁺`. -/
theorem exists_radius_Eplus : ∃ r > 0, ∀ z ∈ Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) r,
    vE / 2 ≤ cvec (Eplus.toVec + EulerFrame.frame.symm z) := by
  apply exists_closedBall_lower
    ((continuous_cvec.comp (continuous_const.add EulerFrame.frame.symm.continuous)).continuousAt)
  show vE / 2 < cvec (Eplus.toVec + EulerFrame.frame.symm 0)
  rw [map_zero, add_zero, cvec_Eplus]
  linarith [vE_pos]

/-- The factor is at most `-√6 / 2` on a closed ball at `L⁻`. -/
theorem exists_radius_Lminus :
    ∃ r > 0, ∀ z ∈ Metric.closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) r,
      cvec (Lminus.toVec + LagrangeFrame.frame.symm z) ≤ -(√6 / 2) := by
  obtain ⟨r, hr, h⟩ := exists_closedBall_lower (c := √6 / 2)
    (f := fun z : LagrangeFrame.E3 × LagrangeFrame.E3 => -cvec (Lminus.toVec + LagrangeFrame.frame.symm z))
    ((continuous_cvec.comp (continuous_const.add LagrangeFrame.frame.symm.continuous)).neg.continuousAt)
    (by
      show √6 / 2 < -cvec (Lminus.toVec + LagrangeFrame.frame.symm 0)
      rw [map_zero, add_zero, cvec_Lminus, neg_neg]
      linarith [LagrangeFrame.sqrt_six_pos])
  exact ⟨r, hr, fun z hz => by have := h z hz; linarith⟩

/-- **(E3) at `E⁺`: `G = 0` on the stable graph** of a box at the Euler ejection point whose
ball has no collisions of body 2 and on which the factor is at least `v_E / 2`. -/
theorem G_zero_stable_graph_Eplus {ℓ L ρ : ℝ} {Φ : EulerFrame.E2 → EulerFrame.E4}
    {Ψ : EulerFrame.E4 → EulerFrame.E2}
    (hB : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      vE (vE / 4) ℓ L ρ Φ Ψ)
    (hreg : ∀ z ∈ Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ,
      (State.ofVec (Eplus.toVec + EulerFrame.frame.symm z)).Regular)
    (hc : ∀ z ∈ Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ,
      vE / 2 ≤ cvec (Eplus.toVec + EulerFrame.frame.symm z)) :
    ∀ y : EulerFrame.E4, ‖y‖ + ℓ * ρ / (vE / 4) ≤ ρ →
      Gvec (Eplus.toVec + EulerFrame.frame.symm (Ψ y, y)) = 0 :=
  G_zero_stable_graph hB hreg (by linarith [vE_pos]) hc

/-- **(E3) at `L⁻`: `G = 0` on the unstable graph** of a box at the Lagrange collision point
whose ball has no collisions of body 2 and on which the factor is at most `-√6 / 2`. -/
theorem G_zero_unstable_graph_Lminus {ℓ L ρ : ℝ} {Φ : LagrangeFrame.E3 → LagrangeFrame.E3}
    {Ψ : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hB : ConnectingData.Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A
      LagrangeFrame.D (√6 / 2) LagrangeFrame.bL ℓ L ρ Φ Ψ)
    (hreg : ∀ z ∈ Metric.closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρ,
      (State.ofVec (Lminus.toVec + LagrangeFrame.frame.symm z)).Regular)
    (hc : ∀ z ∈ Metric.closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρ,
      cvec (Lminus.toVec + LagrangeFrame.frame.symm z) ≤ -(√6 / 2)) :
    ∀ x : LagrangeFrame.E3, ‖x‖ + ℓ * ρ / (√6 / 2) ≤ ρ →
      Gvec (Lminus.toVec + LagrangeFrame.frame.symm (x, Φ x)) = 0 :=
  G_zero_unstable_graph hB hreg (by linarith [LagrangeFrame.sqrt_six_pos]) hc

/-! ## (E4) `G` as a coordinate at the entrance of the box at `E⁺` -/

/-- `G` in the adapted coordinates at `E⁺`. -/
def gam (z : EulerFrame.E2 × EulerFrame.E4) : ℝ := Gvec (Eplus.toVec + EulerFrame.frame.symm z)

/-- (E4a) `gam` is twice continuously differentiable at every regular point. -/
theorem contDiffAt_gam {z : EulerFrame.E2 × EulerFrame.E4}
    (hreg : (State.ofVec (Eplus.toVec + EulerFrame.frame.symm z)).Regular) :
    ContDiffAt ℝ 2 gam z :=
  ContDiffAt.comp (g := Gvec) (f := fun z => Eplus.toVec + EulerFrame.frame.symm z) z
    (contDiffAt_Gvec hreg) (contDiffAt_const.add EulerFrame.frame.symm.contDiff.contDiffAt)

theorem hasFDerivAt_gam {z : EulerFrame.E2 × EulerFrame.E4}
    (hreg : (State.ofVec (Eplus.toVec + EulerFrame.frame.symm z)).Regular) :
    HasFDerivAt gam ((fderiv ℝ Gvec (Eplus.toVec + EulerFrame.frame.symm z)).comp
      (EulerFrame.frame.symm : EulerFrame.E2 × EulerFrame.E4 →L[ℝ] (Fin 6 → ℝ))) z := by
  have hG := ((contDiffAt_Gvec hreg).differentiableAt (by norm_num)).hasFDerivAt
  have hA : HasFDerivAt (fun z : EulerFrame.E2 × EulerFrame.E4 => Eplus.toVec + EulerFrame.frame.symm z)
      (EulerFrame.frame.symm : EulerFrame.E2 × EulerFrame.E4 →L[ℝ] (Fin 6 → ℝ)) z :=
    EulerFrame.frame.symm.hasFDerivAt.const_add _
  exact hG.comp z hA

lemma regular_gam_zero :
    (State.ofVec (Eplus.toVec + EulerFrame.frame.symm (0 : EulerFrame.E2 × EulerFrame.E4))).Regular := by
  rw [map_zero, add_zero]
  exact Eplus_regular

lemma frame_symm_two (z : EulerFrame.E2 × EulerFrame.E4) : (EulerFrame.frame.symm z) 2 = z.1 0 :=
  rfl

/-- (E4a) `gam` vanishes on the stable graph. -/
theorem gam_graph {ℓ L ρ : ℝ} {Φ : EulerFrame.E2 → EulerFrame.E4}
    {Ψ : EulerFrame.E4 → EulerFrame.E2}
    (hB : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      vE (vE / 4) ℓ L ρ Φ Ψ)
    (hreg : ∀ z ∈ Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ,
      (State.ofVec (Eplus.toVec + EulerFrame.frame.symm z)).Regular)
    (hc : ∀ z ∈ Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ,
      vE / 2 ≤ cvec (Eplus.toVec + EulerFrame.frame.symm z)) :
    ∀ y : EulerFrame.E4, ‖y‖ + ℓ * ρ / (vE / 4) ≤ ρ → gam (Ψ y, y) = 0 :=
  G_zero_stable_graph_Eplus hB hreg hc

/-- **(E4b) The derivative of `gam` at `0`:** `D gam(0) (u, s) = v_E · u 0`. Only the first
unstable coordinate (the `a` direction, eigenvalue `v_E`) is transverse to the collision
manifold; the second unstable direction (eigenvalue `lamP`) and all stable directions are
tangent to it. -/
theorem fderiv_gam_zero (z : EulerFrame.E2 × EulerFrame.E4) : fderiv ℝ gam 0 z = vE * z.1 0 := by
  rw [(hasFDerivAt_gam regular_gam_zero).fderiv, ContinuousLinearMap.comp_apply]
  have e : Eplus.toVec + EulerFrame.frame.symm (0 : EulerFrame.E2 × EulerFrame.E4) = Eplus.toVec := by
    rw [map_zero, add_zero]
  rw [e, fderiv_Gvec_apply (show (State.ofVec Eplus.toVec).Regular from Eplus_regular)]
  rw [State.ofVec_toVec]
  simp only [State.Gdot, Eplus_N, Eplus_rN, Eplus_iP, Eplus_iM, ContinuousLinearEquiv.coe_coe]
  rw [frame_symm_two]
  simp only [Eplus]
  unfold vE
  ring

theorem fderiv_gam_zero_unstable (u : EulerFrame.E2) :
    fderiv ℝ gam 0 (u, 0) = vE * u 0 := fderiv_gam_zero _

theorem fderiv_gam_zero_stable (s : EulerFrame.E4) : fderiv ℝ gam 0 (0, s) = 0 := by
  rw [fderiv_gam_zero]; simp

/-- The second unstable direction lies in the tangent space of the collision manifold. -/
theorem fderiv_gam_zero_e1 : fderiv ℝ gam 0 (EuclideanSpace.single 1 1, 0) = 0 := by
  rw [fderiv_gam_zero]; simp

/-- The first unstable direction is transverse to the collision manifold. -/
theorem fderiv_gam_zero_e0 : fderiv ℝ gam 0 (EuclideanSpace.single 0 1, 0) = vE := by
  rw [fderiv_gam_zero]; simp

/-- **(E4b) Near `0` the derivative of `gam` in the transverse unstable direction is at least
`v_E / 2`.** -/
theorem exists_radius_transverse :
    ∃ r > 0, ∀ z ∈ Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) r,
      vE / 2 ≤ fderiv ℝ gam z (EuclideanSpace.single 0 1, 0) := by
  have hc : ContinuousAt (fderiv ℝ gam) 0 :=
    ((contDiffAt_gam regular_gam_zero).fderiv_right (m := 1) (by norm_num)).continuousAt
  have hc' : ContinuousAt (fun z => fderiv ℝ gam z (EuclideanSpace.single 0 1, 0)) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ), (0 : EulerFrame.E4))).continuous.continuousAt).comp
      (f := fderiv ℝ gam) hc
  apply exists_closedBall_lower hc'
  show vE / 2 < fderiv ℝ gam 0 (EuclideanSpace.single 0 1, 0)
  rw [fderiv_gam_zero_e0]
  linarith [vE_pos]

/-! ### (E4c) Local injectivity -/

/-- **Local injectivity of `u ↦ (φ u, f (u, s))`.** If `f` is differentiable near `z₀` with
derivative continuous at `z₀`, and `φ` together with the partial derivative of `f` in `u` at
`z₀` is injective, then `u ↦ (φ u, f (u, s))` is injective on a ball, uniformly for `s` near
`z₀.2`. -/
theorem inj_near {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X × Y → ℝ} {z₀ : X × Y}
    (hd : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ f z) (hc : ContinuousAt (fderiv ℝ f) z₀)
    (φ : X →L[ℝ] ℝ) (hφ : ∀ v, φ v = 0 → fderiv ℝ f z₀ (v, 0) = 0 → v = 0) :
    ∃ r > 0, ∀ s : Y, ‖s - z₀.2‖ < r → ∀ u u' : X, ‖u - z₀.1‖ < r → ‖u' - z₀.1‖ < r →
      φ u = φ u' → f (u, s) = f (u', s) → u = u' := by
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : X →L[ℝ] ℝ, L₀ = (fderiv ℝ f z₀).comp (ContinuousLinearMap.inl ℝ X Y) :=
    ⟨_, rfl⟩
  have hL₀v : ∀ v, L₀ v = fderiv ℝ f z₀ (v, 0) := fun v => by rw [hL₀]; rfl
  obtain ⟨T, hT⟩ : ∃ T : X →L[ℝ] ℝ × ℝ, T = φ.prod L₀ := ⟨_, rfl⟩
  have hTv : ∀ v, T v = (φ v, L₀ v) := fun v => by rw [hT]; rfl
  have hker : LinearMap.ker (T : X →ₗ[ℝ] ℝ × ℝ) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hv' : T v = 0 := hv
    rw [hTv, Prod.mk_eq_zero] at hv'
    exact hφ v hv'.1 (by rw [← hL₀v]; exact hv'.2)
  obtain ⟨K, hK, hA⟩ := LinearMap.exists_antilipschitzWith _ hker
  have hb : ∀ v, ‖v‖ ≤ K * ‖T v‖ := fun v => ContinuousLinearMap.bound_of_antilipschitz T hA v
  have hKr : (0 : ℝ) < K := NNReal.coe_pos.mpr hK
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1 / (2 * K) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hKε : (K : ℝ) * ε = 1 / 2 := by rw [hεdef]; field_simp; try ring
  obtain ⟨δ₁, hδ₁, H1⟩ := Metric.continuousAt_iff.mp hc ε hε
  obtain ⟨δ₂, hδ₂, H2⟩ := Metric.eventually_nhds_iff.mp hd
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs u u' hu hu' hφu hfu => ?_⟩
  have hball : ∀ v ∈ Metric.ball z₀.1 (min δ₁ δ₂), dist (v, s) z₀ < min δ₁ δ₂ := by
    intro v hv
    rw [Prod.dist_eq]
    exact max_lt hv (by rw [dist_eq_norm]; exact hs)
  have hderiv : ∀ v ∈ Metric.ball z₀.1 (min δ₁ δ₂), HasFDerivWithinAt (fun v => f (v, s))
      ((fderiv ℝ f (v, s)).comp (ContinuousLinearMap.inl ℝ X Y)) (Metric.ball z₀.1 (min δ₁ δ₂)) v :=
    fun v hv => ((H2 (lt_of_lt_of_le (hball v hv) (min_le_right _ _))).hasFDerivAt.comp v
      (hasFDerivAt_prodMk_left v s)).hasFDerivWithinAt
  have hinl : ‖ContinuousLinearMap.inl ℝ X Y‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
    rw [ContinuousLinearMap.inl_apply, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg x),
      one_mul]
  have hbound : ∀ v ∈ Metric.ball z₀.1 (min δ₁ δ₂),
      ‖(fderiv ℝ f (v, s)).comp (ContinuousLinearMap.inl ℝ X Y) - L₀‖ ≤ ε := by
    intro v hv
    have h1 := H1 (lt_of_lt_of_le (hball v hv) (min_le_left _ _))
    rw [dist_eq_norm] at h1
    rw [hL₀, ← ContinuousLinearMap.sub_comp]
    calc ‖(fderiv ℝ f (v, s) - fderiv ℝ f z₀).comp (ContinuousLinearMap.inl ℝ X Y)‖
        ≤ ‖fderiv ℝ f (v, s) - fderiv ℝ f z₀‖ * ‖ContinuousLinearMap.inl ℝ X Y‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ε * 1 := mul_le_mul h1.le hinl (norm_nonneg _) hε.le
      _ = ε := mul_one ε
  have hmv : ‖f (u', s) - f (u, s) - L₀ (u' - u)‖ ≤ ε * ‖u' - u‖ :=
    (convex_ball z₀.1 (min δ₁ δ₂)).norm_image_sub_le_of_norm_hasFDerivWithin_le' hderiv hbound
      (mem_ball_iff_norm.mpr hu) (mem_ball_iff_norm.mpr hu')
  rw [hfu, sub_self, zero_sub, norm_neg] at hmv
  have hφd : φ (u' - u) = 0 := by rw [map_sub, hφu, sub_self]
  have hTd : ‖T (u' - u)‖ = ‖L₀ (u' - u)‖ := by
    rw [hTv, hφd, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  have h1 := hb (u' - u)
  rw [hTd] at h1
  have h2 : ‖u' - u‖ ≤ ‖u' - u‖ / 2 := by
    calc ‖u' - u‖ ≤ K * ‖L₀ (u' - u)‖ := h1
      _ ≤ K * (ε * ‖u' - u‖) := mul_le_mul_of_nonneg_left hmv hKr.le
      _ = (K * ε) * ‖u' - u‖ := by ring
      _ = ‖u' - u‖ / 2 := by rw [hKε]; ring
  have h3 : ‖u' - u‖ = 0 := by linarith [norm_nonneg (u' - u)]
  rw [norm_eq_zero, sub_eq_zero] at h3
  exact h3.symm

/-- **Joint injectivity in dimension two.** If `ℓ₀ ≠ 0` annihilates `w` and `φ w ≠ 0`, then
`v ↦ (φ v, ℓ₀ v)` is injective. -/
theorem joint_inj_of_kernel {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (h2 : finrank ℝ X = 2) (φ ℓ₀ : X →L[ℝ] ℝ) {w : X}
    (hφw : φ w ≠ 0) (hℓw : ℓ₀ w = 0) (hℓ : ℓ₀ ≠ 0) :
    ∀ v, φ v = 0 → ℓ₀ v = 0 → v = 0 := by
  intro v hφv hℓv
  have hrank := LinearMap.finrank_range_add_finrank_ker (ℓ₀ : X →ₗ[ℝ] ℝ)
  have hr : finrank ℝ (LinearMap.range (ℓ₀ : X →ₗ[ℝ] ℝ)) = 1 := by
    have hle : finrank ℝ (LinearMap.range (ℓ₀ : X →ₗ[ℝ] ℝ)) ≤ 1 :=
      (Submodule.finrank_le _).trans (by rw [Module.finrank_self])
    have hne : LinearMap.range (ℓ₀ : X →ₗ[ℝ] ℝ) ≠ ⊥ := by
      intro hb
      apply hℓ
      ext x
      have hx : ℓ₀ x ∈ LinearMap.range (ℓ₀ : X →ₗ[ℝ] ℝ) := LinearMap.mem_range_self _ x
      rw [hb, Submodule.mem_bot] at hx
      simpa using hx
    have hnz : finrank ℝ (LinearMap.range (ℓ₀ : X →ₗ[ℝ] ℝ)) ≠ 0 :=
      fun h => hne (Submodule.finrank_eq_zero.mp h)
    omega
  have hk : finrank ℝ (LinearMap.ker (ℓ₀ : X →ₗ[ℝ] ℝ)) = 1 := by omega
  have hwk : w ∈ LinearMap.ker (ℓ₀ : X →ₗ[ℝ] ℝ) := by
    rw [LinearMap.mem_ker]; exact hℓw
  have hvk : v ∈ LinearMap.ker (ℓ₀ : X →ₗ[ℝ] ℝ) := by
    rw [LinearMap.mem_ker]; exact hℓv
  have hw0 : (⟨w, hwk⟩ : LinearMap.ker (ℓ₀ : X →ₗ[ℝ] ℝ)) ≠ 0 := by
    intro h
    apply hφw
    have : w = 0 := congrArg Subtype.val h
    rw [this, map_zero]
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hw0).mp hk ⟨v, hvk⟩
  have hcv : c • w = v := congrArg Subtype.val hc
  rw [← hcv, map_smul, smul_eq_mul] at hφv
  rcases mul_eq_zero.mp hφv with h | h
  · rw [← hcv, h, zero_smul]
  · exact absurd h hφw

/-! ### (E4d) The defect is tangent to the collision manifold at the base point -/

/-- **The defect `Λ κ` is annihilated by the unstable partial derivative of `gam` at the base
point of `FutureEnd`.** For a variation `w` along a connecting orbit that decays in the past,
`D gam(z_E) ((frame w(τE)).1 - B₀ (frame w(τE)).2, 0) = 0`, where `z_E` is the base point.
Reason: `DG · w = 0` (`tangent_of_decay_past`), and `gam (Ψ σ, σ) = 0` near the base point, so
the tangent vectors `(B₀ σ, σ)` of the stable graph are annihilated too. -/
theorem dgam_defect {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (hq : IsConnecting q ψ Δ)
    {ℓ L ρ : ℝ} {Φ : EulerFrame.E2 → EulerFrame.E4} {Ψ : EulerFrame.E4 → EulerFrame.E2}
    (hB : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      vE (vE / 4) ℓ L ρ Φ Ψ)
    (hreg : ∀ z ∈ Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ,
      (State.ofVec (Eplus.toVec + EulerFrame.frame.symm z)).Regular)
    (hc : ∀ z ∈ Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ,
      vE / 2 ≤ cvec (Eplus.toVec + EulerFrame.frame.symm z))
    {τE : ℝ} {B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2}
    (hF : FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
      (vE / 4) ℓ ρ L Ψ τE B₀)
    {w : ℝ → Fin 6 → ℝ} (hv : IsVariation q w) (hm : Tendsto w atBot (𝓝 0)) :
    fderiv ℝ gam (EulerFrame.frame ((q τE).toVec - Eplus.toVec))
      ((EulerFrame.frame (w τE)).1 - B₀ (EulerFrame.frame (w τE)).2, 0) = 0 := by
  obtain ⟨zE, hzE⟩ : ∃ z, z = EulerFrame.frame ((q τE).toVec - Eplus.toVec) := ⟨_, rfl⟩
  rw [← hzE]
  have hpt : Eplus.toVec + EulerFrame.frame.symm zE = (q τE).toVec := by
    rw [hzE, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]
  have hregE : (State.ofVec (Eplus.toVec + EulerFrame.frame.symm zE)).Regular := by
    rw [hpt]; exact hq.sol.reg τE
  have hD := hasFDerivAt_gam hregE
  have hgraph : zE.1 = Ψ zE.2 := by rw [hzE]; exact hF.graph
  have hstrict : ‖zE.2‖ + ℓ * ρ / (vE / 4) < ρ := by rw [hzE]; exact hF.strict
  have hloc : ∀ᶠ σ in 𝓝 zE.2, gam (Ψ σ, σ) = 0 := by
    have hcont : ContinuousAt (fun σ : EulerFrame.E4 => ‖σ‖ + ℓ * ρ / (vE / 4)) zE.2 :=
      (continuous_norm.add continuous_const).continuousAt
    filter_upwards [hcont.eventually (gt_mem_nhds hstrict)] with σ hσ
    exact gam_graph hB hreg hc σ hσ.le
  have hΨd : HasFDerivAt Ψ B₀ zE.2 := by rw [hzE]; exact hF.deriv
  have h1 : HasFDerivAt (fun σ => (Ψ σ, σ)) (B₀.prod (ContinuousLinearMap.id ℝ EulerFrame.E4))
      zE.2 := hΨd.prodMk (hasFDerivAt_id _)
  have h2 : HasFDerivAt gam (fderiv ℝ gam zE) (Ψ zE.2, zE.2) := by
    rw [← hgraph, Prod.mk.eta]
    exact hD.differentiableAt.hasFDerivAt
  have hcomp := HasFDerivAt.comp (g := gam) (f := fun σ => (Ψ σ, σ)) zE.2 h2 h1
  have hzero : (fderiv ℝ gam zE).comp (B₀.prod (ContinuousLinearMap.id ℝ EulerFrame.E4)) = 0 :=
    hcomp.unique ((hasFDerivAt_const (0 : ℝ) zE.2).congr_of_eventuallyEq hloc)
  have hBσ : ∀ σ, fderiv ℝ gam zE (B₀ σ, σ) = 0 := fun σ => by
    have := congrArg (fun M : EulerFrame.E4 →L[ℝ] ℝ => M σ) hzero
    simpa using this
  have htan := tangent_of_decay_past hq hv hm τE
  have hW : fderiv ℝ gam zE (EulerFrame.frame (w τE)) = 0 := by
    rw [hD.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, hpt]
    exact htan
  have hsplit : ((EulerFrame.frame (w τE)).1 - B₀ (EulerFrame.frame (w τE)).2, (0 : EulerFrame.E4))
      = EulerFrame.frame (w τE) - (B₀ (EulerFrame.frame (w τE)).2, (EulerFrame.frame (w τE)).2) := by
    ext <;> simp
  rw [hsplit, map_sub, hW, hBσ, sub_zero]

/-- **(E4) Injectivity at the entrance of the box at `E⁺`, at the base point of `FutureEnd`.**
For a connecting orbit, a box at `E⁺` (ball without collisions of body 2, factor at least
`v_E / 2`, transverse derivative of `gam` at least `v_E / 2` on the ball), the future end at
`τE` with derivative `B₀` of the stable graph, a variation `w` decaying in the past with defect
`Λ = (frame w(τE)).1 - B₀ (frame w(τE)).2`, and a functional `φ` with `φ Λ ≠ 0`: there is
`r > 0` such that `u ↦ (φ u, gam (u, s))` is injective on the `r`-ball around the unstable
coordinate of the base point, for every `s` in the `r`-ball around its stable coordinate. -/
theorem matching_injective {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (hq : IsConnecting q ψ Δ)
    {ℓ L ρ : ℝ} {Φ : EulerFrame.E2 → EulerFrame.E4} {Ψ : EulerFrame.E4 → EulerFrame.E2}
    (hB : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      vE (vE / 4) ℓ L ρ Φ Ψ)
    (hreg : ∀ z ∈ Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ,
      (State.ofVec (Eplus.toVec + EulerFrame.frame.symm z)).Regular)
    (hc : ∀ z ∈ Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ,
      vE / 2 ≤ cvec (Eplus.toVec + EulerFrame.frame.symm z))
    (hdr : ∀ z ∈ Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ,
      vE / 2 ≤ fderiv ℝ gam z (EuclideanSpace.single 0 1, 0))
    {τE : ℝ} {B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2}
    (hF : FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
      (vE / 4) ℓ ρ L Ψ τE B₀)
    {w : ℝ → Fin 6 → ℝ} (hv : IsVariation q w) (hm : Tendsto w atBot (𝓝 0))
    (φ : EulerFrame.E2 →L[ℝ] ℝ)
    (hφ : φ ((EulerFrame.frame (w τE)).1 - B₀ (EulerFrame.frame (w τE)).2) ≠ 0) :
    ∃ r > 0, ∀ s : EulerFrame.E4,
      ‖s - (EulerFrame.frame ((q τE).toVec - Eplus.toVec)).2‖ < r →
      ∀ u u' : EulerFrame.E2, ‖u - (EulerFrame.frame ((q τE).toVec - Eplus.toVec)).1‖ < r →
        ‖u' - (EulerFrame.frame ((q τE).toVec - Eplus.toVec)).1‖ < r →
        φ u = φ u' → gam (u, s) = gam (u', s) → u = u' := by
  have hann := dgam_defect hq hB hreg hc hF hv hm
  obtain ⟨zE, hzE⟩ : ∃ z, z = EulerFrame.frame ((q τE).toVec - Eplus.toVec) := ⟨_, rfl⟩
  rw [← hzE] at hann ⊢
  have hpt : Eplus.toVec + EulerFrame.frame.symm zE = (q τE).toVec := by
    rw [hzE, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]
  have hregE : (State.ofVec (Eplus.toVec + EulerFrame.frame.symm zE)).Regular := by
    rw [hpt]; exact hq.sol.reg τE
  have hd : ∀ᶠ z in 𝓝 zE, DifferentiableAt ℝ gam z := by
    have hev := eventually_regular hregE
    have hct : ContinuousAt (fun z : EulerFrame.E2 × EulerFrame.E4 =>
        Eplus.toVec + EulerFrame.frame.symm z) zE :=
      (continuous_const.add EulerFrame.frame.symm.continuous).continuousAt
    exact (hct.eventually hev).mono fun z hz => (contDiffAt_gam hz).differentiableAt (by norm_num)
  have hcd : ContinuousAt (fderiv ℝ gam) zE :=
    ((contDiffAt_gam hregE).fderiv_right (m := 1) (by norm_num)).continuousAt
  have hzmem : zE ∈ Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ := by
    have h := hF.orbit.mem 0 (le_refl 0)
    simp only [zero_add, Prod.mk.eta] at h
    rw [hzE]; exact h
  have hℓ0 : (fderiv ℝ gam zE).comp (ContinuousLinearMap.inl ℝ EulerFrame.E2 EulerFrame.E4) ≠ 0 := by
    intro h
    have h1 : ((fderiv ℝ gam zE).comp (ContinuousLinearMap.inl ℝ EulerFrame.E2 EulerFrame.E4))
        (EuclideanSpace.single 0 1) = fderiv ℝ gam zE (EuclideanSpace.single 0 1, 0) := rfl
    rw [h, ContinuousLinearMap.zero_apply] at h1
    linarith [hdr zE hzmem, vE_pos]
  have hjoint := joint_inj_of_kernel finrank_euclideanSpace_fin φ
    ((fderiv ℝ gam zE).comp (ContinuousLinearMap.inl ℝ EulerFrame.E2 EulerFrame.E4)) hφ hann hℓ0
  exact inj_near hd hcd φ (fun v h1 h2 => hjoint v h1 h2)

/-- **(E4) The injectivity hypothesis of `MatchingScheme.unstable_agree` from the rank
statement.** In the setting of `matching_injective`, for the variations `Wv`, the defect `Λ`,
the unit vector `e` and the functional `φ` of `RankStatement`: every `Λ κ` is annihilated by the
unstable partial derivative of `gam` at the base point, and `u ↦ (φ u, gam (u, s))` is injective
near the base point. -/
theorem rank_injective {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (hq : IsConnecting q ψ Δ)
    {ℓ L ρ : ℝ} {Φ : EulerFrame.E2 → EulerFrame.E4} {Ψ : EulerFrame.E4 → EulerFrame.E2}
    (hB : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      vE (vE / 4) ℓ L ρ Φ Ψ)
    (hreg : ∀ z ∈ Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ,
      (State.ofVec (Eplus.toVec + EulerFrame.frame.symm z)).Regular)
    (hc : ∀ z ∈ Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ,
      vE / 2 ≤ cvec (Eplus.toVec + EulerFrame.frame.symm z))
    (hdr : ∀ z ∈ Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ,
      vE / 2 ≤ fderiv ℝ gam z (EuclideanSpace.single 0 1, 0))
    {τL τE : ℝ} {A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3}
    {B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2}
    (hF : FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
      (vE / 4) ℓ ρ L Ψ τE B₀)
    (hR : RankStatement q τL τE A₀ B₀) :
    ∃ (Wv : LagrangeFrame.E3 →ₗ[ℝ] (ℝ → Fin 6 → ℝ))
      (Λ : LagrangeFrame.E3 →ₗ[ℝ] EulerFrame.E2) (e : LagrangeFrame.E3)
      (φ : EulerFrame.E2 →L[ℝ] ℝ),
      (∀ κ, Λ κ = (EulerFrame.frame (Wv κ τE)).1 - B₀ (EulerFrame.frame (Wv κ τE)).2) ∧
      ‖e‖ = 1 ∧ φ (Λ e) ≠ 0 ∧
      (∀ κ, fderiv ℝ gam (EulerFrame.frame ((q τE).toVec - Eplus.toVec)) (Λ κ, 0) = 0) ∧
      ∃ r > 0, ∀ s : EulerFrame.E4,
        ‖s - (EulerFrame.frame ((q τE).toVec - Eplus.toVec)).2‖ < r →
        ∀ u u' : EulerFrame.E2, ‖u - (EulerFrame.frame ((q τE).toVec - Eplus.toVec)).1‖ < r →
          ‖u' - (EulerFrame.frame ((q τE).toVec - Eplus.toVec)).1‖ < r →
          φ u = φ u' → gam (u, s) = gam (u', s) → u = u' := by
  obtain ⟨Wv, Λ, hvar, -, hpast, hΛ, -, -, -, -, e, φ, he, -, hφe, -⟩ := hR
  refine ⟨Wv, Λ, e, φ, hΛ, he, hφe, fun κ => ?_, ?_⟩
  · rw [hΛ κ]
    exact dgam_defect hq hB hreg hc hF (hvar κ) (hpast κ)
  · rw [hΛ e] at hφe
    exact matching_injective hq hB hreg hc hdr hF (hvar e) (hpast e) φ hφe

end

end CollinearScattering.EnergyCoordinate
