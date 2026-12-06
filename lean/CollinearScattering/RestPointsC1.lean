import CollinearScattering.RestPoints

/-!
# The hypotheses at a rest point on small balls, from continuous differentiability

`RestData` asks for bounds on the Jacobian of the field over a ball. For a field that is
continuously differentiable at the rest point and whose linear part there is exactly block
diagonal in the adapted coordinates, the bounds hold on every sufficiently small ball, for any
prescribed remainder `ℓ > 0`.

* `Reduced.contDiffAt_fieldVec`: the reduced field is continuously differentiable at every
  state without collision of body 2.
* `exists_restData_of_contDiffAt`: the abstract statement.

This is a qualitative statement: the radius comes from continuity and is not explicit. The
certificates of the computer-assisted part use the bounds on balls of given radii; those are
proved in `RadiusLminus.lean` (`restData_Lminus_explicit`) and `RadiusEplus.lean`
(`restData_Eplus_explicit`).
-/

namespace CollinearScattering

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Reduced

/-- **The reduced field is continuously differentiable away from collisions.** -/
theorem contDiffAt_fieldVec {w : Fin 6 → ℝ} (h : (State.ofVec w).Regular) :
    ContDiffAt ℝ 1 fieldVec w := by
  obtain ⟨hP, hM⟩ := h
  have hN0 : (State.ofVec w).N ≠ 0 := (State.N_pos _).ne'
  have dx : ContDiffAt ℝ 1 (fun u : Fin 6 → ℝ => (State.ofVec u).x) w :=
    (contDiff_apply ℝ ℝ (0 : Fin 6)).contDiffAt
  have dy : ContDiffAt ℝ 1 (fun u : Fin 6 → ℝ => (State.ofVec u).y) w :=
    (contDiff_apply ℝ ℝ (1 : Fin 6)).contDiffAt
  have da : ContDiffAt ℝ 1 (fun u : Fin 6 → ℝ => (State.ofVec u).a) w :=
    (contDiff_apply ℝ ℝ (2 : Fin 6)).contDiffAt
  have db : ContDiffAt ℝ 1 (fun u : Fin 6 → ℝ => (State.ofVec u).b) w :=
    (contDiff_apply ℝ ℝ (3 : Fin 6)).contDiffAt
  have dc : ContDiffAt ℝ 1 (fun u : Fin 6 → ℝ => (State.ofVec u).c) w :=
    (contDiff_apply ℝ ℝ (4 : Fin 6)).contDiffAt
  have dd : ContDiffAt ℝ 1 (fun u : Fin 6 → ℝ => (State.ofVec u).d) w :=
    (contDiff_apply ℝ ℝ (5 : Fin 6)).contDiffAt
  have dN : ContDiffAt ℝ 1 (fun u : Fin 6 → ℝ => (State.ofVec u).N) w :=
    (contDiffAt_const.add (dx.pow 2)).add (dy.pow 2)
  have dP : ContDiffAt ℝ 1 (fun u : Fin 6 → ℝ => (State.ofVec u).P) w :=
    (((contDiffAt_const.mul dx).add contDiffAt_const).pow 2).add ((contDiffAt_const.mul dy).pow 2)
  have dM : ContDiffAt ℝ 1 (fun u : Fin 6 → ℝ => (State.ofVec u).M) w :=
    (((contDiffAt_const.mul dx).sub contDiffAt_const).pow 2).add ((contDiffAt_const.mul dy).pow 2)
  have drN : ContDiffAt ℝ 1 (fun u : Fin 6 → ℝ => (State.ofVec u).rN) w := dN.sqrt hN0
  have diP : ContDiffAt ℝ 1 (fun u : Fin 6 → ℝ => (State.ofVec u).iP) w :=
    (dP.sqrt hP.ne').inv (Real.sqrt_pos.mpr hP).ne'
  have diM : ContDiffAt ℝ 1 (fun u : Fin 6 → ℝ => (State.ofVec u).iM) w :=
    (dM.sqrt hM.ne').inv (Real.sqrt_pos.mpr hM).ne'
  have dv : ContDiffAt ℝ 1 (fun u : Fin 6 → ℝ => (State.ofVec u).v) w :=
    ((da.add (dx.mul dc)).add (dy.mul dd)).div dN hN0
  have dF1r : ContDiffAt ℝ 1 (fun u : Fin 6 → ℝ => (State.ofVec u).F1r) w :=
    contDiffAt_const.sub (contDiffAt_const.mul
      ((((contDiffAt_const.mul dx).add contDiffAt_const).mul (diP.pow 3)).sub
        (((contDiffAt_const.mul dx).sub contDiffAt_const).mul (diM.pow 3))))
  have dF1i : ContDiffAt ℝ 1 (fun u : Fin 6 → ℝ => (State.ofVec u).F1i) w :=
    contDiffAt_const.mul
      (((contDiffAt_const.mul dy).mul (diP.pow 3)).sub ((contDiffAt_const.mul dy).mul (diM.pow 3)))
  have dF2r : ContDiffAt ℝ 1 (fun u : Fin 6 → ℝ => (State.ofVec u).F2r) w :=
    contDiffAt_const.mul
      ((((contDiffAt_const.mul dx).add contDiffAt_const).mul (diP.pow 3)).add
        (((contDiffAt_const.mul dx).sub contDiffAt_const).mul (diM.pow 3)))
  have dF2i : ContDiffAt ℝ 1 (fun u : Fin 6 → ℝ => (State.ofVec u).F2i) w :=
    contDiffAt_const.mul
      (((contDiffAt_const.mul dy).mul (diP.pow 3)).add ((contDiffAt_const.mul dy).mul (diM.pow 3)))
  have dfx : ContDiffAt ℝ 1 (fun u : Fin 6 → ℝ => (State.ofVec u).field.x) w :=
    dc.sub ((dx.mul da).sub (dy.mul db))
  have dfy : ContDiffAt ℝ 1 (fun u : Fin 6 → ℝ => (State.ofVec u).field.y) w :=
    dd.sub ((dx.mul db).add (dy.mul da))
  have dfa : ContDiffAt ℝ 1 (fun u : Fin 6 → ℝ => (State.ofVec u).field.a) w :=
    (((dN.mul drN).mul dF1r).add ((contDiffAt_const.mul dv).mul da)).sub ((da.pow 2).sub (db.pow 2))
  have dfb : ContDiffAt ℝ 1 (fun u : Fin 6 → ℝ => (State.ofVec u).field.b) w :=
    (((dN.mul drN).mul dF1i).add ((contDiffAt_const.mul dv).mul db)).sub
      ((contDiffAt_const.mul da).mul db)
  have dfc : ContDiffAt ℝ 1 (fun u : Fin 6 → ℝ => (State.ofVec u).field.c) w :=
    (((dN.mul drN).mul dF2r).add ((contDiffAt_const.mul dv).mul dc)).sub
      ((dc.mul da).sub (dd.mul db))
  have dfd : ContDiffAt ℝ 1 (fun u : Fin 6 → ℝ => (State.ofVec u).field.d) w :=
    (((dN.mul drN).mul dF2i).add ((contDiffAt_const.mul dv).mul dd)).sub
      ((dc.mul db).add (dd.mul da))
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · exact dfx
  · exact dfy
  · exact dfa
  · exact dfb
  · exact dfc
  · exact dfd

end Reduced

section abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- **`RestData` on small balls.** Let `F` vanish at `p` and be continuously differentiable
there, and let its derivative at `p` be block diagonal in the coordinates `W`, with blocks `A`
and `D` whose quadratic forms are bounded by `a > 0` from below and by `-b < 0` from above. Then
for every `ℓ` with `0 < ℓ < a`, `ℓ < b` there is `ρ₀ > 0` such that `RestData` holds with the
remainder `ℓ` on every ball of radius `ρ ≤ ρ₀`. -/
theorem exists_restData_of_contDiffAt {F : E → E} {p : E} (hp : F p = 0) (W : E ≃L[ℝ] X × Y)
    {A : X →L[ℝ] X} {D : Y →L[ℝ] Y} {a b ℓ : ℝ} (ha : 0 < a) (hb : 0 < b) (hℓ : 0 < ℓ)
    (hℓa : ℓ < a) (hℓb : ℓ < b) (hA : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪x, A x⟫)
    (hD : ∀ y, ⟪y, D y⟫ ≤ -b * ‖y‖ ^ 2) (hC : ContDiffAt ℝ 1 F p)
    (hlin : ∀ z : X × Y, W (fderiv ℝ F p (W.symm z)) = (A z.1, D z.2)) :
    ∃ ρ₀ > 0, ∀ ρ, 0 ≤ ρ → ρ ≤ ρ₀ →
      RestData (adaptedU F p W) (adaptedS F p W) A D
        (fun z => (ContinuousLinearMap.fst ℝ X Y).comp (adaptedD F p W z))
        (fun z => (ContinuousLinearMap.snd ℝ X Y).comp (adaptedD F p W z)) a b ℓ ρ := by
  set Wf : E →L[ℝ] X × Y := (W : E →L[ℝ] X × Y) with hWf
  set Wb : X × Y →L[ℝ] E := (W.symm : X × Y →L[ℝ] E) with hWb
  set c : ℝ := ‖Wf‖ * ‖Wb‖ with hc
  have hc0 : 0 ≤ c := by positivity
  set ε : ℝ := ℓ / (c + 1) with hε
  have hε0 : 0 < ε := div_pos hℓ (by linarith)
  have hcε : c * ε ≤ ℓ := by
    rw [hε, mul_div_assoc']
    rw [div_le_iff₀ (by linarith)]
    linarith
  -- near `p` the field is differentiable and its derivative is close to the one at `p`
  have hdiff : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ F x :=
    (hC.eventually (by simp)).mono fun x hx => hx.differentiableAt one_ne_zero
  have hcont : ContinuousAt (fderiv ℝ F) p :=
    (hC.fderiv_right (m := 0) (by simp)).continuousAt
  have hclose : ∀ᶠ x in 𝓝 p, ‖fderiv ℝ F x - fderiv ℝ F p‖ < ε := by
    have h := hcont.eventually (Metric.ball_mem_nhds (fderiv ℝ F p) hε0)
    refine h.mono fun x hx => ?_
    have hx' : dist (fderiv ℝ F x) (fderiv ℝ F p) < ε := hx
    rwa [dist_eq_norm] at hx'
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hdiff.and hclose)
  refine ⟨δ / (2 * (‖Wb‖ + 1)), by positivity, fun ρ hρ0 hρ => ?_⟩
  have hin : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, dist (p + Wb z) p < δ := by
    intro z hz
    have hz' : ‖z‖ ≤ ρ := by simpa using hz
    rw [dist_eq_norm, add_sub_cancel_left]
    have h1 : ‖Wb z‖ ≤ ‖Wb‖ * ‖z‖ := Wb.le_opNorm z
    have h2 : ‖Wb‖ * ‖z‖ ≤ ‖Wb‖ * (δ / (2 * (‖Wb‖ + 1))) :=
      mul_le_mul_of_nonneg_left (hz'.trans hρ) (by positivity)
    have h3 : ‖Wb‖ * (δ / (2 * (‖Wb‖ + 1))) < δ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      have hWb0 : 0 ≤ ‖Wb‖ * δ := by positivity
      linarith
    linarith
  have hkey : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ,
      ‖Wf.comp ((fderiv ℝ F (p + Wb z) - fderiv ℝ F p).comp Wb)‖ ≤ ℓ := by
    intro z hz
    have h1 := (hball (hin z hz)).2
    calc ‖Wf.comp ((fderiv ℝ F (p + Wb z) - fderiv ℝ F p).comp Wb)‖
        ≤ ‖Wf‖ * (‖fderiv ℝ F (p + Wb z) - fderiv ℝ F p‖ * ‖Wb‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity))
      _ ≤ ‖Wf‖ * (ε * ‖Wb‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1.le (by positivity))
            (by positivity)
      _ = c * ε := by rw [hc]; ring
      _ ≤ ℓ := hcε
  refine restData_of_field hp W ha hb hρ0 hℓ.le hℓa hℓb hA hD
    (fun z hz => (hball (hin z hz)).1) (fun z hz => ?_) (fun z hz => ?_)
  · have e : (ContinuousLinearMap.fst ℝ X Y).comp (adaptedD F p W z)
        - A.comp (ContinuousLinearMap.fst ℝ X Y)
        = (ContinuousLinearMap.fst ℝ X Y).comp
          (Wf.comp ((fderiv ℝ F (p + Wb z) - fderiv ℝ F p).comp Wb)) := by
      refine ContinuousLinearMap.ext fun z' => ?_
      have h := congrArg Prod.fst (hlin z')
      simp only [adaptedD, hWf, hWb, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearEquiv.coe_coe, map_sub, Prod.fst_sub] at h ⊢
      rw [h]
    rw [e]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_fst_le ℝ X Y) (by positivity)).trans
        (by rw [one_mul]; exact hkey z hz))
  · have e : (ContinuousLinearMap.snd ℝ X Y).comp (adaptedD F p W z)
        - D.comp (ContinuousLinearMap.snd ℝ X Y)
        = (ContinuousLinearMap.snd ℝ X Y).comp
          (Wf.comp ((fderiv ℝ F (p + Wb z) - fderiv ℝ F p).comp Wb)) := by
      refine ContinuousLinearMap.ext fun z' => ?_
      have h := congrArg Prod.snd (hlin z')
      simp only [adaptedD, hWf, hWb, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearEquiv.coe_coe, map_sub, Prod.snd_sub] at h ⊢
      rw [h]
    rw [e]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_snd_le ℝ X Y) (by positivity)).trans
        (by rw [one_mul]; exact hkey z hz))

end abstract

end CollinearScattering
