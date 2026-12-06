import CollinearScattering.AdmissibleCertificate

/-!
# The hypotheses at the two rest points, in terms of the reduced field itself

`admissible_of_certificate` asks, at each rest point, for adapted coordinates `W`, the field in
those coordinates (`Conjugate`), and derivative bounds on a ball (`RestData`). This file removes
everything from that list that is not a computation:

* `conjugate_adapted`: for any linear coordinates `W` the field has an adapted form
  (`adaptedU`, `adaptedS`), so `Conjugate` is not a hypothesis;
* `restData_of_field`: if the field vanishes at `p` and is differentiable on the ball, `RestData`
  holds as soon as the two blocks of `W ∘ DF(p + W⁻¹ z) ∘ W⁻¹` differ from the reference linear
  parts `A`, `D` by at most `ℓ` in operator norm on the ball;
* `Reduced.restData_Lminus`, `Reduced.restData_Eplus`: for the reduced three-body field at the
  Lagrange collision point and at the Euler ejection point, where the field vanishes
  (`field_Lminus`, `field_Eplus`) and is differentiable away from the collisions of body 2
  (`differentiableAt_fieldVec`).

The hypotheses at each rest point are then a choice of `W`, `A`, `D` and five inequalities: two
for `A` and `D` (quadratic forms), two operator norm bounds for the Jacobian of `fieldVec` over
the ball, and the absence of collisions on the ball. These are finite computations with the
explicit field. They are proved for balls of radius at most `10⁻⁶` in `RadiusLminus.lean`
(`restData_Lminus_explicit`) and `RadiusEplus.lean` (`restData_Eplus_explicit`); the interval
code evaluates the same quantities (`manifolds.py`).
-/

namespace CollinearScattering

open Set Filter Topology
open scoped RealInnerProductSpace

section canonical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The two components of the field `F` in the coordinates `W (x - p)`. -/
def adaptedU (F : E → E) (p : E) (W : E ≃L[ℝ] X × Y) (z : X × Y) : X :=
  (W (F (p + W.symm z))).1

def adaptedS (F : E → E) (p : E) (W : E ≃L[ℝ] X × Y) (z : X × Y) : Y :=
  (W (F (p + W.symm z))).2

/-- Every field has an adapted form in any linear coordinates. -/
lemma conjugate_adapted (F : E → E) (p : E) (W : E ≃L[ℝ] X × Y) :
    Conjugate F p W (adaptedU F p W) (adaptedS F p W) := by
  intro x
  show W (F x) = ((W (F (p + W.symm (W (x - p))))).1, (W (F (p + W.symm (W (x - p))))).2)
  rw [ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]

lemma adaptedU_zero {F : E → E} {p : E} (hp : F p = 0) (W : E ≃L[ℝ] X × Y) :
    adaptedU F p W 0 = 0 := by
  simp [adaptedU, hp]

lemma adaptedS_zero {F : E → E} {p : E} (hp : F p = 0) (W : E ≃L[ℝ] X × Y) :
    adaptedS F p W 0 = 0 := by
  simp [adaptedS, hp]

/-- The Jacobian of the field in the adapted coordinates: `W ∘ DF(p + W⁻¹ z) ∘ W⁻¹`. -/
noncomputable def adaptedD (F : E → E) (p : E) (W : E ≃L[ℝ] X × Y) (z : X × Y) :
    X × Y →L[ℝ] X × Y :=
  (W : E →L[ℝ] X × Y).comp ((fderiv ℝ F (p + W.symm z)).comp (W.symm : X × Y →L[ℝ] E))

lemma hasFDerivAt_adapted {F : E → E} {p : E} {W : E ≃L[ℝ] X × Y} {z : X × Y}
    (hF : DifferentiableAt ℝ F (p + W.symm z)) :
    HasFDerivAt (fun z : X × Y => W (F (p + W.symm z))) (adaptedD F p W z) z := by
  have h1 : HasFDerivAt (fun z : X × Y => p + W.symm z) (W.symm : X × Y →L[ℝ] E) z :=
    (W.symm : X × Y →L[ℝ] E).hasFDerivAt.const_add p
  have h2 := hF.hasFDerivAt.comp z h1
  exact (W : E →L[ℝ] X × Y).hasFDerivAt.comp z h2

/-- **`RestData` from bounds on the Jacobian of the field.** -/
theorem restData_of_field {F : E → E} {p : E} (hp : F p = 0) (W : E ≃L[ℝ] X × Y)
    {A : X →L[ℝ] X} {D : Y →L[ℝ] Y} {a b ℓ ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : 0 ≤ ρ)
    (hℓ : 0 ≤ ℓ) (hℓa : ℓ < a) (hℓb : ℓ < b) (hA : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪x, A x⟫)
    (hD : ∀ y, ⟪y, D y⟫ ≤ -b * ‖y‖ ^ 2)
    (hdiff : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, DifferentiableAt ℝ F (p + W.symm z))
    (hbu : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ,
      ‖(ContinuousLinearMap.fst ℝ X Y).comp (adaptedD F p W z)
        - A.comp (ContinuousLinearMap.fst ℝ X Y)‖ ≤ ℓ)
    (hbs : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ,
      ‖(ContinuousLinearMap.snd ℝ X Y).comp (adaptedD F p W z)
        - D.comp (ContinuousLinearMap.snd ℝ X Y)‖ ≤ ℓ) :
    RestData (adaptedU F p W) (adaptedS F p W) A D
      (fun z => (ContinuousLinearMap.fst ℝ X Y).comp (adaptedD F p W z))
      (fun z => (ContinuousLinearMap.snd ℝ X Y).comp (adaptedD F p W z)) a b ℓ ρ where
  ha := ha
  hb := hb
  hρ := hρ
  hℓ := hℓ
  hℓa := hℓa
  hℓb := hℓb
  hA := hA
  hD := hD
  hgu := fun z hz =>
    (ContinuousLinearMap.fst ℝ X Y).hasFDerivAt.comp z (hasFDerivAt_adapted (hdiff z hz))
  hgs := fun z hz =>
    (ContinuousLinearMap.snd ℝ X Y).hasFDerivAt.comp z (hasFDerivAt_adapted (hdiff z hz))
  hbu := hbu
  hbs := hbs
  h0u := adaptedU_zero hp W
  h0s := adaptedS_zero hp W

end canonical

namespace Reduced

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

lemma zero_state_toVec : (⟨0, 0, 0, 0, 0, 0⟩ : State).toVec = 0 := by
  funext i
  fin_cases i <;> rfl

/-- The Lagrange collision point is a rest point of the reduced field. -/
lemma fieldVec_Lminus : fieldVec Lminus.toVec = 0 := by
  rw [fieldVec_toVec, field_Lminus, zero_state_toVec]

/-- The Euler ejection point is a rest point of the reduced field. -/
lemma fieldVec_Eplus : fieldVec Eplus.toVec = 0 := by
  rw [fieldVec_toVec, field_Eplus, zero_state_toVec]

/-- **The hypotheses at the Lagrange collision point**, from bounds on the Jacobian of the
reduced field over a ball without collisions of body 2. -/
theorem restData_Lminus (W : (Fin 6 → ℝ) ≃L[ℝ] X × Y) {A : X →L[ℝ] X} {D : Y →L[ℝ] Y}
    {a b ℓ ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : 0 ≤ ρ) (hℓ : 0 ≤ ℓ) (hℓa : ℓ < a)
    (hℓb : ℓ < b) (hA : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) (hD : ∀ y, ⟪y, D y⟫ ≤ -b * ‖y‖ ^ 2)
    (hreg : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ,
      (State.ofVec (Lminus.toVec + W.symm z)).Regular)
    (hbu : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ,
      ‖(ContinuousLinearMap.fst ℝ X Y).comp (adaptedD fieldVec Lminus.toVec W z)
        - A.comp (ContinuousLinearMap.fst ℝ X Y)‖ ≤ ℓ)
    (hbs : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ,
      ‖(ContinuousLinearMap.snd ℝ X Y).comp (adaptedD fieldVec Lminus.toVec W z)
        - D.comp (ContinuousLinearMap.snd ℝ X Y)‖ ≤ ℓ) :
    RestData (adaptedU fieldVec Lminus.toVec W) (adaptedS fieldVec Lminus.toVec W) A D
      (fun z => (ContinuousLinearMap.fst ℝ X Y).comp (adaptedD fieldVec Lminus.toVec W z))
      (fun z => (ContinuousLinearMap.snd ℝ X Y).comp (adaptedD fieldVec Lminus.toVec W z))
      a b ℓ ρ :=
  restData_of_field fieldVec_Lminus W ha hb hρ hℓ hℓa hℓb hA hD
    (fun z hz => differentiableAt_fieldVec (hreg z hz)) hbu hbs

/-- **The hypotheses at the Euler ejection point.** -/
theorem restData_Eplus (W : (Fin 6 → ℝ) ≃L[ℝ] X × Y) {A : X →L[ℝ] X} {D : Y →L[ℝ] Y}
    {a b ℓ ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : 0 ≤ ρ) (hℓ : 0 ≤ ℓ) (hℓa : ℓ < a)
    (hℓb : ℓ < b) (hA : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) (hD : ∀ y, ⟪y, D y⟫ ≤ -b * ‖y‖ ^ 2)
    (hreg : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ,
      (State.ofVec (Eplus.toVec + W.symm z)).Regular)
    (hbu : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ,
      ‖(ContinuousLinearMap.fst ℝ X Y).comp (adaptedD fieldVec Eplus.toVec W z)
        - A.comp (ContinuousLinearMap.fst ℝ X Y)‖ ≤ ℓ)
    (hbs : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ,
      ‖(ContinuousLinearMap.snd ℝ X Y).comp (adaptedD fieldVec Eplus.toVec W z)
        - D.comp (ContinuousLinearMap.snd ℝ X Y)‖ ≤ ℓ) :
    RestData (adaptedU fieldVec Eplus.toVec W) (adaptedS fieldVec Eplus.toVec W) A D
      (fun z => (ContinuousLinearMap.fst ℝ X Y).comp (adaptedD fieldVec Eplus.toVec W z))
      (fun z => (ContinuousLinearMap.snd ℝ X Y).comp (adaptedD fieldVec Eplus.toVec W z))
      a b ℓ ρ :=
  restData_of_field fieldVec_Eplus W ha hb hρ hℓ hℓa hℓb hA hD
    (fun z hz => differentiableAt_fieldVec (hreg z hz)) hbu hbs

end Reduced

end CollinearScattering
