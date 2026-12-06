import CollinearScattering.StableManifold

/-!
# What a computation has to certify for the manifold theorems

`Perron.Hyp` asks for Lipschitz bounds on the nonlinear remainders. A program does not bound
remainders directly; it bounds derivatives on a box. This file proves that derivative bounds are
enough (`Perron.Hyp.of_fderiv`), so that the hypotheses of the two manifold theorems become:

* a reference linear part: `A` on the unstable coordinates with `⟪x, A x⟫ ≥ a |x|²` and `D` on the
  stable coordinates with `⟪y, D y⟫ ≤ -b |y|²` (in the application, the diagonal blocks of the
  Jacobian at the rest point in approximate eigen-coordinates);
* on the closed ball of radius `ρ`, the derivative of each component of the field differs from
  that reference by at most `ℓ` in operator norm, with `ℓ < min a b`;
* the field vanishes at the centre.

All three are finite interval computations with the Jacobian of the field over the box.
`exists_unstable_manifold_of_fderiv` and `exists_stable_manifold_of_fderiv` are the two manifold
theorems under these hypotheses, stated for the field itself.
-/

namespace CollinearScattering.Perron

open Set

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

open scoped RealInnerProductSpace

/-- **Derivative bounds give the hypotheses of the manifold theorems.** -/
theorem Hyp.of_fderiv {gu : X × Y → X} {gs : X × Y → Y} {A : X →L[ℝ] X} {D : Y →L[ℝ] Y}
    {a b ℓ ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : 0 ≤ ρ) (hℓ : 0 ≤ ℓ) (hℓa : ℓ < a)
    (hℓb : ℓ < b) (hA : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) (hD : ∀ y, ⟪y, D y⟫ ≤ -b * ‖y‖ ^ 2)
    {Du : X × Y → (X × Y →L[ℝ] X)} {Ds : X × Y → (X × Y →L[ℝ] Y)}
    (hgu : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, HasFDerivAt gu (Du z) z)
    (hgs : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, HasFDerivAt gs (Ds z) z)
    (hbu : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ,
      ‖Du z - A.comp (ContinuousLinearMap.fst ℝ X Y)‖ ≤ ℓ)
    (hbs : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ,
      ‖Ds z - D.comp (ContinuousLinearMap.snd ℝ X Y)‖ ≤ ℓ)
    (h0u : gu 0 = 0) (h0s : gs 0 = 0) :
    Hyp A D (fun z => gu z - A z.1) (fun z => gs z - D z.2) a b ℓ ρ where
  ha := ha
  hb := hb
  hρ := hρ
  hℓ := hℓ
  hℓa := hℓa
  hℓb := hℓb
  hA := hA
  hD := hD
  hNu := fun z hz w hw => by
    have hd : ∀ x ∈ Metric.closedBall (0 : X × Y) ρ,
        HasFDerivWithinAt (fun z : X × Y => gu z - A z.1)
          (Du x - A.comp (ContinuousLinearMap.fst ℝ X Y)) (Metric.closedBall (0 : X × Y) ρ) x := by
      intro x hx
      have h1 : HasFDerivAt (fun z : X × Y => A z.1) (A.comp (ContinuousLinearMap.fst ℝ X Y)) x :=
        (A.comp (ContinuousLinearMap.fst ℝ X Y)).hasFDerivAt
      exact ((hgu x hx).sub h1).hasFDerivWithinAt
    exact (convex_closedBall (0 : X × Y) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hbu hw hz
  hNs := fun z hz w hw => by
    have hd : ∀ x ∈ Metric.closedBall (0 : X × Y) ρ,
        HasFDerivWithinAt (fun z : X × Y => gs z - D z.2)
          (Ds x - D.comp (ContinuousLinearMap.snd ℝ X Y)) (Metric.closedBall (0 : X × Y) ρ) x := by
      intro x hx
      have h1 : HasFDerivAt (fun z : X × Y => D z.2) (D.comp (ContinuousLinearMap.snd ℝ X Y)) x :=
        (D.comp (ContinuousLinearMap.snd ℝ X Y)).hasFDerivAt
      exact ((hgs x hx).sub h1).hasFDerivWithinAt
    exact (convex_closedBall (0 : X × Y) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hbs hw hz
  hNu0 := by
    show gu 0 - A (0 : X × Y).1 = 0
    rw [h0u, Prod.fst_zero, map_zero, sub_zero]
  hNs0 := by
    show gs 0 - D (0 : X × Y).2 = 0
    rw [h0s, Prod.snd_zero, map_zero, sub_zero]

/-- The field is its reference linear part plus the remainder. -/
lemma field_eq_u (gu : X × Y → X) (A : X →L[ℝ] X) :
    (fun z : X × Y => A z.1 + (gu z - A z.1)) = gu := by
  funext z; abel

lemma field_eq_s (gs : X × Y → Y) (D : Y →L[ℝ] Y) :
    (fun z : X × Y => D z.2 + (gs z - D z.2)) = gs := by
  funext z; abel

/-- **The local unstable manifold from derivative bounds**, stated for the field itself. -/
theorem exists_unstable_manifold_of_fderiv {gu : X × Y → X} {gs : X × Y → Y}
    {A : X →L[ℝ] X} {D : Y →L[ℝ] Y} {a b ℓ ρ : ℝ}
    (h : Hyp A D (fun z => gu z - A z.1) (fun z => gs z - D z.2) a b ℓ ρ) {L : ℝ} (hL : 0 < L)
    (hL1 : ℓ < (b - ℓ) * L) (hL2 : ℓ * L < a - ℓ) :
    ∃ Φ : X → Y,
      (∀ u₀ : X, ‖u₀‖ + ℓ * ρ / a ≤ ρ → ∃ (u : ℝ → X) (s : ℝ → Y),
        Cone.BackwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u s 0 ∧ u 0 = u₀ ∧
          s 0 = Φ u₀) ∧
      (∀ (u : ℝ → X) (s : ℝ → Y),
        Cone.BackwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u s 0 →
        ‖u 0‖ + ℓ * ρ / a ≤ ρ →
        s 0 = Φ (u 0) ∧ (∀ t ≤ 0, ‖s t‖ ≤ L * ‖u t‖) ∧
          ∀ t ≤ 0, ‖u t‖ ≤ ‖u 0‖ * Real.exp ((a - ℓ - ℓ * L) * (t - 0))) ∧
      (∀ u₀ u₁ : X, ‖u₀‖ + ℓ * ρ / a ≤ ρ → ‖u₁‖ + ℓ * ρ / a ≤ ρ →
        ‖Φ u₀ - Φ u₁‖ ≤ L * ‖u₀ - u₁‖) ∧
      Φ 0 = 0 := by
  have := exists_unstable_manifold h hL hL1 hL2
  rwa [field_eq_u gu A, field_eq_s gs D] at this

/-- **The local stable manifold from derivative bounds**, stated for the field itself. -/
theorem exists_stable_manifold_of_fderiv {gu : X × Y → X} {gs : X × Y → Y}
    {A : X →L[ℝ] X} {D : Y →L[ℝ] Y} {a b ℓ ρ : ℝ}
    (h : Hyp A D (fun z => gu z - A z.1) (fun z => gs z - D z.2) a b ℓ ρ) {L : ℝ} (hL : 0 < L)
    (hL1 : ℓ < (a - ℓ) * L) (hL2 : ℓ * L < b - ℓ) :
    ∃ Ψ : Y → X,
      (∀ s₀ : Y, ‖s₀‖ + ℓ * ρ / b ≤ ρ → ∃ (u : ℝ → X) (s : ℝ → Y),
        Cone.ForwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u s 0 ∧ s 0 = s₀ ∧
          u 0 = Ψ s₀) ∧
      (∀ (u : ℝ → X) (s : ℝ → Y),
        Cone.ForwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u s 0 →
        ‖s 0‖ + ℓ * ρ / b ≤ ρ →
        u 0 = Ψ (s 0) ∧ (∀ t ≥ 0, ‖u t‖ ≤ L * ‖s t‖) ∧
          ∀ t ≥ 0, ‖s t‖ ≤ ‖s 0‖ * Real.exp (-(b - ℓ - ℓ * L) * t)) ∧
      (∀ s₀ s₁ : Y, ‖s₀‖ + ℓ * ρ / b ≤ ρ → ‖s₁‖ + ℓ * ρ / b ≤ ρ →
        ‖Ψ s₀ - Ψ s₁‖ ≤ L * ‖s₀ - s₁‖) ∧
      Ψ 0 = 0 := by
  have := exists_stable_manifold h hL hL1 hL2
  rwa [field_eq_u gu A, field_eq_s gs D] at this

end CollinearScattering.Perron
