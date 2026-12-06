import CollinearScattering.RotationEnclosure

/-!
# The tails of the rotation depend continuously on the end nodes

The rotation of a certified orbit is the sum of the integrals of `Im β₁` over the certified pieces
and of two tails: the integral over the part of the orbit on the local unstable manifold of the
first rest point, and the integral over the part on the local stable manifold of the second
(`RotationEnclosure.lean`). To pass from single orbits to a family (the chain lemma
`chain_values_mod` assumes that the rotation is continuous on the family) one needs these tails
to depend continuously on the orbit. This file proves that they are Lipschitz functions of the
base point:

* `backward_tail_lipschitz`: for two orbits that stay in the ball for all `t ≤ 0` and a Lipschitz
  function `g`, `|∫_{(-∞, 0]} g(z₁) - ∫_{(-∞, 0]} g(z₂)| ≤ K (1 + L) |u₁(0) - u₂(0)| / κ`,
  `κ = a - ℓ - ℓ L`;
* `forward_tail_lipschitz`: the same for `t ≥ 0` with `|s₁(0) - s₂(0)|` and `κ = b - ℓ - ℓ L`.

The integrals over the finite pieces depend continuously on the nodes by the continuous
dependence of solutions on initial values on a compact time interval; the joint continuity of the
orbits of a certified family is proved in `ChainJointContinuity.lean`
(`CertifiedFamily.jointContinuity`).
-/

namespace CollinearScattering

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {gu : X × Y → X} {gs : X × Y → Y} {A : X →L[ℝ] X} {D : Y →L[ℝ] Y} {a b ℓ ρ L : ℝ}

/-- Two orbits that stay in the ball for all earlier times approach each other, backward in
time, at the rate of the unstable manifold theorem, and their difference lies in the cone. -/
theorem backward_orbits_diff
    (h : Perron.Hyp A D (fun z => gu z - A z.1) (fun z => gs z - D z.2) a b ℓ ρ)
    (hL : 0 < L) (hL1 : ℓ < (b - ℓ) * L) (hL2 : ℓ * L < a - ℓ)
    {u₁ u₂ : ℝ → X} {s₁ s₂ : ℝ → Y}
    (o₁ : Cone.BackwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u₁ s₁ 0)
    (o₂ : Cone.BackwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u₂ s₂ 0) :
    ∀ t ≤ 0, ‖(u₁ t, s₁ t) - (u₂ t, s₂ t)‖
      ≤ (1 + L) * ‖u₁ 0 - u₂ 0‖ * Real.exp ((a - ℓ - ℓ * L) * t) := by
  have e₁ : ∀ (u : ℝ → X) (s : ℝ → Y) (t : ℝ),
      A (u t) + (fun z : X × Y => gu z - A z.1) (u t, s t) = gu (u t, s t) := fun u s t => by
    simp
  have e₂ : ∀ (u : ℝ → X) (s : ℝ → Y) (t : ℝ),
      D (s t) + (fun z : X × Y => gs z - D z.2) (u t, s t) = gs (u t, s t) := fun u s t => by
    simp
  have hcc := PassageBVP.curveCone_sub h (I := Iic 0) (u₁ := u₁) (s₁ := s₁) (u₂ := u₂) (s₂ := s₂)
    (fun t ht => by rw [e₁]; exact o₁.du t ht) (fun t ht => by rw [e₂]; exact o₁.ds t ht)
    (fun t ht => o₁.mem t ht)
    (fun t ht => by rw [e₁]; exact o₂.du t ht) (fun t ht => by rw [e₂]; exact o₂.ds t ht)
    (fun t ht => o₂.mem t ht)
  have hbd : ∀ t ≤ 0, ‖s₁ t - s₂ t‖ ≤ 2 * ρ := by
    intro t ht
    have h1 : ‖s₁ t‖ ≤ ρ :=
      le_trans (norm_snd_le (u₁ t, s₁ t)) (mem_closedBall_zero_iff.mp (o₁.mem t ht))
    have h2 : ‖s₂ t‖ ≤ ρ :=
      le_trans (norm_snd_le (u₂ t, s₂ t)) (mem_closedBall_zero_iff.mp (o₂.mem t ht))
    calc ‖s₁ t - s₂ t‖ ≤ ‖s₁ t‖ + ‖s₂ t‖ := norm_sub_le _ _
      _ ≤ 2 * ρ := by linarith
  have hcone : ∀ t ∈ Iic (0 : ℝ), ‖s₁ t - s₂ t‖ ≤ L * ‖u₁ t - u₂ t‖ := fun t ht =>
    (hcc.mono (Iic_subset_Iic.mpr ht)).cone_of_bounded hL h.hℓ h.hℓ hL1 hL2
      (fun τ hτ => hbd τ (le_trans hτ ht))
  intro t ht
  have hg := hcc.u_growth (convex_Iic 0) h.hℓ hcone (mem_Iic.mpr ht) (mem_Iic.mpr le_rfl) ht
  have hu := Cone.le_mul_exp_neg_of_mul_exp_le hg
  have e : -((a - ℓ - ℓ * L) * (0 - t)) = (a - ℓ - ℓ * L) * t := by ring
  rw [e] at hu
  have hE : 0 < Real.exp ((a - ℓ - ℓ * L) * t) := Real.exp_pos _
  have hs := hcone t ht
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · show ‖u₁ t - u₂ t‖ ≤ _
    nlinarith [mul_nonneg hL.le (mul_nonneg (norm_nonneg (u₁ 0 - u₂ 0)) hE.le)]
  · show ‖s₁ t - s₂ t‖ ≤ _
    have h3 : L * ‖u₁ t - u₂ t‖ ≤ L * (‖u₁ 0 - u₂ 0‖ * Real.exp ((a - ℓ - ℓ * L) * t)) :=
      mul_le_mul_of_nonneg_left hu hL.le
    nlinarith [mul_nonneg (norm_nonneg (u₁ 0 - u₂ 0)) hE.le]

/-- **The tail before the first node is a Lipschitz function of the base point.** -/
theorem backward_tail_lipschitz
    (h : Perron.Hyp A D (fun z => gu z - A z.1) (fun z => gs z - D z.2) a b ℓ ρ)
    (hL : 0 < L) (hL1 : ℓ < (b - ℓ) * L) (hL2 : ℓ * L < a - ℓ)
    {u₁ u₂ : ℝ → X} {s₁ s₂ : ℝ → Y}
    (o₁ : Cone.BackwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u₁ s₁ 0)
    (o₂ : Cone.BackwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u₂ s₂ 0)
    {g : X × Y → ℝ} {K : ℝ} (hK : 0 ≤ K) (hg : ∀ z w, |g z - g w| ≤ K * ‖z - w‖)
    (hint₁ : IntegrableOn (fun t => g (u₁ t, s₁ t)) (Iic 0))
    (hint₂ : IntegrableOn (fun t => g (u₂ t, s₂ t)) (Iic 0)) :
    |(∫ t in Iic 0, g (u₁ t, s₁ t)) - ∫ t in Iic 0, g (u₂ t, s₂ t)|
      ≤ K * ((1 + L) * ‖u₁ 0 - u₂ 0‖) / (a - ℓ - ℓ * L) := by
  have hd := backward_orbits_diff h hL hL1 hL2 o₁ o₂
  have hκ : 0 < a - ℓ - ℓ * L := by linarith
  rw [← integral_sub hint₁ hint₂]
  refine Reduced.abs_integral_Iic_le hκ
    (mul_nonneg hK (mul_nonneg (by linarith) (norm_nonneg _))) (hint₁.sub hint₂) (fun t ht => ?_)
  calc |g (u₁ t, s₁ t) - g (u₂ t, s₂ t)| ≤ K * ‖(u₁ t, s₁ t) - (u₂ t, s₂ t)‖ := hg _ _
    _ ≤ K * ((1 + L) * ‖u₁ 0 - u₂ 0‖ * Real.exp ((a - ℓ - ℓ * L) * t)) :=
        mul_le_mul_of_nonneg_left (hd t ht) hK
    _ = K * ((1 + L) * ‖u₁ 0 - u₂ 0‖) * Real.exp ((a - ℓ - ℓ * L) * t) := by ring

/-- Two orbits that stay in the ball for all later times approach each other at the rate of the
stable manifold theorem. -/
theorem forward_orbits_diff
    (h : Perron.Hyp A D (fun z => gu z - A z.1) (fun z => gs z - D z.2) a b ℓ ρ)
    (hL : 0 < L) (hL1 : ℓ < (a - ℓ) * L) (hL2 : ℓ * L < b - ℓ)
    {u₁ u₂ : ℝ → X} {s₁ s₂ : ℝ → Y}
    (o₁ : Cone.ForwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u₁ s₁ 0)
    (o₂ : Cone.ForwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u₂ s₂ 0) :
    ∀ t ≥ 0, ‖(u₁ t, s₁ t) - (u₂ t, s₂ t)‖
      ≤ (1 + L) * ‖s₁ 0 - s₂ 0‖ * Real.exp (-(b - ℓ - ℓ * L) * t) := by
  have e₁ : ∀ (u : ℝ → X) (s : ℝ → Y) (t : ℝ),
      A (u t) + (fun z : X × Y => gu z - A z.1) (u t, s t) = gu (u t, s t) := fun u s t => by
    simp
  have e₂ : ∀ (u : ℝ → X) (s : ℝ → Y) (t : ℝ),
      D (s t) + (fun z : X × Y => gs z - D z.2) (u t, s t) = gs (u t, s t) := fun u s t => by
    simp
  have hcc := PassageBVP.curveCone_sub h (I := Ici 0) (u₁ := u₁) (s₁ := s₁) (u₂ := u₂) (s₂ := s₂)
    (fun t ht => by rw [e₁]; exact o₁.du t ht) (fun t ht => by rw [e₂]; exact o₁.ds t ht)
    (fun t ht => o₁.mem t ht)
    (fun t ht => by rw [e₁]; exact o₂.du t ht) (fun t ht => by rw [e₂]; exact o₂.ds t ht)
    (fun t ht => o₂.mem t ht)
  have hbd : ∀ t ≥ 0, ‖u₁ t - u₂ t‖ ≤ 2 * ρ := by
    intro t ht
    have h1 : ‖u₁ t‖ ≤ ρ :=
      le_trans (norm_fst_le (u₁ t, s₁ t)) (mem_closedBall_zero_iff.mp (o₁.mem t ht))
    have h2 : ‖u₂ t‖ ≤ ρ :=
      le_trans (norm_fst_le (u₂ t, s₂ t)) (mem_closedBall_zero_iff.mp (o₂.mem t ht))
    calc ‖u₁ t - u₂ t‖ ≤ ‖u₁ t‖ + ‖u₂ t‖ := norm_sub_le _ _
      _ ≤ 2 * ρ := by linarith
  have hcone : ∀ t ≥ 0, ‖u₁ t - u₂ t‖ ≤ L * ‖s₁ t - s₂ t‖ := fun t ht =>
    (hcc.mono (Ici_subset_Ici.mpr ht)).cone_of_bounded_forward hL h.hℓ h.hℓ hL1 hL2
      (fun τ hτ => hbd τ (le_trans ht hτ))
  intro t ht
  have hg := hcc.s_decay h.hℓ hcone ht
  have hsd := Cone.le_mul_exp_neg_of_mul_exp_le hg
  have e : -((b - ℓ - ℓ * L) * (t - 0)) = -(b - ℓ - ℓ * L) * t := by ring
  rw [e] at hsd
  have hE : 0 < Real.exp (-(b - ℓ - ℓ * L) * t) := Real.exp_pos _
  have hu := hcone t ht
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · show ‖u₁ t - u₂ t‖ ≤ _
    have h3 : L * ‖s₁ t - s₂ t‖ ≤ L * (‖s₁ 0 - s₂ 0‖ * Real.exp (-(b - ℓ - ℓ * L) * t)) :=
      mul_le_mul_of_nonneg_left hsd hL.le
    nlinarith [mul_nonneg (norm_nonneg (s₁ 0 - s₂ 0)) hE.le]
  · show ‖s₁ t - s₂ t‖ ≤ _
    nlinarith [mul_nonneg hL.le (mul_nonneg (norm_nonneg (s₁ 0 - s₂ 0)) hE.le)]

/-- **The tail after the last node is a Lipschitz function of the base point.** -/
theorem forward_tail_lipschitz
    (h : Perron.Hyp A D (fun z => gu z - A z.1) (fun z => gs z - D z.2) a b ℓ ρ)
    (hL : 0 < L) (hL1 : ℓ < (a - ℓ) * L) (hL2 : ℓ * L < b - ℓ)
    {u₁ u₂ : ℝ → X} {s₁ s₂ : ℝ → Y}
    (o₁ : Cone.ForwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u₁ s₁ 0)
    (o₂ : Cone.ForwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u₂ s₂ 0)
    {g : X × Y → ℝ} {K : ℝ} (hK : 0 ≤ K) (hg : ∀ z w, |g z - g w| ≤ K * ‖z - w‖)
    (hint₁ : IntegrableOn (fun t => g (u₁ t, s₁ t)) (Ioi 0))
    (hint₂ : IntegrableOn (fun t => g (u₂ t, s₂ t)) (Ioi 0)) :
    |(∫ t in Ioi 0, g (u₁ t, s₁ t)) - ∫ t in Ioi 0, g (u₂ t, s₂ t)|
      ≤ K * ((1 + L) * ‖s₁ 0 - s₂ 0‖) / (b - ℓ - ℓ * L) := by
  have hd := forward_orbits_diff h hL hL1 hL2 o₁ o₂
  have hκ : 0 < b - ℓ - ℓ * L := by linarith
  rw [← integral_sub hint₁ hint₂]
  refine Reduced.abs_integral_Ioi_le hκ
    (mul_nonneg hK (mul_nonneg (by linarith) (norm_nonneg _))) (hint₁.sub hint₂) (fun t ht => ?_)
  rw [sub_zero]
  calc |g (u₁ t, s₁ t) - g (u₂ t, s₂ t)| ≤ K * ‖(u₁ t, s₁ t) - (u₂ t, s₂ t)‖ := hg _ _
    _ ≤ K * ((1 + L) * ‖s₁ 0 - s₂ 0‖ * Real.exp (-(b - ℓ - ℓ * L) * t)) :=
        mul_le_mul_of_nonneg_left (hd t ht) hK
    _ = K * ((1 + L) * ‖s₁ 0 - s₂ 0‖) * Real.exp (-(b - ℓ - ℓ * L) * t) := by ring

end CollinearScattering
