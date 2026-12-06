import CollinearScattering.RestPoints
import CollinearScattering.Spiral

/-!
# Quantitative bounds for the equal-mass rest-point certificates

Collision denominators are bounded throughout a slab in the actual shape chart.
The Euler bending block is conjugated explicitly to a scalar contraction plus
a skew matrix. The last lemmas convert diagonal and off-diagonal block estimates
into the operator norm with the product maximum norm used by `RestData`.
-/

noncomputable section

namespace CollinearScattering.Reduced.RestMargins

open CollinearScattering.Reduced
open scoped RealInnerProductSpace

/-- Both physical denominators exceed 1/16 throughout the slab, irrespective of
the other shape coordinate and of the velocities. Both rest points have x = 0. -/
theorem denominator_margin (s : State) (hx : |s.x| ≤ 1 / 4) :
    1 / 16 < s.P ∧ 1 / 16 < s.M := by
  have ha : a0 < 3 / 2 := by nlinarith [a0_sq, a0_pos]
  have hb : 2 / 3 < b0 := by nlinarith [b0_sq, b0_pos]
  have hm : |a0 * s.x| ≤ 3 / 8 := by
    rw [abs_mul, abs_of_pos a0_pos]
    calc a0 * |s.x| ≤ (3 / 2) * (1 / 4) := mul_le_mul ha.le hx (abs_nonneg _) (by norm_num)
         _ = _ := by norm_num
  obtain ⟨h₁, h₂⟩ := abs_le.mp hm
  have h₃ : 1 / 4 < a0 * s.x + b0 := by linarith
  have h₄ : a0 * s.x - b0 < -(1 / 4 : ℝ) := by linarith
  constructor
  · unfold State.P
    nlinarith [sq_nonneg (a0 * s.x + b0 - 1/4), sq_nonneg (a0 * s.y)]
  · unfold State.M
    nlinarith [sq_nonneg (a0 * s.x - b0 + 1/4), sq_nonneg (a0 * s.y)]

theorem regular_of_slab (s : State) (hx : |s.x| ≤ 1 / 4) : s.Regular := by
  obtain ⟨hp, hm⟩ := denominator_margin s hx
  exact ⟨lt_trans (by norm_num) hp, lt_trans (by norm_num) hm⟩

/-- Pull the physical collision-free slab back to an adapted ball. -/
theorem regular_on_adapted_ball {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : State) (hp : p.x = 0) (W : (Fin 6 → ℝ) ≃L[ℝ] X)
    {ρ : ℝ} (hW : ‖(W.symm : X →L[ℝ] (Fin 6 → ℝ))‖ * ρ ≤ 1/4) :
    ∀ z ∈ Metric.closedBall (0 : X) ρ, (State.ofVec (p.toVec + W.symm z)).Regular := by
  intro z hz
  apply regular_of_slab
  have hz' : ‖z‖ ≤ ρ := by simpa using hz
  change |p.x + W.symm z 0| ≤ 1/4
  rw [hp, zero_add, ← Real.norm_eq_abs]
  calc ‖W.symm z 0‖ ≤ ‖W.symm z‖ := norm_le_pi_norm _ _
       _ ≤ ‖(W.symm : X →L[ℝ] (Fin 6 → ℝ))‖ * ‖z‖ := W.symm.toContinuousLinearMap.le_opNorm z
       _ ≤ _ := (mul_le_mul_of_nonneg_left hz' (norm_nonneg _)).trans hW

/-- The frequency obtained from the bending Jacobian in `Spiral.lean`. -/
def omega : ℝ := Real.sqrt (51 * Real.sqrt 2 / 16)

theorem omega_pos : 0 < omega := by unfold omega; positivity

theorem omega_sq : omega ^ 2 = 51 * Real.sqrt 2 / 16 := Real.sq_sqrt (by positivity)

/-- Under (y,d) ↦ (y,(d-3v_E y/4)/ω), the Euler bending system acts by
(-v_E/4)y + ωz and -ωy + (-v_E/4)z. -/
theorem euler_bending_frame (y d : ℝ) :
    let z := (d - 3 * vE * y / 4) / omega
    let dy := -vE * y + d
    let dd := -(6 * Real.sqrt 2) * y + vE / 2 * d
    dy = -vE / 4 * y + omega * z ∧
      (dd - 3 * vE * dy / 4) / omega = -omega * y - vE / 4 * z := by
  dsimp
  constructor
  · field_simp [omega_pos.ne']; ring
  · have h : omega ^ 2 = 6 * Real.sqrt 2 - 9 * vE ^ 2 / 16 := by
      linarith [omega_sq, vE_sq]
    calc
      _ = (-omega ^ 2 * y - vE / 4 * (d - 3 * vE * y / 4)) / omega := by rw [h]; ring
      _ = _ := by field_simp [omega_pos.ne']

/-- Exact quadratic form of the reference slow block in this frame. -/
theorem euler_bending_form (y z : ℝ) :
    y * (-vE / 4 * y + omega * z) + z * (-omega * y - vE / 4 * z) =
      -(vE / 4) * (y ^ 2 + z ^ 2) := by ring

theorem vE_bounds : 5/2 < vE ∧ vE < 11/4 := by
  have hr := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hs := Real.sqrt_nonneg (2:ℝ)
  have hl : (5/4:ℝ) < Real.sqrt 2 := by nlinarith
  have hu : Real.sqrt 2 < (3/2:ℝ) := by nlinarith
  constructor <;> nlinarith [vE_sq, vE_pos]

/-- The two scalar slow-cone hypotheses of `admissible_of_certificate`,
for σ=1 and any certified remainder up to 1/100 in the equal-mass frame. -/
theorem slow_gap {ℓ L : ℝ} (hℓ : ℓ ≤ 1/100) (hL : L ≤ 1) :
    ℓ * max 1 L * (1 + (1 : ℝ) ^ 2) ≤
      (vE / 2 - vE / 4 - 2 * (ℓ * max 1 L)) * 1 ∧
      vE / 4 + ℓ * max 1 L * (1 + 1) < 1 := by
  rw [max_eq_left hL]
  obtain ⟨hl, hu⟩ := vE_bounds
  constructor <;> nlinarith


/-- Convert separate diagonal and off-diagonal enclosures into the operator
norm required by RestData. The norm on X × Y is the maximum of its block norms. -/
theorem row_remainder_le {X Y V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : X × Y →L[ℝ] V) (A : X →L[ℝ] V)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hd : ∀ x, ‖B (x, 0) - A x‖ ≤ δ * ‖x‖)
    (ho : ∀ y, ‖B (0, y)‖ ≤ ε * ‖y‖) :
    ‖B - A.comp (ContinuousLinearMap.fst ℝ X Y)‖ ≤ δ + ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hδ hε)
  rintro ⟨x,y⟩
  have e : B (x,y) = B (x,0) + B (0,y) := by
    rw [← B.map_add]; simp
  change ‖B (x, y) - A x‖ ≤ _
  rw [e, add_sub_right_comm]
  calc ‖B (x, 0) - A x + B (0, y)‖ ≤ ‖B (x, 0) - A x‖ + ‖B (0, y)‖ := norm_add_le _ _
       _ ≤ δ * ‖x‖ + ε * ‖y‖ := add_le_add (hd x) (ho y)
       _ ≤ (δ + ε) * ‖(x,y)‖ := by
         rw [add_mul]
         exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le (x, y)) hδ)
           (mul_le_mul_of_nonneg_left (norm_snd_le (x, y)) hε)

theorem row_remainder_le_snd {X Y V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : X × Y →L[ℝ] V) (D : Y →L[ℝ] V)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hd : ∀ y, ‖B (0, y) - D y‖ ≤ δ * ‖y‖)
    (ho : ∀ x, ‖B (x, 0)‖ ≤ ε * ‖x‖) :
    ‖B - D.comp (ContinuousLinearMap.snd ℝ X Y)‖ ≤ δ + ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hδ hε)
  rintro ⟨x,y⟩
  have e : B (x,y) = B (0,y) + B (x,0) := by
    rw [← B.map_add]; simp
  change ‖B (x, y) - D y‖ ≤ _
  rw [e, add_sub_right_comm]
  calc ‖B (0, y) - D y + B (x, 0)‖ ≤ ‖B (0, y) - D y‖ + ‖B (x, 0)‖ := norm_add_le _ _
       _ ≤ δ * ‖y‖ + ε * ‖x‖ := add_le_add (hd y) (ho x)
       _ ≤ (δ + ε) * ‖(x,y)‖ := by
         rw [add_mul]
         exact add_le_add (mul_le_mul_of_nonneg_left (norm_snd_le (x, y)) hδ)
           (mul_le_mul_of_nonneg_left (norm_fst_le (x, y)) hε)


end CollinearScattering.Reduced.RestMargins
