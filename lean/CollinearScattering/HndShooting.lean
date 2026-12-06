import CollinearScattering.FinalCertificate

/-!
# Finite shooting equations for transversality

The numerical proof uses a finite system in the nodal variations. The endpoint equations use
arbitrary rows dominated by the certified cone slopes.
-/

namespace CollinearScattering.HndShooting

open Reduced
open scoped BigOperators

local notation "V" => (Fin 6 → ℝ)

/-- Each component of an output in a Euclidean cone is a row with bounded entries. -/
theorem cone_row {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) {s L : ℝ}
    (hL : 0 ≤ L) (h : |s| ≤ L * ‖u‖) :
    ∃ a : Fin n → ℝ, (∀ k, |a k| ≤ L) ∧ s = ∑ k, a k * u k := by
  by_cases hu : u = 0
  · have hs : s = 0 := abs_eq_zero.mp (le_antisymm (by simpa [hu] using h) (abs_nonneg _))
    exact ⟨0, fun k => by simpa using hL, by simp [hs]⟩
  · have hp := norm_pos_iff.mpr hu
    refine ⟨fun k => s * u k / ‖u‖ ^ 2, fun k => ?_, ?_⟩
    · have hk : |u k| ≤ ‖u‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u k
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖u‖), div_le_iff₀ (pow_pos hp 2)]
      calc
        |s| * |u k| ≤ (L * ‖u‖) * ‖u‖ :=
          mul_le_mul h hk (abs_nonneg _) (mul_nonneg hL (norm_nonneg _))
        _ = L * ‖u‖ ^ 2 := by ring
    · simp_rw [div_mul_eq_mul_div, mul_assoc s, ← pow_two]
      rw [← Finset.sum_div, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
      exact (mul_div_cancel_right₀ s (pow_ne_zero _ hp.ne')).symm

/-- The verifier's homogeneous rows at a fixed family parameter. The transition and energy
operators are expressed in the node charts. -/
structure Rows {N : ℕ} (M : Fin N → V →ₗ[ℝ] V) (dG : Fin (N + 1) → V →L[ℝ] ℝ)
    (drop : Fin (N + 1) → Fin 6) (mid : Fin (N + 1)) (phase family : V →ₗ[ℝ] ℝ)
    (a : Fin 2 → Fin 3 → ℝ) (b : Fin 4 → ℝ) (X : Fin (N + 1) → V) : Prop where
  transit : ∀ i c, c ≠ drop i.succ → M i (X i.castSucc) c = X i.succ c
  energy : ∀ j, dG j (X j) = 0
  left : ∀ c : Fin 2, (RadiusLminus.frame (X 0)).2 (Fin.castSucc c)
    = ∑ k, a c k * (RadiusLminus.frame (X 0)).1 k
  right : (RadiusEplus.frame (X (Fin.last N))).1 0
    = ∑ j, b j * (RadiusEplus.frame (X (Fin.last N))).2 j
  phase_zero : phase (X mid) = 0
  family_zero : family (X mid) = 0

/-- The finite claim checked by the nonsingularity part of `krawczyk_fam`, with rows from
`assemble` and `assemble_sig`. Its numerical use requires those routines to enclose the
exact transition, energy and phase rows and every endpoint row in the stated entry bounds. -/
def Shoot {N : ℕ} (M : Fin N → V →ₗ[ℝ] V) (dG : Fin (N + 1) → V →L[ℝ] ℝ)
    (drop : Fin (N + 1) → Fin 6) (mid : Fin (N + 1)) (phase family : V →ₗ[ℝ] ℝ)
    (L₁ L₂ : ℝ) : Prop :=
  ∀ (a : Fin 2 → Fin 3 → ℝ) (b : Fin 4 → ℝ), (∀ c k, |a c k| ≤ L₁) →
    (∀ j, |b j| ≤ L₂) → ∀ X, Rows M dG drop mid phase family a b X → X = 0

/-- Full transport and the endpoint cones imply the finite homogeneous shooting system. -/
theorem zero_of_transport {N : ℕ} {M : Fin N → V →ₗ[ℝ] V}
    {dG : Fin (N + 1) → V →L[ℝ] ℝ} {drop : Fin (N + 1) → Fin 6}
    {mid : Fin (N + 1)} {phase family : V →ₗ[ℝ] ℝ} {L₁ L₂ : ℝ}
    (hshoot : Shoot M dG drop mid phase family L₁ L₂) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (X : Fin (N + 1) → V)
    (hM : ∀ i, M i (X i.castSucc) = X i.succ) (hG : ∀ j, dG j (X j) = 0)
    (hL : ‖(RadiusLminus.frame (X 0)).2‖ ≤ L₁ * ‖(RadiusLminus.frame (X 0)).1‖)
    (hE : ‖(RadiusEplus.frame (X (Fin.last N))).1‖ ≤
      L₂ * ‖(RadiusEplus.frame (X (Fin.last N))).2‖)
    (hp : phase (X mid) = 0) (hf : family (X mid) = 0) : X = 0 := by
  have hl (c : Fin 2) : |(RadiusLminus.frame (X 0)).2 c.castSucc| ≤
      L₁ * ‖(RadiusLminus.frame (X 0)).1‖ := by
    exact (show |(RadiusLminus.frame (X 0)).2 c.castSucc| ≤ ‖(RadiusLminus.frame (X 0)).2‖ by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (RadiusLminus.frame (X 0)).2 c.castSucc).trans hL
  have he : |(RadiusEplus.frame (X (Fin.last N))).1 0| ≤
      L₂ * ‖(RadiusEplus.frame (X (Fin.last N))).2‖ := by
    exact (show |(RadiusEplus.frame (X (Fin.last N))).1 0| ≤ ‖(RadiusEplus.frame (X (Fin.last N))).1‖ by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (RadiusEplus.frame (X (Fin.last N))).1 0).trans hE
  choose a ha using fun c => cone_row _ hL₁ (hl c)
  obtain ⟨b, hb, hbr⟩ := cone_row _ hL₂ he
  exact hshoot a b (fun c => (ha c).1) hb X
    ⟨fun i c _ => congrFun (hM i) c, hG, fun c => (ha c).2, hbr, hp, hf⟩

/-- Evaluate the time corrected variation in each node chart. The step functional is zero for
a red segment and is the derivative of the clock integral for a regularized segment. -/
def correction (pull : ℕ → V →ₗ[ℝ] V) (velocity : ℕ → V)
    (step : ℕ → V →ₗ[ℝ] ℝ) (w : ℕ → V) : ℕ → ℝ
  | 0 => 0
  | i + 1 => correction pull velocity step w i +
      step i (pull i (w i + correction pull velocity step w i • velocity i))

theorem correction_add (pull : ℕ → V →ₗ[ℝ] V) (velocity : ℕ → V)
    (step : ℕ → V →ₗ[ℝ] ℝ) (u v : ℕ → V) (i : ℕ) :
    correction pull velocity step (u + v) i =
      correction pull velocity step u i + correction pull velocity step v i := by
  induction i with
  | zero => simp [correction]
  | succ i ih =>
    simp only [correction, ih, Pi.add_apply, add_smul]
    rw [show u i + v i +
        (correction pull velocity step u i • velocity i +
          correction pull velocity step v i • velocity i) =
        (u i + correction pull velocity step u i • velocity i) +
          (v i + correction pull velocity step v i • velocity i) by abel]
    simp only [map_add]
    ring

theorem correction_smul (pull : ℕ → V →ₗ[ℝ] V) (velocity : ℕ → V)
    (step : ℕ → V →ₗ[ℝ] ℝ) (r : ℝ) (u : ℕ → V) (i : ℕ) :
    correction pull velocity step (r • u) i =
      r * correction pull velocity step u i := by
  induction i with
  | zero => simp [correction]
  | succ i ih =>
    simp only [correction, ih, Pi.smul_apply, mul_smul, ← smul_add, map_smul, smul_eq_mul]
    ring

/-- Linear evaluation in a node chart, including the accumulated clock correction. -/
def nodalMap (pull : ℕ → V →ₗ[ℝ] V) (velocity : ℕ → V)
    (step : ℕ → V →ₗ[ℝ] ℝ) (times : ℕ → ℝ) (i : ℕ) : (ℝ → V) →ₗ[ℝ] V where
  toFun w := pull i (w (times i) +
    correction pull velocity step (fun j => w (times j)) i • velocity i)
  map_add' u v := by
    change pull i ((u (times i) + v (times i)) +
      correction pull velocity step ((fun j => u (times j)) + fun j => v (times j)) i •
        velocity i) = _
    rw [correction_add, add_smul, add_add_add_comm, map_add]
  map_smul' r u := by
    change pull i (r • u (times i) +
      correction pull velocity step (r • fun j => u (times j)) i • velocity i) = _
    rw [correction_smul, mul_smul, ← smul_add, map_smul]
    rfl

end CollinearScattering.HndShooting
