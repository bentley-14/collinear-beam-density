import CollinearScattering.CollisionReduced
import CollinearScattering.EulerRestData

/-!
# The sign of an ordered pair of collinear states in the adapted coordinates at `E⁺`

Two collinear states of three unit masses, given by gaps `(g₀, g₁)` and gap velocities
`(v₀, v₁)`, are ordered if `g₀ ≤ k₀`, `k₁ ≤ g₁`, `w₀ ≤ v₀`, `v₁ ≤ w₁` (the order kept by
`gap_comparison`). If both reduced states are within `coneRadius = 1/16` of the Euler ejection
point, their difference `D` lies in a cone around the positive stable direction of the
collinear block:

  `0 ≤ sk D`,  `|D 2| ≤ coneK * sk D`,  `|uP D| ≤ coneK * sk D`.

Consequently the second state is on the positive side of every graph (stable coordinates as a
function of the unstable ones) with small Lipschitz constant through the first state, and the
mirror statement holds for the opposite order.

The proof is by finite differences, without derivatives. With `x = κ ρ / σ`, `a = q σ'`,
`c = κ q ρ'`, `8 q ^ 4 = σ ^ 2 (1 + x ^ 2) ^ 3`:
* `(x₂ - x₁) σ₂ = κ Δρ - x₁ Δσ ≥ (κ - 1/16) Δρ` (`core_x`);
* `|q₁ - q₂| ≤ 11 (x₂ - x₁) q₂` (`core_q`);
* `κ |q₁ a₂ - q₂ a₁| ≤ q₂ c₁ - q₁ c₂` is the order of the velocities (`core_v`).
-/

namespace CollinearScattering.CollinearSign

open CollinearScattering.Reduced CollinearScattering.Reduced.EulerFrame
open CollinearScattering.CollisionAsymptotics

noncomputable section

/-! ## Real algebra -/

lemma core_x {κ σ₁ σ₂ ρ₁ ρ₂ x₁ x₂ : ℝ} (hκ : 1 / 2 ≤ κ)
    (hx₁ : x₁ * σ₁ = κ * ρ₁) (hx₂ : x₂ * σ₂ = κ * ρ₂) (bx₁ : |x₁| ≤ 1 / 16)
    (hσ : |σ₂ - σ₁| ≤ ρ₂ - ρ₁) :
    ρ₂ - ρ₁ ≤ 4 * ((x₂ - x₁) * σ₂) := by
  have e : (x₂ - x₁) * σ₂ = κ * (ρ₂ - ρ₁) - x₁ * (σ₂ - σ₁) := by linear_combination hx₂ - hx₁
  have h1 : x₁ * (σ₂ - σ₁) ≤ 1 / 16 * (ρ₂ - ρ₁) := by
    calc x₁ * (σ₂ - σ₁) ≤ |x₁ * (σ₂ - σ₁)| := le_abs_self _
      _ = |x₁| * |σ₂ - σ₁| := abs_mul _ _
      _ ≤ 1 / 16 * (ρ₂ - ρ₁) := mul_le_mul bx₁ hσ (abs_nonneg _) (by norm_num)
  have h0 : 0 ≤ ρ₂ - ρ₁ := (abs_nonneg _).trans hσ
  have h2 := mul_le_mul_of_nonneg_right hκ h0
  linarith

lemma core_q {σ₁ σ₂ x₁ x₂ q₁ q₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hq₁ : 0 < q₁)
    (hq₂ : 0 < q₂)
    (hq₁4 : 8 * q₁ ^ 4 = σ₁ ^ 2 * (1 + x₁ ^ 2) ^ 3)
    (hq₂4 : 8 * q₂ ^ 4 = σ₂ ^ 2 * (1 + x₂ ^ 2) ^ 3)
    (bx₁ : |x₁| ≤ 1 / 16) (bx₂ : |x₂| ≤ 1 / 16) (hd : 0 ≤ x₂ - x₁)
    (hσ : |σ₂ - σ₁| ≤ 4 * ((x₂ - x₁) * σ₂)) :
    |q₁ - q₂| ≤ 11 * (x₂ - x₁) * q₂ := by
  obtain ⟨l₁, u₁⟩ := abs_le.mp bx₁
  obtain ⟨l₂, u₂⟩ := abs_le.mp bx₂
  have hx1 : x₁ ^ 2 ≤ 1 / 256 := by nlinarith
  have hx2 : x₂ ^ 2 ≤ 1 / 256 := by nlinarith
  obtain ⟨P₁, hP₁⟩ : ∃ P, P = 1 + x₁ ^ 2 := ⟨_, rfl⟩
  obtain ⟨P₂, hP₂⟩ : ∃ P, P = 1 + x₂ ^ 2 := ⟨_, rfl⟩
  have ePd : P₁ - P₂ = -((x₂ - x₁) * (x₁ + x₂)) := by rw [hP₁, hP₂]; ring
  obtain ⟨d, hdd⟩ : ∃ d, d = x₂ - x₁ := ⟨_, rfl⟩
  rw [← hdd] at hd hσ ePd ⊢
  rw [← hP₁] at hq₁4
  rw [← hP₂] at hq₂4
  have d8 : d ≤ 1 / 8 := by linarith
  have P1l : 1 ≤ P₁ := by linarith [sq_nonneg x₁]
  have P1u : P₁ ≤ 257 / 256 := by linarith
  have P2l : 1 ≤ P₂ := by linarith [sq_nonneg x₂]
  have P2u : P₂ ≤ 257 / 256 := by linarith
  have hPd : |P₁ - P₂| ≤ d / 8 := by
    rw [ePd, abs_neg, abs_mul, abs_of_nonneg hd]
    have : |x₁ + x₂| ≤ 1 / 8 := by rw [abs_le]; constructor <;> linarith
    have := mul_le_mul_of_nonneg_left this hd
    linarith
  have hF0 : 0 ≤ P₁ ^ 2 + P₁ * P₂ + P₂ ^ 2 := by positivity
  have hF4 : P₁ ^ 2 + P₁ * P₂ + P₂ ^ 2 ≤ 4 := by nlinarith
  have hw : |P₁ ^ 3 - P₂ ^ 3| ≤ d / 2 := by
    have e : P₁ ^ 3 - P₂ ^ 3 = (P₁ - P₂) * (P₁ ^ 2 + P₁ * P₂ + P₂ ^ 2) := by ring
    rw [e, abs_mul, abs_of_nonneg hF0]
    have := mul_le_mul hPd hF4 hF0 (by linarith)
    linarith
  have hp0 : 0 ≤ P₁ ^ 3 := by positivity
  have hp1 : P₁ ^ 3 ≤ 41 / 40 := by
    have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ P₁) P1u 3
    norm_num at this ⊢
    linarith
  have hp2 : 1 ≤ P₂ ^ 3 := one_le_pow₀ P2l
  obtain ⟨ls, us⟩ := abs_le.mp hσ
  have hdσ : d * σ₂ ≤ 1 / 8 * σ₂ := mul_le_mul_of_nonneg_right d8 hσ₂.le
  have hdσ0 : 0 ≤ d * σ₂ := mul_nonneg hd hσ₂.le
  have hσ1 : σ₁ + σ₂ ≤ 5 / 2 * σ₂ := by linarith
  have hT : 0 ≤ σ₂ ^ 2 := sq_nonneg _
  have hu : |σ₁ ^ 2 - σ₂ ^ 2| ≤ 10 * d * σ₂ ^ 2 := by
    have e : σ₁ ^ 2 - σ₂ ^ 2 = -((σ₂ - σ₁) * (σ₁ + σ₂)) := by ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ σ₁ + σ₂)]
    have := mul_le_mul hσ hσ1 (by linarith) (by linarith)
    calc |σ₂ - σ₁| * (σ₁ + σ₂) ≤ 4 * (d * σ₂) * (5 / 2 * σ₂) := this
      _ = 10 * d * σ₂ ^ 2 := by ring
  have hdT : 0 ≤ d * σ₂ ^ 2 := mul_nonneg hd hT
  have hmain : |8 * q₁ ^ 4 - 8 * q₂ ^ 4| ≤ 11 * d * σ₂ ^ 2 := by
    have e : 8 * q₁ ^ 4 - 8 * q₂ ^ 4
        = (σ₁ ^ 2 - σ₂ ^ 2) * P₁ ^ 3 + σ₂ ^ 2 * (P₁ ^ 3 - P₂ ^ 3) := by
      rw [hq₁4, hq₂4]; ring
    rw [e]
    have t1 : |(σ₁ ^ 2 - σ₂ ^ 2) * P₁ ^ 3| ≤ 10 * d * σ₂ ^ 2 * (41 / 40) := by
      rw [abs_mul, abs_of_nonneg hp0]
      exact mul_le_mul hu hp1 hp0 (by linarith)
    have t2 : |σ₂ ^ 2 * (P₁ ^ 3 - P₂ ^ 3)| ≤ σ₂ ^ 2 * (d / 2) := by
      rw [abs_mul, abs_of_nonneg hT]
      exact mul_le_mul_of_nonneg_left hw hT
    have := abs_add_le ((σ₁ ^ 2 - σ₂ ^ 2) * P₁ ^ 3) (σ₂ ^ 2 * (P₁ ^ 3 - P₂ ^ 3))
    linarith
  have hT8 : σ₂ ^ 2 ≤ 8 * q₂ ^ 4 := by
    rw [hq₂4]
    have := mul_le_mul_of_nonneg_left hp2 hT
    linarith
  have h4 : |q₁ ^ 4 - q₂ ^ 4| ≤ 11 * d * q₂ ^ 4 := by
    have e : 8 * q₁ ^ 4 - 8 * q₂ ^ 4 = 8 * (q₁ ^ 4 - q₂ ^ 4) := by ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at hmain
    have := mul_le_mul_of_nonneg_left hT8 hd
    linarith
  have hG : q₂ ^ 3 ≤ q₁ ^ 3 + q₁ ^ 2 * q₂ + q₁ * q₂ ^ 2 + q₂ ^ 3 := by
    have : 0 ≤ q₁ ^ 3 + q₁ ^ 2 * q₂ + q₁ * q₂ ^ 2 := by positivity
    linarith
  have hq3 : 0 < q₂ ^ 3 := by positivity
  have h5 : |q₁ - q₂| * q₂ ^ 3 ≤ 11 * d * q₂ * q₂ ^ 3 := by
    have e : q₁ ^ 4 - q₂ ^ 4 = (q₁ - q₂) * (q₁ ^ 3 + q₁ ^ 2 * q₂ + q₁ * q₂ ^ 2 + q₂ ^ 3) := by
      ring
    rw [e, abs_mul, abs_of_pos (by linarith : 0 < q₁ ^ 3 + q₁ ^ 2 * q₂ + q₁ * q₂ ^ 2 + q₂ ^ 3)]
      at h4
    have := mul_le_mul_of_nonneg_left hG (abs_nonneg (q₁ - q₂))
    calc |q₁ - q₂| * q₂ ^ 3 ≤ 11 * d * q₂ ^ 4 := by linarith
      _ = 11 * d * q₂ * q₂ ^ 3 := by ring
  exact le_of_mul_le_mul_right h5 hq3

lemma core_v {κ q₁ q₂ s₁ s₂ r₁ r₂ a₁ a₂ c₁ c₂ d A : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (ha₁ : a₁ = q₁ * s₁) (ha₂ : a₂ = q₂ * s₂) (hc₁ : c₁ = κ * q₁ * r₁) (hc₂ : c₂ = κ * q₂ * r₂)
    (hs : |s₂ - s₁| ≤ r₁ - r₂) (hη : |q₁ - q₂| ≤ 11 * d * q₂) (hd : 0 ≤ d)
    (bc₂ : |c₂| ≤ 1 / 16) (ba₂ : |a₂| ≤ A) :
    -(11 / 16 * d) ≤ -(c₂ - c₁) ∧ κ * |a₂ - a₁| ≤ -(c₂ - c₁) + 11 * d * (1 / 16 + A) := by
  have hA : 0 ≤ A := (abs_nonneg _).trans ba₂
  have hdq : 0 ≤ 11 * d * q₂ := by positivity
  have key : κ * |q₂ * (a₂ - a₁) + (q₁ - q₂) * a₂| ≤ -(q₂ * (c₂ - c₁)) - (q₁ - q₂) * c₂ := by
    have e1 : q₂ * (a₂ - a₁) + (q₁ - q₂) * a₂ = q₁ * q₂ * (s₂ - s₁) := by
      rw [ha₁, ha₂]; ring
    have e2 : -(q₂ * (c₂ - c₁)) - (q₁ - q₂) * c₂ = κ * (q₁ * q₂ * (r₁ - r₂)) := by
      rw [hc₁, hc₂]; ring
    have hqq : 0 < q₁ * q₂ := mul_pos hq₁ hq₂
    rw [e1, e2, abs_mul, abs_of_pos hqq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hqq.le) hκ0.le
  have tc : |(q₁ - q₂) * c₂| ≤ 11 * d * q₂ * (1 / 16) := by
    rw [abs_mul]
    exact mul_le_mul hη bc₂ (abs_nonneg _) hdq
  have ta : |(q₁ - q₂) * a₂| ≤ 11 * d * q₂ * A := by
    rw [abs_mul]
    exact mul_le_mul hη ba₂ (abs_nonneg _) hdq
  have tc' := abs_le.mp tc
  have k0 : 0 ≤ κ * |q₂ * (a₂ - a₁) + (q₁ - q₂) * a₂| := by positivity
  constructor
  · have h : 0 ≤ q₂ * (-(c₂ - c₁) + 11 / 16 * d) := by linarith [tc'.1, tc'.2]
    have := nonneg_of_mul_nonneg_right h hq₂
    linarith
  · have tri : |q₂ * (a₂ - a₁)| ≤ |q₂ * (a₂ - a₁) + (q₁ - q₂) * a₂| + |(q₁ - q₂) * a₂| := by
      have := abs_sub (q₂ * (a₂ - a₁) + (q₁ - q₂) * a₂) ((q₁ - q₂) * a₂)
      rw [add_sub_cancel_right] at this
      exact this
    rw [abs_mul, abs_of_pos hq₂] at tri
    have h1 : κ * (q₂ * |a₂ - a₁|)
        ≤ κ * |q₂ * (a₂ - a₁) + (q₁ - q₂) * a₂| + κ * |(q₁ - q₂) * a₂| := by
      have := mul_le_mul_of_nonneg_left tri hκ0.le
      linarith
    have h2 : κ * |(q₁ - q₂) * a₂| ≤ |(q₁ - q₂) * a₂| := by
      have := mul_le_mul_of_nonneg_right hκ1 (abs_nonneg ((q₁ - q₂) * a₂))
      linarith
    have h : 0 ≤ q₂ * (-(c₂ - c₁) + 11 * d * (1 / 16 + A) - κ * |a₂ - a₁|) := by
      have e : q₂ * (-(c₂ - c₁) + 11 * d * (1 / 16 + A) - κ * |a₂ - a₁|)
          = -(q₂ * (c₂ - c₁)) + 11 * d * q₂ * (1 / 16) + 11 * d * q₂ * A
            - κ * (q₂ * |a₂ - a₁|) := by ring
      rw [e]
      linarith [tc'.1, tc'.2]
    have := nonneg_of_mul_nonneg_right h hq₂
    linarith

/-! ## Constants -/

/-- `κ = a0 / (3 b0) = 1 / √3`. -/
def kap : ℝ := a0 / (3 * b0)

lemma kap_pos : 0 < kap := div_pos a0_pos (mul_pos three_pos b0_pos)

lemma kap_sq : kap ^ 2 = 1 / 3 := by
  unfold kap
  rw [div_pow, mul_pow, a0_sq, b0_sq]
  norm_num

lemma kap_ge : 1 / 2 ≤ kap := by nlinarith [kap_sq, kap_pos]
lemma kap_le : kap ≤ 1 := by nlinarith [kap_sq, kap_pos]

lemma vE_ge : 5 / 2 ≤ vE := by
  have h2 : (5 / 4 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  nlinarith [vE_sq, vE_pos]

/-- The stable coordinate of the collinear block. -/
def sk (w : Fin 6 → ℝ) : ℝ := ((vE + lamP) * w 0 - w 4) / (lamP - lamM)

/-- The unstable eigencoordinate of the collinear block. -/
def uP (w : Fin 6 → ℝ) : ℝ := (w 4 - (vE + lamM) * w 0) / (lamP - lamM)

lemma frame_fst_zero (w : Fin 6 → ℝ) : (frame w).1 0 = w 2 := rfl
lemma frame_fst_one (w : Fin 6 → ℝ) : (frame w).1 1 = uP w := rfl
lemma frame_snd_zero (w : Fin 6 → ℝ) : (frame w).2 0 = w 1 := rfl
lemma frame_snd_one (w : Fin 6 → ℝ) : (frame w).2 1 = (w 5 - 3 * vE / 4 * w 1) / RestMargins.omega := rfl
lemma frame_snd_two (w : Fin 6 → ℝ) : (frame w).2 2 = w 3 := rfl
lemma frame_snd_three (w : Fin 6 → ℝ) : (frame w).2 3 = sk w := rfl

/-- The radius of the neighbourhood of `E⁺` (sup norm of `ℝ⁶`) in the cone lemma. -/
def coneRadius : ℝ := 1 / 16

/-- The opening of the cone. -/
def coneK : ℝ := 2 * (1 + 11 * (1 / 16 + (vE + 1))) * (lamP - lamM) + (1 + |vE + lamM|)

lemma coneRadius_pos : 0 < coneRadius := by unfold coneRadius; norm_num

lemma coneK_pos : 0 < coneK := by
  have h1 : 0 < lamP - lamM := by rw [lam_gap]; exact disc_pos
  have h2 := vE_pos
  have h3 := abs_nonneg (vE + lamM)
  unfold coneK
  positivity

/-! ## The reduced state of a gap state -/

/-- The reduced state of the collinear configuration of three unit masses with gaps `g₀, g₁`
and gap velocities `v₀, v₁`. -/
def red (g₀ g₁ v₀ v₁ : ℝ) : State :=
  toState ((b0 * (g₀ + g₁) : ℝ) : ℂ) ((a0 / 3 * (g₀ - g₁) : ℝ) : ℂ)
    ((b0 * (v₀ + v₁) : ℝ) : ℂ) ((a0 / 3 * (v₀ - v₁) : ℝ) : ℂ)

lemma red_data (g₀ g₁ v₀ v₁ : ℝ) (hσ : 0 < g₀ + g₁) :
    ∃ q : ℝ, 0 < q ∧ 8 * q ^ 4 = (g₀ + g₁) ^ 2 * (1 + (red g₀ g₁ v₀ v₁).x ^ 2) ^ 3 ∧
      (red g₀ g₁ v₀ v₁).x * (g₀ + g₁) = kap * (g₀ - g₁) ∧
      (red g₀ g₁ v₀ v₁).a = q * (v₀ + v₁) ∧ (red g₀ g₁ v₀ v₁).c = kap * q * (v₀ - v₁) ∧
      (red g₀ g₁ v₀ v₁).y = 0 ∧ (red g₀ g₁ v₀ v₁).b = 0 ∧ (red g₀ g₁ v₀ v₁).d = 0 := by
  have hred := toState_collinear (g₀ + g₁) (g₀ - g₁) (v₀ + v₁) (v₀ - v₁) hσ
  obtain ⟨σ, hσd⟩ : ∃ σ, σ = g₀ + g₁ := ⟨_, rfl⟩
  obtain ⟨ρ, hρd⟩ : ∃ ρ, ρ = g₀ - g₁ := ⟨_, rfl⟩
  obtain ⟨s, hsd⟩ : ∃ s, s = v₀ + v₁ := ⟨_, rfl⟩
  obtain ⟨r, hrd⟩ : ∃ r, r = v₀ - v₁ := ⟨_, rfl⟩
  unfold red
  rw [← hσd] at hσ
  rw [← hσd, ← hρd, ← hsd, ← hrd] at hred ⊢
  rw [hred]
  have hW : 0 < σ ^ 2 / 2 + ρ ^ 2 / 6 := by positivity
  obtain ⟨W, hWd⟩ : ∃ W, W = σ ^ 2 / 2 + ρ ^ 2 / 6 := ⟨_, rfl⟩
  rw [← hWd] at hW ⊢
  have hr0 : 0 < √W := Real.sqrt_pos.mpr hW
  have hrr0 : 0 < √(√W) := Real.sqrt_pos.mpr hr0
  have hr2 : √W ^ 2 = W := Real.sq_sqrt hW.le
  have hrr2 : √(√W) ^ 2 = √W := Real.sq_sqrt hr0.le
  have hR0 : 0 < √W * √(√W) := mul_pos hr0 hrr0
  have hR4 : (√W * √(√W)) ^ 4 = W ^ 3 := by
    have e : (√W * √(√W)) ^ 4 = (√W ^ 2) ^ 2 * (√(√W) ^ 2) ^ 2 := by ring
    rw [e, hrr2, hr2]
    ring
  have hb := b0_pos.ne'
  have hs := hσ.ne'
  have hx2 : (a0 * ρ / (3 * b0 * σ)) ^ 2 = ρ ^ 2 / (3 * σ ^ 2) := by
    rw [div_pow, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (3 * ρ ^ 2 * σ ^ 2) * a0_sq - (9 * ρ ^ 2 * σ ^ 2) * b0_sq
  refine ⟨√W * √(√W) / σ, div_pos hR0 hσ, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · show 8 * (√W * √(√W) / σ) ^ 4 = σ ^ 2 * (1 + (a0 * ρ / (3 * b0 * σ)) ^ 2) ^ 3
    rw [hx2, div_pow, hR4, hWd]
    field_simp
    try ring
  · show a0 * ρ / (3 * b0 * σ) * σ = kap * ρ
    unfold kap
    field_simp
    try ring
  · show √W * √(√W) * s / σ = √W * √(√W) / σ * s
    ring
  · show √W * √(√W) * (a0 * r) / (3 * b0 * σ) = kap * (√W * √(√W) / σ) * r
    unfold kap
    field_simp
    try ring

lemma toVec_0 (s : State) : s.toVec 0 = s.x := rfl
lemma toVec_1 (s : State) : s.toVec 1 = s.y := rfl
lemma toVec_2 (s : State) : s.toVec 2 = s.a := rfl
lemma toVec_3 (s : State) : s.toVec 3 = s.b := rfl
lemma toVec_4 (s : State) : s.toVec 4 = s.c := rfl
lemma toVec_5 (s : State) : s.toVec 5 = s.d := rfl

lemma near_Eplus {s : State} {ε : ℝ} (h : ‖s.toVec - Eplus.toVec‖ ≤ ε) :
    |s.x| ≤ ε ∧ |s.a - vE| ≤ ε ∧ |s.c| ≤ ε := by
  have h0 := (norm_le_pi_norm (s.toVec - Eplus.toVec) 0).trans h
  have h2 := (norm_le_pi_norm (s.toVec - Eplus.toVec) 2).trans h
  have h4 := (norm_le_pi_norm (s.toVec - Eplus.toVec) 4).trans h
  rw [Real.norm_eq_abs, Pi.sub_apply] at h0 h2 h4
  rw [toVec_0, toVec_0] at h0
  rw [toVec_2, toVec_2] at h2
  rw [toVec_4, toVec_4] at h4
  have e0 : Eplus.x = 0 := rfl
  have e2 : Eplus.a = vE := rfl
  have e4 : Eplus.c = 0 := rfl
  rw [e0, sub_zero] at h0
  rw [e2] at h2
  rw [e4, sub_zero] at h4
  exact ⟨h0, h2, h4⟩

/-! ## S1: the cone lemma -/

/-- **The cone lemma.** Two ordered collinear states near the Euler ejection point differ by a
vector in the cone `|D 2|, |uP D| ≤ coneK * sk D` around the positive stable direction. -/
theorem cone {g₀ g₁ v₀ v₁ k₀ k₁ w₀ w₁ : ℝ}
    (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) (hk₀ : 0 < k₀) (hk₁ : 0 < k₁)
    (h₀ : g₀ ≤ k₀) (h₁ : k₁ ≤ g₁) (hw₀ : w₀ ≤ v₀) (hw₁ : v₁ ≤ w₁)
    (hn₁ : ‖(red g₀ g₁ v₀ v₁).toVec - Eplus.toVec‖ ≤ coneRadius)
    (hn₂ : ‖(red k₀ k₁ w₀ w₁).toVec - Eplus.toVec‖ ≤ coneRadius) :
    0 ≤ sk ((red k₀ k₁ w₀ w₁).toVec - (red g₀ g₁ v₀ v₁).toVec) ∧
    |((red k₀ k₁ w₀ w₁).toVec - (red g₀ g₁ v₀ v₁).toVec) 2|
      ≤ coneK * sk ((red k₀ k₁ w₀ w₁).toVec - (red g₀ g₁ v₀ v₁).toVec) ∧
    |uP ((red k₀ k₁ w₀ w₁).toVec - (red g₀ g₁ v₀ v₁).toVec)|
      ≤ coneK * sk ((red k₀ k₁ w₀ w₁).toVec - (red g₀ g₁ v₀ v₁).toVec) ∧
    (g₀ < k₀ ∨ k₁ < g₁ → 0 < sk ((red k₀ k₁ w₀ w₁).toVec - (red g₀ g₁ v₀ v₁).toVec)) := by
  have hσ₁ : 0 < g₀ + g₁ := by linarith
  have hσ₂ : 0 < k₀ + k₁ := by linarith
  obtain ⟨q₁, hq₁, hq₁4, hx₁, ha₁, hc₁, -, -, -⟩ := red_data g₀ g₁ v₀ v₁ hσ₁
  obtain ⟨q₂, hq₂, hq₂4, hx₂, ha₂, hc₂, -, -, -⟩ := red_data k₀ k₁ w₀ w₁ hσ₂
  obtain ⟨bx₁, -, -⟩ := near_Eplus hn₁
  obtain ⟨bx₂, ba₂, bc₂⟩ := near_Eplus hn₂
  unfold coneRadius at bx₁ bx₂ ba₂ bc₂
  have eD0 : ((red k₀ k₁ w₀ w₁).toVec - (red g₀ g₁ v₀ v₁).toVec) 0
      = (red k₀ k₁ w₀ w₁).x - (red g₀ g₁ v₀ v₁).x := rfl
  have eD2 : ((red k₀ k₁ w₀ w₁).toVec - (red g₀ g₁ v₀ v₁).toVec) 2
      = (red k₀ k₁ w₀ w₁).a - (red g₀ g₁ v₀ v₁).a := rfl
  have eD4 : ((red k₀ k₁ w₀ w₁).toVec - (red g₀ g₁ v₀ v₁).toVec) 4
      = (red k₀ k₁ w₀ w₁).c - (red g₀ g₁ v₀ v₁).c := rfl
  unfold sk uP
  rw [eD0, eD2, eD4]
  obtain ⟨x₁, hx₁d⟩ : ∃ x, x = (red g₀ g₁ v₀ v₁).x := ⟨_, rfl⟩
  obtain ⟨a₁, ha₁d⟩ : ∃ x, x = (red g₀ g₁ v₀ v₁).a := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁d⟩ : ∃ x, x = (red g₀ g₁ v₀ v₁).c := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂d⟩ : ∃ x, x = (red k₀ k₁ w₀ w₁).x := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂d⟩ : ∃ x, x = (red k₀ k₁ w₀ w₁).a := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂d⟩ : ∃ x, x = (red k₀ k₁ w₀ w₁).c := ⟨_, rfl⟩
  rw [← hx₁d] at hq₁4 hx₁ bx₁
  rw [← ha₁d] at ha₁
  rw [← hc₁d] at hc₁
  rw [← hx₂d] at hq₂4 hx₂ bx₂
  rw [← ha₂d] at ha₂ ba₂
  rw [← hc₂d] at hc₂ bc₂
  rw [← hx₁d, ← ha₁d, ← hc₁d, ← hx₂d, ← ha₂d, ← hc₂d]
  -- the order
  have hσ : |(k₀ + k₁) - (g₀ + g₁)| ≤ (k₀ - k₁) - (g₀ - g₁) := by
    rw [abs_le]; constructor <;> linarith
  have hs : |(w₀ + w₁) - (v₀ + v₁)| ≤ (v₀ - v₁) - (w₀ - w₁) := by
    rw [abs_le]; constructor <;> linarith
  have hρ0 : 0 ≤ (k₀ - k₁) - (g₀ - g₁) := by linarith
  -- positions
  have hX := core_x kap_ge hx₁ hx₂ bx₁ hσ
  have hdσ : 0 ≤ (x₂ - x₁) * (k₀ + k₁) := by linarith
  have hd : 0 ≤ x₂ - x₁ := nonneg_of_mul_nonneg_left hdσ hσ₂
  have hσ' : |(k₀ + k₁) - (g₀ + g₁)| ≤ 4 * ((x₂ - x₁) * (k₀ + k₁)) := hσ.trans hX
  have hQ := core_q hσ₁ hσ₂ hq₁ hq₂ hq₁4 hq₂4 bx₁ bx₂ hd hσ'
  have ba₂' : |a₂| ≤ vE + 1 := by
    have := abs_le.mp ba₂
    rw [abs_le]
    constructor <;> linarith [vE_pos]
  obtain ⟨hC, hA⟩ := core_v kap_pos kap_le hq₁ hq₂ ha₁ ha₂ hc₁ hc₂ hs hQ hd bc₂ ba₂'
  -- assembly
  obtain ⟨d, hdd⟩ : ∃ d, d = x₂ - x₁ := ⟨_, rfl⟩
  rw [← hdd] at hd hC hA hdσ hX ⊢
  have hgap : 0 < lamP - lamM := by rw [lam_gap]; exact disc_pos
  have hvl : 5 ≤ vE + lamP := by linarith [vE_ge, vE_lt_lamP]
  obtain ⟨S, hS⟩ : ∃ S, S = (vE + lamP) * d - (c₂ - c₁) := ⟨_, rfl⟩
  rw [← hS]
  have hvd : 5 * d ≤ (vE + lamP) * d := mul_le_mul_of_nonneg_right hvl hd
  have hdS : d ≤ S := by linarith
  have hS0 : 0 ≤ S := hd.trans hdS
  have hc : |c₂ - c₁| ≤ S := by
    rw [abs_le]; constructor <;> linarith
  have hsk0 : 0 ≤ S / (lamP - lamM) := div_nonneg hS0 hgap.le
  have hSeq : S = (lamP - lamM) * (S / (lamP - lamM)) := by
    field_simp
  have ha : |a₂ - a₁| ≤ 2 * (1 + 11 * (1 / 16 + (vE + 1))) * S := by
    have hpos : 0 ≤ 11 * (1 / 16 + (vE + 1)) := by have := vE_pos; positivity
    have h1 : 11 * d * (1 / 16 + (vE + 1)) ≤ 11 * (1 / 16 + (vE + 1)) * S := by
      have := mul_le_mul_of_nonneg_left hdS hpos
      linarith
    have h2 : 1 / 2 * |a₂ - a₁| ≤ kap * |a₂ - a₁| :=
      mul_le_mul_of_nonneg_right kap_ge (abs_nonneg _)
    linarith
  have hK1 : 0 ≤ 2 * (1 + 11 * (1 / 16 + (vE + 1))) := by have := vE_pos; positivity
  have hK2 : 0 ≤ 1 + |vE + lamM| := by positivity
  refine ⟨hsk0, ?_, ?_, ?_⟩
  · unfold coneK
    have h1 : 2 * (1 + 11 * (1 / 16 + (vE + 1))) * S
        = 2 * (1 + 11 * (1 / 16 + (vE + 1))) * (lamP - lamM) * (S / (lamP - lamM)) := by
      rw [mul_assoc _ (lamP - lamM), ← hSeq]
    have h2 : 0 ≤ (1 + |vE + lamM|) * (S / (lamP - lamM)) := mul_nonneg hK2 hsk0
    rw [add_mul]
    linarith
  · have hu : |c₂ - c₁ - (vE + lamM) * d| ≤ (1 + |vE + lamM|) * S := by
      have t1 := abs_sub (c₂ - c₁) ((vE + lamM) * d)
      have t2 : |(vE + lamM) * d| ≤ |vE + lamM| * S := by
        rw [abs_mul, abs_of_nonneg hd]
        exact mul_le_mul_of_nonneg_left hdS (abs_nonneg _)
      linarith
    rw [abs_div, abs_of_pos hgap]
    unfold coneK
    have h1 : (1 + |vE + lamM|) * S / (lamP - lamM)
        = (1 + |vE + lamM|) * (S / (lamP - lamM)) := by ring
    have h2 : 0 ≤ 2 * (1 + 11 * (1 / 16 + (vE + 1))) * (lamP - lamM) * (S / (lamP - lamM)) :=
      mul_nonneg (mul_nonneg hK1 hgap.le) hsk0
    have h3 : |c₂ - c₁ - (vE + lamM) * d| / (lamP - lamM)
        ≤ (1 + |vE + lamM|) * S / (lamP - lamM) := div_le_div_of_nonneg_right hu hgap.le
    have h4 : (2 * (1 + 11 * (1 / 16 + (vE + 1))) * (lamP - lamM) + (1 + |vE + lamM|))
          * (S / (lamP - lamM))
        = 2 * (1 + 11 * (1 / 16 + (vE + 1))) * (lamP - lamM) * (S / (lamP - lamM))
          + (1 + |vE + lamM|) * (S / (lamP - lamM)) := by ring
    rw [h4]
    linarith
  · intro hstrict
    have hρpos : 0 < (k₀ - k₁) - (g₀ - g₁) := by
      rcases hstrict with h | h <;> linarith
    have hdpos : 0 < d * (k₀ + k₁) := by linarith
    have hd' : 0 < d := by
      rcases hd.eq_or_lt with h | h
      · rw [← h, zero_mul] at hdpos
        exact absurd hdpos (lt_irrefl _)
      · exact h
    exact div_pos (lt_of_lt_of_le hd' hdS) hgap

/-- The cone lemma with the constants quantified. -/
theorem exists_cone : ∃ K > 0, ∃ ρ₁ > 0, ∀ g₀ g₁ v₀ v₁ k₀ k₁ w₀ w₁ : ℝ,
    0 < g₀ → 0 < g₁ → 0 < k₀ → 0 < k₁ → g₀ ≤ k₀ → k₁ ≤ g₁ → w₀ ≤ v₀ → v₁ ≤ w₁ →
    ‖(red g₀ g₁ v₀ v₁).toVec - Eplus.toVec‖ ≤ ρ₁ →
    ‖(red k₀ k₁ w₀ w₁).toVec - Eplus.toVec‖ ≤ ρ₁ →
    0 ≤ sk ((red k₀ k₁ w₀ w₁).toVec - (red g₀ g₁ v₀ v₁).toVec) ∧
    |((red k₀ k₁ w₀ w₁).toVec - (red g₀ g₁ v₀ v₁).toVec) 2|
      ≤ K * sk ((red k₀ k₁ w₀ w₁).toVec - (red g₀ g₁ v₀ v₁).toVec) ∧
    |uP ((red k₀ k₁ w₀ w₁).toVec - (red g₀ g₁ v₀ v₁).toVec)|
      ≤ K * sk ((red k₀ k₁ w₀ w₁).toVec - (red g₀ g₁ v₀ v₁).toVec) ∧
    (g₀ < k₀ ∨ k₁ < g₁ → 0 < sk ((red k₀ k₁ w₀ w₁).toVec - (red g₀ g₁ v₀ v₁).toVec)) :=
  ⟨coneK, coneK_pos, coneRadius, coneRadius_pos,
    fun _ _ _ _ _ _ _ _ a b c d e f g h i j => cone a b c d e f g h i j⟩

/-- The difference of two collinear states has no component in the three transverse stable
directions. -/
lemma frame_diff_transverse {g₀ g₁ v₀ v₁ k₀ k₁ w₀ w₁ : ℝ} (hσ₁ : 0 < g₀ + g₁)
    (hσ₂ : 0 < k₀ + k₁) :
    (frame ((red k₀ k₁ w₀ w₁).toVec - (red g₀ g₁ v₀ v₁).toVec)).2 0 = 0 ∧
    (frame ((red k₀ k₁ w₀ w₁).toVec - (red g₀ g₁ v₀ v₁).toVec)).2 1 = 0 ∧
    (frame ((red k₀ k₁ w₀ w₁).toVec - (red g₀ g₁ v₀ v₁).toVec)).2 2 = 0 := by
  obtain ⟨q₁, -, -, -, -, -, y₁, b₁, d₁⟩ := red_data g₀ g₁ v₀ v₁ hσ₁
  obtain ⟨q₂, -, -, -, -, -, y₂, b₂, d₂⟩ := red_data k₀ k₁ w₀ w₁ hσ₂
  have e1 : ((red k₀ k₁ w₀ w₁).toVec - (red g₀ g₁ v₀ v₁).toVec) 1 = 0 := by
    rw [Pi.sub_apply, toVec_1, toVec_1, y₁, y₂, sub_zero]
  have e3 : ((red k₀ k₁ w₀ w₁).toVec - (red g₀ g₁ v₀ v₁).toVec) 3 = 0 := by
    rw [Pi.sub_apply, toVec_3, toVec_3, b₁, b₂, sub_zero]
  have e5 : ((red k₀ k₁ w₀ w₁).toVec - (red g₀ g₁ v₀ v₁).toVec) 5 = 0 := by
    rw [Pi.sub_apply, toVec_5, toVec_5, d₁, d₂, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [frame_snd_zero, e1]
  · rw [frame_snd_one, e1, e5, mul_zero, sub_zero, zero_div]
  · rw [frame_snd_two, e3]

/-! ## S2 and S3: the side of a Lipschitz graph -/

/-- The unstable part of a vector of the cone is at most `2 K` times its stable coordinate. -/
lemma norm_frame_fst_le {D : Fin 6 → ℝ} {K : ℝ} (hK : 0 ≤ K) (hs0 : 0 ≤ sk D)
    (h0 : |D 2| ≤ K * sk D) (h1 : |uP D| ≤ K * sk D) :
    ‖(frame D).1‖ ≤ 2 * K * sk D := by
  have hKs : 0 ≤ K * sk D := mul_nonneg hK hs0
  have hn := norm2 (frame D).1
  rw [frame_fst_zero, frame_fst_one] at hn
  have a0' : D 2 ^ 2 ≤ (K * sk D) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
  have a1' : uP D ^ 2 ≤ (K * sk D) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  refine le_of_pow_le_pow_left₀ two_ne_zero (by linarith) ?_
  rw [hn]
  nlinarith [sq_nonneg (K * sk D)]

lemma abs_three_le_norm (v : E4) : |v 3| ≤ ‖v‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg v) ?_
  rw [sq_abs, norm4]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

/-- **The side of a graph.** If the difference `X₂ - X₁` of two points lies in the cone and a
graph `s = Φ u` over the unstable coordinates (in the adapted coordinates at `p`) passes
through `X₁`, then `X₂` is above the graph in the last stable coordinate; if the graph passes
through `X₂`, then `X₁` is below it. Only the Lipschitz estimate between the two points is
used. -/
theorem graph_side {X₁ X₂ p : Fin 6 → ℝ} {Φ : E2 → E4} {L K : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hs0 : 0 ≤ sk (X₂ - X₁)) (h0 : |(X₂ - X₁) 2| ≤ K * sk (X₂ - X₁))
    (h1 : |uP (X₂ - X₁)| ≤ K * sk (X₂ - X₁))
    (hΦ : ‖Φ (frame (X₂ - p)).1 - Φ (frame (X₁ - p)).1‖
      ≤ L * ‖(frame (X₂ - p)).1 - (frame (X₁ - p)).1‖) :
    ((frame (X₁ - p)).2 = Φ (frame (X₁ - p)).1 →
      (1 - L * (2 * K)) * sk (X₂ - X₁) ≤ ((frame (X₂ - p)).2 - Φ (frame (X₂ - p)).1) 3) ∧
    ((frame (X₂ - p)).2 = Φ (frame (X₂ - p)).1 →
      ((frame (X₁ - p)).2 - Φ (frame (X₁ - p)).1) 3 ≤ -((1 - L * (2 * K)) * sk (X₂ - X₁))) := by
  have hz : frame (X₂ - p) - frame (X₁ - p) = frame (X₂ - X₁) := by
    rw [← map_sub]; congr 1; abel
  have hz1 : (frame (X₂ - p)).1 - (frame (X₁ - p)).1 = (frame (X₂ - X₁)).1 := by
    rw [← hz]; rfl
  have hz2 : (frame (X₂ - p)).2 3 - (frame (X₁ - p)).2 3 = sk (X₂ - X₁) := by
    rw [← frame_snd_three, ← hz]; rfl
  have hu := norm_frame_fst_le hK hs0 h0 h1
  rw [hz1] at hΦ
  have hΦ' : ‖Φ (frame (X₂ - p)).1 - Φ (frame (X₁ - p)).1‖ ≤ L * (2 * K) * sk (X₂ - X₁) := by
    have := mul_le_mul_of_nonneg_left hu hL
    linarith
  have hcomp := abs_three_le_norm (Φ (frame (X₂ - p)).1 - Φ (frame (X₁ - p)).1)
  have hc3 : (Φ (frame (X₂ - p)).1 - Φ (frame (X₁ - p)).1) 3
      = (Φ (frame (X₂ - p)).1) 3 - (Φ (frame (X₁ - p)).1) 3 := rfl
  rw [hc3] at hcomp
  obtain ⟨hl, hr⟩ := abs_le.mp (hcomp.trans hΦ')
  constructor
  · intro hgraph
    have e : ((frame (X₂ - p)).2 - Φ (frame (X₂ - p)).1) 3
        = (frame (X₂ - p)).2 3 - (Φ (frame (X₂ - p)).1) 3 := rfl
    have e' : (frame (X₁ - p)).2 3 = (Φ (frame (X₁ - p)).1) 3 := by rw [hgraph]
    rw [e]
    linarith
  · intro hgraph
    have e : ((frame (X₁ - p)).2 - Φ (frame (X₁ - p)).1) 3
        = (frame (X₁ - p)).2 3 - (Φ (frame (X₁ - p)).1) 3 := rfl
    have e' : (frame (X₂ - p)).2 3 = (Φ (frame (X₂ - p)).1) 3 := by rw [hgraph]
    rw [e]
    linarith

/-- **S2.** The second of two ordered collinear states near `E⁺` lies on the positive side of
any graph through the first whose Lipschitz constant `L` (between the two points) satisfies
`L * (2 * coneK) < 1`. -/
theorem above_graph {g₀ g₁ v₀ v₁ k₀ k₁ w₀ w₁ L : ℝ} {Φ : E2 → E4}
    (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) (hk₀ : 0 < k₀) (hk₁ : 0 < k₁)
    (h₀ : g₀ ≤ k₀) (h₁ : k₁ ≤ g₁) (hw₀ : w₀ ≤ v₀) (hw₁ : v₁ ≤ w₁)
    (hn₁ : ‖(red g₀ g₁ v₀ v₁).toVec - Eplus.toVec‖ ≤ coneRadius)
    (hn₂ : ‖(red k₀ k₁ w₀ w₁).toVec - Eplus.toVec‖ ≤ coneRadius)
    (hL : 0 ≤ L)
    (hΦ : ‖Φ (frame ((red k₀ k₁ w₀ w₁).toVec - Eplus.toVec)).1
        - Φ (frame ((red g₀ g₁ v₀ v₁).toVec - Eplus.toVec)).1‖
      ≤ L * ‖(frame ((red k₀ k₁ w₀ w₁).toVec - Eplus.toVec)).1
        - (frame ((red g₀ g₁ v₀ v₁).toVec - Eplus.toVec)).1‖)
    (hgraph : (frame ((red g₀ g₁ v₀ v₁).toVec - Eplus.toVec)).2
      = Φ (frame ((red g₀ g₁ v₀ v₁).toVec - Eplus.toVec)).1) :
    (1 - L * (2 * coneK)) * sk ((red k₀ k₁ w₀ w₁).toVec - (red g₀ g₁ v₀ v₁).toVec)
      ≤ ((frame ((red k₀ k₁ w₀ w₁).toVec - Eplus.toVec)).2
        - Φ (frame ((red k₀ k₁ w₀ w₁).toVec - Eplus.toVec)).1) 3 ∧
    (L * (2 * coneK) < 1 → (g₀ < k₀ ∨ k₁ < g₁) →
      0 < ((frame ((red k₀ k₁ w₀ w₁).toVec - Eplus.toVec)).2
        - Φ (frame ((red k₀ k₁ w₀ w₁).toVec - Eplus.toVec)).1) 3) := by
  obtain ⟨c0, c1, c2, c3⟩ := cone hg₀ hg₁ hk₀ hk₁ h₀ h₁ hw₀ hw₁ hn₁ hn₂
  have hmain := (graph_side hL coneK_pos.le c0 c1 c2 hΦ).1 hgraph
  refine ⟨hmain, fun hLK hstrict => ?_⟩
  have := mul_pos (by linarith : 0 < 1 - L * (2 * coneK)) (c3 hstrict)
  linarith

/-- **S3.** The mirror statement: with the opposite order, the second state lies on the
negative side of any such graph through the first. The quantity `sk` is evaluated on the first
state minus the second, and is nonnegative. -/
theorem below_graph {g₀ g₁ v₀ v₁ k₀ k₁ w₀ w₁ L : ℝ} {Φ : E2 → E4}
    (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) (hk₀ : 0 < k₀) (hk₁ : 0 < k₁)
    (h₀ : k₀ ≤ g₀) (h₁ : g₁ ≤ k₁) (hw₀ : v₀ ≤ w₀) (hw₁ : w₁ ≤ v₁)
    (hn₁ : ‖(red g₀ g₁ v₀ v₁).toVec - Eplus.toVec‖ ≤ coneRadius)
    (hn₂ : ‖(red k₀ k₁ w₀ w₁).toVec - Eplus.toVec‖ ≤ coneRadius)
    (hL : 0 ≤ L)
    (hΦ : ‖Φ (frame ((red k₀ k₁ w₀ w₁).toVec - Eplus.toVec)).1
        - Φ (frame ((red g₀ g₁ v₀ v₁).toVec - Eplus.toVec)).1‖
      ≤ L * ‖(frame ((red k₀ k₁ w₀ w₁).toVec - Eplus.toVec)).1
        - (frame ((red g₀ g₁ v₀ v₁).toVec - Eplus.toVec)).1‖)
    (hgraph : (frame ((red g₀ g₁ v₀ v₁).toVec - Eplus.toVec)).2
      = Φ (frame ((red g₀ g₁ v₀ v₁).toVec - Eplus.toVec)).1) :
    ((frame ((red k₀ k₁ w₀ w₁).toVec - Eplus.toVec)).2
        - Φ (frame ((red k₀ k₁ w₀ w₁).toVec - Eplus.toVec)).1) 3
      ≤ -((1 - L * (2 * coneK))
        * sk ((red g₀ g₁ v₀ v₁).toVec - (red k₀ k₁ w₀ w₁).toVec)) ∧
    0 ≤ sk ((red g₀ g₁ v₀ v₁).toVec - (red k₀ k₁ w₀ w₁).toVec) ∧
    (L * (2 * coneK) < 1 → (k₀ < g₀ ∨ g₁ < k₁) →
      ((frame ((red k₀ k₁ w₀ w₁).toVec - Eplus.toVec)).2
        - Φ (frame ((red k₀ k₁ w₀ w₁).toVec - Eplus.toVec)).1) 3 < 0) := by
  obtain ⟨c0, c1, c2, c3⟩ := cone hk₀ hk₁ hg₀ hg₁ h₀ h₁ hw₀ hw₁ hn₂ hn₁
  have hΦ' : ‖Φ (frame ((red g₀ g₁ v₀ v₁).toVec - Eplus.toVec)).1
        - Φ (frame ((red k₀ k₁ w₀ w₁).toVec - Eplus.toVec)).1‖
      ≤ L * ‖(frame ((red g₀ g₁ v₀ v₁).toVec - Eplus.toVec)).1
        - (frame ((red k₀ k₁ w₀ w₁).toVec - Eplus.toVec)).1‖ := by
    rw [norm_sub_rev, norm_sub_rev (frame ((red g₀ g₁ v₀ v₁).toVec - Eplus.toVec)).1]
    exact hΦ
  have hmain := (graph_side hL coneK_pos.le c0 c1 c2 hΦ').2 hgraph
  refine ⟨hmain, c0, fun hLK hstrict => ?_⟩
  have := mul_pos (by linarith : 0 < 1 - L * (2 * coneK)) (c3 hstrict)
  linarith

end

end CollinearScattering.CollinearSign
