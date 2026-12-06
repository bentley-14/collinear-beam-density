import Mathlib

/-!
# First-order Taylor models with rational coefficients

Used for an explicit radius of the rest-point hypotheses at `E⁺` (`RadiusEplus*.lean`).

For a point `z ∈ ℝ⁶` of the cube `|z i| ≤ ρ`, `ρ ≤ R`, a real `f` (a function evaluated at the point
`p + W⁻¹ z`) and its value `f0` at the rest point, `TM z ρ f f0 q ε c₀ … c₅ γ` says

  `|f0 - q| ≤ ε`   and   `|f - f0 - (c₀ z₀ + … + c₅ z₅)| ≤ γ ρ`.

The lemmas below propagate such models through sums, products, inverses and square roots. All
side conditions are inequalities between rational numbers, checked by `norm_num` in the generated
files.
-/

namespace CollinearScattering.RadiusEplus

/-- A linear form in the six frame coordinates. -/
def lin (z : Fin 6 → ℝ) (c0 c1 c2 c3 c4 c5 : ℝ) : ℝ :=
  c0 * z 0 + c1 * z 1 + c2 * z 2 + c3 * z 3 + c4 * z 4 + c5 * z 5

/-- A first-order Taylor model. -/
def TM (z : Fin 6 → ℝ) (ρ f f0 q ε c0 c1 c2 c3 c4 c5 γ : ℝ) : Prop :=
  |f0 - q| ≤ ε ∧ |f - f0 - lin z c0 c1 c2 c3 c4 c5| ≤ γ * ρ ∧ 0 ≤ γ

lemma abs6 (a b c d e f : ℝ) : |a + b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  have h1 := abs_add_le (a + b + c + d + e) f
  have h2 := abs_add_le (a + b + c + d) e
  have h3 := abs_add_le (a + b + c) d
  have h4 := abs_add_three a b c
  linarith

lemma lin_le {z : Fin 6 → ℝ} {ρ : ℝ} (hz : ∀ i, |z i| ≤ ρ) (c0 c1 c2 c3 c4 c5 : ℝ) :
    |lin z c0 c1 c2 c3 c4 c5| ≤ (|c0| + |c1| + |c2| + |c3| + |c4| + |c5|) * ρ := by
  have e : ∀ (c : ℝ) (i : Fin 6), |c * z i| ≤ |c| * ρ := fun c i => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg c)
  have := abs6 (c0 * z 0) (c1 * z 1) (c2 * z 2) (c3 * z 3) (c4 * z 4) (c5 * z 5)
  unfold lin
  nlinarith [e c0 0, e c1 1, e c2 2, e c3 3, e c4 4, e c5 5]

lemma lin_add (z : Fin 6 → ℝ) (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℝ) :
    lin z a0 a1 a2 a3 a4 a5 + lin z b0 b1 b2 b3 b4 b5
      = lin z (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) (a5 + b5) := by
  unfold lin; ring

/-- The model of a quantity that is exactly linear in `z`. -/
lemma tm_leaf {z : Fin 6 → ℝ} {ρ f f0 q ε c0 c1 c2 c3 c4 c5 : ℝ} (hρ : 0 ≤ ρ)
    (h : f - f0 = lin z c0 c1 c2 c3 c4 c5) (hq : |f0 - q| ≤ ε) :
    TM z ρ f f0 q ε c0 c1 c2 c3 c4 c5 0 :=
  ⟨hq, by rw [h, sub_self, abs_zero, zero_mul], le_rfl⟩

/-- The model of a constant. -/
lemma tm_const {z : Fin 6 → ℝ} {ρ k q ε : ℝ} (hρ : 0 ≤ ρ) (hq : |k - q| ≤ ε) :
    TM z ρ k k q ε 0 0 0 0 0 0 0 :=
  tm_leaf hρ (by unfold lin; ring) hq

lemma tm_num {z : Fin 6 → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℝ) : TM z ρ k k k 0 0 0 0 0 0 0 0 :=
  tm_const hρ (by simp)

lemma tm_neg {z : Fin 6 → ℝ} {ρ f f0 q ε c0 c1 c2 c3 c4 c5 γ : ℝ}
    (hf : TM z ρ f f0 q ε c0 c1 c2 c3 c4 c5 γ) :
    TM z ρ (-f) (-f0) (-q) ε (-c0) (-c1) (-c2) (-c3) (-c4) (-c5) γ := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨?_, ?_, h3⟩
  · rw [show -f0 - -q = -(f0 - q) by ring, abs_neg]; exact h1
  · rw [show -f - -f0 - lin z (-c0) (-c1) (-c2) (-c3) (-c4) (-c5)
        = -(f - f0 - lin z c0 c1 c2 c3 c4 c5) by unfold lin; ring, abs_neg]
    exact h2

/-- Negation, with rounded output. -/
lemma tm_neg' {z : Fin 6 → ℝ} {ρ f f0 qf εf a0 a1 a2 a3 a4 a5 γf q ε c0 c1 c2 c3 c4 c5 γ : ℝ}
    (hz : ∀ i, |z i| ≤ ρ) (hρ : 0 ≤ ρ)
    (hf : TM z ρ f f0 qf εf a0 a1 a2 a3 a4 a5 γf)
    (he : |-qf - q| + εf ≤ ε)
    (hc : |-a0 - c0| + |-a1 - c1| + |-a2 - c2| + |-a3 - c3| + |-a4 - c4| + |-a5 - c5| + γf ≤ γ) :
    TM z ρ (-f) (-f0) q ε c0 c1 c2 c3 c4 c5 γ := by
  obtain ⟨hf1, hf2, hf3⟩ := hf
  refine ⟨?_, ?_, le_trans (by apply_rules [add_nonneg, abs_nonneg]) hc⟩
  · have e : -f0 - q = -(f0 - qf) + (-qf - q) := by ring
    rw [e]
    have := abs_add_le (-(f0 - qf)) (-qf - q)
    rw [abs_neg] at this
    linarith
  · have e : -f - -f0 - lin z c0 c1 c2 c3 c4 c5
        = -(f - f0 - lin z a0 a1 a2 a3 a4 a5)
          + lin z (-a0 - c0) (-a1 - c1) (-a2 - c2) (-a3 - c3) (-a4 - c4) (-a5 - c5) := by
      unfold lin; ring
    rw [e]
    have h3 := lin_le hz (-a0 - c0) (-a1 - c1) (-a2 - c2) (-a3 - c3) (-a4 - c4) (-a5 - c5)
    have h4 := abs_add_le (-(f - f0 - lin z a0 a1 a2 a3 a4 a5))
      (lin z (-a0 - c0) (-a1 - c1) (-a2 - c2) (-a3 - c3) (-a4 - c4) (-a5 - c5))
    rw [abs_neg] at h4
    have h5 := mul_le_mul_of_nonneg_right hc hρ
    nlinarith

lemma tm_add {z : Fin 6 → ℝ} {ρ f g f0 g0 qf εf a0 a1 a2 a3 a4 a5 γf qg εg b0 b1 b2 b3 b4 b5 γg
      q ε c0 c1 c2 c3 c4 c5 γ : ℝ}
    (hz : ∀ i, |z i| ≤ ρ) (hρ : 0 ≤ ρ)
    (hf : TM z ρ f f0 qf εf a0 a1 a2 a3 a4 a5 γf) (hg : TM z ρ g g0 qg εg b0 b1 b2 b3 b4 b5 γg)
    (he : |qf + qg - q| + εf + εg ≤ ε)
    (hc : |a0 + b0 - c0| + |a1 + b1 - c1| + |a2 + b2 - c2| + |a3 + b3 - c3| + |a4 + b4 - c4|
      + |a5 + b5 - c5| + γf + γg ≤ γ) :
    TM z ρ (f + g) (f0 + g0) q ε c0 c1 c2 c3 c4 c5 γ := by
  obtain ⟨hf1, hf2, hf3⟩ := hf
  obtain ⟨hg1, hg2, hg3⟩ := hg
  refine ⟨?_, ?_, le_trans (by apply_rules [add_nonneg, abs_nonneg]) hc⟩
  · have e : f0 + g0 - q = (f0 - qf) + (g0 - qg) + (qf + qg - q) := by ring
    rw [e]
    have := abs_add_three (f0 - qf) (g0 - qg) (qf + qg - q)
    linarith
  · have e : f + g - (f0 + g0) - lin z c0 c1 c2 c3 c4 c5
        = (f - f0 - lin z a0 a1 a2 a3 a4 a5) + (g - g0 - lin z b0 b1 b2 b3 b4 b5)
          + lin z (a0 + b0 - c0) (a1 + b1 - c1) (a2 + b2 - c2) (a3 + b3 - c3) (a4 + b4 - c4)
            (a5 + b5 - c5) := by unfold lin; ring
    rw [e]
    have h3 := lin_le hz (a0 + b0 - c0) (a1 + b1 - c1) (a2 + b2 - c2) (a3 + b3 - c3)
      (a4 + b4 - c4) (a5 + b5 - c5)
    have h4 := abs_add_three (f - f0 - lin z a0 a1 a2 a3 a4 a5) (g - g0 - lin z b0 b1 b2 b3 b4 b5)
      (lin z (a0 + b0 - c0) (a1 + b1 - c1) (a2 + b2 - c2) (a3 + b3 - c3) (a4 + b4 - c4)
        (a5 + b5 - c5))
    have h5 := mul_le_mul_of_nonneg_right hc hρ
    nlinarith

lemma tm_sub {z : Fin 6 → ℝ} {ρ f g f0 g0 qf εf a0 a1 a2 a3 a4 a5 γf qg εg b0 b1 b2 b3 b4 b5 γg
      q ε c0 c1 c2 c3 c4 c5 γ : ℝ}
    (hz : ∀ i, |z i| ≤ ρ) (hρ : 0 ≤ ρ)
    (hf : TM z ρ f f0 qf εf a0 a1 a2 a3 a4 a5 γf) (hg : TM z ρ g g0 qg εg b0 b1 b2 b3 b4 b5 γg)
    (he : |qf + -qg - q| + εf + εg ≤ ε)
    (hc : |a0 + -b0 - c0| + |a1 + -b1 - c1| + |a2 + -b2 - c2| + |a3 + -b3 - c3|
      + |a4 + -b4 - c4| + |a5 + -b5 - c5| + γf + γg ≤ γ) :
    TM z ρ (f - g) (f0 - g0) q ε c0 c1 c2 c3 c4 c5 γ := by
  have h := tm_add hz hρ hf (tm_neg hg) he hc
  rw [sub_eq_add_neg f, sub_eq_add_neg f0]
  exact h

/-- Products. -/
lemma tm_mul {z : Fin 6 → ℝ} {ρ R f g f0 g0 qf εf a0 a1 a2 a3 a4 a5 γf qg εg b0 b1 b2 b3 b4 b5 γg
      q ε c0 c1 c2 c3 c4 c5 γ : ℝ}
    (hz : ∀ i, |z i| ≤ ρ) (hρ : 0 ≤ ρ) (hR : ρ ≤ R)
    (hf : TM z ρ f f0 qf εf a0 a1 a2 a3 a4 a5 γf) (hg : TM z ρ g g0 qg εg b0 b1 b2 b3 b4 b5 γg)
    (he : |qf * qg - q| + εf * |qg| + |qf| * εg + εf * εg ≤ ε)
    (hc : |qf * b0 + qg * a0 - c0| + |qf * b1 + qg * a1 - c1| + |qf * b2 + qg * a2 - c2|
      + |qf * b3 + qg * a3 - c3| + |qf * b4 + qg * a4 - c4| + |qf * b5 + qg * a5 - c5|
      + εf * (|b0| + |b1| + |b2| + |b3| + |b4| + |b5|) + (|qf| + εf) * γg
      + εg * (|a0| + |a1| + |a2| + |a3| + |a4| + |a5|) + (|qg| + εg) * γf
      + ((|a0| + |a1| + |a2| + |a3| + |a4| + |a5|) + γf)
        * ((|b0| + |b1| + |b2| + |b3| + |b4| + |b5|) + γg) * R ≤ γ) :
    TM z ρ (f * g) (f0 * g0) q ε c0 c1 c2 c3 c4 c5 γ := by
  obtain ⟨hf1, hf2, hγf0⟩ := hf
  obtain ⟨hg1, hg2, hγg0⟩ := hg
  have hR0 : 0 ≤ R := hρ.trans hR
  have hLf' := lin_le hz a0 a1 a2 a3 a4 a5
  have hLg' := lin_le hz b0 b1 b2 b3 b4 b5
  have e : f * g - f0 * g0 - lin z c0 c1 c2 c3 c4 c5
      = (f0 - qf) * lin z b0 b1 b2 b3 b4 b5 + f0 * (g - g0 - lin z b0 b1 b2 b3 b4 b5)
        + (g0 - qg) * lin z a0 a1 a2 a3 a4 a5 + g0 * (f - f0 - lin z a0 a1 a2 a3 a4 a5)
        + (f - f0) * (g - g0)
        + lin z (qf * b0 + qg * a0 - c0) (qf * b1 + qg * a1 - c1) (qf * b2 + qg * a2 - c2)
          (qf * b3 + qg * a3 - c3) (qf * b4 + qg * a4 - c4) (qf * b5 + qg * a5 - c5) := by
    simp only [lin]; ring
  have hdf' : f - f0 = (f - f0 - lin z a0 a1 a2 a3 a4 a5) + lin z a0 a1 a2 a3 a4 a5 := by ring
  have hdg' : g - g0 = (g - g0 - lin z b0 b1 b2 b3 b4 b5) + lin z b0 b1 b2 b3 b4 b5 := by ring
  generalize lin z a0 a1 a2 a3 a4 a5 = Lf at hLf' hf2 e hdf'
  generalize lin z b0 b1 b2 b3 b4 b5 = Lg at hLg' hg2 e hdg'
  have hlfn : 0 ≤ |a0| + |a1| + |a2| + |a3| + |a4| + |a5| := by positivity
  have hlgn : 0 ≤ |b0| + |b1| + |b2| + |b3| + |b4| + |b5| := by positivity
  generalize |a0| + |a1| + |a2| + |a3| + |a4| + |a5| = lf at hLf' hc hlfn
  generalize |b0| + |b1| + |b2| + |b3| + |b4| + |b5| = lg at hLg' hc hlgn
  have hεf : 0 ≤ εf := (abs_nonneg _).trans hf1
  have hεg : 0 ≤ εg := (abs_nonneg _).trans hg1
  have hγf : 0 ≤ γf * ρ := (abs_nonneg _).trans hf2
  have hγg : 0 ≤ γg * ρ := (abs_nonneg _).trans hg2
  have hlf0 : 0 ≤ lf * ρ := (abs_nonneg _).trans hLf'
  have hlg0 : 0 ≤ lg * ρ := (abs_nonneg _).trans hLg'
  have hf0 : |f0| ≤ |qf| + εf := by
    have := abs_add_le (f0 - qf) qf; rw [sub_add_cancel] at this; linarith
  have hg0 : |g0| ≤ |qg| + εg := by
    have := abs_add_le (g0 - qg) qg; rw [sub_add_cancel] at this; linarith
  have hdf : |f - f0| ≤ lf * ρ + γf * ρ := by
    have := abs_add_le (f - f0 - Lf) Lf; rw [← hdf'] at this; linarith
  have hdg : |g - g0| ≤ lg * ρ + γg * ρ := by
    have := abs_add_le (g - g0 - Lg) Lg; rw [← hdg'] at this; linarith
  refine ⟨?_, ?_, le_trans (by apply_rules [add_nonneg, mul_nonneg, abs_nonneg]) hc⟩
  · have e : f0 * g0 - q = (f0 - qf) * g0 + qf * (g0 - qg) + (qf * qg - q) := by ring
    rw [e]
    have h1 := abs_add_three ((f0 - qf) * g0) (qf * (g0 - qg)) (qf * qg - q)
    have h2 : |(f0 - qf) * g0| ≤ εf * (|qg| + εg) := by
      rw [abs_mul]; exact mul_le_mul hf1 hg0 (abs_nonneg _) hεf
    have h3 : |qf * (g0 - qg)| ≤ |qf| * εg := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hg1 (abs_nonneg _)
    nlinarith
  · rw [e]
    have t6 := abs6 ((f0 - qf) * Lg) (f0 * (g - g0 - Lg)) ((g0 - qg) * Lf) (g0 * (f - f0 - Lf))
      ((f - f0) * (g - g0))
      (lin z (qf * b0 + qg * a0 - c0) (qf * b1 + qg * a1 - c1) (qf * b2 + qg * a2 - c2)
            (qf * b3 + qg * a3 - c3) (qf * b4 + qg * a4 - c4) (qf * b5 + qg * a5 - c5))
    have b1' : |(f0 - qf) * Lg| ≤ εf * (lg * ρ) := by
      rw [abs_mul]; exact mul_le_mul hf1 hLg' (abs_nonneg _) hεf
    have b2' : |f0 * (g - g0 - Lg)| ≤ (|qf| + εf) * (γg * ρ) := by
      rw [abs_mul]; exact mul_le_mul hf0 hg2 (abs_nonneg _) (add_nonneg (abs_nonneg _) hεf)
    have b3' : |(g0 - qg) * Lf| ≤ εg * (lf * ρ) := by
      rw [abs_mul]; exact mul_le_mul hg1 hLf' (abs_nonneg _) hεg
    have b4' : |g0 * (f - f0 - Lf)| ≤ (|qg| + εg) * (γf * ρ) := by
      rw [abs_mul]; exact mul_le_mul hg0 hf2 (abs_nonneg _) (add_nonneg (abs_nonneg _) hεg)
    have b5' : |(f - f0) * (g - g0)| ≤ (lf + γf) * (lg + γg) * R * ρ := by
      rw [abs_mul]
      have hρR : ρ * ρ ≤ R * ρ := mul_le_mul_of_nonneg_right hR hρ
      calc |f - f0| * |g - g0| ≤ (lf * ρ + γf * ρ) * (lg * ρ + γg * ρ) :=
            mul_le_mul hdf hdg (abs_nonneg _) (by linarith)
        _ = (lf + γf) * (lg + γg) * (ρ * ρ) := by ring
        _ ≤ (lf + γf) * (lg + γg) * (R * ρ) :=
            mul_le_mul_of_nonneg_left hρR (mul_nonneg (by linarith) (by linarith))
        _ = (lf + γf) * (lg + γg) * R * ρ := by ring
    have b6' := lin_le hz (qf * b0 + qg * a0 - c0) (qf * b1 + qg * a1 - c1)
      (qf * b2 + qg * a2 - c2) (qf * b3 + qg * a3 - c3) (qf * b4 + qg * a4 - c4)
      (qf * b5 + qg * a5 - c5)
    have h5 := mul_le_mul_of_nonneg_right hc hρ
    have h6 : (|qf * b0 + qg * a0 - c0| + |qf * b1 + qg * a1 - c1| + |qf * b2 + qg * a2 - c2|
      + |qf * b3 + qg * a3 - c3| + |qf * b4 + qg * a4 - c4| + |qf * b5 + qg * a5 - c5|
      + εf * lg + (|qf| + εf) * γg + εg * lf + (|qg| + εg) * γf + (lf + γf) * (lg + γg) * R) * ρ
      = (|qf * b0 + qg * a0 - c0| + |qf * b1 + qg * a1 - c1| + |qf * b2 + qg * a2 - c2|
      + |qf * b3 + qg * a3 - c3| + |qf * b4 + qg * a4 - c4| + |qf * b5 + qg * a5 - c5|) * ρ
      + εf * (lg * ρ) + (|qf| + εf) * (γg * ρ) + εg * (lf * ρ) + (|qg| + εg) * (γf * ρ)
      + (lf + γf) * (lg + γg) * R * ρ := by ring
    linarith

lemma tm_pow2 {z : Fin 6 → ℝ} {ρ R f f0 qf εf a0 a1 a2 a3 a4 a5 γf q ε c0 c1 c2 c3 c4 c5 γ : ℝ}
    (hz : ∀ i, |z i| ≤ ρ) (hρ : 0 ≤ ρ) (hR : ρ ≤ R)
    (hf : TM z ρ f f0 qf εf a0 a1 a2 a3 a4 a5 γf)
    (he : |qf * qf - q| + εf * |qf| + |qf| * εf + εf * εf ≤ ε)
    (hc : |qf * a0 + qf * a0 - c0| + |qf * a1 + qf * a1 - c1| + |qf * a2 + qf * a2 - c2|
      + |qf * a3 + qf * a3 - c3| + |qf * a4 + qf * a4 - c4| + |qf * a5 + qf * a5 - c5|
      + εf * (|a0| + |a1| + |a2| + |a3| + |a4| + |a5|) + (|qf| + εf) * γf
      + εf * (|a0| + |a1| + |a2| + |a3| + |a4| + |a5|) + (|qf| + εf) * γf
      + ((|a0| + |a1| + |a2| + |a3| + |a4| + |a5|) + γf)
        * ((|a0| + |a1| + |a2| + |a3| + |a4| + |a5|) + γf) * R ≤ γ) :
    TM z ρ (f ^ 2) (f0 ^ 2) q ε c0 c1 c2 c3 c4 c5 γ := by
  rw [sq, sq]; exact tm_mul hz hρ hR hf hf he hc

lemma tm_pow_succ {n : ℕ} {z : Fin 6 → ℝ} {ρ R f f0 qf εf a0 a1 a2 a3 a4 a5 γf qg εg
      b0 b1 b2 b3 b4 b5 γg q ε c0 c1 c2 c3 c4 c5 γ : ℝ}
    (hz : ∀ i, |z i| ≤ ρ) (hρ : 0 ≤ ρ) (hR : ρ ≤ R)
    (hf : TM z ρ (f ^ n) (f0 ^ n) qf εf a0 a1 a2 a3 a4 a5 γf)
    (hg : TM z ρ f f0 qg εg b0 b1 b2 b3 b4 b5 γg)
    (he : |qf * qg - q| + εf * |qg| + |qf| * εg + εf * εg ≤ ε)
    (hc : |qf * b0 + qg * a0 - c0| + |qf * b1 + qg * a1 - c1| + |qf * b2 + qg * a2 - c2|
      + |qf * b3 + qg * a3 - c3| + |qf * b4 + qg * a4 - c4| + |qf * b5 + qg * a5 - c5|
      + εf * (|b0| + |b1| + |b2| + |b3| + |b4| + |b5|) + (|qf| + εf) * γg
      + εg * (|a0| + |a1| + |a2| + |a3| + |a4| + |a5|) + (|qg| + εg) * γf
      + ((|a0| + |a1| + |a2| + |a3| + |a4| + |a5|) + γf)
        * ((|b0| + |b1| + |b2| + |b3| + |b4| + |b5|) + γg) * R ≤ γ) :
    TM z ρ (f ^ (n + 1)) (f0 ^ (n + 1)) q ε c0 c1 c2 c3 c4 c5 γ := by
  rw [pow_succ, pow_succ]; exact tm_mul hz hρ hR hf hg he hc

lemma abs_div_le {x y A B : ℝ} (hx : |x| ≤ A) (hB : 0 < B) (hy : B ≤ |y|) : |x / y| ≤ A / B := by
  rw [abs_div]; exact div_le_div₀ ((abs_nonneg _).trans hx) hx hB hy

/-- Inverses, for a positive centre. -/
lemma tm_inv {z : Fin 6 → ℝ} {ρ R f f0 q ε a0 a1 a2 a3 a4 a5 γf q' ε' c0 c1 c2 c3 c4 c5 γ : ℝ}
    (hz : ∀ i, |z i| ≤ ρ) (hρ : 0 ≤ ρ) (hR : ρ ≤ R)
    (hf : TM z ρ f f0 q ε a0 a1 a2 a3 a4 a5 γf)
    (hm : 0 < q - ε - ((|a0| + |a1| + |a2| + |a3| + |a4| + |a5|) + γf) * R)
    (he : |1 / q - q'| + ε / ((q - ε) * q) ≤ ε')
    (hc : |-a0 / q ^ 2 - c0| + |-a1 / q ^ 2 - c1| + |-a2 / q ^ 2 - c2| + |-a3 / q ^ 2 - c3|
      + |-a4 / q ^ 2 - c4| + |-a5 / q ^ 2 - c5|
      + (|a0| + |a1| + |a2| + |a3| + |a4| + |a5|) * (ε * (2 * q + ε) / ((q - ε) ^ 2 * q ^ 2))
      + γf / (q - ε) ^ 2
      + ((|a0| + |a1| + |a2| + |a3| + |a4| + |a5|) + γf) ^ 2 * R
        / ((q - ε - ((|a0| + |a1| + |a2| + |a3| + |a4| + |a5|) + γf) * R) * (q - ε) ^ 2) ≤ γ) :
    TM z ρ f⁻¹ f0⁻¹ q' ε' c0 c1 c2 c3 c4 c5 γ := by
  unfold TM at hf ⊢
  obtain ⟨h1, h2, hγf0⟩ := hf
  have hR0 : 0 ≤ R := hρ.trans hR
  have hε : 0 ≤ ε := (abs_nonneg _).trans h1
  have hLf' := lin_le hz a0 a1 a2 a3 a4 a5
  have hlfn : 0 ≤ |a0| + |a1| + |a2| + |a3| + |a4| + |a5| := by positivity
  have hT2 := lin_le hz (-a0 / q ^ 2 - c0) (-a1 / q ^ 2 - c1) (-a2 / q ^ 2 - c2)
    (-a3 / q ^ 2 - c3) (-a4 / q ^ 2 - c4) (-a5 / q ^ 2 - c5)
  have e2 : lin z (-a0 / q ^ 2 - c0) (-a1 / q ^ 2 - c1) (-a2 / q ^ 2 - c2)
      (-a3 / q ^ 2 - c3) (-a4 / q ^ 2 - c4) (-a5 / q ^ 2 - c5)
      = -lin z a0 a1 a2 a3 a4 a5 / q ^ 2 - lin z c0 c1 c2 c3 c4 c5 := by
    unfold lin; ring
  rw [e2] at hT2
  generalize lin z a0 a1 a2 a3 a4 a5 = Lf at hLf' h2 hT2
  generalize lin z c0 c1 c2 c3 c4 c5 = Lc at hT2 ⊢
  generalize |a0| + |a1| + |a2| + |a3| + |a4| + |a5| = lf at hLf' hc hlfn hm
  have hSn : 0 ≤ |-a0 / q ^ 2 - c0| + |-a1 / q ^ 2 - c1| + |-a2 / q ^ 2 - c2| + |-a3 / q ^ 2 - c3|
      + |-a4 / q ^ 2 - c4| + |-a5 / q ^ 2 - c5| := by positivity
  generalize |-a0 / q ^ 2 - c0| + |-a1 / q ^ 2 - c1| + |-a2 / q ^ 2 - c2| + |-a3 / q ^ 2 - c3|
      + |-a4 / q ^ 2 - c4| + |-a5 / q ^ 2 - c5| = S at hT2 hc hSn
  obtain ⟨hq1, hq2⟩ := abs_le.mp h1
  have hlR : 0 ≤ (lf + γf) * R := mul_nonneg (add_nonneg hlfn hγf0) hR0
  have hqe : 0 < q - ε := by linarith
  have hq : 0 < q := by linarith
  have hf0 : 0 < f0 := by linarith
  have hd : |f - f0| ≤ (lf + γf) * ρ := by
    have := abs_add_le (f - f0 - Lf) Lf
    rw [sub_add_cancel] at this; nlinarith
  have hdR : (lf + γf) * ρ ≤ (lf + γf) * R := mul_le_mul_of_nonneg_left hR (add_nonneg hlfn hγf0)
  have hfm : q - ε - (lf + γf) * R ≤ f := by
    have := (abs_le.mp hd).1; linarith
  have hfpos : 0 < f := by linarith
  have hγ : 0 ≤ γ := le_trans (add_nonneg (add_nonneg (add_nonneg hSn
    (mul_nonneg hlfn (div_nonneg (mul_nonneg hε (by linarith))
      (mul_pos (pow_pos hqe 2) (pow_pos hq 2)).le)))
    (div_nonneg hγf0 (pow_pos hqe 2).le))
    (div_nonneg (mul_nonneg (sq_nonneg _) hR0) (mul_pos hm (pow_pos hqe 2)).le)) hc
  refine ⟨?_, ?_, hγ⟩
  · have e : f0⁻¹ - q' = (q - f0) / (f0 * q) + (1 / q - q') := by field_simp; ring
    rw [e]
    have h3 : |(q - f0) / (f0 * q)| ≤ ε / ((q - ε) * q) := by
      apply abs_div_le (by rw [abs_sub_comm]; exact h1) (mul_pos hqe hq)
      rw [abs_of_pos (mul_pos hf0 hq)]
      exact mul_le_mul_of_nonneg_right (by linarith) hq.le
    have := abs_add_le ((q - f0) / (f0 * q)) (1 / q - q')
    linarith
  · have e : f⁻¹ - f0⁻¹ - Lc = -Lf * (q ^ 2 - f0 ^ 2) / (f0 ^ 2 * q ^ 2)
        + (-Lf / q ^ 2 - Lc) + -(f - f0 - Lf) / f0 ^ 2 + (f - f0) ^ 2 / (f * f0 ^ 2) := by
      field_simp; ring
    rw [e]
    have t1 : |-Lf * (q ^ 2 - f0 ^ 2) / (f0 ^ 2 * q ^ 2)|
        ≤ lf * (ε * (2 * q + ε) / ((q - ε) ^ 2 * q ^ 2)) * ρ := by
      rw [mul_div_assoc, abs_mul, abs_neg]
      have hn : |q ^ 2 - f0 ^ 2| ≤ ε * (2 * q + ε) := by
        rw [show q ^ 2 - f0 ^ 2 = (q - f0) * (q + f0) by ring, abs_mul,
          abs_of_pos (by linarith : 0 < q + f0)]
        exact mul_le_mul (by rw [abs_sub_comm]; exact h1) (by linarith) (by linarith) hε
      have hk : |(q ^ 2 - f0 ^ 2) / (f0 ^ 2 * q ^ 2)| ≤ ε * (2 * q + ε) / ((q - ε) ^ 2 * q ^ 2) := by
        apply abs_div_le hn (mul_pos (pow_pos hqe 2) (pow_pos hq 2))
        rw [abs_of_pos (mul_pos (pow_pos hf0 2) (pow_pos hq 2))]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hqe.le (by linarith) 2) (by positivity)
      calc |Lf| * |(q ^ 2 - f0 ^ 2) / (f0 ^ 2 * q ^ 2)|
          ≤ (lf * ρ) * (ε * (2 * q + ε) / ((q - ε) ^ 2 * q ^ 2)) :=
            mul_le_mul hLf' hk (abs_nonneg _) ((abs_nonneg _).trans hLf')
        _ = _ := by ring
    have t3 : |-(f - f0 - Lf) / f0 ^ 2| ≤ γf / (q - ε) ^ 2 * ρ := by
      rw [div_mul_eq_mul_div]
      apply abs_div_le (by rw [abs_neg]; exact h2) (pow_pos hqe 2)
      rw [abs_of_pos (pow_pos hf0 2)]
      exact pow_le_pow_left₀ hqe.le (by linarith) 2
    have t4 : |(f - f0) ^ 2 / (f * f0 ^ 2)|
        ≤ (lf + γf) ^ 2 * R / ((q - ε - (lf + γf) * R) * (q - ε) ^ 2) * ρ := by
      rw [div_mul_eq_mul_div]
      apply abs_div_le _ (mul_pos hm (pow_pos hqe 2))
      · rw [abs_of_pos (mul_pos hfpos (pow_pos hf0 2))]
        exact mul_le_mul hfm (pow_le_pow_left₀ hqe.le (by linarith) 2) (by positivity) hfpos.le
      · rw [abs_of_nonneg (sq_nonneg _)]
        have h5 : (f - f0) ^ 2 ≤ ((lf + γf) * ρ) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
        have h6 : ((lf + γf) * ρ) ^ 2 ≤ (lf + γf) ^ 2 * R * ρ := by
          have : ((lf + γf) * ρ) ^ 2 = (lf + γf) ^ 2 * ρ * ρ := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (sq_nonneg _)) hρ
        linarith
    have t6 := abs_add_three (-Lf * (q ^ 2 - f0 ^ 2) / (f0 ^ 2 * q ^ 2) + (-Lf / q ^ 2 - Lc))
      (-(f - f0 - Lf) / f0 ^ 2) ((f - f0) ^ 2 / (f * f0 ^ 2))
    have t7 := abs_add_le (-Lf * (q ^ 2 - f0 ^ 2) / (f0 ^ 2 * q ^ 2)) (-Lf / q ^ 2 - Lc)
    have h5 := mul_le_mul_of_nonneg_right hc hρ
    have h6 : (S + lf * (ε * (2 * q + ε) / ((q - ε) ^ 2 * q ^ 2)) + γf / (q - ε) ^ 2
        + (lf + γf) ^ 2 * R / ((q - ε - (lf + γf) * R) * (q - ε) ^ 2)) * ρ
        = S * ρ + lf * (ε * (2 * q + ε) / ((q - ε) ^ 2 * q ^ 2)) * ρ + γf / (q - ε) ^ 2 * ρ
          + (lf + γf) ^ 2 * R / ((q - ε - (lf + γf) * R) * (q - ε) ^ 2) * ρ := by ring
    linarith

/-- Square roots, for a positive centre; `s` approximates the square root of the centre. -/
lemma tm_sqrt {z : Fin 6 → ℝ} {ρ R f f0 q ε a0 a1 a2 a3 a4 a5 γf s ε' c0 c1 c2 c3 c4 c5 γ : ℝ}
    (hz : ∀ i, |z i| ≤ ρ) (hρ : 0 ≤ ρ) (hR : ρ ≤ R)
    (hf : TM z ρ f f0 q ε a0 a1 a2 a3 a4 a5 γf)
    (hs0 : 0 < s) (hs : 0 < s - ε')
    (hm : 0 < q - ε - ((|a0| + |a1| + |a2| + |a3| + |a4| + |a5|) + γf) * R)
    (he : (ε + |q - s ^ 2|) / s ≤ ε')
    (hc : |a0 / (2 * s) - c0| + |a1 / (2 * s) - c1| + |a2 / (2 * s) - c2| + |a3 / (2 * s) - c3|
      + |a4 / (2 * s) - c4| + |a5 / (2 * s) - c5|
      + (|a0| + |a1| + |a2| + |a3| + |a4| + |a5|) * (ε' / (2 * s * (s - ε')))
      + γf / (2 * (s - ε'))
      + ((|a0| + |a1| + |a2| + |a3| + |a4| + |a5|) + γf) ^ 2 * R / (2 * (s - ε') ^ 3) ≤ γ) :
    TM z ρ (√f) (√f0) s ε' c0 c1 c2 c3 c4 c5 γ := by
  unfold TM at hf ⊢
  obtain ⟨h1, h2, hγf0⟩ := hf
  have hR0 : 0 ≤ R := hρ.trans hR
  have hε : 0 ≤ ε := (abs_nonneg _).trans h1
  have hLf' := lin_le hz a0 a1 a2 a3 a4 a5
  have hlfn : 0 ≤ |a0| + |a1| + |a2| + |a3| + |a4| + |a5| := by positivity
  have hT2 := lin_le hz (a0 / (2 * s) - c0) (a1 / (2 * s) - c1) (a2 / (2 * s) - c2)
    (a3 / (2 * s) - c3) (a4 / (2 * s) - c4) (a5 / (2 * s) - c5)
  have e2 : lin z (a0 / (2 * s) - c0) (a1 / (2 * s) - c1) (a2 / (2 * s) - c2)
      (a3 / (2 * s) - c3) (a4 / (2 * s) - c4) (a5 / (2 * s) - c5)
      = lin z a0 a1 a2 a3 a4 a5 / (2 * s) - lin z c0 c1 c2 c3 c4 c5 := by
    unfold lin; ring
  rw [e2] at hT2
  generalize lin z a0 a1 a2 a3 a4 a5 = Lf at hLf' h2 hT2
  generalize lin z c0 c1 c2 c3 c4 c5 = Lc at hT2 ⊢
  generalize |a0| + |a1| + |a2| + |a3| + |a4| + |a5| = lf at hLf' hc hlfn hm
  have hSn : 0 ≤ |a0 / (2 * s) - c0| + |a1 / (2 * s) - c1| + |a2 / (2 * s) - c2|
      + |a3 / (2 * s) - c3| + |a4 / (2 * s) - c4| + |a5 / (2 * s) - c5| := by positivity
  generalize |a0 / (2 * s) - c0| + |a1 / (2 * s) - c1| + |a2 / (2 * s) - c2|
      + |a3 / (2 * s) - c3| + |a4 / (2 * s) - c4| + |a5 / (2 * s) - c5| = S at hT2 hc hSn
  obtain ⟨hq1, hq2⟩ := abs_le.mp h1
  have hlR : 0 ≤ (lf + γf) * R := mul_nonneg (add_nonneg hlfn hγf0) hR0
  have hf0 : 0 < f0 := by linarith
  have hd : |f - f0| ≤ (lf + γf) * ρ := by
    have := abs_add_le (f - f0 - Lf) Lf
    rw [sub_add_cancel] at this; nlinarith
  have hfm : q - ε - (lf + γf) * R ≤ f := by
    have hdR : (lf + γf) * ρ ≤ (lf + γf) * R :=
      mul_le_mul_of_nonneg_left hR (add_nonneg hlfn hγf0)
    have := (abs_le.mp hd).1; linarith
  have hfpos : 0 < f := by linarith
  set σ := √f0 with hσ
  set τ := √f with hτ
  have hσ2 : σ ^ 2 = f0 := Real.sq_sqrt hf0.le
  have hτ2 : τ ^ 2 = f := Real.sq_sqrt hfpos.le
  have hσp : 0 < σ := Real.sqrt_pos.mpr hf0
  have hτp : 0 < τ := Real.sqrt_pos.mpr hfpos
  have hc1 : |σ - s| ≤ ε' := by
    have e : σ - s = (f0 - s ^ 2) / (σ + s) := by
      rw [← hσ2]; field_simp; ring
    rw [e]
    have hn : |f0 - s ^ 2| ≤ ε + |q - s ^ 2| := by
      have := abs_add_le (f0 - q) (q - s ^ 2)
      rw [show f0 - q + (q - s ^ 2) = f0 - s ^ 2 by ring] at this; linarith
    refine le_trans (abs_div_le hn hs0 ?_) he
    rw [abs_of_pos (by linarith)]; linarith
  have hσs : s - ε' ≤ σ := by linarith [(abs_le.mp hc1).1]
  have hε' : 0 ≤ ε' := (abs_nonneg _).trans hc1
  have hγ : 0 ≤ γ := le_trans (add_nonneg (add_nonneg (add_nonneg hSn
    (mul_nonneg hlfn (div_nonneg hε' (mul_pos (mul_pos two_pos hs0) hs).le)))
    (div_nonneg hγf0 (mul_pos two_pos hs).le))
    (div_nonneg (mul_nonneg (sq_nonneg _) hR0) (mul_pos two_pos (pow_pos hs 3)).le)) hc
  refine ⟨hc1, ?_, hγ⟩
  have e : τ - σ - Lc = Lf * ((s - σ) / (2 * σ * s)) + (Lf / (2 * s) - Lc)
      + (f - f0 - Lf) / (2 * σ) - (f - f0) ^ 2 / (2 * σ * (τ + σ) ^ 2) := by
    rw [← hσ2, ← hτ2]
    field_simp
    ring
  rw [e]
  have t1 : |Lf * ((s - σ) / (2 * σ * s))| ≤ lf * (ε' / (2 * s * (s - ε'))) * ρ := by
    rw [abs_mul]
    have hk : |(s - σ) / (2 * σ * s)| ≤ ε' / (2 * s * (s - ε')) := by
      apply abs_div_le (by rw [abs_sub_comm]; exact hc1) (mul_pos (mul_pos two_pos hs0) hs)
      rw [abs_of_pos (mul_pos (mul_pos two_pos hσp) hs0)]
      calc 2 * s * (s - ε') ≤ 2 * s * σ := mul_le_mul_of_nonneg_left hσs (by linarith)
        _ = 2 * σ * s := by ring
    calc |Lf| * |(s - σ) / (2 * σ * s)| ≤ (lf * ρ) * (ε' / (2 * s * (s - ε'))) :=
          mul_le_mul hLf' hk (abs_nonneg _) ((abs_nonneg _).trans hLf')
      _ = _ := by ring
  have t3 : |(f - f0 - Lf) / (2 * σ)| ≤ γf / (2 * (s - ε')) * ρ := by
    rw [div_mul_eq_mul_div]
    apply abs_div_le h2 (by linarith)
    rw [abs_of_pos (by linarith)]; linarith
  have t4 : |(f - f0) ^ 2 / (2 * σ * (τ + σ) ^ 2)| ≤ (lf + γf) ^ 2 * R / (2 * (s - ε') ^ 3) * ρ := by
    rw [div_mul_eq_mul_div]
    apply abs_div_le _ (mul_pos two_pos (pow_pos hs 3))
    · rw [abs_of_pos (mul_pos (mul_pos two_pos hσp) (pow_pos (add_pos hτp hσp) 2))]
      have h7 : (s - ε') ^ 2 ≤ (τ + σ) ^ 2 := pow_le_pow_left₀ hs.le (by linarith) 2
      have h8 : 2 * (s - ε') ^ 3 = 2 * (s - ε') * (s - ε') ^ 2 := by ring
      rw [h8]
      exact mul_le_mul (by linarith) h7 (by positivity) (by linarith)
    · rw [abs_of_nonneg (sq_nonneg _)]
      have h5 : (f - f0) ^ 2 ≤ ((lf + γf) * ρ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
      have h6 : ((lf + γf) * ρ) ^ 2 ≤ (lf + γf) ^ 2 * R * ρ := by
        have : ((lf + γf) * ρ) ^ 2 = (lf + γf) ^ 2 * ρ * ρ := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (sq_nonneg _)) hρ
      linarith
  have t6 := abs_add_three (Lf * ((s - σ) / (2 * σ * s)) + (Lf / (2 * s) - Lc))
    ((f - f0 - Lf) / (2 * σ)) (-((f - f0) ^ 2 / (2 * σ * (τ + σ) ^ 2)))
  have t7 := abs_add_le (Lf * ((s - σ) / (2 * σ * s))) (Lf / (2 * s) - Lc)
  rw [abs_neg] at t6
  rw [sub_eq_add_neg _ ((f - f0) ^ 2 / (2 * σ * (τ + σ) ^ 2))]
  have h5 := mul_le_mul_of_nonneg_right hc hρ
  have h6 : (S + lf * (ε' / (2 * s * (s - ε'))) + γf / (2 * (s - ε'))
      + (lf + γf) ^ 2 * R / (2 * (s - ε') ^ 3)) * ρ
      = S * ρ + lf * (ε' / (2 * s * (s - ε'))) * ρ + γf / (2 * (s - ε')) * ρ
        + (lf + γf) ^ 2 * R / (2 * (s - ε') ^ 3) * ρ := by ring
  linarith only [t1, t3, t4, t6, t7, hT2, h5, h6]

end CollinearScattering.RadiusEplus
