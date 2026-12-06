import CollinearScattering.PassageEnergy

/-!
# The radial equation in the two-box beam matching

A growing second passage must absorb the exponentially small energy leaving
the first passage. We control the signed logarithmic energy residual uniformly
for all incoming times in a fixed spiral window. The constants also allow the
unmatched boundary data and the bounded flight multiplier to vary.

The main face estimate has no differentiability or uniqueness assumption.
The last lemma uses one-dimensional IVT for frozen auxiliary parameters only.
-/

namespace CollinearScattering.BeamMatchingBounds

open Set Real

/-- A two-ended bound on the scalar ODE coefficient gives a bound for its
logarithmic growth factor. This uses the formalized passage energy theorem. -/
theorem log_transport {g μ : ℝ → ℝ} {T lam c₁ c₂ κ₁ κ₂ : ℝ} (hT : 0 ≤ T)
    (hμ : ContinuousOn μ (Icc 0 T)) (hg : ∀ t ∈ Icc 0 T, HasDerivAt g (μ t * g t) t)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hb : ∀ t ∈ Icc 0 T, |μ t - lam| ≤ c₁ * exp (-κ₁ * t) + c₂ * exp (-κ₂ * (T - t)))
    (h0 : 0 < g 0) :
    0 < g T ∧ |log (g T) - log (g 0) - lam * T| ≤ c₁ / κ₁ + c₂ / κ₂ := by
  have ⟨hl, hr⟩ := growth_of_two_exp hT hμ hg hκ₁ hκ₂ hc₁ hc₂ hb h0.le
  have hp : 0 < g T := lt_of_lt_of_le (mul_pos h0 (exp_pos _)) hl
  have hlo := log_le_log (mul_pos h0 (exp_pos _)) hl
  have hhi := log_le_log hp hr
  rw [log_mul h0.ne' (exp_pos _).ne', log_exp] at hlo hhi
  exact ⟨hp, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Add the two transport errors and the mismatch of the reference end
energies. The finite transition multiplies the first energy by a positive
factor m; its contribution to the bound can be grouped with the end data. -/
theorem two_box_log_error {eIn eOut lIn lOut m a b τ T A B C : ℝ}
    (he : 0 < eOut) (hm : 0 < m)
    (hE : |log eOut - log eIn + a * τ| ≤ A)
    (hL : |log lOut - log lIn - b * T| ≤ B)
    (hM : |log m + log eIn - log lOut| ≤ C) :
    |(log (m * eOut) - log lIn) - (b * T - a * τ)| ≤ A + B + C := by
  rw [log_mul hm.ne' he.ne']
  obtain ⟨he₁, he₂⟩ := abs_le.mp hE
  obtain ⟨hl₁, hl₂⟩ := abs_le.mp hL
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp hM
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- At the two ends of a single common residence-time interval the signed
residuals have opposite signs, with a unit logarithmic margin. Each face
may use different auxiliary parameters and a different Euler time. -/
theorem common_residence_faces {a b H W τ₀ τ₁ τ₂ R₁ R₂ : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b)
    (hτ₁ : |τ₁ - τ₀| ≤ W) (hτ₂ : |τ₂ - τ₀| ≤ W)
    (h₁ : |R₁ - (b * ((a * τ₀ - (H + a * W + 1)) / b) - a * τ₁)| ≤ H)
    (h₂ : |R₂ - (b * ((a * τ₀ + (H + a * W + 1)) / b) - a * τ₂)| ≤ H) :
    R₁ ≤ -1 ∧ 1 ≤ R₂ := by
  have cancel (x : ℝ) : b * (x / b) = x := by field_simp
  rw [cancel] at h₁ h₂
  have hlow := mul_le_mul_of_nonneg_left (abs_le.mp hτ₁).1 ha
  have hhigh := mul_le_mul_of_nonneg_left (abs_le.mp hτ₂).2 ha
  exact ⟨by linarith [(abs_le.mp h₁).2],
    by linarith [(abs_le.mp h₂).1]⟩

/-- Existence for the scalar radial match with all other parameters frozen.
The first residence time and both entering energies may still depend on
the second residence time. Only relative log continuity is needed. -/
theorem exists_residence_match {a b H W τ₀ : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hH : 0 ≤ H) (hW : 0 ≤ W) (τ X Y : ℝ → ℝ)
    (lo hi : ℝ) (hlo : lo = (a * τ₀ - (H + a * W + 1)) / b)
    (hhi : hi = (a * τ₀ + (H + a * W + 1)) / b)
    (hpos : ∀ t ∈ Icc lo hi, 0 < X t ∧ 0 < Y t)
    (hc : ContinuousOn (fun t => log (X t) - log (Y t)) (Icc lo hi))
    (hτ : ∀ t ∈ Icc lo hi, |τ t - τ₀| ≤ W)
    (hr : ∀ t ∈ Icc lo hi, |(log (X t) - log (Y t)) - (b * t - a * τ t)| ≤ H) :
    ∃ t ∈ Ioo lo hi, X t = Y t := by
  have hs : lo < hi := by
    rw [hlo, hhi]
    apply div_lt_div_of_pos_right _ hb
    linarith [mul_nonneg ha hW]
  have hl := left_mem_Icc.mpr hs.le
  have hh := right_mem_Icc.mpr hs.le
  have h1' := hr lo hl
  have h2' := hr hi hh
  rw [show b * lo = b * ((a * τ₀ - (H + a * W + 1)) / b) by rw [hlo]] at h1'
  rw [show b * hi = b * ((a * τ₀ + (H + a * W + 1)) / b) by rw [hhi]] at h2'
  have hsign := common_residence_faces ha hb (hτ lo hl) (hτ hi hh) h1' h2'
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hs.le hc
    (show (0 : ℝ) ∈ Icc (log (X lo) - log (Y lo)) (log (X hi) - log (Y hi)) from
      ⟨by linarith [hsign.1], by linarith [hsign.2]⟩)
  change log (X x) - log (Y x) = 0 at hx0
  have hxl : lo < x := lt_of_le_of_ne hx.1 (by
    intro h; subst x; linarith [hsign.1])
  have hxh : x < hi := lt_of_le_of_ne hx.2 (by
    intro h; subst x; linarith [hsign.2])
  exact ⟨x, ⟨hxl,hxh⟩, log_injOn_pos (hpos x hx).1 (hpos x hx).2 (sub_eq_zero.mp hx0)⟩

end CollinearScattering.BeamMatchingBounds
