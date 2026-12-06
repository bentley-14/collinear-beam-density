import CollinearScattering.ClusteringAnalysis
import CollinearScattering.ClusteringTopology
import CollinearScattering.ClusteringAlgebra
import CollinearScattering.RestShapes

/-!
# Shape clustering: the reduced theorem

For a solution `y` of
`y' = fieldVec y` on `(-∞, τ₁]`, regular there, with a budget `B` (`B' ≥ Tperp`, `B` bounded
below) and bounds `|v| ≤ V`, `|G/N| ≤ g`, the shape `ζ(y τ)` tends to the set `CCζ` of central
configuration shapes as `τ → -∞`.

Proof: band lemma for `N` (pair 0-2), then for `-P` and `-M` on the half-line where `N < n₂`
(pairs 0-1 and 1-2); the orbit then stays in the compact set `Kset`; the budget lemma gives
`Tperp → 0`, hence `ζ' → 0`; Barbalat gives `fxdot, fydot → 0`, hence `Hr, Hi → 0`; the gauge
`Hsq` on `Kzeta`, whose zeros are central (`zeta_mem_CC_of_H`), gives `infDist → 0`.
-/

namespace CollinearScattering.Clustering

open Set Filter Topology
open CollinearScattering.Reduced

noncomputable section

/-- If `u² ≤ c T` eventually and `T → 0`, then `u → 0`. -/
lemma tendsto_zero_of_sq_le {u T : ℝ → ℝ} {c : ℝ} (hT : Tendsto T atBot (𝓝 0))
    (h : ∀ᶠ τ in atBot, u τ ^ 2 ≤ c * T τ) : Tendsto u atBot (𝓝 0) := by
  have hc : Tendsto (fun τ => c * T τ) atBot (𝓝 0) := by simpa using hT.const_mul c
  have h2 : Tendsto (fun τ => u τ ^ 2) atBot (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun τ => sq_nonneg _) h hc
  have h3 : Tendsto (fun τ => √(u τ ^ 2)) atBot (𝓝 0) := by
    simpa using h2.sqrt
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simp only [Real.sqrt_sq_eq_abs] at h3
  exact h3

/-- From `X = H + c Y + d Z` with `|c| ≤ Cc`, `|d| ≤ Cd`: `|H| ≤ |X| + Cc |Y| + Cd |Z|`. -/
lemma abs_le_of_eq_add {H X c Y d Z Cc Cd : ℝ} (e : X = H + c * Y + d * Z) (hc : |c| ≤ Cc)
    (hd : |d| ≤ Cd) : |H| ≤ |X| + Cc * |Y| + Cd * |Z| := by
  have hH : H = X - c * Y - d * Z := by rw [e]; ring
  have h1 : |c * Y| ≤ Cc * |Y| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  have h2 : |d * Z| ≤ Cd * |Z| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
  rw [hH]
  refine abs_le.mpr ⟨?_, ?_⟩ <;>
    linarith [le_abs_self X, neg_abs_le X, le_abs_self (c * Y), neg_abs_le (c * Y),
      le_abs_self (d * Z), neg_abs_le (d * Z)]

set_option maxHeartbeats 1000000 in
/-- **The reduced clustering theorem** (Theorem "Reduced clustering", section 10 of the paper). -/
theorem reduced_clustering {y : ℝ → Fin 6 → ℝ} {B B' : ℝ → ℝ} {τ₁ V g m : ℝ}
    (hreg : ∀ τ ≤ τ₁, (State.ofVec (y τ)).Regular)
    (hy : ∀ τ ≤ τ₁, HasDerivAt y (fieldVec (y τ)) τ)
    (hB : ∀ τ ≤ τ₁, HasDerivAt B (B' τ) τ)
    (hB' : ∀ τ ≤ τ₁, Tperp (State.ofVec (y τ)) ≤ B' τ)
    (hBm : ∀ τ ≤ τ₁, m ≤ B τ)
    (hv : ∀ τ ≤ τ₁, |(State.ofVec (y τ)).v| ≤ V)
    (hg : ∀ τ ≤ τ₁, |(State.ofVec (y τ)).G / (State.ofVec (y τ)).N| ≤ g) :
    Tendsto (fun τ => Metric.infDist (State.ofVec (y τ)).ζ ShapeLimit.CCζ) atBot (𝓝 0) := by
  have hg0 : 0 ≤ g := (abs_nonneg _).trans (hg τ₁ le_rfl)
  have hb0 := b0_pos
  have hB0 : ∀ τ ≤ τ₁, 0 ≤ B' τ := fun τ hτ => (Tperp_nonneg _).trans (hB' τ hτ)
  -- the constants of the band lemma
  obtain ⟨K0, hK0⟩ : ∃ K : ℝ, K = 1 + g + V ^ 2 / 2 := ⟨_, rfl⟩
  have hK0pos : 0 < K0 := by rw [hK0]; have := sq_nonneg V; linarith
  obtain ⟨n₁, hn₁⟩ : ∃ n : ℝ, n = (K0 / b0) ^ 2 := ⟨_, rfl⟩
  have hn₁0 : 0 ≤ n₁ := by rw [hn₁]; positivity
  obtain ⟨n₂, hn₂⟩ : ∃ n : ℝ, n = n₁ + 1 := ⟨_, rfl⟩
  have hn₂0 : 0 ≤ n₂ := by rw [hn₂]; linarith
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ : ℝ, δ = (K0 ^ 2)⁻¹ := ⟨_, rfl⟩
  have hδ₁pos : 0 < δ₁ := by rw [hδ₁]; exact inv_pos.mpr (pow_pos hK0pos 2)
  obtain ⟨δ₂, hδ₂⟩ : ∃ δ : ℝ, δ = δ₁ / 2 := ⟨_, rfl⟩
  have hδ₂pos : 0 < δ₂ := by rw [hδ₂]; linarith
  -- the pushes: far from the good region, `Tperp ≥ 1`
  have pushN : ∀ τ ≤ τ₁, n₁ ≤ (State.ofVec (y τ)).N → 1 ≤ Tperp (State.ofVec (y τ)) := by
    intro τ hτ h
    exact one_le_Tperp_of_N _ (hv τ hτ) (hg τ hτ) (by rw [← hK0, ← hn₁]; exact h)
  have pushP : ∀ τ ≤ τ₁, (State.ofVec (y τ)).P ≤ δ₁ → 1 ≤ Tperp (State.ofVec (y τ)) := by
    intro τ hτ h
    exact one_le_Tperp_of_P _ (hreg τ hτ) (hv τ hτ) (hg τ hτ) (by rw [← hK0, ← hδ₁]; exact h)
  have pushM : ∀ τ ≤ τ₁, (State.ofVec (y τ)).M ≤ δ₁ → 1 ≤ Tperp (State.ofVec (y τ)) := by
    intro τ hτ h
    exact one_le_Tperp_of_M _ (hreg τ hτ) (hv τ hτ) (hg τ hτ) (by rw [← hK0, ← hδ₁]; exact h)
  -- Application 1: `N < n₂` eventually
  have hCN : 0 ≤ 8 * n₂ ^ 3 := by have := pow_nonneg hn₂0 3; linarith
  have stepN : ∀ᶠ τ in atBot, (State.ofVec (y τ)).N < n₂ := by
    refine eventually_lt_of_band (f := fun τ => (State.ofVec (y τ)).N)
      (f' := fun τ => 2 * (State.ofVec (y τ)).x * (State.ofVec (y τ)).field.x
        + 2 * (State.ofVec (y τ)).y * (State.ofVec (y τ)).field.y)
      (a := n₁) (C := 8 * n₂ ^ 3 + 1) (by rw [hn₂]; linarith) (by linarith)
      (fun τ hτ => hasDerivAt_N_vec (hy τ hτ)) hB hB0 hBm ?_ ?_
    · intro τ hτ h1 h2
      try dsimp only at h1 h2 ⊢
      have hT := pushN τ hτ h1
      have hT0 : 0 ≤ Tperp (State.ofVec (y τ)) := by linarith
      have hN0 : 0 ≤ (State.ofVec (y τ)).N := (State.N_pos _).le
      have hN3 : (State.ofVec (y τ)).N ^ 3 ≤ n₂ ^ 3 := pow_le_pow_left₀ hN0 h2 3
      have hsq := (N_deriv_sq_le (State.ofVec (y τ))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN3 (by norm_num)) hT0)
      exact (Clustering.abs_le_of_sq_le hCN hT hsq).trans
        (mul_le_mul_of_nonneg_left (hB' τ hτ) (by linarith))
    · intro τ hτ h
      exact (pushN τ hτ h).trans (hB' τ hτ)
  obtain ⟨σN, hσN⟩ := eventually_atBot.mp stepN
  -- Application 2: `P > δ₂` and `M > δ₂` eventually, on the half-line where `N < n₂`
  have hCP : 0 ≤ 8 * a0 ^ 2 * δ₁ * n₂ ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) hδ₁pos.le) (sq_nonneg _)
  have stepP : ∀ᶠ τ in atBot, -(State.ofVec (y τ)).P < -δ₂ := by
    refine eventually_lt_of_band (f := fun τ => -(State.ofVec (y τ)).P)
      (f' := fun τ => -(2 * (a0 * (State.ofVec (y τ)).x + b0) * (a0 * (State.ofVec (y τ)).field.x)
        + 2 * (a0 * (State.ofVec (y τ)).y) * (a0 * (State.ofVec (y τ)).field.y)))
      (τ₁ := min σN τ₁) (a := -δ₁) (C := 8 * a0 ^ 2 * δ₁ * n₂ ^ 2 + 1) (m := m)
      (by rw [hδ₂]; linarith) (by linarith)
      (fun τ hτ => (hasDerivAt_P_vec (hy τ (hτ.trans (min_le_right _ _)))).neg)
      (fun τ hτ => hB τ (hτ.trans (min_le_right _ _)))
      (fun τ hτ => hB0 τ (hτ.trans (min_le_right _ _)))
      (fun τ hτ => hBm τ (hτ.trans (min_le_right _ _))) ?_ ?_
    · intro τ hτ h1 h2
      try dsimp only at h1 h2 ⊢
      have hτ1 : τ ≤ τ₁ := hτ.trans (min_le_right _ _)
      have hN : (State.ofVec (y τ)).N ≤ n₂ := (hσN τ (hτ.trans (min_le_left _ _))).le
      have hT := pushP τ hτ1 (by linarith)
      have hT0 : 0 ≤ Tperp (State.ofVec (y τ)) := by linarith
      have hN0 : 0 ≤ (State.ofVec (y τ)).N := (State.N_pos _).le
      have hN2 : (State.ofVec (y τ)).N ^ 2 ≤ n₂ ^ 2 := pow_le_pow_left₀ hN0 hN 2
      have hP0 : 0 ≤ (State.ofVec (y τ)).P := (hreg τ hτ1).1.le
      have hPd : (State.ofVec (y τ)).P ≤ δ₁ := by linarith
      have hmul : 8 * a0 ^ 2 * (State.ofVec (y τ)).P * (State.ofVec (y τ)).N ^ 2
          ≤ 8 * a0 ^ 2 * δ₁ * n₂ ^ 2 := by
        have ha : 0 ≤ 8 * a0 ^ 2 := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left hPd ha) hN2 (sq_nonneg _)
          (mul_nonneg ha hδ₁pos.le)
      have hsq := (P_deriv_sq_le (State.ofVec (y τ))).trans
        (mul_le_mul_of_nonneg_right hmul hT0)
      rw [abs_neg]
      exact (Clustering.abs_le_of_sq_le hCP hT hsq).trans
        (mul_le_mul_of_nonneg_left (hB' τ hτ1) (by linarith))
    · intro τ hτ h
      try dsimp only at h
      have hτ1 : τ ≤ τ₁ := hτ.trans (min_le_right _ _)
      exact (pushP τ hτ1 (by linarith)).trans (hB' τ hτ1)
  have stepM : ∀ᶠ τ in atBot, -(State.ofVec (y τ)).M < -δ₂ := by
    refine eventually_lt_of_band (f := fun τ => -(State.ofVec (y τ)).M)
      (f' := fun τ => -(2 * (a0 * (State.ofVec (y τ)).x - b0) * (a0 * (State.ofVec (y τ)).field.x)
        + 2 * (a0 * (State.ofVec (y τ)).y) * (a0 * (State.ofVec (y τ)).field.y)))
      (τ₁ := min σN τ₁) (a := -δ₁) (C := 8 * a0 ^ 2 * δ₁ * n₂ ^ 2 + 1) (m := m)
      (by rw [hδ₂]; linarith) (by linarith)
      (fun τ hτ => (hasDerivAt_M_vec (hy τ (hτ.trans (min_le_right _ _)))).neg)
      (fun τ hτ => hB τ (hτ.trans (min_le_right _ _)))
      (fun τ hτ => hB0 τ (hτ.trans (min_le_right _ _)))
      (fun τ hτ => hBm τ (hτ.trans (min_le_right _ _))) ?_ ?_
    · intro τ hτ h1 h2
      try dsimp only at h1 h2 ⊢
      have hτ1 : τ ≤ τ₁ := hτ.trans (min_le_right _ _)
      have hN : (State.ofVec (y τ)).N ≤ n₂ := (hσN τ (hτ.trans (min_le_left _ _))).le
      have hT := pushM τ hτ1 (by linarith)
      have hT0 : 0 ≤ Tperp (State.ofVec (y τ)) := by linarith
      have hN0 : 0 ≤ (State.ofVec (y τ)).N := (State.N_pos _).le
      have hN2 : (State.ofVec (y τ)).N ^ 2 ≤ n₂ ^ 2 := pow_le_pow_left₀ hN0 hN 2
      have hMd : (State.ofVec (y τ)).M ≤ δ₁ := by linarith
      have hmul : 8 * a0 ^ 2 * (State.ofVec (y τ)).M * (State.ofVec (y τ)).N ^ 2
          ≤ 8 * a0 ^ 2 * δ₁ * n₂ ^ 2 := by
        have ha : 0 ≤ 8 * a0 ^ 2 := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left hMd ha) hN2 (sq_nonneg _)
          (mul_nonneg ha hδ₁pos.le)
      have hsq := (M_deriv_sq_le (State.ofVec (y τ))).trans
        (mul_le_mul_of_nonneg_right hmul hT0)
      rw [abs_neg]
      exact (Clustering.abs_le_of_sq_le hCP hT hsq).trans
        (mul_le_mul_of_nonneg_left (hB' τ hτ1) (by linarith))
    · intro τ hτ h
      try dsimp only at h
      have hτ1 : τ ≤ τ₁ := hτ.trans (min_le_right _ _)
      exact (pushM τ hτ1 (by linarith)).trans (hB' τ hτ1)
  obtain ⟨σP, hσP⟩ := eventually_atBot.mp stepP
  obtain ⟨σM, hσM⟩ := eventually_atBot.mp stepM
  -- compactness
  obtain ⟨σ, hσ⟩ : ∃ s : ℝ, s = min (min σP σM) (min σN τ₁) := ⟨_, rfl⟩
  have hσx : ∀ τ ≤ σ, τ ≤ σP ∧ τ ≤ σM ∧ τ ≤ σN ∧ τ ≤ τ₁ := by
    intro τ hτ
    rw [hσ] at hτ
    simp only [le_min_iff] at hτ
    exact ⟨hτ.1.1, hτ.1.2, hτ.2.1, hτ.2.2⟩
  have hσ1 : ∀ τ ≤ σ, τ ≤ τ₁ := fun τ hτ => (hσx τ hτ).2.2.2
  have hK : ∀ τ ≤ σ, y τ ∈ Kset n₂ δ₂ (Bbeta n₂ δ₂ g) := by
    intro τ hτ
    obtain ⟨h1, h2, h3, h4⟩ := hσx τ hτ
    have hP := hσP τ h1
    have hM := hσM τ h2
    exact mem_Kset_of_bounds hδ₂pos (hσN τ h3).le (by linarith) (by linarith) (hg τ h4)
  have hKc : IsCompact (Kset n₂ δ₂ (Bbeta n₂ δ₂ g)) := isCompact_Kset _ _ _
  have hKreg : Kset n₂ δ₂ (Bbeta n₂ δ₂ g) ⊆ RegSet := Kset_subset_RegSet hδ₂pos
  obtain ⟨L, hL⟩ := hKc.exists_bound_of_continuousOn (continuousOn_fieldVec.mono hKreg)
  have hLip := lipschitz_of_deriv_bound (τ₁ := σ) (y' := fun τ => fieldVec (y τ))
    (fun τ hτ => hy τ (hσ1 τ hτ)) (fun τ hτ => hL _ (hK τ hτ))
  -- `Tperp → 0`, hence `ζ' → 0`
  have hT : Tendsto (fun τ => Tperp (State.ofVec (y τ))) atBot (𝓝 0) :=
    tendsto_zero_of_le_deriv (τ₁ := σ) (B := B) (fun τ hτ => hB τ (hσ1 τ hτ))
      (fun τ hτ => hBm τ (hσ1 τ hτ)) (fun τ _ => Tperp_nonneg _) (fun τ hτ => hB' τ (hσ1 τ hτ))
      (uniformContinuousOn_comp hKc (continuousOn_Tperp _) hK hLip)
  have hfsq : ∀ᶠ τ in atBot, (State.ofVec (y τ)).field.x ^ 2 + (State.ofVec (y τ)).field.y ^ 2
      ≤ 2 * n₂ ^ 2 * Tperp (State.ofVec (y τ)) := by
    filter_upwards [eventually_le_atBot σ] with τ hτ
    obtain ⟨hN, -, -, -⟩ := hK τ hτ
    have hN0 : 0 ≤ (State.ofVec (y τ)).N := (State.N_pos _).le
    have hN2 : (State.ofVec (y τ)).N ^ 2 ≤ n₂ ^ 2 := pow_le_pow_left₀ hN0 hN 2
    exact (fsq_le _).trans (mul_le_mul_of_nonneg_right (by linarith) (Tperp_nonneg _))
  have hfx : Tendsto (fun τ => (State.ofVec (y τ)).field.x) atBot (𝓝 0) := by
    refine tendsto_zero_of_sq_le (c := 2 * n₂ ^ 2) hT ?_
    filter_upwards [hfsq] with τ hτ
    nlinarith [sq_nonneg (State.ofVec (y τ)).field.y]
  have hfy : Tendsto (fun τ => (State.ofVec (y τ)).field.y) atBot (𝓝 0) := by
    refine tendsto_zero_of_sq_le (c := 2 * n₂ ^ 2) hT ?_
    filter_upwards [hfsq] with τ hτ
    nlinarith [sq_nonneg (State.ofVec (y τ)).field.x]
  -- Barbalat for `fxdot`, `fydot`
  have hfxd : Tendsto (fun τ => fxdot (State.ofVec (y τ))) atBot (𝓝 0) :=
    tendsto_deriv_zero (τ₁ := σ) (Q := fun τ => (State.ofVec (y τ)).field.x)
      (fun τ hτ => hasDerivAt_fx_vec (hy τ (hσ1 τ hτ))) hfx
      (uniformContinuousOn_comp hKc (continuousOn_fxdot.mono hKreg) hK hLip)
  have hfyd : Tendsto (fun τ => fydot (State.ofVec (y τ))) atBot (𝓝 0) :=
    tendsto_deriv_zero (τ₁ := σ) (Q := fun τ => (State.ofVec (y τ)).field.y)
      (fun τ hτ => hasDerivAt_fy_vec (hy τ (hσ1 τ hτ))) hfy
      (uniformContinuousOn_comp hKc (continuousOn_fydot.mono hKreg) hK hLip)
  -- bounded coefficients on `K`
  obtain ⟨Cb, hCb⟩ : ∃ c : ℝ, c = Bbeta n₂ δ₂ g + 1 := ⟨_, rfl⟩
  have hcoef : ∀ τ ≤ σ, |3 / 2 * (State.ofVec (y τ)).v - 2 * (State.ofVec (y τ)).a|
      ≤ 3 / 2 * V + 2 * Cb ∧ |2 * (State.ofVec (y τ)).b| ≤ 2 * Cb := by
    intro τ hτ
    obtain ⟨-, -, -, hβ⟩ := hK τ hτ
    have hv' := abs_le.mp (hv τ (hσ1 τ hτ))
    have ha : |(State.ofVec (y τ)).a| ≤ Cb := by
      show |y τ 2| ≤ Cb
      have := abs_le_sq_add_one (y τ 2)
      rw [hCb]
      nlinarith [sq_nonneg (y τ 3), sq_nonneg (y τ 4), sq_nonneg (y τ 5)]
    have hb : |(State.ofVec (y τ)).b| ≤ Cb := by
      show |y τ 3| ≤ Cb
      have := abs_le_sq_add_one (y τ 3)
      rw [hCb]
      nlinarith [sq_nonneg (y τ 2), sq_nonneg (y τ 4), sq_nonneg (y τ 5)]
    have ha' := abs_le.mp ha
    have hb' := abs_le.mp hb
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  -- `Hr, Hi → 0`
  have hlim : ∀ X Y Z : ℝ → ℝ, Tendsto X atBot (𝓝 0) → Tendsto Y atBot (𝓝 0) →
      Tendsto Z atBot (𝓝 0) →
      Tendsto (fun τ => |X τ| + (3 / 2 * V + 2 * Cb) * |Y τ| + 2 * Cb * |Z τ|) atBot (𝓝 0) := by
    intro X Y Z hX hY hZ
    have := ((hX.abs).add ((hY.abs).const_mul (3 / 2 * V + 2 * Cb))).add
      ((hZ.abs).const_mul (2 * Cb))
    simpa using this
  have hHr : Tendsto (fun τ => Hr (State.ofVec (y τ))) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun τ => abs_nonneg _) ?_ (hlim _ _ _ hfxd hfx hfy)
    filter_upwards [eventually_le_atBot σ] with τ hτ
    obtain ⟨h1, h2⟩ := hcoef τ hτ
    exact abs_le_of_eq_add (fxdot_eq _) h1 h2
  have hHi : Tendsto (fun τ => Hi (State.ofVec (y τ))) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun τ => abs_nonneg _) ?_ (hlim _ _ _ hfyd hfy hfx)
    filter_upwards [eventually_le_atBot σ] with τ hτ
    obtain ⟨h1, h2⟩ := hcoef τ hτ
    have e : fydot (State.ofVec (y τ)) = Hi (State.ofVec (y τ))
        + (3 / 2 * (State.ofVec (y τ)).v - 2 * (State.ofVec (y τ)).a)
          * (State.ofVec (y τ)).field.y
        + (-(2 * (State.ofVec (y τ)).b)) * (State.ofVec (y τ)).field.x := by
      rw [fydot_eq]; ring
    exact abs_le_of_eq_add e h1 (by rw [abs_neg]; exact h2)
  -- the gauge
  have hH : Tendsto (fun τ => |Hsq (State.ofVec (y τ)).ζ|) atBot (𝓝 0) := by
    have := ((hHr.pow 2).add (hHi.pow 2)).abs
    simp only [Hsq_ζ]
    simpa using this
  refine tendsto_infDist_of_gauge (isCompact_Kzeta n₂ δ₂) (continuousOn_Hsq_Kzeta hδ₂pos) ?_ ?_ hH
  · intro w hw h0
    obtain ⟨h1, h2⟩ := Hr_Hi_eq_zero_of_Hsq h0
    have := zeta_mem_CC_of_H (zstate w) (regular_of_mem_Kzeta hδ₂pos hw) h1 h2
    rwa [zstate_ζ] at this
  · filter_upwards [eventually_le_atBot σ] with τ hτ
    exact zeta_mem_Kzeta_of_mem_Kset (hK τ hτ)

end

end CollinearScattering.Clustering
