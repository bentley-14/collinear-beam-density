import CollinearScattering.MatchingScheme

/-!
# The face signs of the matching scheme, with the choices of `Scheme.exists_solution` explicit

`MatchingScheme.Scheme.exists_solution` proves, inside its proof, that the six residuals `G`
composed with the normalized controls `vX` have the twelve Poincare-Miranda face signs on the
cube, after choosing `ξ₀`, `μ₀`, the windows of `z0_near` and `transversal`, and a winding time
`t = τₙ` beyond fourteen thresholds. This file states that block as a lemma with all those
choices as explicit hypotheses (`FaceData.faces`), so that it can be applied at every parameter
of a family with one common `t`. `FaceData` is `Scheme` without the continuity fields and with
`z0_near`, `transversal`, `long_pos`, `long_neg` replaced by the explicit hypotheses of `faces`;
the winding time `t` is any real with `e^{iωt} z* = r Z₀`. The proof is that of
`exists_solution` with these substitutions.
-/

namespace CollinearScattering.FaceLemma

open Set Real Filter Topology
open CollinearScattering.MatchingScheme

/-- The data of the matching scheme used by the face argument. -/
structure FaceData where
  /-- Decay rate of the bending modulus through the box at E (`ν = γ_E/4`). -/
  ν : ℝ
  /-- Rotation frequency of the bending coordinate. -/
  ω : ℝ
  /-- Decay rate of the angular momentum through the box at E (any `ρ > ν`). -/
  ρ : ℝ
  /-- Rate of approach of the exit to the unstable graph (longitudinal coordinate). -/
  bK : ℝ
  /-- Rate of approach of the entrance to the stable graph at E. -/
  α : ℝ
  /-- Rate of approach of the exit to the unstable graph at L. -/
  β : ℝ
  γE : ℝ
  γL : ℝ
  /-- Uniform logarithmic energy error. -/
  H : ℝ
  /-- Relative error of the bending through the box at E. -/
  ε : ℝ
  Mz : ℝ
  Mℓ : ℝ
  Cb : ℝ
  /-- Quadratic remainder of the angular momentum of the family. -/
  Cℓ : ℝ
  LΛ : ℝ
  CK : ℝ
  Cα : ℝ
  Cβ : ℝ
  /-- Bounded factor in the angular momentum decay (`ell_decay_Eplus_sharp`). -/
  Kℓ : ℝ
  /-- Transversality coefficient. -/
  c : ℝ
  g₀ : ℝ
  /-- Bending at the entrance of E of the reference connection. -/
  zstar : ℂ
  /-- Bending derivative of the incoming family in `x`. -/
  Z₀ : ℂ
  ξmax : ℝ
  xmax : ℝ
  ymax : ℝ
  μmax : ℝ
  T₀ : ℝ
  S₀ : ℝ
  /-- Bending coordinate of the incoming family `𝔅(ξ, x, y)`. -/
  zB : ℝ → ℝ → ℝ → ℂ
  /-- Leading coefficient of the angular momentum of the family: `ℓB ≈ y gB`. -/
  gB : ℝ → ℝ → ℝ → ℝ
  /-- Angular momentum of the family point `𝔅(ξ, x, y)`. -/
  ℓB : ℝ → ℝ → ℝ → ℝ
  /-- k-coordinate of the family minus the unstable graph over its unstable coordinates. -/
  Λ : ℝ → ℝ → ℝ → ℝ
  /-- Bending coordinate of the exit stable coordinates `S_E`. -/
  zS : V → ℂ
  /-- Angular momentum of `S_E`. -/
  ℓS : V → ℝ
  /-- k-coordinate of `S_E` minus the unstable graph over `u₁`. -/
  eK : V → ℝ
  /-- Bending coordinate at the entrance of E (of `s₀ = Tr(...).2`). -/
  z0 : V → ℂ
  /-- Angular momentum at the entrance of E. -/
  ℓ0 : V → ℝ
  /-- `φ(U_E - Ψ_E(s₀))`. -/
  eU : V → ℝ
  /-- Transversality defect `φ(Tr.1 - Ψ_E(Tr.2))`. -/
  δ : V → ℝ
  /-- Energy at the entrance of E from the E side. -/
  enE : V → ℝ
  /-- Energy at the entrance of E from the L side. -/
  enL : V → ℝ
  ν_pos : 0 < ν
  ω_pos : 0 < ω
  ν_lt_ρ : ν < ρ
  ρ_le_two_ν : ρ ≤ 2 * ν
  bK_pos : 0 < bK
  α_pos : 0 < α
  β_pos : 0 < β
  γE_pos : 0 < γE
  γL_pos : 0 < γL
  H_nonneg : 0 ≤ H
  ε_nonneg : 0 ≤ ε
  Mℓ_nonneg : 0 ≤ Mℓ
  Cb_nonneg : 0 ≤ Cb
  Cℓ_nonneg : 0 ≤ Cℓ
  LΛ_nonneg : 0 ≤ LΛ
  CK_nonneg : 0 ≤ CK
  Cα_nonneg : 0 ≤ Cα
  Cβ_nonneg : 0 ≤ Cβ
  c_ne : c ≠ 0
  g₀_pos : 0 < g₀
  zstar_ne : zstar ≠ 0
  Z₀_ne : Z₀ ≠ 0
  ξmax_pos : 0 < ξmax
  xmax_pos : 0 < xmax
  ymax_pos : 0 < ymax
  μmax_pos : 0 < μmax
  /-- Bending through the box at E: `|e^{λτ} z(S_E) - z₀| ≤ ε (|z₀| + |ℓ₀|)`, multiplied by
  `e^{-λτ}`, `λ = ν - iω`. -/
  bend_exit : ∀ v ∈ dom ξmax xmax ymax μmax T₀ S₀,
    ‖zS v - (Real.exp (-ν * v 3) : ℂ) * Complex.exp ((ω * v 3 : ℝ) * Complex.I) * z0 v‖ ≤
      ε * Real.exp (-ν * v 3) * (‖z0 v‖ + |ℓ0 v|)
  z0_bound : ∀ v ∈ dom ξmax xmax ymax μmax T₀ S₀, ‖z0 v‖ ≤ Mz
  ℓ0_bound : ∀ v ∈ dom ξmax xmax ymax μmax T₀ S₀, |ℓ0 v| ≤ Mℓ
  /-- The box condition on `ε`. -/
  bend_budget : ε * (Mz + Mℓ) ≤ ‖zstar‖ / 40
  /-- Decay of the angular momentum through the box at E. -/
  ell_exit : ∀ v ∈ dom ξmax xmax ymax μmax T₀ S₀,
    |ℓS v| ≤ |ℓ0 v| * Real.exp (-ρ * v 3) * Real.exp Kℓ
  /-- The exit is near the unstable graph (longitudinal part). -/
  long_exit : ∀ v ∈ dom ξmax xmax ymax μmax T₀ S₀, |eK v| ≤ CK * Real.exp (-bK * v 3)
  /-- Bending of the incoming family. -/
  bend_family : ∀ v ∈ dom ξmax xmax ymax μmax T₀ S₀,
    ‖zB (v 0) (v 1) (v 2) - (v 1 : ℂ) * Z₀‖ ≤ Cb * (|v 0| * |v 1| + |v 2| + v 1 ^ 2)
  /-- Angular momentum of the incoming family is `y gB` with `gB ≥ g₀`. -/
  ell_family : ∀ v ∈ dom ξmax xmax ymax μmax T₀ S₀, g₀ ≤ gB (v 0) (v 1) (v 2)
  /-- Expansion of the angular momentum of the family. -/
  ell_expand : ∀ v ∈ dom ξmax xmax ymax μmax T₀ S₀,
    |ℓB (v 0) (v 1) (v 2) - v 2 * gB (v 0) (v 1) (v 2)| ≤ Cℓ * (v 1 ^ 2 + v 2 ^ 2)
  long_lip : ∀ v ∈ dom ξmax xmax ymax μmax T₀ S₀,
    |Λ (v 0) (v 1) (v 2) - Λ (v 0) 0 0| ≤ LΛ * (|v 1| + |v 2|)
  /-- The entrance of the E boundary value problem is near the stable graph. -/
  entr_unstable : ∀ v ∈ dom ξmax xmax ymax μmax T₀ S₀, |eU v| ≤ Cα * Real.exp (-α * v 3)
  enE_pos : ∀ v ∈ dom ξmax xmax ymax μmax T₀ S₀, 0 < enE v
  enL_pos : ∀ v ∈ dom ξmax xmax ymax μmax T₀ S₀, 0 < enL v
  /-- Logarithmic energy transport through both boxes and the transit. -/
  energy : ∀ v ∈ dom ξmax xmax ymax μmax T₀ S₀,
    |Real.log (enE v) - Real.log (enL v) - (γL * v 5 - γE * v 3)| ≤ H

namespace FaceData

variable (S : FaceData)

/-- The control region. -/
def D : Set V := dom S.ξmax S.xmax S.ymax S.μmax S.T₀ S.S₀

/-- `r = |z*|/|Z₀|`. -/
noncomputable def r : ℝ := ‖S.zstar‖ / ‖S.Z₀‖

/-- The angular momentum window `e^{-θ t}`, `θ = (ν + ρ)/2`. -/
noncomputable def yWin (t : ℝ) : ℝ := Real.exp (-((S.ν + S.ρ) / 2) * t)

/-- Half-width (times `γ_L`) of the window of the residence time at L. -/
noncomputable def W : ℝ := S.H + S.γE * (π / (2 * S.ω)) + 1

lemma r_pos : 0 < S.r := div_pos (norm_pos_iff.mpr S.zstar_ne) (norm_pos_iff.mpr S.Z₀_ne)

lemma r_mul : S.r * ‖S.Z₀‖ = ‖S.zstar‖ := div_mul_cancel₀ _ (norm_pos_iff.mpr S.Z₀_ne).ne'

/-- The normalized controls. -/
noncomputable def vX (ξ₀ μ₀ t : ℝ) (X : V) : V :=
  ![ξ₀ * X 0, Real.exp (-S.ν * (t + Real.arcsin (X 2 / 2) / S.ω)) *
      BeamMatchSystem.amplitude S.r (X 1), Real.exp (-((S.ν + S.ρ) / 2) * t) * X 3,
    t + Real.arcsin (X 2 / 2) / S.ω, μ₀ * X 4, (S.γE * t + S.W * X 5) / S.γL]

/-- The normalized bending residual. -/
noncomputable def Nf (v : V) : ℂ :=
  (Real.exp (S.ν * v 3) : ℂ) * (S.zB (v 0) (v 1) (v 2) - S.zS v) / S.Z₀

/-- The six residuals. -/
noncomputable def G (v : V) : V :=
  ![S.Λ (v 0) (v 1) (v 2) - S.eK v, (S.Nf v).re, -(S.Nf v).im,
    S.ℓB (v 0) (v 1) (v 2) - S.ℓS v, (S.δ v - S.eU v) / S.c,
    Real.log (S.enE v) - Real.log (S.enL v)]

set_option maxHeartbeats 2000000 in
/-- **The twelve face signs and the zero set**, for one winding time `t`, with the choices of
`exists_solution` as hypotheses. -/
theorem faces {t ξ₀ μ₀ ξ₁ μ₁' μ₁ σ₁ μT mΛ : ℝ}
    (hrot : Complex.exp ((S.ω * t : ℝ) * Complex.I) * S.zstar = (S.r : ℂ) * S.Z₀)
    (hz0 : ∀ v ∈ S.D, |v 4| ≤ μ₁ → σ₁ ≤ v 5 → ‖S.z0 v - S.zstar‖ ≤ ‖S.zstar‖ / 40)
    (htr : ∀ v ∈ S.D, |v 4| ≤ μT →
      |S.δ v - S.c * v 4| ≤ |S.c| / 4 * |v 4| + S.Cβ * Real.exp (-S.β * v 5))
    (hξ₀pos : 0 < ξ₀) (hξ₀max : ξ₀ ≤ S.ξmax) (hξ₀1 : ξ₀ ≤ ξ₁) (hξ₀b : 80 * S.Cb * ξ₀ ≤ ‖S.Z₀‖)
    (hmΛpos : 0 < mΛ) (hmΛ1 : mΛ ≤ S.Λ ξ₀ 0 0) (hmΛ2 : mΛ ≤ -S.Λ (-ξ₀) 0 0)
    (hμ₀pos : 0 < μ₀) (hμ₀max : μ₀ ≤ S.μmax) (hμ₀1' : μ₀ ≤ μ₁') (hμ₀1 : μ₀ ≤ μ₁)
    (hμ₀T : μ₀ ≤ μT)
    (c1 : S.T₀ ≤ t - π / (2 * S.ω))
    (c2a : S.S₀ ≤ (S.γE * t - S.W) / S.γL) (c2b : σ₁ ≤ (S.γE * t - S.W) / S.γL)
    (c3 : 2 * S.r * Real.exp (-(S.ν * t + -(S.ν * (π / (2 * S.ω))))) < S.xmax)
    (c4 : 1 * Real.exp (-((S.ν + S.ρ) / 2 * t + 0)) < S.ymax)
    (c5 : S.LΛ * (2 * S.r) * Real.exp (-(S.ν * t + -(S.ν * (π / (2 * S.ω))))) < mΛ / 3)
    (c6 : S.LΛ * Real.exp (-((S.ν + S.ρ) / 2 * t + 0)) < mΛ / 3)
    (c7 : S.CK * Real.exp (-(S.bK * t + -(S.bK * (π / (2 * S.ω))))) < mΛ / 3)
    (c8 : S.Cb * Real.exp (-(((S.ν + S.ρ) / 2 - S.ν) * t + -(S.ν * (π / (2 * S.ω))))) <
      ‖S.zstar‖ / 40)
    (c9 : S.Cb * (4 * S.r ^ 2) * Real.exp (-(S.ν * t + -(S.ν * (π / (2 * S.ω))))) <
      ‖S.zstar‖ / 40)
    (c10 : S.Mℓ * Real.exp S.Kℓ *
      Real.exp (-((S.ρ - (S.ν + S.ρ) / 2) * t + -(S.ρ * (π / (2 * S.ω))))) < S.g₀ / 3)
    (c11 : S.Cβ * Real.exp (-(S.β * S.γE / S.γL * t + -(S.β * S.W / S.γL))) < |S.c| * μ₀ / 4)
    (c12 : S.Cα * Real.exp (-(S.α * t + -(S.α * (π / (2 * S.ω))))) < |S.c| * μ₀ / 4)
    (c13 : S.Cℓ * (4 * S.r ^ 2) *
      Real.exp (-((2 * S.ν - (S.ν + S.ρ) / 2) * t + -(2 * S.ν * (π / (2 * S.ω))))) < S.g₀ / 3)
    (c14 : S.Cℓ * Real.exp (-((S.ν + S.ρ) / 2 * t + 0)) < S.g₀ / 3) :
    ∀ X ∈ Brouwer.cube 6,
      (S.vX ξ₀ μ₀ t X ∈ S.D ∧ |S.vX ξ₀ μ₀ t X 0| ≤ ξ₁ ∧
        S.r / 4 * Real.exp (-S.ν * S.vX ξ₀ μ₀ t X 3) ≤ S.vX ξ₀ μ₀ t X 1 ∧
        S.vX ξ₀ μ₀ t X 1 ≤ 2 * S.r * Real.exp (-S.ν * S.vX ξ₀ μ₀ t X 3) ∧
        |S.vX ξ₀ μ₀ t X 2| ≤ S.yWin t ∧ |S.vX ξ₀ μ₀ t X 3 - t| ≤ π / (2 * S.ω) ∧
        |S.vX ξ₀ μ₀ t X 4| ≤ μ₁' ∧ |S.vX ξ₀ μ₀ t X 5 - S.γE * t / S.γL| ≤ S.W / S.γL) ∧
      (∀ i, X i = -1 → S.G (S.vX ξ₀ μ₀ t X) i ≤ 0) ∧
      (∀ i, X i = 1 → 0 ≤ S.G (S.vX ξ₀ μ₀ t X) i) ∧
      (S.G (S.vX ξ₀ μ₀ t X) = 0 →
        S.Λ (S.vX ξ₀ μ₀ t X 0) (S.vX ξ₀ μ₀ t X 1) (S.vX ξ₀ μ₀ t X 2) = S.eK (S.vX ξ₀ μ₀ t X) ∧
        S.zB (S.vX ξ₀ μ₀ t X 0) (S.vX ξ₀ μ₀ t X 1) (S.vX ξ₀ μ₀ t X 2) =
          S.zS (S.vX ξ₀ μ₀ t X) ∧
        S.ℓB (S.vX ξ₀ μ₀ t X 0) (S.vX ξ₀ μ₀ t X 1) (S.vX ξ₀ μ₀ t X 2) =
          S.ℓS (S.vX ξ₀ μ₀ t X) ∧
        S.enE (S.vX ξ₀ μ₀ t X) = S.enL (S.vX ξ₀ μ₀ t X) ∧
        S.eU (S.vX ξ₀ μ₀ t X) = S.δ (S.vX ξ₀ μ₀ t X)) := by
  have hν := S.ν_pos
  have hω := S.ω_pos
  have hγE := S.γE_pos
  have hγL := S.γL_pos
  have hr := S.r_pos
  have hrZ := S.r_mul
  have hZn : 0 < ‖S.Z₀‖ := norm_pos_iff.mpr S.Z₀_ne
  have hzn : 0 < ‖S.zstar‖ := norm_pos_iff.mpr S.zstar_ne
  have hc : 0 < |S.c| := abs_pos.mpr S.c_ne
  have hCb := S.Cb_nonneg
  have hLΛ := S.LΛ_nonneg
  have hMℓ := S.Mℓ_nonneg
  obtain ⟨P, hP⟩ : ∃ P, P = π / (2 * S.ω) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hωP : S.ω * P = π / 2 := by rw [hP]; field_simp
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (S.ν + S.ρ) / 2 := ⟨_, rfl⟩
  have hθν : 0 < θ - S.ν := by rw [hθ]; linarith [S.ν_lt_ρ]
  have hρθ : 0 < S.ρ - θ := by rw [hθ]; linarith [S.ν_lt_ρ]
  have hθpos : 0 < θ := by linarith
  have hyW : ∀ t, S.yWin t = Real.exp (-θ * t) := fun t => by unfold yWin; rw [hθ]
  obtain ⟨W, hW⟩ : ∃ W, W = S.W := ⟨_, rfl⟩
  have hWdef : W = S.H + S.γE * P + 1 := by rw [hW, hP]; rfl
  have hWpos : 0 < W := by rw [hWdef]; nlinarith [S.H_nonneg, mul_nonneg hγE.le hP0]
  rw [← hP] at c1 c3 c5 c7 c8 c9 c10 c12 c13
  rw [← hθ] at c4 c6 c8 c10 c13 c14
  rw [← hW] at c2a c2b c11
  have hyn : Real.exp (-θ * t) = Real.exp (-(θ * t + 0)) := by congr 1; ring
  have hynpos : 0 < Real.exp (-θ * t) := Real.exp_pos _
  obtain ⟨vX, hvX⟩ : ∃ f : V → V, f = S.vX ξ₀ μ₀ t := ⟨_, rfl⟩
  have hv0 : ∀ X, vX X 0 = ξ₀ * X 0 := fun X => by rw [hvX]; rfl
  have hv1 : ∀ X, vX X 1 = Real.exp (-S.ν * (t + Real.arcsin (X 2 / 2) / S.ω)) *
      BeamMatchSystem.amplitude S.r (X 1) := fun X => by rw [hvX]; rfl
  have hv2 : ∀ X, vX X 2 = Real.exp (-θ * t) * X 3 := fun X => by rw [hvX, hθ]; rfl
  have hv3 : ∀ X, vX X 3 = t + Real.arcsin (X 2 / 2) / S.ω := fun X => by rw [hvX]; rfl
  have hv4 : ∀ X, vX X 4 = μ₀ * X 4 := fun X => by rw [hvX]; rfl
  have hv5 : ∀ X, vX X 5 = (S.γE * t + W * X 5) / S.γL := fun X => by rw [hvX, hW]; rfl
  obtain ⟨Nf, hNf'⟩ : ∃ f : V → ℂ, f = S.Nf := ⟨_, rfl⟩
  have hNf : ∀ v, Nf v =
      (Real.exp (S.ν * v 3) : ℂ) * (S.zB (v 0) (v 1) (v 2) - S.zS v) / S.Z₀ :=
    fun v => by rw [hNf']; rfl
  obtain ⟨G, hG'⟩ : ∃ f : V → V, f = S.G := ⟨_, rfl⟩
  have hG0 : ∀ v, G v 0 = S.Λ (v 0) (v 1) (v 2) - S.eK v := fun v => by rw [hG']; rfl
  have hG1 : ∀ v, G v 1 = (Nf v).re := fun v => by rw [hG', hNf']; rfl
  have hG2 : ∀ v, G v 2 = -(Nf v).im := fun v => by rw [hG', hNf']; rfl
  have hG3 : ∀ v, G v 3 = S.ℓB (v 0) (v 1) (v 2) - S.ℓS v := fun v => by rw [hG']; rfl
  have hG4 : ∀ v, G v 4 = (S.δ v - S.eU v) / S.c := fun v => by rw [hG']; rfl
  have hG5 : ∀ v, G v 5 = Real.log (S.enE v) - Real.log (S.enL v) := fun v => by rw [hG']; rfl
  rw [← hvX, ← hG', ← hP, ← hW]
  -- basic facts on the cube
  have hbase : ∀ X ∈ Brouwer.cube 6, vX X ∈ S.D ∧ t - P ≤ vX X 3 ∧ vX X 3 ≤ t + P ∧
      (S.γE * t - W) / S.γL ≤ vX X 5 ∧ 0 ≤ vX X 1 ∧ |vX X 0| ≤ ξ₀ ∧
      |vX X 2| ≤ Real.exp (-θ * t) ∧ |vX X 4| ≤ μ₀ ∧
      vX X 1 ≤ 2 * S.r * Real.exp (-S.ν * vX X 3) ∧
      S.r / 4 * Real.exp (-S.ν * vX X 3) ≤ vX X 1 ∧
      vX X 1 = Real.exp (-S.ν * vX X 3) * BeamMatchSystem.amplitude S.r (X 1) ∧
      S.r / 4 ≤ BeamMatchSystem.amplitude S.r (X 1) ∧
      BeamMatchSystem.amplitude S.r (X 1) ≤ 2 * S.r ∧
      S.ω * vX X 3 = S.ω * t + Real.arcsin (X 2 / 2) := by
    intro X hX
    have hXi := Brouwer.mem_cube.mp hX
    obtain ⟨a0l, a0h⟩ := hXi 0
    obtain ⟨a1l, a1h⟩ := hXi 1
    obtain ⟨a3l, a3h⟩ := hXi 3
    obtain ⟨a4l, a4h⟩ := hXi 4
    obtain ⟨a5l, a5h⟩ := hXi 5
    have hp1 := Real.neg_pi_div_two_le_arcsin (X 2 / 2)
    have hp2 := Real.arcsin_le_pi_div_two (X 2 / 2)
    have hτω : S.ω * vX X 3 = S.ω * t + Real.arcsin (X 2 / 2) := by
      rw [hv3]; field_simp
    have hτlo : t - P ≤ vX X 3 := by
      have := le_of_mul_le_mul_left (show S.ω * (-P) ≤ S.ω * (vX X 3 - t) by
        linarith only [hτω, hωP, hp1]) hω
      linarith only [this]
    have hτhi : vX X 3 ≤ t + P := by
      have := le_of_mul_le_mul_left (show S.ω * (vX X 3 - t) ≤ S.ω * P by
        linarith only [hτω, hωP, hp2]) hω
      linarith only [this]
    have hamp : vX X 1 = Real.exp (-S.ν * vX X 3) * BeamMatchSystem.amplitude S.r (X 1) := by
      rw [hv1, hv3]
    have hal : S.r / 4 ≤ BeamMatchSystem.amplitude S.r (X 1) := by
      unfold BeamMatchSystem.amplitude
      nlinarith only [mul_nonneg hr.le (show 0 ≤ X 1 + 1 by linarith only [a1l])]
    have hah : BeamMatchSystem.amplitude S.r (X 1) ≤ 2 * S.r := by
      unfold BeamMatchSystem.amplitude
      nlinarith only [mul_nonneg hr.le (show 0 ≤ 1 - X 1 by linarith only [a1h])]
    have hex := Real.exp_pos (-S.ν * vX X 3)
    have hx0 : 0 ≤ vX X 1 := by rw [hamp]; exact mul_nonneg hex.le (by linarith only [hal, hr])
    have hxhi : vX X 1 ≤ 2 * S.r * Real.exp (-S.ν * vX X 3) := by
      rw [hamp, mul_comm (2 * S.r)]; exact mul_le_mul_of_nonneg_left hah hex.le
    have hxlo : S.r / 4 * Real.exp (-S.ν * vX X 3) ≤ vX X 1 := by
      rw [hamp, mul_comm (S.r / 4)]; exact mul_le_mul_of_nonneg_left hal hex.le
    have hξb : |vX X 0| ≤ ξ₀ := by
      rw [hv0, abs_mul, abs_of_pos hξ₀pos]
      exact mul_le_of_le_one_right hξ₀pos.le (abs_le.mpr ⟨a0l, a0h⟩)
    have hyb : |vX X 2| ≤ Real.exp (-θ * t) := by
      rw [hv2, abs_mul, abs_of_pos hynpos]
      exact mul_le_of_le_one_right hynpos.le (abs_le.mpr ⟨a3l, a3h⟩)
    have hμb : |vX X 4| ≤ μ₀ := by
      rw [hv4, abs_mul, abs_of_pos hμ₀pos]
      exact mul_le_of_le_one_right hμ₀pos.le (abs_le.mpr ⟨a4l, a4h⟩)
    have hσlo : (S.γE * t - W) / S.γL ≤ vX X 5 := by
      rw [hv5]
      exact (div_le_div_iff_of_pos_right hγL).mpr
        (by nlinarith only [mul_le_mul_of_nonneg_left a5l hWpos.le])
    have hxe : 2 * S.r * Real.exp (-S.ν * vX X 3) ≤ 2 * S.r *
        Real.exp (-(S.ν * t + -(S.ν * P))) :=
      mul_le_mul_of_nonneg_left (exp_shift hν.le hτlo) (by positivity)
    refine ⟨⟨hξb.trans hξ₀max, ?_, ?_, by linarith only [c1, hτlo], hμb.trans hμ₀max,
      c2a.trans hσlo⟩, hτlo, hτhi, hσlo, hx0, hξb, hyb, hμb, hxhi, hxlo, hamp, hal, hah, hτω⟩
    · rw [abs_of_nonneg hx0]; linarith only [hxhi, hxe, c3]
    · rw [hyn] at hyb; linarith only [hyb, c4]
  -- the bending residual is within `r/8` of its leading term on the whole cube
  have hbend : ∀ X ∈ Brouwer.cube 6, ‖Nf (vX X) -
      ((BeamMatchSystem.amplitude S.r (X 1) : ℂ) -
        (S.r : ℂ) * Complex.exp ((Real.arcsin (X 2 / 2) : ℝ) * Complex.I))‖ ≤ S.r / 8 := by
    intro X hX
    obtain ⟨hD, hτlo, hτhi, hσlo, hx0, hξb, hyb, hμb, hxhi, -, hamp, hal, hah, hτω⟩ :=
      hbase X hX
    have hal0 : 0 ≤ BeamMatchSystem.amplitude S.r (X 1) := by linarith only [hal, hr]
    have hdec := bend_decomp (zB := S.zB (vX X 0) (vX X 1) (vX X 2)) (zS := S.zS (vX X))
      (z0 := S.z0 (vX X)) S.Z₀_ne hτω hamp hrot
    rw [hNf]
    refine hdec.trans ?_
    obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (S.ν * vX X 3) := ⟨_, rfl⟩
    rw [← hE]
    have hEpos : 0 < E := by rw [hE]; exact Real.exp_pos _
    have hEe : E * Real.exp (-S.ν * vX X 3) = 1 := by
      rw [hE, ← Real.exp_add, show S.ν * vX X 3 + -S.ν * vX X 3 = 0 by ring, Real.exp_zero]
    have hEx : E * vX X 1 = BeamMatchSystem.amplitude S.r (X 1) := by
      rw [hamp, ← mul_assoc, hEe, one_mul]
    have hT1 : E * ‖S.zB (vX X 0) (vX X 1) (vX X 2) - (vX X 1 : ℂ) * S.Z₀‖ ≤
        3 * (‖S.zstar‖ / 40) := by
      have h1 := S.bend_family _ hD
      have h2 := mul_le_mul_of_nonneg_left h1 hEpos.le
      have h3 : E * (S.Cb * (|vX X 0| * |vX X 1| + |vX X 2| + vX X 1 ^ 2)) =
          S.Cb * (|vX X 0| * (E * vX X 1) + E * |vX X 2| + (E * vX X 1) * vX X 1) := by
        rw [abs_of_nonneg hx0]; ring
      rw [h3, hEx] at h2
      have h4 : |vX X 0| * BeamMatchSystem.amplitude S.r (X 1) ≤ ξ₀ * (2 * S.r) :=
        mul_le_mul hξb hah hal0 hξ₀pos.le
      have h5 : E * |vX X 2| ≤ Real.exp (-((θ - S.ν) * t + -(S.ν * P))) := by
        rw [hE]
        exact (mul_le_mul_of_nonneg_left hyb (Real.exp_pos _).le).trans (exp_up hν.le hτhi)
      have h6 : BeamMatchSystem.amplitude S.r (X 1) * vX X 1 ≤
          (2 * S.r) * (2 * S.r * Real.exp (-(S.ν * t + -(S.ν * P)))) :=
        mul_le_mul hah (hxhi.trans (mul_le_mul_of_nonneg_left (exp_shift hν.le hτlo)
          (by positivity))) hx0 (by positivity)
      have h7 : S.Cb * (|vX X 0| * BeamMatchSystem.amplitude S.r (X 1) + E * |vX X 2| +
          BeamMatchSystem.amplitude S.r (X 1) * vX X 1) ≤
          S.Cb * (ξ₀ * (2 * S.r) + Real.exp (-((θ - S.ν) * t + -(S.ν * P))) +
            (2 * S.r) * (2 * S.r * Real.exp (-(S.ν * t + -(S.ν * P))))) :=
        mul_le_mul_of_nonneg_left (by linarith only [h4, h5, h6]) hCb
      have h8 : S.Cb * (ξ₀ * (2 * S.r)) ≤ ‖S.zstar‖ / 40 := by
        have := mul_le_mul_of_nonneg_left hξ₀b hr.le
        linarith only [this, hrZ]
      have h9 : S.Cb * (ξ₀ * (2 * S.r) + Real.exp (-((θ - S.ν) * t + -(S.ν * P))) +
          (2 * S.r) * (2 * S.r * Real.exp (-(S.ν * t + -(S.ν * P))))) =
          S.Cb * (ξ₀ * (2 * S.r)) + S.Cb * Real.exp (-((θ - S.ν) * t + -(S.ν * P))) +
          S.Cb * (4 * S.r ^ 2) * Real.exp (-(S.ν * t + -(S.ν * P))) := by ring
      linarith only [h2, h7, h8, h9, c8, c9]
    have hT2 : E * ‖S.zS (vX X) - (Real.exp (-S.ν * vX X 3) : ℂ) *
        Complex.exp ((S.ω * vX X 3 : ℝ) * Complex.I) * S.z0 (vX X)‖ ≤ ‖S.zstar‖ / 40 := by
      have h1 := mul_le_mul_of_nonneg_left (S.bend_exit _ hD) hEpos.le
      have h2 : E * (S.ε * Real.exp (-S.ν * vX X 3) * (‖S.z0 (vX X)‖ + |S.ℓ0 (vX X)|)) =
          S.ε * (‖S.z0 (vX X)‖ + |S.ℓ0 (vX X)|) := by
        rw [show E * (S.ε * Real.exp (-S.ν * vX X 3) * (‖S.z0 (vX X)‖ + |S.ℓ0 (vX X)|)) =
          (E * Real.exp (-S.ν * vX X 3)) * (S.ε * (‖S.z0 (vX X)‖ + |S.ℓ0 (vX X)|)) by ring,
          hEe, one_mul]
      have h3 : S.ε * (‖S.z0 (vX X)‖ + |S.ℓ0 (vX X)|) ≤ S.ε * (S.Mz + S.Mℓ) :=
        mul_le_mul_of_nonneg_left (add_le_add (S.z0_bound _ hD) (S.ℓ0_bound _ hD)) S.ε_nonneg
      linarith only [h1, h2, h3, S.bend_budget]
    have hT3 := hz0 (vX X) hD (hμb.trans hμ₀1) (c2b.trans hσlo)
    rw [← add_div, ← add_div, div_le_iff₀ hZn]
    linarith only [hT1, hT2, hT3, hrZ]
  -- the longitudinal errors
  have hΛs : ∀ X ∈ Brouwer.cube 6, |S.Λ (vX X 0) (vX X 1) (vX X 2) - S.Λ (vX X 0) 0 0| +
      |S.eK (vX X)| < mΛ := by
    intro X hX
    obtain ⟨hD, hτlo, -, -, hx0, -, hyb, -, hxhi, -⟩ := hbase X hX
    have h1 := S.long_lip _ hD
    have h2 := S.long_exit _ hD
    have h4 : |vX X 1| ≤ 2 * S.r * Real.exp (-(S.ν * t + -(S.ν * P))) := by
      rw [abs_of_nonneg hx0]
      exact hxhi.trans (mul_le_mul_of_nonneg_left (exp_shift hν.le hτlo) (by positivity))
    rw [hyn] at hyb
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h4 hyb) hLΛ
    have h5 : S.CK * Real.exp (-S.bK * vX X 3) ≤
        S.CK * Real.exp (-(S.bK * t + -(S.bK * P))) :=
      mul_le_mul_of_nonneg_left (exp_shift S.bK_pos.le hτlo) S.CK_nonneg
    linarith only [h1, h2, h3, h5, c5, c6, c7]
  -- the angular momentum error
  have hℓs : ∀ X ∈ Brouwer.cube 6, |S.ℓS (vX X)| ≤ S.g₀ / 3 * Real.exp (-θ * t) := by
    intro X hX
    obtain ⟨hD, hτlo, -⟩ := hbase X hX
    have h1 := S.ell_exit _ hD
    have h2 : |S.ℓ0 (vX X)| * Real.exp (-S.ρ * vX X 3) ≤
        S.Mℓ * Real.exp (-(S.ρ * t + -(S.ρ * P))) :=
      mul_le_mul (S.ℓ0_bound _ hD) (exp_shift (by linarith only [hν, S.ν_lt_ρ]) hτlo)
        (Real.exp_pos _).le hMℓ
    have h3 : Real.exp (-(S.ρ * t + -(S.ρ * P))) =
        Real.exp (-((S.ρ - θ) * t + -(S.ρ * P))) * Real.exp (-θ * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 := mul_le_mul_of_nonneg_right c10.le hynpos.le
    rw [h3] at h2
    have h2' := mul_le_mul_of_nonneg_right h2 (Real.exp_pos S.Kℓ).le
    linarith only [h1, h2', h4]
  -- the quadratic remainder of the angular momentum of the family
  have hℓB : ∀ X ∈ Brouwer.cube 6, |S.ℓB (vX X 0) (vX X 1) (vX X 2) -
      vX X 2 * S.gB (vX X 0) (vX X 1) (vX X 2)| ≤ 2 * (S.g₀ / 3) * Real.exp (-θ * t) := by
    intro X hX
    obtain ⟨hD, hτlo, -, -, hx0, -, hyb, -, hxhi, -⟩ := hbase X hX
    have h1 := S.ell_expand _ hD
    have hx1 : vX X 1 ≤ 2 * S.r * Real.exp (-(S.ν * t + -(S.ν * P))) :=
      hxhi.trans (mul_le_mul_of_nonneg_left (exp_shift hν.le hτlo) (by positivity))
    have hx2 : vX X 1 ^ 2 ≤ (2 * S.r * Real.exp (-(S.ν * t + -(S.ν * P)))) ^ 2 :=
      pow_le_pow_left₀ hx0 hx1 2
    have hid : (2 * S.r * Real.exp (-(S.ν * t + -(S.ν * P)))) ^ 2 = 4 * S.r ^ 2 *
        (Real.exp (-((2 * S.ν - θ) * t + -(2 * S.ν * P))) * Real.exp (-θ * t)) := by
      have he : Real.exp (-(S.ν * t + -(S.ν * P))) * Real.exp (-(S.ν * t + -(S.ν * P))) =
          Real.exp (-((2 * S.ν - θ) * t + -(2 * S.ν * P))) * Real.exp (-θ * t) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [← he]; ring
    have hy2 : vX X 2 ^ 2 ≤ Real.exp (-θ * t) * Real.exp (-θ * t) := by
      rw [← sq_abs, ← sq]; exact pow_le_pow_left₀ (abs_nonneg _) hyb 2
    have h2 := mul_le_mul_of_nonneg_left (add_le_add (hx2.trans hid.le) hy2) S.Cℓ_nonneg
    have h3 := mul_le_mul_of_nonneg_right c13.le hynpos.le
    rw [← hyn] at c14
    have h4 := mul_le_mul_of_nonneg_right c14.le hynpos.le
    linarith only [h1, h2, h3, h4]
  -- the transversality residual is within `μ₀` of `μ`
  have hμs : ∀ X ∈ Brouwer.cube 6, |(S.δ (vX X) - S.eU (vX X)) / S.c - vX X 4| ≤ μ₀ := by
    intro X hX
    obtain ⟨hD, hτlo, -, hσlo, -, -, -, hμb, -⟩ := hbase X hX
    have h1 := abs_le.mp (htr _ hD (hμb.trans hμ₀T))
    have h2 := abs_le.mp (S.entr_unstable _ hD)
    have h3 : |S.c| / 4 * |vX X 4| ≤ |S.c| / 4 * μ₀ :=
      mul_le_mul_of_nonneg_left hμb (by positivity)
    have h7 : S.Cβ * Real.exp (-S.β * vX X 5) ≤
        S.Cβ * Real.exp (-(S.β * S.γE / S.γL * t + -(S.β * W / S.γL))) := by
      apply mul_le_mul_of_nonneg_left _ S.Cβ_nonneg
      apply Real.exp_le_exp.mpr
      have h8 := mul_le_mul_of_nonneg_left hσlo S.β_pos.le
      have h9 : S.β * ((S.γE * t - W) / S.γL) = S.β * S.γE / S.γL * t + -(S.β * W / S.γL) := by
        ring
      linarith only [h8, h9]
    have h10 : S.Cα * Real.exp (-S.α * vX X 3) ≤ S.Cα * Real.exp (-(S.α * t + -(S.α * P))) :=
      mul_le_mul_of_nonneg_left (exp_shift S.α_pos.le hτlo) S.Cα_nonneg
    have h11 : |(S.δ (vX X) - S.eU (vX X)) - S.c * vX X 4| ≤ |S.c| * μ₀ :=
      abs_le.mpr ⟨by linarith only [h1.1, h2.2, h3, h7, h10, c11, c12, mul_pos hc hμ₀pos],
        by linarith only [h1.2, h2.1, h3, h7, h10, c11, c12, mul_pos hc hμ₀pos]⟩
    have h12 : (S.δ (vX X) - S.eU (vX X)) / S.c - vX X 4 =
        ((S.δ (vX X) - S.eU (vX X)) - S.c * vX X 4) / S.c := by
      field_simp [S.c_ne]
    rw [h12, abs_div, div_le_iff₀ hc]
    linarith only [h11]
  -- the twelve faces
  have hlo : ∀ X ∈ Brouwer.cube 6, ∀ i, X i = -1 → (fun X => G (vX X)) X i ≤ 0 := by
    intro X hX i hi
    have hXi := Brouwer.mem_cube.mp hX
    fin_cases i
    · show G (vX X) 0 ≤ 0
      have hi' : X 0 = -1 := hi
      have hξ : vX X 0 = -ξ₀ := by rw [hv0, hi']; ring
      rw [hG0]
      have h1 := hΛs X hX
      rw [hξ] at h1 ⊢
      linarith only [h1, le_abs_self (S.Λ (-ξ₀) (vX X 1) (vX X 2) - S.Λ (-ξ₀) 0 0),
        neg_abs_le (S.eK (vX X)), hmΛ2]
    · show G (vX X) 1 ≤ 0
      rw [hG1]; exact (bend_faces hr (hXi 2) (hbend X hX)).1 hi
    · show G (vX X) 2 ≤ 0
      rw [hG2]; exact (bend_faces hr (hXi 2) (hbend X hX)).2.2.1 hi
    · show G (vX X) 3 ≤ 0
      have hi' : X 3 = -1 := hi
      obtain ⟨hD, -⟩ := hbase X hX
      have hy : vX X 2 = -Real.exp (-θ * t) := by rw [hv2, hi']; ring
      have h5 : vX X 2 * S.gB (vX X 0) (vX X 1) (vX X 2) =
          -(Real.exp (-θ * t) * S.gB (vX X 0) (vX X 1) (vX X 2)) := by rw [hy]; ring
      rw [hG3]
      have h3 := mul_le_mul_of_nonneg_left (S.ell_family _ hD) hynpos.le
      linarith only [hℓs X hX, hℓB X hX, h3, h5, neg_abs_le (S.ℓS (vX X)),
        le_abs_self (S.ℓB (vX X 0) (vX X 1) (vX X 2) -
          vX X 2 * S.gB (vX X 0) (vX X 1) (vX X 2))]
    · show G (vX X) 4 ≤ 0
      have hi' : X 4 = -1 := hi
      have h1 := hμs X hX
      have hμv : vX X 4 = -μ₀ := by rw [hv4, hi']; ring
      rw [hG4]; rw [hμv] at h1
      linarith only [le_abs_self ((S.δ (vX X) - S.eU (vX X)) / S.c - -μ₀), h1]
    · show G (vX X) 5 ≤ 0
      have hi' : X 5 = -1 := hi
      obtain ⟨hD, hτlo, hτhi, -⟩ := hbase X hX
      have h1 := abs_le.mp (S.energy _ hD)
      have h2 : S.γL * vX X 5 = S.γE * t - W := by
        rw [hv5, hi']; field_simp; ring
      have h3 := mul_le_mul_of_nonneg_left hτlo hγE.le
      rw [hG5]
      linarith only [h1.2, h2, h3, hWdef]
  have hhi : ∀ X ∈ Brouwer.cube 6, ∀ i, X i = 1 → 0 ≤ (fun X => G (vX X)) X i := by
    intro X hX i hi
    have hXi := Brouwer.mem_cube.mp hX
    fin_cases i
    · show 0 ≤ G (vX X) 0
      have hi' : X 0 = 1 := hi
      have hξ : vX X 0 = ξ₀ := by rw [hv0, hi']; ring
      rw [hG0]
      have h1 := hΛs X hX
      rw [hξ] at h1 ⊢
      linarith only [h1, neg_abs_le (S.Λ ξ₀ (vX X 1) (vX X 2) - S.Λ ξ₀ 0 0),
        le_abs_self (S.eK (vX X)), hmΛ1]
    · show 0 ≤ G (vX X) 1
      rw [hG1]; exact (bend_faces hr (hXi 2) (hbend X hX)).2.1 hi
    · show 0 ≤ G (vX X) 2
      rw [hG2]; exact (bend_faces hr (hXi 2) (hbend X hX)).2.2.2 hi
    · show 0 ≤ G (vX X) 3
      have hi' : X 3 = 1 := hi
      obtain ⟨hD, -⟩ := hbase X hX
      have hy : vX X 2 = Real.exp (-θ * t) := by rw [hv2, hi']; ring
      have h5 : vX X 2 * S.gB (vX X 0) (vX X 1) (vX X 2) =
          Real.exp (-θ * t) * S.gB (vX X 0) (vX X 1) (vX X 2) := by rw [hy]
      rw [hG3]
      have h3 := mul_le_mul_of_nonneg_left (S.ell_family _ hD) hynpos.le
      linarith only [hℓs X hX, hℓB X hX, h3, h5, le_abs_self (S.ℓS (vX X)),
        neg_abs_le (S.ℓB (vX X 0) (vX X 1) (vX X 2) -
          vX X 2 * S.gB (vX X 0) (vX X 1) (vX X 2))]
    · show 0 ≤ G (vX X) 4
      have hi' : X 4 = 1 := hi
      have h1 := hμs X hX
      have hμv : vX X 4 = μ₀ := by rw [hv4, hi']; ring
      rw [hG4]; rw [hμv] at h1
      linarith only [neg_abs_le ((S.δ (vX X) - S.eU (vX X)) / S.c - μ₀), h1]
    · show 0 ≤ G (vX X) 5
      have hi' : X 5 = 1 := hi
      obtain ⟨hD, hτlo, hτhi, -⟩ := hbase X hX
      have h1 := abs_le.mp (S.energy _ hD)
      have h2 : S.γL * vX X 5 = S.γE * t + W := by
        rw [hv5, hi']; field_simp
      have h3 := mul_le_mul_of_nonneg_left hτhi hγE.le
      rw [hG5]
      linarith only [h1.1, h2, h3, hWdef]
  intro X hX
  have hXi := Brouwer.mem_cube.mp hX
  obtain ⟨hD, hτlo, hτhi, -, -, hξb, hyb, hμb, hxhi, hxlo, -⟩ := hbase X hX
  refine ⟨⟨hD, hξb.trans hξ₀1, hxlo, hxhi, by rw [hyW]; exact hyb,
    abs_le.mpr ⟨by linarith only [hτlo], by linarith only [hτhi]⟩, hμb.trans hμ₀1', ?_⟩,
    hlo X hX, hhi X hX, fun hFX => ?_⟩
  · have h6 : vX X 5 - S.γE * t / S.γL = W * X 5 / S.γL := by rw [hv5]; ring
    rw [h6, abs_div, abs_of_pos hγL, div_le_div_iff_of_pos_right hγL, abs_mul,
      abs_of_pos hWpos]
    exact mul_le_of_le_one_right hWpos.le (abs_le.mpr ⟨(hXi 5).1, (hXi 5).2⟩)
  have h0 : G (vX X) 0 = 0 := congrFun hFX 0
  have h1 : G (vX X) 1 = 0 := congrFun hFX 1
  have h2 : G (vX X) 2 = 0 := congrFun hFX 2
  have h3 : G (vX X) 3 = 0 := congrFun hFX 3
  have h4 : G (vX X) 4 = 0 := congrFun hFX 4
  have h5 : G (vX X) 5 = 0 := congrFun hFX 5
  rw [hG0] at h0
  rw [hG1] at h1
  rw [hG2] at h2
  rw [hG3] at h3
  rw [hG4] at h4
  rw [hG5] at h5
  have hN0 : Nf (vX X) = 0 :=
    Complex.ext (by rw [Complex.zero_re]; exact h1) (by rw [Complex.zero_im]; linarith only [h2])
  have hzz : S.zB (vX X 0) (vX X 1) (vX X 2) - S.zS (vX X) = 0 := by
    rw [hNf, div_eq_zero_iff] at hN0
    rcases hN0 with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
      · exact h'
    · exact absurd h S.Z₀_ne
  have hδ : S.δ (vX X) - S.eU (vX X) = 0 := by
    rcases div_eq_zero_iff.mp h4 with h | h
    · exact h
    · exact absurd h S.c_ne
  exact ⟨by linarith only [h0], sub_eq_zero.mp hzz, by linarith only [h3],
    Real.log_injOn_pos (Set.mem_Ioi.mpr (S.enE_pos _ hD)) (Set.mem_Ioi.mpr (S.enL_pos _ hD))
      (by linarith only [h5]), by linarith only [hδ]⟩

end FaceData

end CollinearScattering.FaceLemma
