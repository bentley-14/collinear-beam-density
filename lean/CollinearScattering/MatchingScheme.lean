import CollinearScattering.PoincareMiranda
import CollinearScattering.BeamMatchSystem

/-!
# The six-equation matching scheme (abstract form)

The last step of the shadowing argument: a simultaneous zero of six scalar equations in six
unknowns, by the Poincare-Miranda theorem (`Brouwer.poincare_miranda`). The component maps (two
boundary value problems, a finite transit, a family of incoming orbits) are abstract functions
of the unknowns, with exactly the estimates of the component files.

## Unknowns and equations

Unknowns `v : Fin 6 → ℝ`: `v 0 = ξ` (longitudinal parameter of the incoming family),
`v 1 = x` (bending amplitude parameter of the family), `v 2 = y` (angular momentum parameter of
the family), `v 3 = τ` (residence time at E), `v 4 = μ` (shift of the exit unstable coordinate at
L along the direction `e`), `v 5 = σ` (residence time at L).

Equations (all at the exit of E, except E5, E6 at the entrance of E):
* E1 `Λ(ξ, x, y) = eK(v)`: longitudinal. `Λ` is the k-coordinate of the family minus the
  unstable graph over its unstable coordinates `u₁`; `eK` is the k-coordinate of the exit of the
  E boundary value problem minus the same graph over the same `u₁`. So E1 is `k(S_E) = k(𝔅)`.
* E2, E3 `zB(ξ, x, y) = zS(v)` (complex): bending of the family equals bending of `S_E`.
* E4 `ℓB(ξ, x, y) = ℓS(v)`: angular momentum (`ℓB = y gB + O(x² + y²)`).
* E5 `enE(v) = enL(v)`: the energy coordinate at the entrance of E computed from the E side
  (backward through the box at E from the family) and from the L side (through the box at L and
  the transit). Solved in logarithmic form.
* E6 `eU(v) = δ(v)`: `eU = φ(U_E - Ψ_E(s₀))`, `δ = φ(Tr.1 - Ψ_E(s₀))`, so E6 is
  `φ(U_E) = φ(Tr.1)`.

## Normalized controls

`X ∈ [-1, 1]⁶`, a winding index `n`, `τₙ = τ' + 2πn/ω` with `e^{iωτ'} z*/Z₀ = r := |z*|/|Z₀|`,
`P := π/(2ω)`, `θ := (ν + ρ)/2`, `yₙ := e^{-θτₙ}`, `W := H + γ_E P + 1`:
* `ξ = ξ₀ X₀`;
* `τ = τₙ + p/ω` with phase `p = arcsin(X₂/2)` (so `|τ - τₙ| ≤ P`, `sin p = X₂/2`, `cos p ≥ 1/2`);
* `x = e^{-ντ} ρ(X₁)` with `ρ(X₁) = r (9 + 7X₁)/8 ∈ [r/4, 2r]` (`BeamMatchSystem.amplitude`);
* `y = yₙ X₃`; `μ = μ₀ X₄`; `σ = (γ_E τₙ + W X₅)/γ_L`.

Residuals (the zero set is unchanged by each normalization):
* `F₀ = Λ - eK`;
* `F₁ = Re 𝒩`, `F₂ = -Im 𝒩`, where `𝒩 = e^{ντ} (zB - zS)/Z₀`;
* `F₃ = ℓB - ℓS`;
* `F₄ = (δ - eU)/c`;
* `F₅ = log enE - log enL`.

## The budget, face by face (12 faces)

Order of constants: the box at E and its constants (`ε`, `Mz`, `Mℓ`, `Cb`, ...) are fixed
first, with `ε (Mz + Mℓ) ≤ |z*|/40`. Then `η := |z*|/40`, giving `μ₁, σ₁` with
`|z₀ - z*| ≤ η` for `|μ| ≤ μ₁`, `σ ≥ σ₁`. Then `ξ₀ ≤ min(ξmax, |Z₀|/(80 (Cb + 1)))`, which fixes
`mΛ := min(Λ(ξ₀,0,0), -Λ(-ξ₀,0,0)) > 0`. Then `μ₀ ≤ min(μmax, μ₁, μT)`, where `μT` is the radius on which the transversality
estimate holds with `ε' = |c|/4`. Last, `N`.

On every face `τ ∈ [τₙ - P, τₙ + P]`, `σ ≥ (γ_E τₙ - W)/γ_L`, `|x| ≤ 2r e^{-ντ}`, `|y| ≤ yₙ`.

* Faces `X₀ = ∓1` (`ξ = ∓ξ₀`), equation E1. Leading term `Λ(∓ξ₀, 0, 0)`, of sign `∓` and size
  at least `mΛ`. Errors: `LΛ (|x| + |y|) ≤ LΛ (2r e^{-ν(τₙ-P)} + e^{-θτₙ})` and
  `|eK| ≤ CK e^{-bK(τₙ - P)}`. Condition: their sum `< mΛ`; holds for `n` large (after `ξ₀`).
  Only `bK > 0` is used, not `bK > 2ν`.
* Faces `X₁ = ∓1` (amplitude) and `X₂ = ∓1` (phase), equations E2, E3. With
  `e^{iωτₙ} z* = r Z₀`, `𝒩 = ρ - r e^{ip} + (a) - (b) - (c)`,
  `(a) = e^{ντ}(zB - x Z₀)/Z₀`, `(b) = e^{ντ}(zS - e^{-ντ} e^{iωτ} z₀)/Z₀`,
  `(c) = e^{ip} e^{iωτₙ}(z₀ - z*)/Z₀`. Each of the five error pieces is at most `r/40`:
  - `(a)`, `ξ` part: `Cb |ξ| |x| e^{ντ}/|Z₀| ≤ 2 Cb ξ₀ r/|Z₀| ≤ r/40` by the choice of `ξ₀`;
  - `(a)`, `y` part: `Cb yₙ e^{ντ}/|Z₀| ≤ Cb e^{νP} e^{-(θ-ν)τₙ}/|Z₀| ≤ r/40` for `n` large.
    This needs `θ > ν`, i.e. `ρ > ν`;
  - `(a)`, `x²` part: `Cb x² e^{ντ}/|Z₀| ≤ 4 Cb r² e^{-ν(τₙ-P)}/|Z₀| ≤ r/40` for `n` large;
  - `(b)`: `≤ ε (|z₀| + |ℓ₀|)/|Z₀| ≤ ε (Mz + Mℓ)/|Z₀| ≤ r/40` by the box condition;
  - `(c)`: `|z₀ - z*|/|Z₀| ≤ η/|Z₀| = r/40` by the choice of `μ₀` and `n` large (`σ ≥ σ₁`).
  So `|𝒩 - (ρ - r e^{ip})| ≤ r/8`. Leading term: `Re = ρ - r cos p`, `-Im = r sin p = r X₂/2`.
  `X₁ = -1`: `Re 𝒩 ≤ r/4 - r/2 + r/8 < 0`; `X₁ = 1`: `Re 𝒩 ≥ 2r - r - r/8 > 0`;
  `X₂ = ∓1`: `-Im 𝒩 = ∓r/2 ± r/8`, signs `∓`.
* Faces `X₃ = ∓1` (`y = ∓yₙ`), equation E4. Leading term `y g`, of size `≥ g₀ yₙ`. Errors,
  each at most `g₀ yₙ/3`:
  - `|ℓS| ≤ |ℓ₀| e^{-ρτ + Kℓ} ≤ Mℓ e^{Kℓ} e^{ρP} e^{-ρτₙ}`; condition
    `Mℓ e^{Kℓ} e^{ρP} e^{-(ρ-θ)τₙ} ≤ g₀/3`, for `n` large; needs `ρ > θ`;
  - `Cℓ x² ≤ 4 Cℓ r² e^{-2ν(τₙ-P)}`; condition `4 Cℓ r² e^{2νP} e^{-(2ν-θ)τₙ} ≤ g₀/3`, for `n`
    large; needs `2ν > θ`, guaranteed by the hypothesis `ρ ≤ 2ν` (then `θ ≤ 3ν/2`);
  - `Cℓ yₙ² = Cℓ e^{-θτₙ} yₙ`; condition `Cℓ e^{-θτₙ} ≤ g₀/3`, for `n` large. Together with the bending
  `y` part: `e^{-ρτ} ≪ yₙ ≪ e^{-ντ}`, which is possible exactly when `ρ > ν`. Any rate `ρ > ν`
  with a bounded factor `e^{Kℓ}` works; `ell_decay_Eplus_sharp` gives `ρ = vE/2 = 2ν`.
* Faces `X₄ = ∓1` (`μ = ∓μ₀`), equation E6. `F₄ = μ + (δ - cμ - eU)/c`, error
  `≤ (|c|/4 |μ| + Cβ e^{-βσ} + Cα e^{-ατ})/|c| ≤ μ₀/4 + μ₀/4 + μ₀/4`: the transversality
  estimate is used in the form `|δ - cμ| ≤ ε'|μ| + Cβ e^{-βσ}` for `|μ| ≤ μT(ε')` (graphs only
  differentiable at base points; no `μ²` term), with `ε' = |c|/4`, and `μ₀ ≤ μT`; the other two
  for `n` large (after `μ₀`).
* Faces `X₅ = ∓1`, equation E5. `|F₅ - (γ_L σ - γ_E τ)| ≤ H` and
  `γ_L σ - γ_E τ = γ_E (τₙ - τ) ± W`, of modulus `≥ W - γ_E P = H + 1`. No condition.
* Domain: for `n` large, `τₙ - P ≥ T₀`, `σ ≥ max(S₀, σ₁)`, `2r e^{-ν(τₙ-P)} ≤ xmax`,
  `yₙ ≤ ymax`; `ξ₀ ≤ ξmax`, `μ₀ ≤ μmax` by choice.

Every condition is either one of the box conditions (`ε (Mz + Mℓ) ≤ |z*|/40`, a property of the
box fixed first) or an inequality between quantities fixed earlier and a decaying exponential of
`τₙ`. So the scheme closes, under the hypothesis `ρ > ν` on the decay of `ℓ` through the box
at E.
-/

namespace CollinearScattering.MatchingScheme

open Set Real Filter Topology

/-- The six unknowns `(ξ, x, y, τ, μ, σ)`. -/
abbrev V := Fin 6 → ℝ

/-- The control region on which the component estimates are assumed. -/
def dom (ξmax xmax ymax μmax T₀ S₀ : ℝ) : Set V :=
  {v | |v 0| ≤ ξmax ∧ |v 1| ≤ xmax ∧ |v 2| ≤ ymax ∧ T₀ ≤ v 3 ∧ |v 4| ≤ μmax ∧ S₀ ≤ v 5}

/-- The abstract matching scheme: component maps as functions of the unknowns, with the
estimates of the component files. -/
structure Scheme where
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
  cont_zB : ContinuousOn (fun v : V => zB (v 0) (v 1) (v 2)) (dom ξmax xmax ymax μmax T₀ S₀)
  cont_gB : ContinuousOn (fun v : V => gB (v 0) (v 1) (v 2)) (dom ξmax xmax ymax μmax T₀ S₀)
  cont_ℓB : ContinuousOn (fun v : V => ℓB (v 0) (v 1) (v 2)) (dom ξmax xmax ymax μmax T₀ S₀)
  cont_Λ : ContinuousOn (fun v : V => Λ (v 0) (v 1) (v 2)) (dom ξmax xmax ymax μmax T₀ S₀)
  cont_zS : ContinuousOn zS (dom ξmax xmax ymax μmax T₀ S₀)
  cont_ℓS : ContinuousOn ℓS (dom ξmax xmax ymax μmax T₀ S₀)
  cont_eK : ContinuousOn eK (dom ξmax xmax ymax μmax T₀ S₀)
  cont_eU : ContinuousOn eU (dom ξmax xmax ymax μmax T₀ S₀)
  cont_δ : ContinuousOn δ (dom ξmax xmax ymax μmax T₀ S₀)
  cont_enE : ContinuousOn enE (dom ξmax xmax ymax μmax T₀ S₀)
  cont_enL : ContinuousOn enL (dom ξmax xmax ymax μmax T₀ S₀)
  /-- Bending through the box at E: `|e^{λτ} z(S_E) - z₀| ≤ ε (|z₀| + |ℓ₀|)`, multiplied by
  `e^{-λτ}`, `λ = ν - iω`. -/
  bend_exit : ∀ v ∈ dom ξmax xmax ymax μmax T₀ S₀,
    ‖zS v - (Real.exp (-ν * v 3) : ℂ) * Complex.exp ((ω * v 3 : ℝ) * Complex.I) * z0 v‖ ≤
      ε * Real.exp (-ν * v 3) * (‖z0 v‖ + |ℓ0 v|)
  z0_bound : ∀ v ∈ dom ξmax xmax ymax μmax T₀ S₀, ‖z0 v‖ ≤ Mz
  ℓ0_bound : ∀ v ∈ dom ξmax xmax ymax μmax T₀ S₀, |ℓ0 v| ≤ Mℓ
  /-- The box condition on `ε`. -/
  bend_budget : ε * (Mz + Mℓ) ≤ ‖zstar‖ / 40
  /-- Continuity of the entrance bending in `(μ, σ)` at the reference, uniformly. -/
  z0_near : ∀ η > 0, ∃ μ₁ > 0, ∃ σ₁ : ℝ, ∀ v ∈ dom ξmax xmax ymax μmax T₀ S₀,
    |v 4| ≤ μ₁ → σ₁ ≤ v 5 → ‖z0 v - zstar‖ ≤ η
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
  long_pos : ∀ ξ, 0 < ξ → ξ ≤ ξmax → 0 < Λ ξ 0 0
  long_neg : ∀ ξ, -ξmax ≤ ξ → ξ < 0 → Λ ξ 0 0 < 0
  long_lip : ∀ v ∈ dom ξmax xmax ymax μmax T₀ S₀,
    |Λ (v 0) (v 1) (v 2) - Λ (v 0) 0 0| ≤ LΛ * (|v 1| + |v 2|)
  /-- The entrance of the E boundary value problem is near the stable graph. -/
  entr_unstable : ∀ v ∈ dom ξmax xmax ymax μmax T₀ S₀, |eU v| ≤ Cα * Real.exp (-α * v 3)
  /-- Transversality, with the L boundary value problem error already inserted. -/
  transversal : ∀ ε' > 0, ∃ μ₁ > 0, ∀ v ∈ dom ξmax xmax ymax μmax T₀ S₀, |v 4| ≤ μ₁ →
    |δ v - c * v 4| ≤ ε' * |v 4| + Cβ * Real.exp (-β * v 5)
  enE_pos : ∀ v ∈ dom ξmax xmax ymax μmax T₀ S₀, 0 < enE v
  enL_pos : ∀ v ∈ dom ξmax xmax ymax μmax T₀ S₀, 0 < enL v
  /-- Logarithmic energy transport through both boxes and the transit. -/
  energy : ∀ v ∈ dom ξmax xmax ymax μmax T₀ S₀,
    |Real.log (enE v) - Real.log (enL v) - (γL * v 5 - γE * v 3)| ≤ H

/-! ## Helper lemmas -/

/-- An exponential of a quantity tending to infinity is eventually small. -/
lemma ev_exp {g : ℝ → ℝ} (hg : Tendsto g atTop atTop) (K : ℝ) {t₀ : ℝ} (h : 0 < t₀) :
    ∀ᶠ t in atTop, K * Real.exp (-(g t)) < t₀ := by
  have h1 : Tendsto (fun t => K * Real.exp (-(g t))) atTop (𝓝 (K * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hg).const_mul K
  rw [mul_zero] at h1
  exact h1.eventually (gt_mem_nhds h)

lemma tendsto_affine {κ : ℝ} (hκ : 0 < κ) (d : ℝ) :
    Tendsto (fun t : ℝ => κ * t + d) atTop atTop :=
  tendsto_atTop_add_const_right _ d (tendsto_id.const_mul_atTop hκ)

/-- The error decomposition of the normalized bending residual. -/
lemma bend_decomp {zB zS z0 zstar Z₀ : ℂ} {ν ω τ tn p x ρ r : ℝ} (hZ : Z₀ ≠ 0)
    (hτ : ω * τ = ω * tn + p) (hx : x = Real.exp (-ν * τ) * ρ)
    (hrot : Complex.exp ((ω * tn : ℝ) * Complex.I) * zstar = (r : ℂ) * Z₀) :
    ‖(Real.exp (ν * τ) : ℂ) * (zB - zS) / Z₀ -
        ((ρ : ℂ) - (r : ℂ) * Complex.exp ((p : ℝ) * Complex.I))‖ ≤
      Real.exp (ν * τ) * ‖zB - (x : ℂ) * Z₀‖ / ‖Z₀‖ +
      Real.exp (ν * τ) * ‖zS - (Real.exp (-ν * τ) : ℂ) *
        Complex.exp ((ω * τ : ℝ) * Complex.I) * z0‖ / ‖Z₀‖ +
      ‖z0 - zstar‖ / ‖Z₀‖ := by
  have hE : (Real.exp (ν * τ) : ℂ) * (Real.exp (-ν * τ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    simp
  have hrot2 : Complex.exp ((ω * τ : ℝ) * Complex.I) =
      Complex.exp ((ω * tn : ℝ) * Complex.I) * Complex.exp ((p : ℝ) * Complex.I) := by
    rw [← Complex.exp_add, hτ]
    congr 1
    push_cast
    ring
  have hxc : (x : ℂ) = (Real.exp (-ν * τ) : ℂ) * (ρ : ℂ) := by rw [hx]; push_cast; ring
  obtain ⟨E, hEdef⟩ : ∃ E : ℂ, E = (Real.exp (ν * τ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨e, hedef⟩ : ∃ e : ℂ, e = (Real.exp (-ν * τ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R : ℂ, R = Complex.exp ((ω * tn : ℝ) * Complex.I) := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℂ, Q = Complex.exp ((p : ℝ) * Complex.I) := ⟨_, rfl⟩
  have key : (Real.exp (ν * τ) : ℂ) * (zB - zS) / Z₀ -
        ((ρ : ℂ) - (r : ℂ) * Complex.exp ((p : ℝ) * Complex.I)) =
      (Real.exp (ν * τ) : ℂ) * (zB - (x : ℂ) * Z₀) / Z₀ -
      (Real.exp (ν * τ) : ℂ) * (zS - (Real.exp (-ν * τ) : ℂ) *
        Complex.exp ((ω * τ : ℝ) * Complex.I) * z0) / Z₀ -
      Complex.exp ((p : ℝ) * Complex.I) * Complex.exp ((ω * tn : ℝ) * Complex.I) *
        (z0 - zstar) / Z₀ := by
    rw [hrot2, hxc, ← hEdef, ← hedef, ← hRdef, ← hQdef]
    rw [← hEdef, ← hedef] at hE
    rw [← hRdef] at hrot
    have hr' : (r : ℂ) = R * zstar / Z₀ := eq_div_of_mul_eq hZ hrot.symm
    rw [hr']
    have hZ' : Z₀ * Z₀⁻¹ = 1 := mul_inv_cancel₀ hZ
    linear_combination (ρ - R * Q * z0 / Z₀) * hE + (E * ρ * e) * hZ'
  rw [key]
  have hZn : 0 < ‖Z₀‖ := norm_pos_iff.mpr hZ
  have hEn : ‖(Real.exp (ν * τ) : ℂ)‖ = Real.exp (ν * τ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc _ ≤ ‖(Real.exp (ν * τ) : ℂ) * (zB - (x : ℂ) * Z₀) / Z₀‖ +
        ‖(Real.exp (ν * τ) : ℂ) * (zS - (Real.exp (-ν * τ) : ℂ) *
          Complex.exp ((ω * τ : ℝ) * Complex.I) * z0) / Z₀‖ +
        ‖Complex.exp ((p : ℝ) * Complex.I) * Complex.exp ((ω * tn : ℝ) * Complex.I) *
          (z0 - zstar) / Z₀‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ = _ := by
        rw [norm_div, norm_div, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, hEn,
          Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul]

/-- The face signs of the two bending components. -/
lemma bend_faces {N : ℂ} {r a b : ℝ} (hr : 0 < r)
    (hb : b ∈ Icc (-1 : ℝ) 1)
    (h : ‖N - ((BeamMatchSystem.amplitude r a : ℂ) -
      (r : ℂ) * Complex.exp ((Real.arcsin (b / 2) : ℝ) * Complex.I))‖ ≤ r / 8) :
    (a = -1 → N.re ≤ 0) ∧ (a = 1 → 0 ≤ N.re) ∧ (b = -1 → -N.im ≤ 0) ∧
      (b = 1 → 0 ≤ -N.im) := by
  obtain ⟨hsin, hcos1, hcos2⟩ := BeamMatchSystem.phase_chart hb
  unfold BeamMatchSystem.phaseCos at hcos1 hcos2
  have hre := (Complex.abs_re_le_norm _).trans h
  have him := (Complex.abs_im_le_norm _).trans h
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, hsin] at hre him
  have hre' := abs_le.mp hre
  have him' := abs_le.mp him
  have hc1 := mul_le_mul_of_nonneg_left hcos1 hr.le
  have hc2 := mul_le_mul_of_nonneg_left hcos2 hr.le
  unfold BeamMatchSystem.amplitude at hre'
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · rw [h1] at hre'; nlinarith [hre'.1, hre'.2]
  · rw [h1] at hre'; nlinarith [hre'.1, hre'.2]
  · rw [h1] at him'; nlinarith [him'.1, him'.2]
  · rw [h1] at him'; nlinarith [him'.1, him'.2]

lemma ev_exp_lin {κ : ℝ} (hκ : 0 < κ) (d K : ℝ) {t₀ : ℝ} (h : 0 < t₀) :
    ∀ᶠ t in atTop, K * Real.exp (-(κ * t + d)) < t₀ :=
  ev_exp (tendsto_affine hκ d) K h

lemma exp_shift {κ τ t P : ℝ} (hκ : 0 ≤ κ) (h : t - P ≤ τ) :
    Real.exp (-κ * τ) ≤ Real.exp (-(κ * t + -(κ * P))) :=
  Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h hκ])

lemma exp_up {ν θ τ t P : ℝ} (hν : 0 ≤ ν) (h : τ ≤ t + P) :
    Real.exp (ν * τ) * Real.exp (-θ * t) ≤ Real.exp (-((θ - ν) * t + -(ν * P))) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h hν])

namespace Scheme

variable (S : Scheme)

/-- The control region. -/
def D : Set V := dom S.ξmax S.xmax S.ymax S.μmax S.T₀ S.S₀

/-- `r = |z*|/|Z₀|`: the reference amplitude of the normalized bending residual. -/
noncomputable def r : ℝ := ‖S.zstar‖ / ‖S.Z₀‖

/-- The residence time at E of winding index `n`: `e^{iωτₙ} z*/Z₀ = r`. -/
noncomputable def tau (n : ℕ) : ℝ := (-Complex.arg (S.zstar / S.Z₀) + 2 * π * n) / S.ω

/-- The angular momentum window `yₙ = e^{-θτₙ}`, `θ = (ν + ρ)/2`. -/
noncomputable def yWin (t : ℝ) : ℝ := Real.exp (-((S.ν + S.ρ) / 2) * t)

/-- Half-width (times `γ_L`) of the window of the residence time at L. -/
noncomputable def W : ℝ := S.H + S.γE * (π / (2 * S.ω)) + 1

lemma r_pos : 0 < S.r := div_pos (norm_pos_iff.mpr S.zstar_ne) (norm_pos_iff.mpr S.Z₀_ne)

lemma r_mul : S.r * ‖S.Z₀‖ = ‖S.zstar‖ := div_mul_cancel₀ _ (norm_pos_iff.mpr S.Z₀_ne).ne'

lemma rot (n : ℕ) :
    Complex.exp ((S.ω * S.tau n : ℝ) * Complex.I) * S.zstar = (S.r : ℂ) * S.Z₀ := by
  obtain ⟨w, hw⟩ : ∃ w, w = S.zstar / S.Z₀ := ⟨_, rfl⟩
  have hz : S.zstar = w * S.Z₀ := by rw [hw]; exact (div_mul_cancel₀ _ S.Z₀_ne).symm
  have hreal : S.ω * S.tau n = -Complex.arg w + 2 * π * n := by
    unfold tau; rw [← hw]; field_simp [S.ω_pos.ne']
  have h1 : Complex.exp ((S.ω * S.tau n : ℝ) * Complex.I) =
      Complex.exp (-(Complex.arg w : ℂ) * Complex.I) := by
    rw [hreal]
    push_cast
    rw [show (-(Complex.arg w : ℂ) + 2 * π * n) * Complex.I =
      -(Complex.arg w : ℂ) * Complex.I + n * (2 * π * Complex.I) by ring, Complex.exp_add,
      Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have h2 : Complex.exp (-(Complex.arg w : ℂ) * Complex.I) *
      Complex.exp ((Complex.arg w : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, show -(Complex.arg w : ℂ) * Complex.I +
      (Complex.arg w : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]
  have h3 : ((‖w‖ : ℝ) : ℂ) = (S.r : ℂ) := by
    congr 1; rw [hw, norm_div]; exact rfl
  have hw2 := (Complex.norm_mul_exp_arg_mul_I w).symm
  rw [h1, hz, ← h3]
  linear_combination (Complex.exp (-(Complex.arg w : ℂ) * Complex.I) * S.Z₀) * hw2 +
    (((‖w‖ : ℝ) : ℂ) * S.Z₀) * h2

lemma tendsto_tau : Tendsto S.tau atTop atTop := by
  have h := (tendsto_affine (κ := 2 * π / S.ω) (by have := S.ω_pos; positivity)
    (-Complex.arg (S.zstar / S.Z₀) / S.ω)).comp tendsto_natCast_atTop_atTop
  refine h.congr fun n => ?_
  simp only [Function.comp]
  unfold tau
  field_simp
  ring

set_option maxHeartbeats 2000000 in
/-- **The six-equation matching theorem.** For every sufficiently large winding index `n` there
is a simultaneous solution of the six matching equations E1 to E6, with `ξ`, `μ` as small as
prescribed, the bending amplitude `x ∈ [r/4, 2r] e^{-ντ}`, `|y| ≤ yₙ = e^{-θτₙ}`, `τ` in the
phase window of `τₙ` and `σ` in a window of fixed width around `γ_E τₙ/γ_L`. -/
theorem exists_solution {ξ₁ μ₁' : ℝ} (hξ₁ : 0 < ξ₁) (hμ₁' : 0 < μ₁') :
    ∃ N : ℕ, ∀ n ≥ N, ∃ v ∈ S.D,
      S.Λ (v 0) (v 1) (v 2) = S.eK v ∧
      S.zB (v 0) (v 1) (v 2) = S.zS v ∧
      S.ℓB (v 0) (v 1) (v 2) = S.ℓS v ∧
      S.enE v = S.enL v ∧
      S.eU v = S.δ v ∧
      |v 0| ≤ ξ₁ ∧
      S.r / 4 * Real.exp (-S.ν * v 3) ≤ v 1 ∧ v 1 ≤ 2 * S.r * Real.exp (-S.ν * v 3) ∧
      |v 2| ≤ S.yWin (S.tau n) ∧
      |v 3 - S.tau n| ≤ π / (2 * S.ω) ∧
      |v 4| ≤ μ₁' ∧
      |v 5 - S.γE * S.tau n / S.γL| ≤ S.W / S.γL := by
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
  -- the entrance bending window
  obtain ⟨μ₁, hμ₁, σ₁, hz0⟩ := S.z0_near (‖S.zstar‖ / 40) (by positivity)
  -- ξ₀
  obtain ⟨ξ₀, hξ₀⟩ : ∃ ξ₀, ξ₀ = min (min S.ξmax ξ₁) (‖S.Z₀‖ / (80 * (S.Cb + 1))) := ⟨_, rfl⟩
  have hξ₀pos : 0 < ξ₀ := by
    rw [hξ₀]; exact lt_min (lt_min S.ξmax_pos hξ₁) (by positivity)
  have hξ₀max : ξ₀ ≤ S.ξmax := by rw [hξ₀]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hξ₀1 : ξ₀ ≤ ξ₁ := by rw [hξ₀]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hξ₀b : 80 * S.Cb * ξ₀ ≤ ‖S.Z₀‖ := by
    have h1 : ξ₀ ≤ ‖S.Z₀‖ / (80 * (S.Cb + 1)) := by rw [hξ₀]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  -- the longitudinal margin
  have hΛp := S.long_pos ξ₀ hξ₀pos hξ₀max
  have hΛn := S.long_neg (-ξ₀) (by linarith) (by linarith)
  obtain ⟨mΛ, hmΛ⟩ : ∃ m, m = min (S.Λ ξ₀ 0 0) (-S.Λ (-ξ₀) 0 0) := ⟨_, rfl⟩
  have hmΛpos : 0 < mΛ := by rw [hmΛ]; exact lt_min hΛp (by linarith)
  have hmΛ1 : mΛ ≤ S.Λ ξ₀ 0 0 := by rw [hmΛ]; exact min_le_left _ _
  have hmΛ2 : mΛ ≤ -S.Λ (-ξ₀) 0 0 := by rw [hmΛ]; exact min_le_right _ _
  -- μ₀
  obtain ⟨μT, hμT, htr⟩ := S.transversal (|S.c| / 4) (by positivity)
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀, μ₀ = min (min S.μmax μ₁') (min μ₁ μT) := ⟨_, rfl⟩
  have hμ₀pos : 0 < μ₀ := by
    rw [hμ₀]; exact lt_min (lt_min S.μmax_pos hμ₁') (lt_min hμ₁ hμT)
  have hμ₀max : μ₀ ≤ S.μmax := by rw [hμ₀]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hμ₀1' : μ₀ ≤ μ₁' := by rw [hμ₀]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hμ₀1 : μ₀ ≤ μ₁ := by rw [hμ₀]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hμ₀T : μ₀ ≤ μT := by rw [hμ₀]; exact (min_le_right _ _).trans (min_le_right _ _)
  -- eventual conditions on the reference time `t = τₙ`
  have e1 : ∀ᶠ t in atTop, S.T₀ ≤ t - P :=
    (eventually_ge_atTop (S.T₀ + P)).mono fun t ht => by linarith
  have e2 : ∀ᶠ t in atTop, S.S₀ ≤ (S.γE * t - W) / S.γL ∧ σ₁ ≤ (S.γE * t - W) / S.γL :=
    (eventually_ge_atTop ((S.γL * max S.S₀ σ₁ + W) / S.γE)).mono fun t ht => by
      have h1 : S.γL * max S.S₀ σ₁ + W ≤ t * S.γE := (div_le_iff₀ hγE).mp ht
      have h2 : max S.S₀ σ₁ ≤ (S.γE * t - W) / S.γL := (le_div_iff₀ hγL).mpr (by linarith)
      exact ⟨(le_max_left _ _).trans h2, (le_max_right _ _).trans h2⟩
  have e3 := ev_exp_lin hν (-(S.ν * P)) (2 * S.r) S.xmax_pos
  have e4 := ev_exp_lin hθpos 0 1 S.ymax_pos
  have e5 := ev_exp_lin hν (-(S.ν * P)) (S.LΛ * (2 * S.r)) (by positivity : 0 < mΛ / 3)
  have e6 := ev_exp_lin hθpos 0 S.LΛ (by positivity : 0 < mΛ / 3)
  have e7 := ev_exp_lin S.bK_pos (-(S.bK * P)) S.CK (by positivity : 0 < mΛ / 3)
  have e8 := ev_exp_lin hθν (-(S.ν * P)) S.Cb (by positivity : 0 < ‖S.zstar‖ / 40)
  have e9 := ev_exp_lin hν (-(S.ν * P)) (S.Cb * (4 * S.r ^ 2))
    (by positivity : 0 < ‖S.zstar‖ / 40)
  have hg3 : 0 < S.g₀ / 3 := by have := S.g₀_pos; positivity
  have h2νθ : 0 < 2 * S.ν - θ := by rw [hθ]; linarith [S.ρ_le_two_ν]
  have e10 := ev_exp_lin hρθ (-(S.ρ * P)) (S.Mℓ * Real.exp S.Kℓ) hg3
  have e13 := ev_exp_lin h2νθ (-(2 * S.ν * P)) (S.Cℓ * (4 * S.r ^ 2)) hg3
  have e14 := ev_exp_lin hθpos 0 S.Cℓ hg3
  have hβγ : 0 < S.β * S.γE / S.γL := by have := S.β_pos; positivity
  have e11 := ev_exp_lin hβγ (-(S.β * W / S.γL)) S.Cβ (by positivity : 0 < |S.c| * μ₀ / 4)
  have e12 := ev_exp_lin S.α_pos (-(S.α * P)) S.Cα (by positivity : 0 < |S.c| * μ₀ / 4)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (S.tendsto_tau.eventually
    (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and (e7.and (e8.and (e9.and (e10.and
      (e11.and (e12.and (e13.and e14))))))))))))))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨c1, ⟨c2a, c2b⟩, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := hN n hn
  obtain ⟨t, ht⟩ : ∃ t, t = S.tau n := ⟨_, rfl⟩
  rw [← ht] at c1 c2a c2b c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14
  have hrot := S.rot n
  rw [← ht] at hrot
  rw [← ht, hyW, ← hW, ← hP]
  have hyn : Real.exp (-θ * t) = Real.exp (-(θ * t + 0)) := by congr 1; ring
  have hynpos : 0 < Real.exp (-θ * t) := Real.exp_pos _
  -- the parametrization of the unknowns by the normalized controls
  obtain ⟨vX, hv0, hv1, hv2, hv3, hv4, hv5, hvc⟩ : ∃ vX : V → V,
      (∀ X, vX X 0 = ξ₀ * X 0) ∧
      (∀ X, vX X 1 = Real.exp (-S.ν * (t + Real.arcsin (X 2 / 2) / S.ω)) *
        BeamMatchSystem.amplitude S.r (X 1)) ∧
      (∀ X, vX X 2 = Real.exp (-θ * t) * X 3) ∧
      (∀ X, vX X 3 = t + Real.arcsin (X 2 / 2) / S.ω) ∧
      (∀ X, vX X 4 = μ₀ * X 4) ∧
      (∀ X, vX X 5 = (S.γE * t + W * X 5) / S.γL) ∧ Continuous vX := by
    have hτc : Continuous fun X : V => t + Real.arcsin (X 2 / 2) / S.ω :=
      continuous_const.add ((Real.continuous_arcsin.comp
        ((continuous_apply 2).div_const 2)).div_const _)
    have hac : Continuous fun X : V => BeamMatchSystem.amplitude S.r (X 1) := by
      unfold BeamMatchSystem.amplitude; fun_prop
    refine ⟨fun X => ![ξ₀ * X 0, Real.exp (-S.ν * (t + Real.arcsin (X 2 / 2) / S.ω)) *
        BeamMatchSystem.amplitude S.r (X 1), Real.exp (-θ * t) * X 3,
        t + Real.arcsin (X 2 / 2) / S.ω, μ₀ * X 4, (S.γE * t + W * X 5) / S.γL],
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
    exact (continuous_const.mul (continuous_apply 0)).matrixVecCons
      (((Real.continuous_exp.comp (continuous_const.mul hτc)).mul hac).matrixVecCons
      ((continuous_const.mul (continuous_apply 3)).matrixVecCons
      (hτc.matrixVecCons ((continuous_const.mul (continuous_apply 4)).matrixVecCons
      (((continuous_const.add (continuous_const.mul (continuous_apply 5))).div_const _
        ).matrixVecCons continuous_const)))))
  -- the normalized bending residual
  obtain ⟨Nf, hNf⟩ : ∃ Nf : V → ℂ, ∀ v, Nf v =
      (Real.exp (S.ν * v 3) : ℂ) * (S.zB (v 0) (v 1) (v 2) - S.zS v) / S.Z₀ :=
    ⟨fun v => (Real.exp (S.ν * v 3) : ℂ) * (S.zB (v 0) (v 1) (v 2) - S.zS v) / S.Z₀,
      fun _ => rfl⟩
  have hNc : ContinuousOn Nf S.D := by
    have h : Nf = fun v =>
        (Real.exp (S.ν * v 3) : ℂ) * (S.zB (v 0) (v 1) (v 2) - S.zS v) / S.Z₀ :=
      funext hNf
    rw [h]
    exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_apply 3)))).continuousOn.mul
      (S.cont_zB.sub S.cont_zS)).div_const S.Z₀
  -- the six residuals
  obtain ⟨G, hG0, hG1, hG2, hG3, hG4, hG5, hGc⟩ : ∃ G : V → V,
      (∀ v, G v 0 = S.Λ (v 0) (v 1) (v 2) - S.eK v) ∧
      (∀ v, G v 1 = (Nf v).re) ∧
      (∀ v, G v 2 = -(Nf v).im) ∧
      (∀ v, G v 3 = S.ℓB (v 0) (v 1) (v 2) - S.ℓS v) ∧
      (∀ v, G v 4 = (S.δ v - S.eU v) / S.c) ∧
      (∀ v, G v 5 = Real.log (S.enE v) - Real.log (S.enL v)) ∧ ContinuousOn G S.D := by
    refine ⟨fun v => ![S.Λ (v 0) (v 1) (v 2) - S.eK v, (Nf v).re, -(Nf v).im,
      S.ℓB (v 0) (v 1) (v 2) - S.ℓS v, (S.δ v - S.eU v) / S.c,
      Real.log (S.enE v) - Real.log (S.enL v)],
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
    exact (S.cont_Λ.sub S.cont_eK).matrixVecCons
      ((Complex.continuous_re.comp_continuousOn hNc).matrixVecCons
      ((Complex.continuous_im.comp_continuousOn hNc).neg.matrixVecCons
      ((S.cont_ℓB.sub S.cont_ℓS).matrixVecCons
      (((S.cont_δ.sub S.cont_eU).div_const S.c).matrixVecCons
      (((S.cont_enE.log fun v hv => (S.enE_pos v hv).ne').sub
        (S.cont_enL.log fun v hv => (S.enL_pos v hv).ne')).matrixVecCons
        continuousOn_const)))))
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
  -- Poincare-Miranda
  obtain ⟨X, hX, hFX⟩ := Brouwer.poincare_miranda (F := fun X => G (vX X))
    (hGc.comp hvc.continuousOn fun X hX => (hbase X hX).1) hlo hhi
  have hXi := Brouwer.mem_cube.mp hX
  obtain ⟨hD, hτlo, hτhi, -, -, hξb, hyb, hμb, hxhi, hxlo, -⟩ := hbase X hX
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
  refine ⟨vX X, hD, by linarith only [h0], sub_eq_zero.mp hzz, by linarith only [h3],
    Real.log_injOn_pos (Set.mem_Ioi.mpr (S.enE_pos _ hD)) (Set.mem_Ioi.mpr (S.enL_pos _ hD))
      (by linarith only [h5]), by linarith only [hδ], hξb.trans hξ₀1, hxlo, hxhi, hyb,
    abs_le.mpr ⟨by linarith only [hτlo], by linarith only [hτhi]⟩, hμb.trans hμ₀1', ?_⟩
  have h6 : vX X 5 - S.γE * t / S.γL = W * X 5 / S.γL := by rw [hv5]; ring
  rw [h6, abs_div, abs_of_pos hγL, div_le_div_iff_of_pos_right hγL, abs_mul, abs_of_pos hWpos]
  exact mul_le_of_le_one_right hWpos.le (abs_le.mpr ⟨(hXi 5).1, (hXi 5).2⟩)

/-- After E5 and E6 the two unstable coordinates at the entrance of E agree, provided `φ` and the
energy determine the unstable coordinate for fixed stable coordinates (injectivity). `UE` is the
entrance unstable coordinate of the E boundary value problem, `UT` the unstable part of the
transit endpoint, `Gen u v` the energy of the point with unstable coordinate `u` and stable
coordinate `s₀(v)`. -/
theorem unstable_agree {U : Type*} (φ : U → ℝ) (Gen : U → V → ℝ) (UE UT : V → U)
    (hφ : ∀ v ∈ S.D, S.eU v - S.δ v = φ (UE v) - φ (UT v))
    (hGE : ∀ v ∈ S.D, S.enE v = Gen (UE v) v) (hGL : ∀ v ∈ S.D, S.enL v = Gen (UT v) v)
    (hinj : ∀ v ∈ S.D, ∀ u u', φ u = φ u' → Gen u v = Gen u' v → u = u')
    {v : V} (hv : v ∈ S.D) (h5 : S.enE v = S.enL v) (h6 : S.eU v = S.δ v) : UE v = UT v := by
  refine hinj v hv _ _ ?_ ?_
  · have := hφ v hv
    rw [h6, sub_self] at this
    linarith only [this]
  · rw [← hGE v hv, ← hGL v hv, h5]

end Scheme

end CollinearScattering.MatchingScheme
