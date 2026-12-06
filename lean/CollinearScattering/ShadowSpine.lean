import CollinearScattering.MatchingStatements
import CollinearScattering.BeamFamilyContinuous

/-!
# The spine of the uniform physical shadow (`MatchingSpine.ShadowStatement`)

`ShadowStatement` is split into six self-contained statements and the assembly `shadow_of`.

Conventions (those of `AccumulationFinal`): the beam orbits are handled in reversed time. A
reversed solution `(Q, P)` has `P → -a` as `t → ∞` (the beam) and `P → b` as `t → -∞`; the
physical outcome is `-b`. `revOutcome S` is that outcome for the reversed global solution with
state `S` at time `0` (by choice; meaningful when such a solution exists).

* `OrbitStatement`: a zero of the parametric scheme gives the reduced orbit `Y` (from the box at
  `L⁻` to the beam chart point), with the data listed in `IsZeroOrbit`.
* `RotStatement`: the uniform rotation limit, with the tail along the stable orbit absorbed for
  `ρL` small: the rotation `∫ Y₃` of a zero orbit is within `δ` of `Δ θ`.
* `PhysStatement`: near a member of a compact continuous family (reduced vector close to the box
  point, direction of the first Jacobi vector equal to `exp (i χ)`, positive energy), a local
  reversed motion completes to a global solution, hyperbolic in the past, whose outcome is within
  `ε` of the member's outcome after a positive rescaling.
* `OutStatement`: for a reversed global solution with both limits pairwise distinct and zero
  momentum, `revOutcome` is its outcome and lies on the energy sphere of the beam.
* `ContStatement`: `revOutcome` along a continuous family of states is continuous at a parameter
  whose reversed solution is global and hyperbolic at both ends.
* `NormStatement`: the general beam reduces to a decreasing beam along `toC e = 1` (rotation,
  positive scaling, reversal of the labels' order).

`ShadowStatementK` is `ShadowStatement` with the cone hypothesis
`2 * LE * (2 * CollinearSign.coneK) < 1` on the box at `E⁺`, which the beam chart
(`BeamSide.exists_beam_chart_continuous`) needs and `AccumulationFinal.exists_boxes_small`
provides.
-/

open Set Filter Topology Metric

namespace CollinearScattering.MatchingSpine

open CollinearScattering CollinearScattering.Reduced CollinearScattering.ConnectingData
open CollinearScattering.PassageBVP CollinearScattering.Reduced.EulerBendingNative
open CollinearScattering.PassageData CollinearScattering.TransitDefect
open CollinearScattering.EnergyCoordinate CollinearScattering.ReducedShadow
open CollinearScattering.ChainFamily CollinearScattering.ParamSchemeSpec
open CollinearScattering.EjectionFamily CollinearScattering.FullImage
open CollinearScattering.GlobalGluing CollinearScattering.LagrangeSide

/-! ## Definitions -/

open Classical in
/-- The physical outcome of the reversed global solution with state `S` at time `0`: minus its
velocity limit in the past (`0` if there is no such solution). -/
noncomputable def revOutcome (S : (Fin 3 → Pt) × (Fin 3 → Pt)) : Fin 3 → Pt :=
  if h : ∃ (Q P : ℝ → Fin 3 → Pt) (b : Fin 3 → Pt), IsSolution 1 (fun _ => 1) Q P ∧
      Q 0 = S.1 ∧ P 0 = S.2 ∧ ∀ i, Tendsto (fun t => P t i) atBot (𝓝 (b i))
  then -h.choose_spec.choose_spec.choose else 0

/-- **The reduced orbit of a zero**: the data of `AccumulationFinal.exists_reduced_shadow_unif`
for one zero `v = (ξ, x, y, τ, μ, σ)`, with `T = σ + (τE - τL) + τ`. -/
def IsZeroOrbit {ℓL ρL ℓE ρE : ℝ} (ΨL : LagrangeFrame.E3 → LagrangeFrame.E3)
    {ΦE : EulerFrame.E2 → EulerFrame.E4} (K : ChartData ℓE ρE ΦE) (q : ℝ → State)
    (τL τE : ℝ) (e sL : LagrangeFrame.E3) (Cq : ℝ) (v : MatchingScheme.V)
    (Y : ℝ → Fin 6 → ℝ) : Prop :=
  0 ≤ v 3 ∧ 0 ≤ v 5 ∧
  (∀ t ∈ Icc 0 (v 5 + (τE - τL) + v 3),
    HasDerivAt Y (fieldVec (Y t)) t ∧ (State.ofVec (Y t)).Regular) ∧
  Y (v 5 + (τE - τL) + v 3) = K.chart (v 0) (v 1) (v 2) ∧
  (LagrangeFrame.frame (Y 0 - Lminus.toVec)).2 = sL ∧
  ‖(LagrangeFrame.frame (Y 0 - Lminus.toVec)).1 - ΨL sL‖ ≤
    2 * ρL * Real.exp (-(√6 / 2 - 2 * ℓL) * v 5) ∧
  (∀ t ∈ Icc 0 (v 5), LagrangeFrame.frame (Y t - Lminus.toVec) ∈
    closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL) ∧
  (LagrangeFrame.frame (Y (v 5) - Lminus.toVec)).1 = (baseL q τL).1 + v 4 • e ∧
  (∀ t ∈ Icc (v 5) (v 5 + (τE - τL)), ‖Y t - (q (t + (τL - v 5))).toVec‖ ≤
    Cq * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5))) ∧
  ‖EulerFrame.frame (Y (v 5 + (τE - τL)) - Eplus.toVec) - baseE q τE‖ ≤
    Cq * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) ∧
  (∀ t ∈ Icc (v 5 + (τE - τL)) (v 5 + (τE - τL) + v 3),
    EulerFrame.frame (Y t - Eplus.toVec) ∈ closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE) ∧
  ‖(EulerFrame.frame (Y (v 5 + (τE - τL) + v 3) - Eplus.toVec)).1‖ + ℓE * ρE / vE ≤ ρE

/-- The conclusion of `ShadowStatement` for one box and one beam `a`. -/
def ShadowFor (ℓL LL ρL : ℝ) (ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3)
    (ℓE LE ρE : ℝ) (ΦE : EulerFrame.E2 → EulerFrame.E4) (ΨE : EulerFrame.E4 → EulerFrame.E2)
    (δ : ℝ) (a : Fin 3 → Pt) : Prop :=
  ∃ (K : ChartData ℓE ρE ΦE) (ι σ : ℝ) (Bout : ℝ → ℝ → ℝ → Fin 3 → Pt), (σ = 1 ∨ σ = -1) ∧
    ∀ {θ₀ θ₁ : ℝ} (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE)
        (LE := LE) (ρE := ρE) ΨE) {P : Type} [TopologicalSpace P] (Sb : Set P)
      (sL : P → LagrangeFrame.E3),
      IsCompact Sb → ContinuousOn sL Sb →
      (∀ s ∈ Sb, (‖sL s‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL ∧ 0 < Gvec (boxPt ΨL (sL s))) ∧
        ∃ (χ : ℝ) (q p : ℝ → Fin 3 → Pt), IsMember ΨL (sL s) χ q p) →
      ∀ (μmax T₀ S₀ Wc Cq : ℝ) (r : ℝ → ℝ), 0 ≤ T₀ → 0 ≤ S₀ → 0 ≤ Cq →
        (∀ θ ∈ Icc θ₀ θ₁, 0 < r θ) → ContinuousOn r (Icc θ₀ θ₁) →
      ∀ ε > 0, ∃ ξ₁ μ₁ M : ℝ, 0 < ξ₁ ∧ 0 < μ₁ ∧
        ∀ s ∈ Sb, ∀ θ ∈ Icc θ₀ θ₁, ∀ (tnn : ℝ) (w : MatchingScheme.V), M ≤ tnn →
          SchemeZero (ℓL := ℓL) (ρL := ρL) K (W.q θ) W.τL W.τE (W.e θ) (sL s)
            μmax T₀ S₀ (r θ) Wc Cq tnn ξ₁ μ₁ w →
          Bout (w 0) (w 1) (w 2) ∈ EnergySphere (fun _ => 1) a ∧
          Scatters 1 (fun _ => 1) a (Bout (w 0) (w 1) (w 2)) ∧
          ContinuousAt (fun y : ℝ × ℝ × ℝ => Bout y.1 y.2.1 y.2.2) (w 0, w 1, w 2) ∧
          ∃ lam : ℝ, 0 < lam ∧ ∃ χ : ℝ, |χ - (ι + σ * W.Δ θ)| ≤ δ ∧
            ‖lam • Bout (w 0) (w 1) (w 2) - Out ΨL (sL s) χ‖ ≤ ε

/-- **`ShadowStatement` with the cone hypothesis on the box at `E⁺`.** -/
def ShadowStatementK : Prop :=
  ∀ δ > 0, ∀ ℓL ℓE : ℝ, ∃ ρ₂ > 0, ∀ {LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    {LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2},
    ReducedShadow.Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE →
    2 * LE * (2 * CollinearSign.coneK) < 1 → ρL ≤ ρ₂ →
    ∀ (e : Pt) (v : Fin 3 → ℝ), e ≠ 0 → Function.Injective v → ∑ i, v i = 0 →
      MiddleIsSecond v → ShadowFor ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE δ (fun i => v i • e)

/-! ## The statements -/

/-- **SH1 (the reduced orbit of a zero).** -/
def OrbitStatement : Prop :=
  ∀ {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2},
    ReducedShadow.Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE →
    ∀ (K : ChartData ℓE ρE ΦE) {θ₀ θ₁ : ℝ} (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL)
      (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE) (ρE := ρE) ΨE),
    ∀ θ ∈ Icc θ₀ θ₁, ∀ sL : LagrangeFrame.E3, ‖sL‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL →
    ∀ (μmax T₀ S₀ r Wc Cq tnn ξ₁ μ₁ : ℝ) (v : MatchingScheme.V), 0 ≤ T₀ → 0 ≤ S₀ →
      SchemeZero (ℓL := ℓL) (ρL := ρL) K (W.q θ) W.τL W.τE (W.e θ) sL
        μmax T₀ S₀ r Wc Cq tnn ξ₁ μ₁ v →
      ∃ Y : ℝ → Fin 6 → ℝ, IsZeroOrbit (ℓL := ℓL) (ρL := ρL) ΨL K (W.q θ) W.τL W.τE (W.e θ) sL
        Cq v Y

/-- **SH2 (uniform rotation limit).** For `ρL` small, the rotation along a zero orbit with
winding time at least `T` is within `δ` of the rotation `Δ θ` of the window orbit, uniformly on
the window. -/
def RotStatement : Prop :=
  ∀ δ > 0, ∀ ℓL ℓE : ℝ, ∃ ρ₂ > 0, ∀ {LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    {LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2},
    ReducedShadow.Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE → ρL ≤ ρ₂ →
    ∀ {θ₀ θ₁ : ℝ} (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE)
      (LE := LE) (ρE := ρE) ΨE) (K : ChartData ℓE ρE ΦE) (Cq Wc : ℝ), 0 ≤ Cq →
    ∃ μ₁ > 0, ∃ T : ℝ, ∀ θ ∈ Icc θ₀ θ₁, ∀ sL : LagrangeFrame.E3,
      ‖sL‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL →
      ∀ (tnn : ℝ) (v : MatchingScheme.V) (Y : ℝ → Fin 6 → ℝ), T ≤ tnn → |v 4| ≤ μ₁ →
        |v 5 - vE * tnn / √6| ≤ Wc / √6 → |v 3 - tnn| ≤ Real.pi / (2 * RestMargins.omega) →
        IsZeroOrbit (ℓL := ℓL) (ρL := ρL) ΨL K (W.q θ) W.τL W.τE (W.e θ) sL Cq v Y →
        |(∫ t in (0 : ℝ)..(v 5 + (W.τE - W.τL) + v 3), Y t 3) - W.Δ θ| ≤ δ

/-- **SH3 (completion and outcome near a member, uniformly on a compact family).** -/
def PhysStatement : Prop :=
  ∀ {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}, LBox ℓL LL ρL ΦL ΨL →
    ∀ {P : Type} [TopologicalSpace P] (Sb : Set P) (sL : P → LagrangeFrame.E3),
    IsCompact Sb → ContinuousOn sL Sb →
    (∀ s ∈ Sb, ‖sL s‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL ∧
      ∃ (χ : ℝ) (q p : ℝ → Fin 3 → Pt), IsMember ΨL (sL s) χ q p) →
    ∀ ε > 0, ∃ η > 0, ∀ s ∈ Sb, ∀ (χ : ℝ) (Q P : ℝ → Fin 3 → Pt) (V : Set ℝ) (T₀ : ℝ),
      IsOpen V → Ici T₀ ⊆ V → NewtonOn 1 (fun _ => 1) Q P V →
      (∃ t₁, T₀ ≤ t₁ ∧ Q t₁ 0 + Q t₁ 1 + Q t₁ 2 = 0 ∧ P t₁ 0 + P t₁ 1 + P t₁ 2 = 0 ∧
        0 < ejEnergy Q P t₁) →
      ‖redVec Q P T₀ - boxPt ΨL (sL s)‖ < η →
      dir (jacobiZ₁ Q T₀) = Complex.exp (χ * Complex.I) →
      ∃ (Q' P' : ℝ → Fin 3 → Pt) (b : Fin 3 → Pt), IsSolution 1 (fun _ => 1) Q' P' ∧
        (∀ t, T₀ ≤ t → Q' t = Q t ∧ P' t = P t) ∧
        (∀ i, Tendsto (fun t => P' t i) atBot (𝓝 (b i))) ∧ (∀ i j, i ≠ j → b i ≠ b j) ∧
        ∃ lam : ℝ, 0 < lam ∧ ‖lam • (-b) - Out ΨL (sL s) χ‖ ≤ ε

/-- **SH4 (the outcome of a reversed global solution).** -/
def OutStatement : Prop :=
  ∀ (a b : Fin 3 → Pt) (Q P : ℝ → Fin 3 → Pt), IsSolution 1 (fun _ => 1) Q P →
    (∀ i, Tendsto (fun t => P t i) atTop (𝓝 (-a i))) →
    (∀ i, Tendsto (fun t => P t i) atBot (𝓝 (b i))) →
    (∀ i j, i ≠ j → a i ≠ a j) → (∀ i j, i ≠ j → b i ≠ b j) →
    P 0 0 + P 0 1 + P 0 2 = 0 →
    revOutcome (Q 0, P 0) = -b ∧ -b ∈ EnergySphere (fun _ => 1) a

/-- **SH5 (continuity of the outcome).** -/
def ContStatement : Prop :=
  ∀ (S₀ : ℝ × ℝ × ℝ → (Fin 3 → Pt) × (Fin 3 → Pt)) (c₀ : ℝ × ℝ × ℝ) (U : Set (ℝ × ℝ × ℝ)),
    U ∈ 𝓝 c₀ → ContinuousOn S₀ U →
    (∃ (Q P : ℝ → Fin 3 → Pt) (b a' : Fin 3 → Pt), IsSolution 1 (fun _ => 1) Q P ∧
      Q 0 = (S₀ c₀).1 ∧ P 0 = (S₀ c₀).2 ∧
      (∀ i, Tendsto (fun t => P t i) atBot (𝓝 (b i))) ∧ (∀ i j, i ≠ j → b i ≠ b j) ∧
      (∀ i, Tendsto (fun t => P t i) atTop (𝓝 (a' i))) ∧ (∀ i j, i ≠ j → a' i ≠ a' j)) →
    ContinuousAt (fun c => revOutcome (S₀ c)) c₀

/-- **SH6 (normalization of the beam).** For one box, the conclusion for every decreasing beam
along `toC e = 1` gives it for every centred collinear beam with body 1 in the middle. -/
def NormStatement : Prop :=
  ∀ {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}
    (δ : ℝ),
    (∀ (α : Fin 3 → ℝ) (e : Pt), α 0 + α 1 + α 2 = 0 → α 1 < α 0 → α 2 < α 1 → toC e = 1 →
      ShadowFor ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE δ (fun i => α i • e)) →
    ∀ (e : Pt) (v : Fin 3 → ℝ), e ≠ 0 → Function.Injective v → ∑ i, v i = 0 →
      MiddleIsSecond v →
      ShadowFor ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE δ (fun i => v i • e)

/-! ## Helpers -/

lemma norm_dir_of_ne {z : ℂ} (hz : z ≠ 0) : ‖dir z‖ = 1 := by
  unfold dir
  rw [norm_div, Complex.norm_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.2 hz)]

lemma exp_arg_dir {z : ℂ} (hz : z ≠ 0) :
    Complex.exp ((Complex.arg (dir z) : ℂ) * Complex.I) = dir z := by
  have h := Complex.norm_mul_exp_arg_mul_I (dir z)
  rw [norm_dir_of_ne hz, Complex.ofReal_one, one_mul] at h
  exact h

lemma small_mul {C k t : ℝ} (hC : 0 ≤ C) (hk : 0 ≤ k) (ht : t ≤ k / (3 * (C + 1))) :
    C * t ≤ k / 3 := by
  have h1 : C * t ≤ C * (k / (3 * (C + 1))) := mul_le_mul_of_nonneg_left ht hC
  have h2 : C * (k / (3 * (C + 1))) ≤ k / 3 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-! ## The normalized assembly -/

set_option maxHeartbeats 1600000 in
/-- **The shadow for a normalized beam** from SH1 to SH5 and the continuous beam chart. -/
theorem shadow_norm (hO : OrbitStatement) (hR : RotStatement) (hPh : PhysStatement)
    (hOut : OutStatement) (hCt : ContStatement) {δ : ℝ} (hδ : 0 < δ) (ℓL ℓE : ℝ) :
    ∃ ρ₂ > 0, ∀ {LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
      {LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2},
      ReducedShadow.Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE →
      2 * LE * (2 * CollinearSign.coneK) < 1 → ρL ≤ ρ₂ →
      ∀ (α : Fin 3 → ℝ) (e : Pt), α 0 + α 1 + α 2 = 0 → α 1 < α 0 → α 2 < α 1 →
        toC e = 1 → ShadowFor ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE δ (fun i => α i • e) := by
  obtain ⟨ρ₂, hρ₂, Hrot0⟩ := hR (δ / 2) (half_pos hδ) ℓL ℓE
  refine ⟨ρ₂, hρ₂, ?_⟩
  intro LL ρL ΦL ΨL LE ρE ΦE ΨE hB hLK hρ α e hα h01 h12 he
  obtain ⟨K, η₁, hη₁, cZ, hcZ, CZ, hCZ, S₀, hS₀c, Hbeam⟩ :=
    BeamSide.exists_beam_chart_continuous hB hLK hα h01 h12 he AccumulationFinal.toC_f₀
  refine ⟨K, 0, -1, fun ξ x y => revOutcome (S₀ (ξ, x, y)), Or.inr rfl, ?_⟩
  intro θ₀ θ₁ W Pp _ Sb sL hSb hsL hadm μmax Tm Sm Wc Cq r hTm hSm hCq hr hrc ε hε
  -- the physical closeness radius
  obtain ⟨η, hη, Hη⟩ := hPh hB.hBL Sb sL hSb hsL (fun s hs => ⟨(hadm s hs).1.1, (hadm s hs).2⟩) ε hε
  -- the uniform rotation limit
  obtain ⟨μ₁, hμ₁, Trot, Hrot⟩ := Hrot0 hB hρ W K Cq Wc hCq
  -- the direction of the beam member: `arg` is continuous at `1`
  obtain ⟨κ, hκ, Hκ⟩ := Metric.continuousAt_iff.1
    (Complex.continuousAt_arg Complex.one_mem_slitPlane) (δ / 2) (half_pos hδ)
  rw [Complex.arg_one] at Hκ
  obtain ⟨κ', hκ'd⟩ : ∃ κ', κ' = min (cZ / 2) (κ * cZ / 8) := ⟨_, rfl⟩
  have hκ' : 0 < κ' := hκ'd ▸ lt_min (half_pos hcZ) (by positivity)
  have hκ'1 : κ' ≤ cZ / 2 := hκ'd ▸ min_le_left _ _
  have hκ'2 : κ' ≤ κ * cZ / 8 := hκ'd ▸ min_le_right _ _
  obtain ⟨kk, hkkd⟩ : ∃ kk, kk = κ' / (3 * (CZ + 1)) := ⟨_, rfl⟩
  have hkk : 0 < kk := by rw [hkkd]; positivity
  have hkkle : ∀ t, t ≤ kk → CZ * t ≤ κ' / 3 := fun t ht =>
    small_mul hCZ hκ'.le (by rw [← hkkd]; exact ht)
  -- a bound for `r` on the window
  obtain ⟨Rr, hRr⟩ := (isCompact_Icc (a := θ₀) (b := θ₁)).exists_bound_of_continuousOn hrc
  have hRr0 : ∀ θ ∈ Icc θ₀ θ₁, r θ ≤ |Rr| := fun θ hθ =>
    (le_abs_self _).trans ((hRr θ hθ).trans (le_abs_self _))
  -- thresholds for the winding time
  obtain ⟨d, hdd⟩ : ∃ d, d = Real.pi / (2 * RestMargins.omega) := ⟨_, rfl⟩
  have hvE := vE_pos
  have hcL : 0 < √6 / 2 - 2 * ℓL := by linarith only [hB.hBL.gapa]
  have h6 : 0 < √6 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨NF, hNFd⟩ : ∃ NF, NF = ‖(LagrangeFrame.frame.symm :
      LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ))‖ := ⟨_, rfl⟩
  have hNF : 0 ≤ NF := by rw [hNFd]; exact norm_nonneg _
  have hxm : 0 < min (K.xmax / 2) kk := lt_min (half_pos K.xmax_pos) hkk
  have hym : 0 < min (K.ymax / 2) kk := lt_min (half_pos K.ymax_pos) hkk
  obtain ⟨T1, HT1⟩ := AccumulationFinal.exists_exp_lt (a := vE / 4) (by positivity)
    (vE / 4 * d) (2 * |Rr|) hxm
  obtain ⟨T2, HT2⟩ := AccumulationFinal.exists_exp_lt (a := (vE / 4 + vE / 2) / 2)
    (by positivity) 0 1 hym
  obtain ⟨T3, HT3⟩ := AccumulationFinal.exists_exp_lt (a := (√6 / 2 - 2 * ℓL) * (vE / √6))
    (by positivity) ((√6 / 2 - 2 * ℓL) * (Wc / √6)) (NF * (2 * ρL)) hη
  obtain ⟨M, hMd⟩ : ∃ M, M = max (max T1 T2) (max T3 (max Trot (d + 1))) := ⟨_, rfl⟩
  obtain ⟨ξ₁, hξ₁d⟩ : ∃ ξ₁, ξ₁ = min (K.ξmax / 2) kk := ⟨_, rfl⟩
  have hξ₁ : 0 < ξ₁ := hξ₁d ▸ lt_min (half_pos K.ξmax_pos) hkk
  refine ⟨ξ₁, μ₁, M, hξ₁, hμ₁, ?_⟩
  intro s hs θ hθ tnn v hM hSZ
  have hM1 : T1 ≤ tnn := le_trans (by rw [hMd]; exact (le_max_left _ _).trans (le_max_left _ _)) hM
  have hM2 : T2 ≤ tnn := le_trans (by rw [hMd]; exact (le_max_right _ _).trans (le_max_left _ _)) hM
  have hM3 : T3 ≤ tnn := le_trans (by rw [hMd]; exact (le_max_left _ _).trans (le_max_right _ _)) hM
  have hM4 : Trot ≤ tnn := le_trans (by
    rw [hMd]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hM
  have hM5 : d + 1 ≤ tnn := le_trans (by
    rw [hMd]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hM
  have hsadm := (hadm s hs).1.1
  -- the reduced orbit and its rotation
  obtain ⟨Y, hY⟩ := hO hB K W θ hθ (sL s) hsadm μmax Tm Sm (r θ) Wc Cq tnn ξ₁ μ₁ v hTm hSm hSZ
  obtain ⟨-, hv0, hx1, hx2, hy2, hτw, hμ, hσw, -⟩ := id hSZ
  have hrot := Hrot θ hθ (sL s) hsadm tnn v Y hM4 hμ hσw hτw hY
  obtain ⟨hv30, hv50, hYsol, hYend, hY0s, hU, -, -, -, -, -, -⟩ := hY
  have hτ := W.hτ
  have hτlow : tnn - d ≤ v 3 := by
    have := (abs_le.mp hτw).1; rw [hdd]; linarith only [this]
  have hσlow : vE * tnn / √6 - Wc / √6 ≤ v 5 := by linarith only [(abs_le.mp hσw).1]
  have hTpos : 0 < v 5 + (W.τE - W.τL) + v 3 := by linarith only [hv50, hτ, hτlow, hM5]
  -- the chart parameters
  have hrθ := hr θ hθ
  have hv1nn : 0 ≤ v 1 := le_trans (mul_pos (div_pos hrθ (by norm_num)) (Real.exp_pos _)).le hx1
  have hv1lt : v 1 < min (K.xmax / 2) kk := by
    have h1 : Real.exp (-(vE / 4) * v 3) ≤ Real.exp (-(vE / 4 * tnn - vE / 4 * d)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hτlow (by positivity : (0 : ℝ) ≤ vE / 4)
      linarith only [this]
    calc v 1 ≤ 2 * r θ * Real.exp (-(vE / 4) * v 3) := hx2
      _ ≤ 2 * |Rr| * Real.exp (-(vE / 4 * tnn - vE / 4 * d)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hRr0 θ hθ) (by norm_num)) h1
            (Real.exp_pos _).le (by positivity)
      _ < min (K.xmax / 2) kk := HT1 tnn hM1
  have hv2lt : |v 2| < min (K.ymax / 2) kk := by
    have e1 : Real.exp (-((vE / 4 + vE / 2) / 2) * tnn)
        = 1 * Real.exp (-((vE / 4 + vE / 2) / 2 * tnn - 0)) := by
      rw [one_mul]; congr 1; ring
    rw [e1] at hy2
    exact lt_of_le_of_lt hy2 (HT2 tnn hM2)
  have hv0k : |v 0| ≤ kk := hv0.trans (by rw [hξ₁d]; exact min_le_right _ _)
  have hv0m : |v 0| < K.ξmax := lt_of_le_of_lt (hv0.trans (by rw [hξ₁d]; exact min_le_left _ _))
    (half_lt_self K.ξmax_pos)
  have hv1m : |v 1| < K.xmax := by
    rw [abs_of_nonneg hv1nn]
    exact lt_of_lt_of_le hv1lt ((min_le_left _ _).trans (half_le_self K.xmax_pos.le))
  have hv2m : |v 2| < K.ymax :=
    lt_of_lt_of_le hv2lt ((min_le_left _ _).trans (half_le_self K.ymax_pos.le))
  have hv1k : |v 1| ≤ kk := by
    rw [abs_of_nonneg hv1nn]; exact hv1lt.le.trans (min_le_right _ _)
  have hv2k : |v 2| ≤ kk := hv2lt.le.trans (min_le_right _ _)
  -- extension to an open interval and the beam member
  obtain ⟨Y', h, hh, hYY', hY'⟩ := AccumulationFinal.extend_open hTpos.le hYsol
  obtain ⟨Qb, Pb, hNb, hcm, hmom, hlimb, hred, hZb, hEb, hS0⟩ :=
    Hbeam (v 0) (v 1) (v 2) hv0m.le hv1m.le hv2m.le
  have hmem0 : (0 : ℝ) ∈ Ioo (-h) (v 5 + (W.τE - W.τL) + v 3 + h) :=
    ⟨by linarith only [hh], by linarith only [hTpos, hh]⟩
  have hmemT : v 5 + (W.τE - W.τL) + v 3 ∈ Ioo (-h) (v 5 + (W.τE - W.τL) + v 3 + h) :=
    ⟨by linarith only [hTpos, hh], by linarith only [hh]⟩
  obtain ⟨Q, P, Wset, T₀, hT₀, hWo, hTW, hNW, hEqb, -, -, hredT, hZT⟩ :=
    exists_extension_of_reduced hη₁ hNb hcm hmom isOpen_Ioo (convex_Ioo _ _) hmem0 hmemT hTpos
      (fun τ hτ => (hY' τ hτ).1) (fun τ hτ => (hY' τ hτ).2)
      (by rw [hYY' _ ⟨hTpos.le, le_rfl⟩, hYend, hred])
  have hQ0 : Q 0 = Qb 0 := (hEqb 0 (by linarith only [hη₁])).1
  have hP0 : P 0 = Pb 0 := (hEqb 0 (by linarith only [hη₁])).2
  -- the energy
  have hEQ0 : ejEnergy Q P 0 = (∑ i, α i ^ 2) / 2 := by
    unfold ejEnergy jacobiZ₁ jacobiZ₂
    rw [hQ0, hP0]
    have := hEb
    unfold jacobiZ₁ jacobiZ₂ at this
    exact this
  have hEpos : 0 < ejEnergy Q P 0 := by
    rw [hEQ0, Fin.sum_univ_three]
    nlinarith [sq_nonneg (α 0 + α 1), sq_nonneg (α 2), mul_pos (sub_pos.2 h01) (sub_pos.2 h01)]
  -- the reduced vector at `T₀`
  obtain ⟨U, hUd⟩ : ∃ U, U = (LagrangeFrame.frame (Y 0 - Lminus.toVec)).1 := ⟨_, rfl⟩
  have hY0v : Y 0 = Lminus.toVec + LagrangeFrame.frame.symm (U, sL s) := by
    rw [hUd, ← hY0s, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]
  rw [← hUd] at hU
  have hσexp : Real.exp (-(√6 / 2 - 2 * ℓL) * v 5) ≤ Real.exp (-((√6 / 2 - 2 * ℓL) * (vE / √6)
      * tnn - (√6 / 2 - 2 * ℓL) * (Wc / √6))) := by
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left hσlow hcL.le
    have e1 : (√6 / 2 - 2 * ℓL) * (vE * tnn / √6 - Wc / √6)
        = (√6 / 2 - 2 * ℓL) * (vE / √6) * tnn - (√6 / 2 - 2 * ℓL) * (Wc / √6) := by ring
    rw [e1] at h1
    linarith only [h1]
  have hredc : ‖redVec Q P T₀ - boxPt ΨL (sL s)‖ < η := by
    unfold boxPt
    rw [hredT, hYY' 0 ⟨le_rfl, hTpos.le⟩, hY0v, add_sub_add_left_eq_sub, ← map_sub,
      Prod.mk_sub_mk, sub_self]
    have h3 := HT3 tnn hM3
    calc ‖LagrangeFrame.frame.symm (U - ΨL (sL s), (0 : LagrangeFrame.E3))‖
        ≤ NF * ‖(U - ΨL (sL s), (0 : LagrangeFrame.E3))‖ := by
          rw [hNFd]
          exact (LagrangeFrame.frame.symm :
            LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ)).le_opNorm _
      _ = NF * ‖U - ΨL (sL s)‖ := by rw [ReducedShadow.norm_pair_zero_right]
      _ ≤ NF * (2 * ρL * Real.exp (-(√6 / 2 - 2 * ℓL) * v 5)) :=
          mul_le_mul_of_nonneg_left hU hNF
      _ ≤ NF * (2 * ρL * Real.exp (-((√6 / 2 - 2 * ℓL) * (vE / √6) * tnn
            - (√6 / 2 - 2 * ℓL) * (Wc / √6)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσexp
            (by linarith only [hB.hBL.hρ])) hNF
      _ = NF * (2 * ρL) * Real.exp (-((√6 / 2 - 2 * ℓL) * (vE / √6) * tnn
            - (√6 / 2 - 2 * ℓL) * (Wc / √6))) := by ring
      _ < η := h3
  -- the direction at `T₀`
  generalize hTg : v 5 + (W.τE - W.τL) + v 3 = T at hTpos hYsol hYend hrot hY' hYY' hZT hmem0 hmemT
  have hYc : ContinuousOn Y' (uIcc T 0) := by
    rw [uIcc_of_ge hTpos.le]
    exact fun t ht => (hY' t ⟨by linarith only [ht.1, hh], by linarith only [ht.2, hh]⟩).1.continuousAt.continuousWithinAt
  have hint' : (∫ t in T..0, Y' t 3) = -∫ t in (0 : ℝ)..T, Y t 3 := by
    rw [intervalIntegral.integral_symm]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hTpos.le] at ht
    simp only [hYY' t ht]
  have hdirQ : dir (jacobiZ₁ Q T₀) = dir (jacobiZ₁ Qb 0)
      * Complex.exp (((-∫ t in (0 : ℝ)..T, Y t 3 : ℝ)) * Complex.I) := by
    rw [hZT]
    unfold jacobiAlong
    rw [dir_mul, dir_exp, PassageRotation.im_integral_β₁ hYc, hint']
  obtain ⟨X, hXd⟩ : ∃ X, X = ∫ t in (0 : ℝ)..T, Y t 3 := ⟨_, rfl⟩
  rw [← hXd] at hdirQ hrot
  -- the first Jacobi vector of the beam member is close to `cZ`
  have hZs : ‖jacobiZ₁ Qb 0 - (cZ : ℂ)‖ ≤ κ' := by
    have e1 : CZ * (|v 0| + |v 1| + |v 2|) = CZ * |v 0| + CZ * |v 1| + CZ * |v 2| := by ring
    linarith only [hZb, e1, hkkle _ hv0k, hkkle _ hv1k, hkkle _ hv2k]
  have hZ0 : jacobiZ₁ Qb 0 ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, Complex.norm_of_nonneg hcZ.le] at hZs
    linarith only [hZs, hκ'1, hcZ]
  have hdZ := AccumulationFinal.abs_dir_sub_one hcZ (hZs.trans hκ'1)
  have hd1 : dist (dir (jacobiZ₁ Qb 0)) 1 < κ := by
    rw [dist_eq_norm]
    have h2 : 4 * ‖jacobiZ₁ Qb 0 - (cZ : ℂ)‖ / cZ ≤ κ / 2 := by
      rw [div_le_iff₀ hcZ]
      linarith only [hZs, hκ'2]
    linarith only [hdZ, h2, hκ]
  have hA := Hκ hd1
  rw [Real.dist_eq, sub_zero] at hA
  obtain ⟨χ, hχd⟩ : ∃ χ, χ = Complex.arg (dir (jacobiZ₁ Qb 0)) - X := ⟨_, rfl⟩
  have hdirχ : dir (jacobiZ₁ Q T₀) = Complex.exp (χ * Complex.I) := by
    rw [hdirQ, hχd]
    have e1 : Complex.exp (((Complex.arg (dir (jacobiZ₁ Qb 0)) - X : ℝ) : ℂ) * Complex.I)
        = Complex.exp ((Complex.arg (dir (jacobiZ₁ Qb 0)) : ℂ) * Complex.I)
          * Complex.exp (((-X : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e1, exp_arg_dir hZ0]
  have hχ : |χ - (0 + -1 * W.Δ θ)| ≤ δ := by
    rw [hχd, abs_le]
    have h1 := abs_lt.1 hA
    have h2 := abs_le.1 hrot
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  -- completion and the outcome
  obtain ⟨Q', P', b, hsol, hagree, hlimP', hbd, lam, hlam, hlamε⟩ :=
    Hη s hs χ Q P Wset T₀ hWo hTW hNW
      ⟨0, hT₀.le, by rw [hQ0]; exact hcm, by rw [hP0]; exact hmom, hEpos⟩ hredc hdirχ
  have hP'top : ∀ i, Tendsto (fun t => P' t i) atTop (𝓝 (-(α i • e))) := fun i => by
    refine (hlimb i).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [(hagree t (by linarith only [hT₀, ht])).2, (hEqb t (by linarith only [hη₁, ht])).2]
  have he0 : e ≠ 0 := by
    intro h0
    have := norm_eq_one_of_toC he
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hαinj : ∀ i j, i ≠ j → α i ≠ α j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> intro h0 <;> linarith
  have hαd : ∀ i j, i ≠ j → α i • e ≠ α j • e := fun i j hij h0 =>
    hαinj i j hij (smul_left_injective ℝ he0 h0)
  have hsum0 : P' 0 0 + P' 0 1 + P' 0 2 = 0 := by
    rw [(hagree 0 hT₀.le).2, hP0]; exact hmom
  obtain ⟨hrev, hsph⟩ := hOut (fun i => α i • e) b Q' P' hsol hP'top hlimP' hαd hbd hsum0
  have hBv : revOutcome (S₀ (v 0, v 1, v 2)) = -b := by
    rw [← hS0, ← hQ0, ← hP0, ← (hagree 0 hT₀.le).1, ← (hagree 0 hT₀.le).2]
    exact hrev
  have hUn : pbox K.ξmax K.xmax K.ymax ∈ 𝓝 ((v 0, v 1, v 2) : ℝ × ℝ × ℝ) := by
    have ho : IsOpen ({p : ℝ × ℝ × ℝ | |p.1| < K.ξmax} ∩ ({p : ℝ × ℝ × ℝ | |p.2.1| < K.xmax}
        ∩ {p : ℝ × ℝ × ℝ | |p.2.2| < K.ymax})) :=
      (isOpen_lt (by fun_prop) continuous_const).inter
        ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const))
    exact Filter.mem_of_superset (ho.mem_nhds ⟨hv0m, hv1m, hv2m⟩)
      fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  have hcont := hCt S₀ (v 0, v 1, v 2) _ hUn hS₀c
    ⟨Q', P', b, fun i => -(α i • e), hsol, by rw [(hagree 0 hT₀.le).1, hQ0, ← hS0],
      by rw [(hagree 0 hT₀.le).2, hP0, ← hS0], hlimP', hbd, hP'top,
      fun i j hij h0 => hαd i j hij (neg_injective h0)⟩
  beta_reduce
  rw [hBv]
  refine ⟨hsph, ⟨fun t i => Q' (-t) i, fun t i => -P' (-t) i, hsol.timeReverse,
    fun i => ?_, fun i => ?_⟩, ?_, lam, hlam, χ, hχ, hlamε⟩
  · have h1 := ((hP'top i).comp tendsto_neg_atBot_atTop).neg
    rw [neg_neg] at h1
    exact h1
  · exact ((hlimP' i).comp tendsto_neg_atTop_atBot).neg
  · exact hcont

/-! ## The assembly -/

/-- **`ShadowStatementK` from the six statements.** -/
theorem shadow_of (hO : OrbitStatement) (hR : RotStatement) (hPh : PhysStatement)
    (hOut : OutStatement) (hCt : ContStatement) (hN : NormStatement) : ShadowStatementK := by
  intro δ hδ ℓL ℓE
  obtain ⟨ρ₂, hρ₂, H⟩ := shadow_norm hO hR hPh hOut hCt hδ ℓL ℓE
  exact ⟨ρ₂, hρ₂, fun hB hLK hρ e v he hv hs hm =>
    hN δ (fun α e' hα h01 h12 he' => H hB hLK hρ α e' hα h01 h12 he') e v he hv hs hm⟩

end CollinearScattering.MatchingSpine
