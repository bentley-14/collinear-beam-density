import CollinearScattering.LagrangeSide
import CollinearScattering.EjectionInputBridge

/-!
# The family of Lagrange ejections, parametrized by the box at `Lminus`

Parameters: a stable coordinate `s : LagrangeFrame.E3` of the box at `Lminus` (box point
`boxPt ΨL s = Lminus + frame⁻¹ (ΨL s, s)`) and an angle `χ`.

* The motion through a general box point need not be hyperbolic in the future, so the family is
  defined on its natural domain (`CollisionFamily.member_of_forward`: a box point whose forward
  motion is hyperbolic is a member): `IsMember ΨL s χ q p`
  says that `(q, p)` is a hyperbolic Lagrange ejection (collision at `t = 0`) whose reversed reduced
  vector equals the box point at some time `ts > 0`, where the first Jacobi vector is exactly
  `exp (i χ)` (this fixes the scale and the rotation).
* `member_unique`: two members with the same `(s, χ)` agree for all `t > 0` (uniqueness of
  solutions, `NewtonOn.eqOn`, together with the collision at `0` to rule out a time shift).
* `Ej ΨL s χ` is then defined by choice, and `Out ΨL s χ` as the limit of its velocities;
  `Ej_spec`, `Out_eq`.
* `IsMember.rotate`, `Out_rotate`: rotation equivariance `Out s (χ + α) = rot α ∘ Out s χ`.
* `exists_member`: every hyperbolic ejection with configuration `rot ψ lagrange0`, after the
  similarity `q ↦ μ² q (t / μ³)`, `p ↦ μ⁻¹ p (t / μ³)` normalizing `|Z₁(ts)| = 1`, is a member,
  with `χ = ψ - IS` and `IS` the integral of the coordinate `b` along the forward box orbit from
  `(ΨL s, s)` (from `entrance_angle_rot`).
-/

namespace CollinearScattering.EjectionFamily

open Set Filter Topology Reduced GlobalGluing LagrangeEjection LagrangeSide

noncomputable section

/-! ## Definitions -/

/-- The point of the box at `Lminus` on the stable graph with stable coordinate `s`. -/
def boxPt (ΨL : LagrangeFrame.E3 → LagrangeFrame.E3) (s : LagrangeFrame.E3) : Fin 6 → ℝ :=
  Lminus.toVec + LagrangeFrame.frame.symm (ΨL s, s)

/-- Admissible stable coordinates. -/
def Admissible (ℓL ρL : ℝ) (ΨL : LagrangeFrame.E3 → LagrangeFrame.E3) (s : LagrangeFrame.E3) :
    Prop :=
  ‖s‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL ∧ 0 < Gvec (boxPt ΨL s)

/-- `(q, p)` is the member of the family with parameters `(s, χ)`: a hyperbolic ejection of three
unit masses (`G = 1`) with collision at `t = 0` and limiting configuration a rotation of
`lagrange0`, whose reversed reduced vector is the box point at a time `ts > 0` at which the first
Jacobi vector is `exp (i χ)`. -/
structure IsMember (ΨL : LagrangeFrame.E3 → LagrangeFrame.E3) (s : LagrangeFrame.E3) (χ : ℝ)
    (q p : ℝ → Fin 3 → Pt) : Prop where
  ejection : ∃ (ψ : ℝ) (b : Fin 3 → Pt),
    IsEjection 1 (fun _ => 1) q p (fun i => rot ψ (lagrange0 i)) b ∧ ∑ i, b i = 0 ∧
      ∀ i j, i ≠ j → b i ≠ b j
  entrance : ∃ ts : ℝ, 0 < ts ∧ redVec q (negV p) ts = boxPt ΨL s ∧
    jacobiZ₁ q ts = Complex.exp (χ * Complex.I)

/-- The domain of the family. -/
def Dom (ℓL ρL : ℝ) (ΨL : LagrangeFrame.E3 → LagrangeFrame.E3) : Set (LagrangeFrame.E3 × ℝ) :=
  {x | Admissible ℓL ρL ΨL x.1 ∧ ∃ q p, IsMember ΨL x.1 x.2 q p}

open Classical in
/-- The ejection with parameters `(s, χ)` (by choice; meaningful on the domain). -/
def Ej (ΨL : LagrangeFrame.E3 → LagrangeFrame.E3) (s : LagrangeFrame.E3) (χ : ℝ) :
    (ℝ → Fin 3 → Pt) × (ℝ → Fin 3 → Pt) :=
  if h : ∃ x : (ℝ → Fin 3 → Pt) × (ℝ → Fin 3 → Pt), IsMember ΨL s χ x.1 x.2 then h.choose
  else (0, 0)

/-- The outgoing velocities of `Ej ΨL s χ`. -/
def Out (ΨL : LagrangeFrame.E3 → LagrangeFrame.E3) (s : LagrangeFrame.E3) (χ : ℝ) :
    Fin 3 → Pt :=
  fun i => limUnder atTop (fun t => (Ej ΨL s χ).2 t i)

/-! ## Uniqueness -/

/-- An ejection that coincides on `t > 0` with a nonnegative time shift of another ejection is
not shifted. -/
theorem eq_of_shift {q p q' p' : ℝ → Fin 3 → Pt} {L L' b b' : Fin 3 → Pt}
    (h : IsEjection 1 (fun _ => 1) q p L b) (h' : IsEjection 1 (fun _ => 1) q' p' L' b')
    {t₁ d : ℝ} (ht₁ : 0 < t₁) (hd : 0 ≤ d) (hq : q t₁ = q' (t₁ + d))
    (hp : p t₁ = p' (t₁ + d)) :
    d = 0 ∧ ∀ t, 0 < t → q t = q' t ∧ p t = p' t := by
  have hN : NewtonOn 1 (fun _ => 1) q p (Ioi 0) := fun t ht =>
    ⟨h.collisionFree t ht, h.velocity t ht, h.newton t ht⟩
  have hN' : NewtonOn 1 (fun _ => 1) (fun t => q' (t + d)) (fun t => p' (t + d)) (Ioi 0) := by
    intro t ht
    have ht' : 0 < t + d := by have : (0 : ℝ) < t := ht; linarith
    exact ⟨h'.collisionFree _ ht', fun i => HasDerivAt.comp_add_const t d (h'.velocity _ ht' i),
      fun i => HasDerivAt.comp_add_const t d (h'.newton _ ht' i)⟩
  have heq := NewtonOn.eqOn zero_le_one (fun _ => zero_le_one) hN hN' isOpen_Ioi
    isPreconnected_Ioi (show t₁ ∈ Ioi (0 : ℝ) from ht₁) hq hp
  have hd0 : d = 0 := by
    by_contra hne
    have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hne)
    have hlim : ∀ i, q' d i = 0 := by
      intro i
      have h1 : Tendsto (fun t => q' (t + d) i) (𝓝[>] 0) (𝓝 (q' d i)) := by
        have hc := (h'.velocity d hdpos i).continuousAt
        have hs : Tendsto (fun t : ℝ => t + d) (𝓝 0) (𝓝 d) := by
          simpa using (continuous_add_right d).tendsto (0 : ℝ)
        exact (hc.tendsto.comp hs).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun t => q' (t + d) i) (𝓝[>] 0) (𝓝 0) := by
        refine (h.collision i).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact congrFun (heq t ht).1 i
      exact tendsto_nhds_unique h1 h2
    exact h'.collisionFree d hdpos 0 1 (by decide) (by rw [hlim 0, hlim 1])
  refine ⟨hd0, fun t ht => ?_⟩
  have := heq t ht
  simp only [hd0, add_zero] at this
  exact this

/-- The state of a member at its entrance time is the reconstruction from the box point and
`exp (i χ)`. -/
theorem IsMember.state {ΨL : LagrangeFrame.E3 → LagrangeFrame.E3} {s : LagrangeFrame.E3} {χ : ℝ}
    {q p : ℝ → Fin 3 → Pt} (h : IsMember ΨL s χ q p) :
    ∃ ts : ℝ, 0 < ts ∧
      q ts = reconQ (revLin (boxPt ΨL s)) (Complex.exp (χ * Complex.I)) ∧
      p ts = reconP (revLin (boxPt ΨL s)) (Complex.exp (χ * Complex.I)) := by
  obtain ⟨ψ, b, hej, hb, -⟩ := h.ejection
  obtain ⟨ts, hts, hred, hZ⟩ := h.entrance
  have hN := hej.newtonAt hb hts
  have hp := hej.momentum_zero hb hts
  have hrec := recon_eq hN.cm hp hN.Z₁_ne_zero
  have hw : redVec q p ts = revLin (boxPt ΨL s) := by
    rw [← hred, redVec_negV, revLin_revLin]
  rw [hw, hZ] at hrec
  exact ⟨ts, hts, hrec.1.symm, hrec.2.symm⟩

/-- **Uniqueness.** Two members with the same parameters agree at every positive time. -/
theorem member_unique {ΨL : LagrangeFrame.E3 → LagrangeFrame.E3} {s : LagrangeFrame.E3} {χ : ℝ}
    {q p q' p' : ℝ → Fin 3 → Pt} (h : IsMember ΨL s χ q p) (h' : IsMember ΨL s χ q' p') :
    ∀ t, 0 < t → q t = q' t ∧ p t = p' t := by
  obtain ⟨ψ, b, hej, -, -⟩ := h.ejection
  obtain ⟨ψ', b', hej', -, -⟩ := h'.ejection
  obtain ⟨ts, hts, hq, hp⟩ := h.state
  obtain ⟨ts', hts', hq', hp'⟩ := h'.state
  rcases le_total ts ts' with hle | hle
  · have e : ts + (ts' - ts) = ts' := by ring
    exact (eq_of_shift hej hej' hts (sub_nonneg.2 hle) (by rw [e, hq, hq'])
      (by rw [e, hp, hp'])).2
  · have e : ts' + (ts - ts') = ts := by ring
    have := (eq_of_shift hej' hej hts' (sub_nonneg.2 hle) (by rw [e, hq, hq'])
      (by rw [e, hp, hp'])).2
    exact fun t ht => ⟨(this t ht).1.symm, (this t ht).2.symm⟩

/-! ## The family map and the outcome map -/

theorem Ej_spec {ΨL : LagrangeFrame.E3 → LagrangeFrame.E3} {s : LagrangeFrame.E3} {χ : ℝ}
    {q p : ℝ → Fin 3 → Pt} (h : IsMember ΨL s χ q p) :
    IsMember ΨL s χ (Ej ΨL s χ).1 (Ej ΨL s χ).2 ∧
      ∀ t, 0 < t → (Ej ΨL s χ).1 t = q t ∧ (Ej ΨL s χ).2 t = p t := by
  have hex : ∃ x : (ℝ → Fin 3 → Pt) × (ℝ → Fin 3 → Pt), IsMember ΨL s χ x.1 x.2 := ⟨(q, p), h⟩
  have e : Ej ΨL s χ = hex.choose := by unfold Ej; rw [dif_pos hex]
  rw [e]
  exact ⟨hex.choose_spec, member_unique hex.choose_spec h⟩

/-- The outcome map evaluates the outgoing velocities of any member. -/
theorem Out_eq {ΨL : LagrangeFrame.E3 → LagrangeFrame.E3} {s : LagrangeFrame.E3} {χ : ℝ}
    {q p : ℝ → Fin 3 → Pt} (h : IsMember ΨL s χ q p) {L b : Fin 3 → Pt}
    (hej : IsEjection 1 (fun _ => 1) q p L b) : Out ΨL s χ = b := by
  funext i
  obtain ⟨-, heq⟩ := Ej_spec h
  have : Tendsto (fun t => (Ej ΨL s χ).2 t i) atTop (𝓝 (b i)) := by
    refine (hej.outgoing i).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (congrFun (heq t ht).2 i).symm
  exact this.limUnder_eq

/-- On the domain, `Ej` is a hyperbolic Lagrange ejection with outgoing velocities `Out`,
centred, with zero momentum, entering the box at the box point with `Z₁ = exp (i χ)`. -/
theorem Ej_isEjection {ΨL : LagrangeFrame.E3 → LagrangeFrame.E3} {s : LagrangeFrame.E3} {χ : ℝ}
    {q p : ℝ → Fin 3 → Pt} (h : IsMember ΨL s χ q p) :
    (∃ ψ : ℝ, IsEjection 1 (fun _ => 1) (Ej ΨL s χ).1 (Ej ΨL s χ).2
      (fun i => rot ψ (lagrange0 i)) (Out ΨL s χ)) ∧
    ∑ i, Out ΨL s χ i = 0 ∧ (∀ i j, i ≠ j → Out ΨL s χ i ≠ Out ΨL s χ j) ∧
    (∀ t, 0 < t → (Ej ΨL s χ).1 t 0 + (Ej ΨL s χ).1 t 1 + (Ej ΨL s χ).1 t 2 = 0) ∧
    (∀ t, 0 < t → (Ej ΨL s χ).2 t 0 + (Ej ΨL s χ).2 t 1 + (Ej ΨL s χ).2 t 2 = 0) ∧
    (∃ ts : ℝ, 0 < ts ∧ redVec (Ej ΨL s χ).1 (negV (Ej ΨL s χ).2) ts = boxPt ΨL s ∧
      jacobiZ₁ (Ej ΨL s χ).1 ts = Complex.exp (χ * Complex.I)) := by
  have hm := (Ej_spec h).1
  obtain ⟨ψ, b, hej, hb, hd⟩ := hm.ejection
  have hO := Out_eq hm hej
  rw [hO]
  exact ⟨⟨ψ, hej⟩, hb, hd, fun t ht => (hej.newtonAt hb ht).cm,
    fun t ht => hej.momentum_zero hb ht, hm.entrance⟩

/-! ## Rotations -/

lemma rot_comp (α ψ : ℝ) (z : Pt) : rot α (rot ψ z) = rot (α + ψ) z := by
  apply toC_injective
  rw [toC_rot, toC_rot, toC_rot, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem IsMember.rotate {ΨL : LagrangeFrame.E3 → LagrangeFrame.E3} {s : LagrangeFrame.E3}
    {χ : ℝ} {q p : ℝ → Fin 3 → Pt} (h : IsMember ΨL s χ q p) (α : ℝ) :
    IsMember ΨL s (χ + α) (fun t i => rot α (q t i)) (fun t i => rot α (p t i)) := by
  obtain ⟨ψ, b, hej, hb, hd⟩ := h.ejection
  obtain ⟨ts, hts, hred, hZ⟩ := h.entrance
  refine ⟨⟨α + ψ, fun i => rot α (b i), ?_, ?_, ?_⟩, ⟨ts, hts, ?_, ?_⟩⟩
  · have hr := hej.rotate α
    have e : (fun i => rot α (rot ψ (lagrange0 i))) = fun i => rot (α + ψ) (lagrange0 i) :=
      funext fun i => rot_comp α ψ _
    rw [e] at hr
    exact hr
  · show ∑ i, rotCLM α (b i) = 0
    rw [← map_sum, hb, map_zero]
  · exact fun i j hij e => hd i j hij (rot_injective α e)
  · have e : negV (fun t i => rot α (p t i)) = fun t i => rot α (negV p t i) := by
      funext t i
      show -(rotCLM α (p t i)) = rotCLM α (-(p t i))
      rw [map_neg]
    rw [e, redVec_rot]
    exact hred
  · rw [jacobiZ₁_rot, hZ, ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- Rotation equivariance of the outcome map. -/
theorem Out_rotate {ΨL : LagrangeFrame.E3 → LagrangeFrame.E3} {s : LagrangeFrame.E3} {χ : ℝ}
    {q p : ℝ → Fin 3 → Pt} (h : IsMember ΨL s χ q p) (α : ℝ) :
    Out ΨL s (χ + α) = fun i => rot α (Out ΨL s χ i) := by
  obtain ⟨ψ, b, hej, -, -⟩ := h.ejection
  rw [Out_eq h hej, Out_eq (h.rotate α) (hej.rotate α)]

/-! ## Surjectivity up to the similarity -/

lemma bigR_scale {μ : ℝ} (hμ : 0 < μ) (Z₁ Z₂ : ℂ) :
    bigR (((μ ^ 2 : ℝ) : ℂ) * Z₁) (((μ ^ 2 : ℝ) : ℂ) * Z₂) = μ ^ 3 * bigR Z₁ Z₂ := by
  have hi : inertia (((μ ^ 2 : ℝ) : ℂ) * Z₁) (((μ ^ 2 : ℝ) : ℂ) * Z₂)
      = (μ ^ 2) ^ 2 * inertia Z₁ Z₂ := by
    unfold inertia
    rw [map_mul, map_mul, Complex.normSq_ofReal]
    ring
  have hs : size (((μ ^ 2 : ℝ) : ℂ) * Z₁) (((μ ^ 2 : ℝ) : ℂ) * Z₂) = μ ^ 2 * size Z₁ Z₂ := by
    unfold size
    rw [hi, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  unfold bigR
  rw [hs, Real.sqrt_mul (by positivity), Real.sqrt_sq hμ.le]
  ring

lemma toState_scale {μ : ℝ} (hμ : 0 < μ) (Z₁ Z₂ V₁ V₂ : ℂ) :
    toState (((μ ^ 2 : ℝ) : ℂ) * Z₁) (((μ ^ 2 : ℝ) : ℂ) * Z₂) (((μ⁻¹ : ℝ) : ℂ) * V₁)
      (((μ⁻¹ : ℝ) : ℂ) * V₂) = toState Z₁ Z₂ V₁ V₂ := by
  have hμ0 : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  have e1 : ((μ ^ 2 : ℝ) : ℂ) * Z₂ / (((μ ^ 2 : ℝ) : ℂ) * Z₁) = Z₂ / Z₁ :=
    mul_div_mul_left _ _ (by push_cast; exact pow_ne_zero 2 hμ0)
  have e2 : ∀ V : ℂ, ((μ ^ 3 * bigR Z₁ Z₂ : ℝ) : ℂ) * (((μ⁻¹ : ℝ) : ℂ) * V)
      / (((μ ^ 2 : ℝ) : ℂ) * Z₁) = (bigR Z₁ Z₂ : ℂ) * V / Z₁ := by
    intro V
    by_cases hZ : Z₁ = 0
    · simp [hZ]
    · push_cast
      field_simp
  unfold toState
  rw [bigR_scale hμ, e1, e2, e2]

lemma jacobiZ₁_scale (c u : ℝ) (q : ℝ → Fin 3 → Pt) (t : ℝ) :
    jacobiZ₁ (fun t i => c • q (u * t) i) t = (c : ℂ) * jacobiZ₁ q (u * t) := by
  simp only [jacobiZ₁, map_smul, Complex.real_smul]
  ring

lemma jacobiZ₂_scale (c u : ℝ) (q : ℝ → Fin 3 → Pt) (t : ℝ) :
    jacobiZ₂ (fun t i => c • q (u * t) i) t = (c : ℂ) * jacobiZ₂ q (u * t) := by
  simp only [jacobiZ₂, map_smul, Complex.real_smul]
  ring

lemma redVec_scale {μ : ℝ} (hμ : 0 < μ) (u : ℝ) (q p : ℝ → Fin 3 → Pt) (t : ℝ) :
    redVec (fun t i => μ ^ 2 • q (u * t) i) (fun t i => μ⁻¹ • p (u * t) i) t
      = redVec q p (u * t) := by
  unfold redVec
  rw [jacobiZ₁_scale, jacobiZ₂_scale, jacobiZ₁_scale, jacobiZ₂_scale, toState_scale hμ]

/-- **Surjectivity.** Every hyperbolic ejection of three unit masses with limiting
configuration `rot ψ lagrange0`, `Σ b = 0` and pairwise distinct `b`, after the similarity with
factor `μ > 0` (positions `μ² q (t / μ³)`, velocities `μ⁻¹ p (t / μ³)`, outgoing velocities
`μ⁻¹ b`), is the member with parameters `(s, χ)`, where `s` is admissible and
`χ = ψ - ∫_{(0,∞)} b_L`, the integral of the coordinate `b` along a forward orbit of the box
from `(ΨL s, s)`. In particular it equals `Ej ΨL s χ` for `t > 0`. -/
theorem exists_member {q p : ℝ → Fin 3 → Pt} {b : Fin 3 → Pt} {ψ : ℝ}
    (h : IsEjection 1 (fun _ => 1) q p (fun i => rot ψ (lagrange0 i)) b) (hb : ∑ i, b i = 0)
    (hdist : ∀ i j, i ≠ j → b i ≠ b j)
    {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hBL : ConnectingData.Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A
      LagrangeFrame.D (√6 / 2) LagrangeFrame.bL ℓL LL ρL ΦL ΨL) :
    ∃ (s : LagrangeFrame.E3) (χ μ : ℝ), 0 < μ ∧ Admissible ℓL ρL ΨL s ∧
      IsMember ΨL s χ (fun t i => μ ^ 2 • q ((μ⁻¹) ^ 3 * t) i)
        (fun t i => μ⁻¹ • p ((μ⁻¹) ^ 3 * t) i) ∧
      (∀ t, 0 < t → (Ej ΨL s χ).1 t = (fun i => μ ^ 2 • q ((μ⁻¹) ^ 3 * t) i) ∧
        (Ej ΨL s χ).2 t = (fun i => μ⁻¹ • p ((μ⁻¹) ^ 3 * t) i)) ∧
      Out ΨL s χ = (fun i => μ⁻¹ • b i) ∧
      ∃ (y : ℝ → Fin 6 → ℝ) (τs : ℝ),
        Cone.ForwardOrbit (adaptedU fieldVec Lminus.toVec LagrangeFrame.frame)
          (adaptedS fieldVec Lminus.toVec LagrangeFrame.frame)
          (Metric.closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL)
          (fun τ => (LagrangeFrame.frame (revLin (y (-(τ + τs))) - Lminus.toVec)).1)
          (fun τ => (LagrangeFrame.frame (revLin (y (-(τ + τs))) - Lminus.toVec)).2) 0 ∧
        s = (LagrangeFrame.frame (revLin (y (-(0 + τs))) - Lminus.toVec)).2 ∧
        MeasureTheory.IntegrableOn (fun τ => revLin (y (-(τ + τs))) 3) (Ioi 0) ∧
        χ = ψ - ∫ τ in Ioi 0, revLin (y (-(τ + τs))) 3 := by
  obtain ⟨θ, y, τs, ts, sL, hts0, -, -, -, -, hfo, hsL, hframe, hadm, hG, -, hint, hang⟩ :=
    entrance_angle_rot h hb hdist hBL one_pos
  have hN := h.newtonAt hb hts0
  have hZ0 := hN.Z₁_ne_zero
  obtain ⟨r, hr⟩ : ∃ r, r = ‖jacobiZ₁ q ts‖ := ⟨_, rfl⟩
  have hrpos : 0 < r := by rw [hr]; exact norm_pos_iff.2 hZ0
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = (√r)⁻¹ := ⟨_, rfl⟩
  have hμ : 0 < μ := by rw [hμdef]; exact inv_pos.2 (Real.sqrt_pos.2 hrpos)
  have hμ0 : μ ≠ 0 := hμ.ne'
  have hμ2 : μ ^ 2 = r⁻¹ := by rw [hμdef, inv_pow, Real.sq_sqrt hrpos.le]
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = ψ - ∫ τ in Ioi 0, revLin (y (-(τ + τs))) 3 := ⟨_, rfl⟩
  -- the similarity
  have hsim := h.similarity (s := μ ^ 2) (u := μ⁻¹ ^ 3) (by positivity) (by positivity)
  have hG1 : (μ ^ 2) ^ 3 * (μ⁻¹ ^ 3) ^ 2 * 1 = 1 := by field_simp
  have hk : μ ^ 2 * μ⁻¹ ^ 3 = μ⁻¹ := by field_simp
  rw [hG1, hk] at hsim
  have hmem : IsMember ΨL sL χ (fun t i => μ ^ 2 • q ((μ⁻¹) ^ 3 * t) i)
      (fun t i => μ⁻¹ • p ((μ⁻¹) ^ 3 * t) i) := by
    refine ⟨⟨ψ, fun i => μ⁻¹ • b i, hsim, ?_, ?_⟩, ⟨μ ^ 3 * ts, by positivity, ?_, ?_⟩⟩
    · rw [← Finset.smul_sum, hb, smul_zero]
    · intro i j hij e
      exact hdist i j hij (smul_right_injective Pt (inv_ne_zero hμ0) e)
    · have e : negV (fun t i => μ⁻¹ • p (μ⁻¹ ^ 3 * t) i)
          = fun t i => μ⁻¹ • negV p (μ⁻¹ ^ 3 * t) i := by
        funext t i
        show -(μ⁻¹ • p (μ⁻¹ ^ 3 * t) i) = μ⁻¹ • -(p (μ⁻¹ ^ 3 * t) i)
        rw [smul_neg]
      have ht : μ⁻¹ ^ 3 * (μ ^ 3 * ts) = ts := by field_simp
      rw [e, redVec_scale hμ, ht]
      unfold boxPt
      rw [← hframe, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]
    · have ht : μ⁻¹ ^ 3 * (μ ^ 3 * ts) = ts := by field_simp
      rw [jacobiZ₁_scale, ht, hμ2, hχ]
      have hd : dir (jacobiZ₁ q ts) = ((r⁻¹ : ℝ) : ℂ) * jacobiZ₁ q ts := by
        unfold dir
        rw [← hr]
        push_cast
        ring
      rw [← hd, hang, ← Complex.exp_add]
      congr 1
      push_cast
      ring
  have hspec := Ej_spec hmem
  refine ⟨sL, χ, μ, hμ, ⟨hadm, hG⟩, hmem, hspec.2, Out_eq hmem hsim, y, τs, hfo, hsL, hint, hχ⟩

end

end CollinearScattering.EjectionFamily
