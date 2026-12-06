import CollinearScattering.CertificateChart
import CollinearScattering.RadiusEplus
import CollinearScattering.RadiusLminus

/-!
# The certificate theorem with the rest-point data discharged

`CertificateChart.admissible_of_certificate'` with every hypothesis that depends only on the two
rest points proved explicitly:

* the adapted forms `hc₁`, `hc₂` (`conjugate_adapted`) in the frozen frames `RadiusLminus.frame`
  and `RadiusEplus.frame`;
* `RestData` at `L⁻` and `E⁺` and the absence of collisions on the two balls (`hd₁`, `hreg₁`,
  `hd₂`, `hreg₂`): `RadiusLminus.restData_Lminus_explicit`, `RadiusEplus.restData_Eplus_explicit`,
  for radii `0 ≤ ρ₁, ρ₂ ≤ 10⁻⁶`, with `ℓ₁ = ellL ρ₁`, `ℓ₂ = ellE ρ₂`;
* the slope conditions `hL₁, hL₁a, hL₁b, hL₂, hL₂a, hL₂b` for every slope in the explicit ranges
  `(63/100) ℓ₁ ≤ L₁ ≤ 1`, `(377/1000) ℓ₂ ≤ L₂ ≤ 1` (the code's slopes `1.01 ℓ / (b - ℓ)` at `L⁻` and
  `1.01 ℓ / (a - ℓ)` at `E⁺`, `lean_constants.py`, lie above the lower ends, since `1/bL < 0.627`
  and `1/aE < 0.3761`);
* the slow cone at `E⁺`: the projections `πp` (bending focus, coordinates 0, 1 of the stable block)
  and `πr` (coordinates 2, 3), the blocks `Ap`, `Ar` of `RadiusEplus.D`, `μ = bE = 0.66479…`,
  `ν = 1.32957…`, `σ = 1`, and the inequalities `hgap`, `hrate` for all `ρ₂ ≤ 10⁻⁶`, `L₂ ≤ 1`.
-/

set_option maxHeartbeats 400000

namespace CollinearScattering.CertificateExplicit

open Set Filter MeasureTheory
open scoped RealInnerProductSpace
open CollinearScattering.Reduced

noncomputable section

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- `ℓ` at `E⁺` on the ball of radius `ρ`. -/
def ellE (ρ : ℝ) : ℝ := RadiusEplus.ell0 + RadiusEplus.ellK * ρ
/-- `ℓ` at `L⁻` on the ball of radius `ρ`. -/
def ellL (ρ : ℝ) : ℝ := RadiusLminus.ell0 + RadiusLminus.ellK * ρ

lemma ellE_pos {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < ellE ρ := by
  unfold ellE RadiusEplus.ell0 RadiusEplus.ellK; nlinarith

lemma ellE_le {ρ : ℝ} (hR : ρ ≤ 1 / 1000000) : ellE ρ ≤ 1 / 10000 := by
  unfold ellE RadiusEplus.ell0 RadiusEplus.ellK; nlinarith

lemma ellL_pos {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < ellL ρ := by
  unfold ellL RadiusLminus.ell0 RadiusLminus.ellK; nlinarith

lemma ellL_le {ρ : ℝ} (hR : ρ ≤ 1 / 1000000) : ellL ρ ≤ 1 / 10000 := by
  unfold ellL RadiusLminus.ell0 RadiusLminus.ellK; nlinarith

/-! ## The slope conditions -/

/-- The slope conditions at `L⁻` (unstable manifold). -/
theorem slope_Lminus {ℓ L : ℝ} (hℓ : 0 < ℓ) (hℓle : ℓ ≤ 1 / 10000)
    (hlo : (63 / 100) * ℓ ≤ L) (hhi : L ≤ 1) :
    0 < L ∧ ℓ < (RadiusLminus.bL - ℓ) * L ∧ ℓ * L < RadiusLminus.aL - ℓ := by
  have hb : 0 ≤ RadiusLminus.bL - ℓ := by unfold RadiusLminus.bL; linarith
  have h1 := mul_le_mul_of_nonneg_left hlo hb
  have h2 := mul_le_mul_of_nonneg_left hℓle hℓ.le
  have h3 := mul_le_mul_of_nonneg_left hhi hℓ.le
  refine ⟨by linarith, ?_, ?_⟩
  · unfold RadiusLminus.bL at h1 ⊢; nlinarith
  · unfold RadiusLminus.aL; nlinarith

/-- The slope conditions at `E⁺` (stable manifold). -/
theorem slope_Eplus {ℓ L : ℝ} (hℓ : 0 < ℓ) (hℓle : ℓ ≤ 1 / 10000)
    (hlo : (377 / 1000) * ℓ ≤ L) (hhi : L ≤ 1) :
    0 < L ∧ ℓ < (RadiusEplus.aE - ℓ) * L ∧ ℓ * L < RadiusEplus.bE - ℓ := by
  have ha : 0 ≤ RadiusEplus.aE - ℓ := by unfold RadiusEplus.aE; linarith
  have h1 := mul_le_mul_of_nonneg_left hlo ha
  have h2 := mul_le_mul_of_nonneg_left hℓle hℓ.le
  have h3 := mul_le_mul_of_nonneg_left hhi hℓ.le
  refine ⟨by linarith, ?_, ?_⟩
  · unfold RadiusEplus.aE at h1 ⊢; nlinarith
  · unfold RadiusEplus.bE; nlinarith

/-! ## The slow cone at `E⁺` -/

/-- The slow (bending focus) coordinates `0, 1` of the stable block at `E⁺`. -/
def πp : E4 →L[ℝ] E2 :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] E2).comp
    ((ContinuousLinearMap.pi (![
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0,
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1] :
          Fin 2 → ((Fin 4 → ℝ) →L[ℝ] ℝ))).comp
      ((EuclideanSpace.equiv (Fin 4) ℝ) : E4 →L[ℝ] (Fin 4 → ℝ)))

/-- The fast coordinates `2, 3` (angular momentum, strong stable) of the stable block at `E⁺`. -/
def πr : E4 →L[ℝ] E2 :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] E2).comp
    ((ContinuousLinearMap.pi (![
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2,
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3] :
          Fin 2 → ((Fin 4 → ℝ) →L[ℝ] ℝ))).comp
      ((EuclideanSpace.equiv (Fin 4) ℝ) : E4 →L[ℝ] (Fin 4 → ℝ)))

/-- The bending focus block of `RadiusEplus.D`. -/
def Ap : E2 →L[ℝ] E2 :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] E2).comp
    ((ContinuousLinearMap.pi (![
        (-166196746779531 / 250000000000000 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
          + (-424631874925293 / 200000000000000 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1,
        (424631874925293 / 200000000000000 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
          + (-166196746779531 / 250000000000000 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1] :
          Fin 2 → ((Fin 2 → ℝ) →L[ℝ] ℝ))).comp
      ((EuclideanSpace.equiv (Fin 2) ℝ) : E2 →L[ℝ] (Fin 2 → ℝ)))

/-- The fast block of `RadiusEplus.D`. -/
def Ar : E2 →L[ℝ] E2 :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] E2).comp
    ((ContinuousLinearMap.pi (![
        (-1.329573974236247 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0,
        (-5.241689694479453 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1] :
          Fin 2 → ((Fin 2 → ℝ) →L[ℝ] ℝ))).comp
      ((EuclideanSpace.equiv (Fin 2) ℝ) : E2 →L[ℝ] (Fin 2 → ℝ)))

lemma πp_0 (y : E4) : (πp y) 0 = y 0 := rfl
lemma πp_1 (y : E4) : (πp y) 1 = y 1 := rfl
lemma πr_0 (y : E4) : (πr y) 0 = y 2 := rfl
lemma πr_1 (y : E4) : (πr y) 1 = y 3 := rfl
lemma Ap_0 (x : E2) : (Ap x) 0 = (-166196746779531 / 250000000000000 : ℝ) * x 0
    + (-424631874925293 / 200000000000000 : ℝ) * x 1 := rfl
lemma Ap_1 (x : E2) : (Ap x) 1 = (424631874925293 / 200000000000000 : ℝ) * x 0
    + (-166196746779531 / 250000000000000 : ℝ) * x 1 := rfl
lemma Ar_0 (x : E2) : (Ar x) 0 = (-1.329573974236247 : ℝ) * x 0 := rfl
lemma Ar_1 (x : E2) : (Ar x) 1 = (-5.241689694479453 : ℝ) * x 1 := rfl

/-- `μ`: minus the rate of the bending focus (equal to `bE`). -/
def muE : ℝ := (166196746779531 / 250000000000000 : ℝ)
/-- `ν`: the slowest rate of the fast block. -/
def nuE : ℝ := (1.329573974236247 : ℝ)

theorem hcp (y : E4) : πp (RadiusEplus.D y) = Ap (πp y) := by
  ext i; fin_cases i
  · show (πp (RadiusEplus.D y)) 0 = (Ap (πp y)) 0
    rw [πp_0, RadiusEplus.D_0, Ap_0, πp_0, πp_1]
  · show (πp (RadiusEplus.D y)) 1 = (Ap (πp y)) 1
    rw [πp_1, RadiusEplus.D_1, Ap_1, πp_0, πp_1]

theorem hcr (y : E4) : πr (RadiusEplus.D y) = Ar (πr y) := by
  ext i; fin_cases i
  · show (πr (RadiusEplus.D y)) 0 = (Ar (πr y)) 0
    rw [πr_0, RadiusEplus.D_2, Ar_0, πr_0]
  · show (πr (RadiusEplus.D y)) 1 = (Ar (πr y)) 1
    rw [πr_1, RadiusEplus.D_3, Ar_1, πr_1]

lemma norm_le_of_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

theorem hnp (y : E4) : ‖πp y‖ ≤ ‖y‖ := by
  apply norm_le_of_sq (norm_nonneg _)
  rw [EulerFrame.norm2, EulerFrame.norm4, πp_0, πp_1]
  nlinarith [sq_nonneg (y 2), sq_nonneg (y 3)]

theorem hnr (y : E4) : ‖πr y‖ ≤ ‖y‖ := by
  apply norm_le_of_sq (norm_nonneg _)
  rw [EulerFrame.norm2, EulerFrame.norm4, πr_0, πr_1]
  nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]

theorem hsum (y : E4) : ‖y‖ ≤ ‖πp y‖ + ‖πr y‖ := by
  apply norm_le_of_sq (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have h1 := EulerFrame.norm2 (πp y)
  have h2 := EulerFrame.norm2 (πr y)
  rw [πp_0, πp_1] at h1
  rw [πr_0, πr_1] at h2
  rw [EulerFrame.norm4]
  nlinarith [mul_nonneg (norm_nonneg (πp y)) (norm_nonneg (πr y))]

theorem hAp (x : E2) : -muE * ‖x‖ ^ 2 ≤ ⟪x, Ap x⟫ := by
  rw [EulerFrame.norm2, EulerFrame.inner2, Ap_0, Ap_1, muE]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

theorem hAr (y : E2) : ⟪y, Ar y⟫ ≤ -nuE * ‖y‖ ^ 2 := by
  rw [EulerFrame.norm2, EulerFrame.inner2, Ar_0, Ar_1, nuE]
  nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]

/-- The gap and rate conditions of the slow cone with `σ = 1`, for `ℓ ≤ 10⁻⁴` and `L ≤ 1`. -/
theorem slow_scalars {ℓ L : ℝ} (hℓle : ℓ ≤ 1 / 10000) (hL : L ≤ 1) :
    ℓ * max 1 L * (1 + 1 ^ 2) ≤ (nuE - muE - 2 * (ℓ * max 1 L)) * 1 ∧
    muE + ℓ * max 1 L * (1 + 1) < 1 := by
  rw [max_eq_left hL, mul_one]
  unfold nuE muE
  constructor <;> norm_num <;> linarith

/-! ## The certificate theorem in the frozen frames -/

/-- **The certificate theorem with the rest-point data discharged.** In the frozen frames
`RadiusLminus.frame` (at `L⁻`) and `RadiusEplus.frame` (at `E⁺`), with the adapted field components
as manifold functions, for radii `0 ≤ ρ₁, ρ₂ ≤ 10⁻⁶` and slopes `(63/100) ℓ₁ ≤ L₁ ≤ 1`,
`(377/1000) ℓ₂ ≤ L₂ ≤ 1`, where `ℓ₁ = ellL ρ₁ = 3.0071e-9 + 25.1693 ρ₁` and
`ℓ₂ = ellE ρ₂ = 1.900003731e-10 + 89.9692 ρ₂`.

The remaining hypotheses are the data of the interval certificate:
* `x, d, γ, N, hseg`: the nodes and the solution pieces between them;
* `hregγ`: no collision of body 2 on any piece;
* `o₁, hbase₁, hx₀`: an orbit of the adapted field at `L⁻` staying in the ball of radius `ρ₁` in the
  past, with `‖u₁ 0‖ + ℓ₁ ρ₁ / aL ≤ ρ₁`, whose point at time `0` is the first node;
* `o₂, hbase₂, hxN`: the same at `E⁺` in the future, with `‖s₂ 0‖ + ℓ₂ ρ₂ / bE ≤ ρ₂`, ending at the
  last node;
* `hslow, hp0`: the slow cone at the last node with `σ = 1`: the fast stable coordinates (`2, 3`)
  of `s₂ 0` are no larger than the slow ones (`0, 1`), and the slow ones are not both zero;
* `Λ₁, Λ₂, hnd`: transversality of the linearized boundary value problem, with the end cones of
  slopes `L₁`, `L₂` in the frozen frames. -/
theorem admissible_of_certificate_explicit
    {ρ₁ ρ₂ L₁ L₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hR₁ : ρ₁ ≤ 1 / 1000000)
    (hρ₂ : 0 ≤ ρ₂) (hR₂ : ρ₂ ≤ 1 / 1000000)
    (hL₁lo : (63 / 100) * ellL ρ₁ ≤ L₁) (hL₁hi : L₁ ≤ 1)
    (hL₂lo : (377 / 1000) * ellE ρ₂ ≤ L₂) (hL₂hi : L₂ ≤ 1)
    -- the nodes and the solution pieces between them
    (x : ℕ → Fin 6 → ℝ) (d : ℕ → ℝ) (γ : ℕ → ℝ → Fin 6 → ℝ) (N : ℕ)
    (hseg : ∀ i < N, 0 ≤ d i ∧ Glue.SolOn fieldVec (γ i) (Icc 0 (d i)) ∧ γ i 0 = x i ∧
      γ i (d i) = x (i + 1))
    -- the end at the Lagrange collision point
    {u₁ : ℝ → E3} {s₁ : ℝ → E3}
    (o₁ : Cone.BackwardOrbit (adaptedU fieldVec Lminus.toVec RadiusLminus.frame)
      (adaptedS fieldVec Lminus.toVec RadiusLminus.frame)
      (Metric.closedBall (0 : E3 × E3) ρ₁) u₁ s₁ 0)
    (hbase₁ : ‖u₁ 0‖ + ellL ρ₁ * ρ₁ / RadiusLminus.aL ≤ ρ₁)
    (hx₀ : x 0 = Lminus.toVec + RadiusLminus.frame.symm (u₁ 0, s₁ 0))
    -- the end at the Euler ejection point
    {u₂ : ℝ → E2} {s₂ : ℝ → E4}
    (o₂ : Cone.ForwardOrbit (adaptedU fieldVec Eplus.toVec RadiusEplus.frame)
      (adaptedS fieldVec Eplus.toVec RadiusEplus.frame)
      (Metric.closedBall (0 : E2 × E4) ρ₂) u₂ s₂ 0)
    (hbase₂ : ‖s₂ 0‖ + ellE ρ₂ * ρ₂ / RadiusEplus.bE ≤ ρ₂)
    (hxN : x N = Eplus.toVec + RadiusEplus.frame.symm (u₂ 0, s₂ 0))
    -- no collision of body 2 on any piece
    (hregγ : ∀ i < N, ∀ t ∈ Icc 0 (d i), (State.ofVec (γ i t)).Regular)
    -- the slow cone at the last node
    (hslow : ‖πr (s₂ 0)‖ ≤ ‖πp (s₂ 0)‖) (hp0 : πp (s₂ 0) ≠ 0)
    -- transversality
    (Λ₁ Λ₂ : (ℝ → Fin 6 → ℝ) →ₗ[ℝ] ℝ)
    (hnd : ∀ Q w : ℝ → Fin 6 → ℝ,
      (∀ i < N, ∀ t ∈ Icc 0 (d i), Q (∑ j ∈ Finset.range i, d j + t) = γ i t) →
      (∀ t ∈ Icc 0 (∑ j ∈ Finset.range N, d j),
        HasDerivAt w (fderiv ℝ fieldVec (Q t) (w t)) t) →
      (∀ t ∈ Icc 0 (∑ j ∈ Finset.range N, d j), fderiv ℝ Gvec (Q t) (w t) = 0) →
      ‖(RadiusLminus.frame (w 0)).2‖ ≤ L₁ * ‖(RadiusLminus.frame (w 0)).1‖ →
      (∀ c : ℝ,
        ‖(RadiusEplus.frame (w (∑ j ∈ Finset.range N, d j) + c • fieldVec (x N))).1‖
          ≤ L₂ * ‖(RadiusEplus.frame (w (∑ j ∈ Finset.range N, d j) + c • fieldVec (x N))).2‖) →
      Λ₁ w = 0 → Λ₂ w = 0 → ∀ t ∈ Icc 0 (∑ j ∈ Finset.range N, d j), w t = 0) :
    ∃ (Q : ℝ → Fin 6 → ℝ) (ψ : ℝ → ℝ),
      IsConnecting (fun t => State.ofVec (Q t)) ψ
        ((∫ τ in Ioi 0, Q τ 3) + ∫ τ in Iic 0, Q τ 3) ∧
      Transversal (fun t => State.ofVec (Q t)) ∧
      SlowApproach (fun t => State.ofVec (Q t)) ∧
      (∀ t ≤ 0, Q t = Lminus.toVec + RadiusLminus.frame.symm (u₁ t, s₁ t)) ∧
      (∀ i < N, ∀ t ∈ Icc 0 (d i), Q (∑ j ∈ Finset.range i, d j + t) = γ i t) ∧
      (∀ t, ∑ j ∈ Finset.range N, d j ≤ t →
        Q t = Eplus.toVec + RadiusEplus.frame.symm (u₂ (t - ∑ j ∈ Finset.range N, d j),
          s₂ (t - ∑ j ∈ Finset.range N, d j))) := by
  obtain ⟨hd₁, hreg₁⟩ := RadiusLminus.restData_Lminus_explicit hρ₁ hR₁
  obtain ⟨hd₂, hreg₂⟩ := RadiusEplus.restData_Eplus_explicit hρ₂ hR₂
  obtain ⟨hL₁, hL₁a, hL₁b⟩ := slope_Lminus (ellL_pos hρ₁) (ellL_le hR₁) hL₁lo hL₁hi
  obtain ⟨hL₂, hL₂a, hL₂b⟩ := slope_Eplus (ellE_pos hρ₂) (ellE_le hR₂) hL₂lo hL₂hi
  obtain ⟨hgap, hrate⟩ := slow_scalars (ellE_le hR₂) hL₂hi
  exact CertificateChart.admissible_of_certificate'
    (conjugate_adapted fieldVec Lminus.toVec RadiusLminus.frame) hd₁ hL₁ hL₁a hL₁b
    (conjugate_adapted fieldVec Eplus.toVec RadiusEplus.frame) hd₂ hL₂ hL₂a hL₂b
    x d γ N hseg o₁ hbase₁ hx₀ o₂ hbase₂ hxN hreg₁ hreg₂ hregγ
    πp πr Ap Ar hcp hcr hnp hnr hsum hAp hAr one_pos hgap hrate
    (by rw [one_mul]; exact hslow) hp0 Λ₁ Λ₂ hnd

end

end CollinearScattering.CertificateExplicit
