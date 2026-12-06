import CollinearScattering.ShadowSpine
import CollinearScattering.AsymptoticSphere

/-!
# `OutStatement` and `NormStatement` of the shadow spine (SH4 and SH6 of `ShadowSpine.lean`)

* `out`: the outcome of a reversed global solution with both limits pairwise distinct is
  `revOutcome` of its state at time `0` (uniqueness of the past limit), and it lies on the energy
  sphere of the beam (`AsymptoticSphere.neg_past_mem_energySphere`).
* `norm`: a centred collinear beam with body 1 in the middle is a rotation of a decreasing beam
  along `toC e = 1` (after swapping `(v, e)` with `(-v, -e)` if needed). The conclusion of the
  shadow is invariant under rotations: rotate `Bout`, shift `ι` and `χ` by the angle, and use the
  rotation equivariance of `Out`.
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

/-! ## SH4 -/

/-- **SH4.** -/
theorem out : OutStatement := by
  intro a b Q P hsol hfut hpast ha hb h0
  refine ⟨?_, AsymptoticSphere.neg_past_mem_energySphere hsol hfut hpast ha hb h0⟩
  have hex : ∃ (Q₁ P₁ : ℝ → Fin 3 → Pt) (b₁ : Fin 3 → Pt), IsSolution 1 (fun _ => 1) Q₁ P₁ ∧
      Q₁ 0 = (Q 0, P 0).1 ∧ P₁ 0 = (Q 0, P 0).2 ∧
      ∀ i, Tendsto (fun t => P₁ t i) atBot (𝓝 (b₁ i)) := ⟨Q, P, b, hsol, rfl, rfl, hpast⟩
  unfold revOutcome
  rw [dif_pos hex]
  obtain ⟨h1, h2, h3, h4⟩ := hex.choose_spec.choose_spec.choose_spec
  rw [AsymptoticSphere.past_limit_unique h1 hsol h2 h3 h4 hpast]

/-! ## SH6 -/

/-- `Out` is rotation equivariant for every `χ` (both sides vanish off the domain). -/
lemma Out_rot_all (ΨL : LagrangeFrame.E3 → LagrangeFrame.E3) (s : LagrangeFrame.E3) (χ φ : ℝ) :
    Out ΨL s (χ + φ) = fun i => rot φ (Out ΨL s χ i) := by
  by_cases hm : ∃ q p, IsMember ΨL s χ q p
  · obtain ⟨q, p, h⟩ := hm
    exact Out_rotate h φ
  · have hm' : ¬ ∃ q p, IsMember ΨL s (χ + φ) q p := by
      rintro ⟨q, p, h⟩
      apply hm
      have h' := h.rotate (-φ)
      rw [add_neg_cancel_right] at h'
      exact ⟨_, _, h'⟩
    have h0 : ∀ c, (¬ ∃ q p, IsMember ΨL s c q p) → Out ΨL s c = 0 := by
      intro c hc
      funext i
      unfold Out Ej
      rw [dif_neg (fun ⟨x, hx⟩ => hc ⟨x.1, x.2, hx⟩)]
      show limUnder atTop (fun _ : ℝ => (0 : Pt)) = 0
      exact tendsto_const_nhds.limUnder_eq
    rw [h0 _ hm', h0 _ hm]
    funext i
    show (0 : Pt) = rotCLM φ (0 : Pt)
    rw [map_zero]

/-- The shadow conclusion is invariant under rotating the beam. -/
theorem shadowFor_rot {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}
    {δ : ℝ} {a : Fin 3 → Pt} (h : ShadowFor ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE δ a) (φ : ℝ) :
    ShadowFor ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE δ (fun i => rot φ (a i)) := by
  obtain ⟨K, ι, σ, Bout, hσ, H⟩ := h
  refine ⟨K, ι + φ, σ, fun ξ x y i => rot φ (Bout ξ x y i), hσ, ?_⟩
  intro θ₀ θ₁ W Pp _ Sb sL hSb hsL hadm μmax T₀ S₀ Wc Cq r hT hS hC hr hrc ε hε
  obtain ⟨ξ₁, μ₁, M, h1, h2, HH⟩ :=
    H W Sb sL hSb hsL hadm μmax T₀ S₀ Wc Cq r hT hS hC hr hrc ε hε
  refine ⟨ξ₁, μ₁, M, h1, h2, fun s hs θ hθ tnn w hM hZ => ?_⟩
  obtain ⟨hsph, hsc, hct, lam, hlam, χ, hχ, hclose⟩ := HH s hs θ hθ tnn w hM hZ
  refine ⟨?_, ?_, ?_, lam, hlam, χ + φ, ?_, ?_⟩
  · obtain ⟨hs1, hs2, hs3⟩ := hsph
    refine ⟨?_, ?_, fun i j hij e => hs3 i j hij (rot_injective φ e)⟩
    · show ∑ i, (1 : ℝ) • rotCLM φ (Bout (w 0) (w 1) (w 2) i) = 0
      simp only [one_smul] at hs1 ⊢
      rw [← map_sum, hs1, map_zero]
    · simp only [norm_rot]
      exact hs2
  · obtain ⟨Q, P, hsol, hb1, hb2⟩ := hsc
    refine ⟨fun t i => rot φ (Q t i), fun t i => rot φ (P t i),
      AccumulationFinal.isSolution_rot hsol φ, fun i => ?_, fun i => ?_⟩
    · exact ((rotCLM φ).continuous.tendsto _).comp (hb1 i)
    · exact ((rotCLM φ).continuous.tendsto _).comp (hb2 i)
  · exact continuousAt_pi.2 fun i =>
      ((rotCLM φ).continuous.continuousAt).comp ((continuousAt_pi.1 hct) i)
  · rw [show χ + φ - (ι + φ + σ * W.Δ θ) = χ - (ι + σ * W.Δ θ) by ring]
    exact hχ
  · have e : (lam • fun i => rot φ (Bout (w 0) (w 1) (w 2) i))
        - (fun i => rot φ (Out ΨL (sL s) χ i))
        = fun i => rot φ ((lam • Bout (w 0) (w 1) (w 2) - Out ΨL (sL s) χ) i) := by
      funext i
      show lam • rotCLM φ (Bout (w 0) (w 1) (w 2) i) - rotCLM φ (Out ΨL (sL s) χ i)
        = rotCLM φ (lam • Bout (w 0) (w 1) (w 2) i - Out ΨL (sL s) χ i)
      rw [map_sub, map_smul]
    show ‖(lam • fun i => rot φ (Bout (w 0) (w 1) (w 2) i)) - Out ΨL (sL s) (χ + φ)‖ ≤ ε
    rw [Out_rot_all, e, AccumulationFinal.pi_norm_rot]
    exact hclose

/-- A decreasing centred beam along any nonzero `e`. -/
theorem shadowFor_decreasing {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}
    {δ : ℝ}
    (H : ∀ (α : Fin 3 → ℝ) (e : Pt), α 0 + α 1 + α 2 = 0 → α 1 < α 0 → α 2 < α 1 →
      toC e = 1 → ShadowFor ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE δ (fun i => α i • e))
    {e : Pt} (he : e ≠ 0) {v : Fin 3 → ℝ} (hs : v 0 + v 1 + v 2 = 0) (h01 : v 1 < v 0)
    (h12 : v 2 < v 1) : ShadowFor ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE δ (fun i => v i • e) := by
  have hz : toC e ≠ 0 := fun h0 => he (toC_injective (by rw [h0, map_zero]))
  obtain ⟨c, hcd⟩ : ∃ c, c = ‖toC e‖ := ⟨_, rfl⟩
  have hc : 0 < c := hcd ▸ norm_pos_iff.2 hz
  obtain ⟨φ, hφd⟩ : ∃ φ, φ = Complex.arg (toC e) := ⟨_, rfl⟩
  have hpol : (c : ℂ) * Complex.exp (φ * Complex.I) = toC e := by
    rw [hcd, hφd]; exact Complex.norm_mul_exp_arg_mul_I _
  have key : (fun i => v i • e) = fun i => rot φ ((c * v i) • AccumulationFinal.e₀) := by
    funext i
    apply toC_injective
    rw [toC_rot, map_smul, map_smul, AccumulationFinal.toC_e₀, Complex.real_smul,
      Complex.real_smul, ← hpol]
    push_cast
    ring
  rw [key]
  refine shadowFor_rot (H (fun i => c * v i) AccumulationFinal.e₀ ?_ ?_ ?_
    AccumulationFinal.toC_e₀) φ
  · show c * v 0 + c * v 1 + c * v 2 = 0
    rw [← mul_add, ← mul_add, hs, mul_zero]
  · exact mul_lt_mul_of_pos_left h01 hc
  · exact mul_lt_mul_of_pos_left h12 hc

/-- **SH6.** -/
theorem norm : NormStatement := by
  intro ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE δ H e v he hv hs hm
  have hs' : v 0 + v 1 + v 2 = 0 := by simpa [Fin.sum_univ_three] using hs
  rcases hm with ⟨h01, h12⟩ | ⟨h21, h10⟩
  · have e1 : (fun i => v i • e) = fun i => (-v i) • (-e) := funext fun i => by
      rw [neg_smul_neg]
    rw [e1]
    exact shadowFor_decreasing H (neg_ne_zero.2 he) (by linarith only [hs'])
      (by linarith only [h01]) (by linarith only [h12])
  · exact shadowFor_decreasing H he hs' h10 h21

end CollinearScattering.MatchingSpine
