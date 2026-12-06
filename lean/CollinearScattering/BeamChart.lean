import CollinearScattering.LongitudinalSign
import CollinearScattering.BendingDerivative
import CollinearScattering.EulerBendingNative
import CollinearScattering.CollisionFlow

/-!
# The three-parameter chart of the beam at the Euler ejection point

The chart `𝔅 b = chart Qf Pf Θ b = (revState (Qf b) (Pf b) Θ).toVec` of the beam family of
`exists_beam_family`, whose needed conclusions are bundled in `FamData`. Configurations are
`b = b₀ + ξ • d + (x • nx + y • ny)` with `b₀ = β • e`, `d = cvec • e`.

* `redMap`: the reduced vector of the time reversed physical state, as a map of phase space;
  `contDiffAt_redMap`: it is `C²` wherever the first Jacobi vector does not vanish.
* `local_taylor`: a `C²` map on an open set has, on a small closed ball around each point,
  a Lipschitz bound and a quadratic Taylor remainder.
* (B1) `chart_regular`, `beam_chart_regular`: the chart is Lipschitz near the base point and
  has at every base point of a ball a first-order expansion along
  `fderiv redMap (Qf b Θ, Pf b Θ) ∘ D_b` with quadratic remainder.
* (B5) `chart_continuousOn`: continuity of the chart and of its unstable coordinates on a box.
* (B2) `chart_sign`: the sign of the last stable coordinate relative to a Lipschitz graph `Φ`
  at `(±ξ₀, x, y)`, uniformly for small `x`, `y`.
* (B3) `jacobi_bending_ne_zero`, `chart_bending`: the bending pair `bendP` vanishes on the
  collinear line and is `x Z₀ + O(|ξ| |x| + |y| + x²)` with `Z₀ ≠ 0`; `lin_diff`: the linear
  parts at two base points differ by `O(distance)`.
* (B4) `ell_derivative_eq`, `chart_ell_expansion`, `chart_ell`: the scaled angular momentum
  vanishes on the collinear line, its derivative along a Jacobi field is `-ellCoeff` times
  the first variation of the angular momentum, and `ℓ (𝔅 (ξ, x, y)) = y G₀ + O(|ξ| (|x| + |y|)
  + x² + y²)` with `G₀ ≠ 0`.
* (R1, R2, R3) `ell_chart_deriv`, `wfun`, `wfun_lip`, `wfun_eq_wronskian`, `exists_cx_cy`,
  `rhoF`, `adPoint`, `adChart`, `chart_G_pos`, `adapted_chart`: the derivative
  `w_ξ c = fderiv (ℓ ∘ 𝔅) (b₀ + ξ d) (c • f)` is linear in `c` and Lipschitz in `ξ`; the adapted
  chart `𝔅(ξ, x, y)` at `b₀ + ξ d + x (cx + ρ(ξ) cy) f + y cy f`, `ρ(ξ) = -w_ξ cx / w_ξ cy`,
  has `ℓ = y w_ξ(cy) + O(x² + y²)`, the bending expansion, the longitudinal signs, continuity,
  and `G > 0` at positive energy.

The transverse direction `nx` is characterised by the vanishing of the first variation of the
angular momentum of its Jacobi field (the Wronskian at time `0`), not by `∑ α i * cx i = 0`:
the Wronskian equals `-∑ α i * δ i` with `δ` the limit at `-∞` of the transverse part of the
field, which differs from its value `cx` at time `0`.
-/
open Filter Topology Set Metric
open scoped RealInnerProductSpace

namespace CollinearScattering.BeamChart

open CollinearScattering CollinearScattering.Reduced CollinearScattering.Reduced.EulerFrame
open CollinearScattering.LongitudinalSign CollinearScattering.TransverseJacobi

noncomputable section

/-! ## The reduction map -/

/-- The first Jacobi vector of a configuration. -/
def jz₁ (x : Fin 3 → Pt) : ℂ := (b0 : ℂ) * (toC (x 2) - toC (x 0))

/-- The second Jacobi vector of a configuration. -/
def jz₂ (x : Fin 3 → Pt) : ℂ := (a0 : ℂ) * toC (x 1)

/-- The reduced vector of the physical state with positions `z.1` and reversed velocities
`-z.2`. -/
def redMap (z : PS 3) : Fin 6 → ℝ :=
  (toState (jz₁ z.1) (jz₂ z.1) (jz₁ (-z.2)) (jz₂ (-z.2))).toVec

lemma revState_toVec (Q P : ℝ → Fin 3 → Pt) (t : ℝ) :
    (revState Q P t).toVec = redMap ((Q t, P t) : PS 3) := rfl

/-- The set of phase points with nonzero first Jacobi vector. -/
def regSet : Set (PS 3) := {z | jz₁ z.1 ≠ 0}

lemma contDiff_jz₁ : ContDiff ℝ ⊤ (fun z : PS 3 => jz₁ z.1) := by
  have h2 : ContDiff ℝ ⊤ (fun z : PS 3 => toCL (z.1 2)) :=
    toCL.contDiff.comp ((contDiff_apply ℝ Pt (2 : Fin 3)).comp contDiff_fst)
  have h0 : ContDiff ℝ ⊤ (fun z : PS 3 => toCL (z.1 0)) :=
    toCL.contDiff.comp ((contDiff_apply ℝ Pt (0 : Fin 3)).comp contDiff_fst)
  exact contDiff_const.mul (h2.sub h0)

lemma contDiff_jz₂ : ContDiff ℝ ⊤ (fun z : PS 3 => jz₂ z.1) := by
  have h1 : ContDiff ℝ ⊤ (fun z : PS 3 => toCL (z.1 1)) :=
    toCL.contDiff.comp ((contDiff_apply ℝ Pt (1 : Fin 3)).comp contDiff_fst)
  exact contDiff_const.mul h1

lemma contDiff_jz₁' : ContDiff ℝ ⊤ (fun z : PS 3 => jz₁ (-z.2)) := by
  have h2 : ContDiff ℝ ⊤ (fun z : PS 3 => toCL (-(z.2 2))) :=
    toCL.contDiff.comp ((contDiff_apply ℝ Pt (2 : Fin 3)).comp contDiff_snd).neg
  have h0 : ContDiff ℝ ⊤ (fun z : PS 3 => toCL (-(z.2 0))) :=
    toCL.contDiff.comp ((contDiff_apply ℝ Pt (0 : Fin 3)).comp contDiff_snd).neg
  exact contDiff_const.mul (h2.sub h0)

lemma contDiff_jz₂' : ContDiff ℝ ⊤ (fun z : PS 3 => jz₂ (-z.2)) := by
  have h1 : ContDiff ℝ ⊤ (fun z : PS 3 => toCL (-(z.2 1))) :=
    toCL.contDiff.comp ((contDiff_apply ℝ Pt (1 : Fin 3)).comp contDiff_snd).neg
  exact contDiff_const.mul h1

lemma contDiff_normSq : ContDiff ℝ ⊤ (fun w : ℂ => Complex.normSq w) := by
  have h : (fun w : ℂ => Complex.normSq w) = fun w => Complex.reCLM w * Complex.reCLM w
      + Complex.imCLM w * Complex.imCLM w := by
    funext w
    rw [Complex.normSq_apply]
    rfl
  rw [h]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

/-- **The reduction map is `C²`** at every phase point with nonzero first Jacobi vector. -/
theorem contDiffAt_redMap {z : PS 3} (hz : jz₁ z.1 ≠ 0) : ContDiffAt ℝ 2 redMap z := by
  have d1 : ContDiffAt ℝ 2 (fun z : PS 3 => jz₁ z.1) z := (contDiff_jz₁.of_le le_top).contDiffAt
  have d2 : ContDiffAt ℝ 2 (fun z : PS 3 => jz₂ z.1) z := (contDiff_jz₂.of_le le_top).contDiffAt
  have d3 : ContDiffAt ℝ 2 (fun z : PS 3 => jz₁ (-z.2)) z :=
    (contDiff_jz₁'.of_le le_top).contDiffAt
  have d4 : ContDiffAt ℝ 2 (fun z : PS 3 => jz₂ (-z.2)) z :=
    (contDiff_jz₂'.of_le le_top).contDiffAt
  have dI : ContDiffAt ℝ 2 (fun z : PS 3 => inertia (jz₁ z.1) (jz₂ z.1)) z :=
    ((contDiff_normSq.of_le le_top).comp_contDiffAt z d1).add
      ((contDiff_normSq.of_le le_top).comp_contDiffAt z d2)
  have hI : inertia (jz₁ z.1) (jz₂ z.1) ≠ 0 := (inertia_pos _ hz).ne'
  have dS : ContDiffAt ℝ 2 (fun z : PS 3 => size (jz₁ z.1) (jz₂ z.1)) z := dI.sqrt hI
  have hS : size (jz₁ z.1) (jz₂ z.1) ≠ 0 := (size_pos _ hz).ne'
  have dR : ContDiffAt ℝ 2 (fun z : PS 3 => bigR (jz₁ z.1) (jz₂ z.1)) z := dS.mul (dS.sqrt hS)
  have dRC : ContDiffAt ℝ 2 (fun z : PS 3 => ((bigR (jz₁ z.1) (jz₂ z.1) : ℝ) : ℂ)) z :=
    (Complex.ofRealCLM.contDiff.of_le le_top).comp_contDiffAt z dR
  have dinv : ContDiffAt ℝ 2 (fun z : PS 3 => (jz₁ z.1)⁻¹) z := d1.inv hz
  have g1 : ContDiffAt ℝ 2 (fun z : PS 3 => jz₂ z.1 / jz₁ z.1) z := by
    have h := d2.mul dinv
    simpa only [← div_eq_mul_inv] using h
  have g2 : ContDiffAt ℝ 2
      (fun z : PS 3 => ((bigR (jz₁ z.1) (jz₂ z.1) : ℝ) : ℂ) * jz₁ (-z.2) / jz₁ z.1) z := by
    have h := (dRC.mul d3).mul dinv
    simpa only [← div_eq_mul_inv] using h
  have g3 : ContDiffAt ℝ 2
      (fun z : PS 3 => ((bigR (jz₁ z.1) (jz₂ z.1) : ℝ) : ℂ) * jz₂ (-z.2) / jz₁ z.1) z := by
    have h := (dRC.mul d4).mul dinv
    simpa only [← div_eq_mul_inv] using h
  have re : ∀ {g : PS 3 → ℂ}, ContDiffAt ℝ 2 g z → ContDiffAt ℝ 2 (fun z => (g z).re) z :=
    fun hg => (Complex.reCLM.contDiff.of_le le_top).comp_contDiffAt z hg
  have im : ∀ {g : PS 3 → ℂ}, ContDiffAt ℝ 2 g z → ContDiffAt ℝ 2 (fun z => (g z).im) z :=
    fun hg => (Complex.imCLM.contDiff.of_le le_top).comp_contDiffAt z hg
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact re g1
  · exact im g1
  · exact re g2
  · exact im g2
  · exact re g3
  · exact im g3

lemma isOpen_regSet : IsOpen regSet :=
  isOpen_ne_fun contDiff_jz₁.continuous continuous_const

theorem contDiffOn_redMap : ContDiffOn ℝ 2 redMap regSet :=
  fun _ hz => (contDiffAt_redMap hz).contDiffWithinAt

/-! ## Local Taylor bounds for a `C²` map -/

section Taylor

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] in
lemma norm_sub_le_of_mem_segment {x y w : E} (hw : w ∈ segment ℝ x y) : ‖w - x‖ ≤ ‖y - x‖ := by
  rw [segment_eq_image'] at hw
  obtain ⟨θ, hθ, rfl⟩ := hw
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hθ.2

/-- **Local Taylor bounds.** A `C²` map on an open set has, on a small closed ball around each
point of the set, a bounded derivative, a Lipschitz bound and a quadratic Taylor remainder. -/
theorem local_taylor {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ ρ > 0, ∃ K ≥ 0, ∃ K₂ ≥ 0, closedBall x₀ ρ ⊆ U ∧
      (∀ x ∈ closedBall x₀ ρ, DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ K) ∧
      (∀ x ∈ closedBall x₀ ρ, ∀ y ∈ closedBall x₀ ρ, ‖f y - f x‖ ≤ K * ‖y - x‖) ∧
      (∀ x ∈ closedBall x₀ ρ, ∀ y ∈ closedBall x₀ ρ,
        ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ K₂ * ‖y - x‖ ^ 2) := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hρ : 0 < ε / 2 := half_pos hε
  have hsub : closedBall x₀ (ε / 2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hε)).trans hεU
  have hS : IsCompact (closedBall x₀ (ε / 2)) := isCompact_closedBall x₀ (ε / 2)
  have hD : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hcd1 : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  have hD2 : ContinuousOn (fderiv ℝ (fderiv ℝ f)) U :=
    hcd1.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨K1, hK1⟩ := hS.exists_bound_of_continuousOn (hD.mono hsub)
  have hD2n : ContinuousOn (fun x => ‖fderiv ℝ (fderiv ℝ f) x‖) (closedBall x₀ (ε / 2)) :=
    ContinuousOn.norm (f := fderiv ℝ (fderiv ℝ f)) (hD2.mono hsub)
  obtain ⟨K2, hK2''⟩ := hS.exists_bound_of_continuousOn hD2n
  have hK2 : ∀ x ∈ closedBall x₀ (ε / 2), ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ K2 := fun x hx => by
    have := hK2'' x hx
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have hdiff : ∀ x ∈ closedBall x₀ (ε / 2), DifferentiableAt ℝ f x := fun x hx =>
    (hf.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (hsub hx))
  have hdiff2 : ∀ x ∈ closedBall x₀ (ε / 2), DifferentiableAt ℝ (fderiv ℝ f) x := fun x hx =>
    (hcd1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hsub hx))
  have hK1' : ∀ x ∈ closedBall x₀ (ε / 2), ‖fderiv ℝ f x‖ ≤ max K1 0 :=
    fun x hx => (hK1 x hx).trans (le_max_left _ _)
  have hK2' : ∀ x ∈ closedBall x₀ (ε / 2), ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ max K2 0 :=
    fun x hx => (hK2 x hx).trans (le_max_left _ _)
  refine ⟨ε / 2, hρ, max K1 0, le_max_right _ _, max K2 0, le_max_right _ _, hsub,
    fun x hx => ⟨hdiff x hx, hK1' x hx⟩, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
  · exact (convex_closedBall x₀ (ε / 2)).norm_image_sub_le_of_norm_fderiv_le hdiff hK1' hx hy
  · have hseg : segment ℝ x y ⊆ closedBall x₀ (ε / 2) :=
      (convex_closedBall x₀ (ε / 2)).segment_subset hx hy
    have hlipD : ∀ w ∈ segment ℝ x y, ‖fderiv ℝ f w - fderiv ℝ f x‖ ≤ max K2 0 * ‖y - x‖ := by
      intro w hw
      have h1 := (convex_closedBall x₀ (ε / 2)).norm_image_sub_le_of_norm_fderiv_le
        (f := fderiv ℝ f) hdiff2 hK2' hx (hseg hw)
      exact h1.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hw)
        (le_max_right _ _))
    have hder : ∀ w ∈ segment ℝ x y, HasFDerivWithinAt (fun u => f u - fderiv ℝ f x u)
        (fderiv ℝ f w - fderiv ℝ f x) (segment ℝ x y) w := fun w hw =>
      ((hdiff w (hseg hw)).hasFDerivAt.sub (fderiv ℝ f x).hasFDerivAt).hasFDerivWithinAt
    have h := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le hder hlipD
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    have e : f y - fderiv ℝ f x y - (f x - fderiv ℝ f x x) = f y - f x - fderiv ℝ f x (y - x) := by
      rw [(fderiv ℝ f x).map_sub y x]; abel
    rw [e] at h
    calc ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ max K2 0 * ‖y - x‖ * ‖y - x‖ := h
      _ = max K2 0 * ‖y - x‖ ^ 2 := by ring

end Taylor

/-! ## (B1) Regularity of the chart -/

/-- **(B1), abstract form.** Let `S` be a map from configurations to phase space, Lipschitz with
constant `C` on the ball `‖b - b₀‖ ≤ δ`, with a first-order expansion `S b' - S b - D_b (b' - b)`
of size at most `C₂ ‖b' - b‖²` (the sum of the norms of the two components) for linear maps
`D_b` with a property `Pr b D_b`, and with nonzero first Jacobi vector at `S b₀`. Then there
are `δ' > 0` and constants `K`, `M` such that `redMap ∘ S` is `K C`-Lipschitz on the ball of
radius `δ'` and has at every base point `b` of that ball the expansion along
`T_b = (fderiv redMap (S b)) ∘ D_b` with remainder `M ‖b' - b‖²`; moreover `‖T_b h‖ ≤ K ‖D_b h‖`. -/
theorem chart_regular {S : (Fin 3 → Pt) → PS 3} {b₀ : Fin 3 → Pt} {δ C C₂ : ℝ}
    {Pr : (Fin 3 → Pt) → ((Fin 3 → Pt) →ₗ[ℝ] PS 3) → Prop}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂) (hz : jz₁ (S b₀).1 ≠ 0)
    (hlip : ∀ b b', ‖b - b₀‖ ≤ δ → ‖b' - b₀‖ ≤ δ → ‖S b' - S b‖ ≤ C * ‖b' - b‖)
    (hD : ∀ b, ‖b - b₀‖ ≤ δ → ∃ D : (Fin 3 → Pt) →ₗ[ℝ] PS 3, Pr b D ∧
      ∀ b', ‖b' - b₀‖ ≤ δ →
        ‖(S b').1 - (S b).1 - (D (b' - b)).1‖ + ‖(S b').2 - (S b).2 - (D (b' - b)).2‖
          ≤ C₂ * ‖b' - b‖ ^ 2) :
    ∃ δ' > 0, δ' ≤ δ ∧ ∃ K ≥ 0, ∃ M ≥ 0,
      (∀ b b', ‖b - b₀‖ ≤ δ' → ‖b' - b₀‖ ≤ δ' →
        ‖redMap (S b') - redMap (S b)‖ ≤ K * C * ‖b' - b‖) ∧
      ∀ b, ‖b - b₀‖ ≤ δ' → ∃ D : (Fin 3 → Pt) →ₗ[ℝ] PS 3, Pr b D ∧
        (∀ b', ‖b' - b₀‖ ≤ δ' →
          ‖redMap (S b') - redMap (S b) - fderiv ℝ redMap (S b) (D (b' - b))‖
            ≤ M * ‖b' - b‖ ^ 2) ∧
        ∀ h, ‖fderiv ℝ redMap (S b) (D h)‖ ≤ K * ‖D h‖ := by
  obtain ⟨ρ, hρ, K, hK, K₂, hK₂, hsub, hd, hl, ht⟩ :=
    local_taylor isOpen_regSet contDiffOn_redMap (show S b₀ ∈ regSet from hz)
  -- the radius `δ'`
  obtain ⟨δ', hδ'd⟩ : ∃ δ', δ' = min δ (ρ / (C + 1)) := ⟨_, rfl⟩
  have hC1 : 0 < C + 1 := by linarith
  have hδ' : 0 < δ' := by rw [hδ'd]; exact lt_min hδ (div_pos hρ hC1)
  have hδ'δ : δ' ≤ δ := by rw [hδ'd]; exact min_le_left _ _
  have hδ'ρ : δ' ≤ ρ / (C + 1) := by rw [hδ'd]; exact min_le_right _ _
  have hin : ∀ b, ‖b - b₀‖ ≤ δ' → S b ∈ closedBall (S b₀) ρ := by
    intro b hb
    rw [mem_closedBall, dist_eq_norm]
    have h1 := hlip b₀ b (by rw [sub_self, norm_zero]; exact hδ.le) (hb.trans hδ'δ)
    have h2 : C * ‖b - b₀‖ ≤ (C + 1) * (ρ / (C + 1)) :=
      mul_le_mul (by linarith) (hb.trans hδ'ρ) (norm_nonneg _) hC1.le
    rw [mul_div_cancel₀ _ hC1.ne'] at h2
    linarith
  refine ⟨δ', hδ', hδ'δ, K, hK, K₂ * C ^ 2 + K * C₂, by positivity, fun b b' hb hb' => ?_,
    fun b hb => ?_⟩
  · have h1 := hl (S b) (hin b hb) (S b') (hin b' hb')
    have h2 := hlip b b' (hb.trans hδ'δ) (hb'.trans hδ'δ)
    calc ‖redMap (S b') - redMap (S b)‖ ≤ K * ‖S b' - S b‖ := h1
      _ ≤ K * (C * ‖b' - b‖) := mul_le_mul_of_nonneg_left h2 hK
      _ = K * C * ‖b' - b‖ := by ring
  · obtain ⟨D, hPr, hDb⟩ := hD b (hb.trans hδ'δ)
    obtain ⟨-, hdK⟩ := hd (S b) (hin b hb)
    refine ⟨D, hPr, fun b' hb' => ?_, fun h => ?_⟩
    · have hT := ht (S b) (hin b hb) (S b') (hin b' hb')
      have hL := hlip b b' (hb.trans hδ'δ) (hb'.trans hδ'δ)
      have hE := hDb b' (hb'.trans hδ'δ)
      -- the error of the linear map in phase space
      obtain ⟨err, herr⟩ : ∃ err : PS 3, err = S b' - S b - D (b' - b) := ⟨_, rfl⟩
      have herrn : ‖err‖ ≤ C₂ * ‖b' - b‖ ^ 2 := by
        rw [herr, Prod.norm_def]
        refine max_le ?_ ?_
        · show ‖(S b').1 - (S b).1 - (D (b' - b)).1‖ ≤ _
          linarith [norm_nonneg ((S b').2 - (S b).2 - (D (b' - b)).2)]
        · show ‖(S b').2 - (S b).2 - (D (b' - b)).2‖ ≤ _
          linarith [norm_nonneg ((S b').1 - (S b).1 - (D (b' - b)).1)]
      have hsplit : redMap (S b') - redMap (S b) - fderiv ℝ redMap (S b) (D (b' - b))
          = (redMap (S b') - redMap (S b) - fderiv ℝ redMap (S b) (S b' - S b))
            + fderiv ℝ redMap (S b) err := by
        rw [herr, (fderiv ℝ redMap (S b)).map_sub (S b' - S b) (D (b' - b))]; abel
      rw [hsplit]
      have h3 : ‖fderiv ℝ redMap (S b) err‖ ≤ K * (C₂ * ‖b' - b‖ ^ 2) :=
        ((fderiv ℝ redMap (S b)).le_opNorm err).trans (mul_le_mul hdK herrn (norm_nonneg _) hK)
      have h4 : K₂ * ‖S b' - S b‖ ^ 2 ≤ K₂ * (C * ‖b' - b‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hL 2) hK₂
      calc _ ≤ ‖redMap (S b') - redMap (S b) - fderiv ℝ redMap (S b) (S b' - S b)‖
            + ‖fderiv ℝ redMap (S b) err‖ := norm_add_le _ _
        _ ≤ K₂ * (C * ‖b' - b‖) ^ 2 + K * (C₂ * ‖b' - b‖ ^ 2) := add_le_add (hT.trans h4) h3
        _ = (K₂ * C ^ 2 + K * C₂) * ‖b' - b‖ ^ 2 := by ring
    · exact ((fderiv ℝ redMap (S b)).le_opNorm (D h)).trans
        (mul_le_mul_of_nonneg_right hdK (norm_nonneg _))

/-! ## The beam family -/

/-- The conclusions of `exists_beam_family` (three unit masses, `G = 1`) that the chart uses,
stated literally: item 1 (the base member), item 2 (the members), item 3 (Lipschitz
dependence), item 6 (Jacobi fields along the members) and item 7 (the linear maps `D`).
In `exists_beam_family` the separation constant `κ'` is `κ / 2` and `Vb` is
`2 * forceConst 1 (κ / 2) (fun _ => 1) / R`. -/
def FamData (Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt) (q p : ℝ → Fin 3 → Pt) (a b₀ : Fin 3 → Pt)
    (Θ r κ' R Vb δ C C₂ : ℝ) : Prop :=
  (∀ t, t ≤ Θ → Qf b₀ t = q t ∧ Pf b₀ t = p t) ∧
  (∀ b, ‖b - b₀‖ ≤ δ →
    Qf b 0 = b ∧
    (∀ t, t ≤ Θ → HasDerivAt (Qf b) (Pf b t) t ∧
      HasDerivAt (Pf b) (accel 1 (fun _ => 1) (Qf b t)) t) ∧
    Tendsto (Pf b) atBot (𝓝 a) ∧
    (∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ' * (R + |t|) ≤ ‖Qf b t j - Qf b t i‖) ∧
    (∀ t, t ≤ 0 → ‖Pf b t - a‖ ≤ Vb) ∧
    (∀ t ∈ Icc 0 Θ, ∀ i j, i ≠ j → r ≤ ‖Qf b t j - Qf b t i‖) ∧
    (∀ t ∈ Icc 0 Θ, ‖Qf b t - q t‖ ≤ C * ‖b - b₀‖ ∧ ‖Pf b t - p t‖ ≤ C * ‖b - b₀‖)) ∧
  (∀ b b', ‖b - b₀‖ ≤ δ → ‖b' - b₀‖ ≤ δ → ∀ t ∈ Icc 0 Θ,
    ‖Qf b' t - Qf b t‖ + ‖Pf b' t - Pf b t‖ ≤ C * ‖b' - b‖) ∧
  (∀ b, ‖b - b₀‖ ≤ δ → ∀ h : Fin 3 → Pt, ∃ Y Y' : ℝ → Fin 3 → Pt,
    (∀ t, t ≤ Θ → HasDerivAt Y (Y' t) t ∧
      HasDerivAt Y' (accelD 1 (fun _ => 1) (Qf b t) (Y t)) t) ∧
    Y 0 = h ∧ Tendsto Y' atBot (𝓝 0)) ∧
  (∀ b, ‖b - b₀‖ ≤ δ → ∃ D : (Fin 3 → Pt) →ₗ[ℝ] PS 3,
    (∀ Y Y' : ℝ → Fin 3 → Pt,
      (∀ t, t ≤ Θ → HasDerivAt Y (Y' t) t ∧
        HasDerivAt Y' (accelD 1 (fun _ => 1) (Qf b t) (Y t)) t) →
      Tendsto Y' atBot (𝓝 0) → ((Y Θ, Y' Θ) : PS 3) = D (Y 0)) ∧
    ∀ b', ‖b' - b₀‖ ≤ δ →
      ‖Qf b' Θ - Qf b Θ - (D (b' - b)).1‖ + ‖Pf b' Θ - Pf b Θ - (D (b' - b)).2‖
        ≤ C₂ * ‖b' - b‖ ^ 2)

/-- The chart: the reduced vector of the time reversed member `b` at time `Θ`. -/
def chart (Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt) (Θ : ℝ) (b : Fin 3 → Pt) : Fin 6 → ℝ :=
  (revState (Qf b) (Pf b) Θ).toVec

/-- The property of the linear map `D` along the member `b` in item 7. -/
def IsJacobiMap (Qf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt) (Θ : ℝ) (b : Fin 3 → Pt)
    (D : (Fin 3 → Pt) →ₗ[ℝ] PS 3) : Prop :=
  ∀ Y Y' : ℝ → Fin 3 → Pt,
    (∀ t, t ≤ Θ → HasDerivAt Y (Y' t) t ∧
      HasDerivAt Y' (accelD 1 (fun _ => 1) (Qf b t) (Y t)) t) →
    Tendsto Y' atBot (𝓝 0) → ((Y Θ, Y' Θ) : PS 3) = D (Y 0)

lemma jz₁_ne_zero {x : Fin 3 → Pt} {r : ℝ} (hr : 0 < r) (h : r ≤ ‖x 2 - x 0‖) : jz₁ x ≠ 0 := by
  intro h0
  have h1 : toC (x 2 - x 0) = 0 := by
    unfold jz₁ at h0
    rw [map_sub]
    rcases mul_eq_zero.mp h0 with h2 | h2
    · exact absurd (Complex.ofReal_eq_zero.mp h2) b0_pos.ne'
    · exact h2
  have h2 : x 2 - x 0 = 0 := toC_injective (by rw [h1, map_zero])
  rw [h2, norm_zero] at h
  linarith

/-- **(B1) Regularity of the chart.** For a beam family (`FamData`) there are `δ' > 0` and
constants `K`, `M` such that the chart is `K C`-Lipschitz on the ball `‖b - b₀‖ ≤ δ'`, and at
every base point `b` of that ball it has the first-order expansion along
`T_b = (fderiv redMap (Qf b Θ, Pf b Θ)) ∘ D_b`, with `D_b` the linear map of item 7, with
remainder `M ‖b' - b‖²`. -/
theorem beam_chart_regular {Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt} {q p : ℝ → Fin 3 → Pt}
    {a b₀ : Fin 3 → Pt} {Θ r κ' R Vb δ C C₂ : ℝ} (hΘ : 0 ≤ Θ) (hr : 0 < r) (hδ : 0 < δ)
    (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂) (hF : FamData Qf Pf q p a b₀ Θ r κ' R Vb δ C C₂) :
    ∃ δ' > 0, δ' ≤ δ ∧ ∃ K ≥ 0, ∃ M ≥ 0,
      (∀ b b', ‖b - b₀‖ ≤ δ' → ‖b' - b₀‖ ≤ δ' →
        ‖chart Qf Pf Θ b' - chart Qf Pf Θ b‖ ≤ K * C * ‖b' - b‖) ∧
      ∀ b, ‖b - b₀‖ ≤ δ' → ∃ D : (Fin 3 → Pt) →ₗ[ℝ] PS 3, IsJacobiMap Qf Θ b D ∧
        (∀ b', ‖b' - b₀‖ ≤ δ' →
          ‖chart Qf Pf Θ b' - chart Qf Pf Θ b
            - fderiv ℝ redMap ((Qf b Θ, Pf b Θ) : PS 3) (D (b' - b))‖ ≤ M * ‖b' - b‖ ^ 2) ∧
        ∀ h, ‖fderiv ℝ redMap ((Qf b Θ, Pf b Θ) : PS 3) (D h)‖ ≤ K * ‖D h‖ := by
  obtain ⟨-, hmem, hlip, -, hD⟩ := hF
  have hb₀ : ‖b₀ - b₀‖ ≤ δ := by rw [sub_self, norm_zero]; exact hδ.le
  have hz : jz₁ (Qf b₀ Θ) ≠ 0 :=
    jz₁_ne_zero hr ((hmem b₀ hb₀).2.2.2.2.2.1 Θ ⟨hΘ, le_rfl⟩ 0 2 (by decide))
  have hΘI : Θ ∈ Icc 0 Θ := ⟨hΘ, le_rfl⟩
  exact chart_regular (S := fun b => ((Qf b Θ, Pf b Θ) : PS 3)) (Pr := IsJacobiMap Qf Θ)
    hδ hC hC₂ hz
    (fun b b' hb hb' => by
      have h := hlip b b' hb hb' Θ hΘI
      show ‖((Qf b' Θ - Qf b Θ, Pf b' Θ - Pf b Θ) : PS 3)‖ ≤ _
      rw [Prod.norm_def]
      exact max_le (by linarith [norm_nonneg (Pf b' Θ - Pf b Θ)])
        (by linarith [norm_nonneg (Qf b' Θ - Qf b Θ)]))
    hD

/-! ## (B5) Continuity in the three parameters -/

/-- **(B5) Continuity.** On a box of parameters `(ξ, x, y)` whose configurations
`b₀ + ξ • d + (x • nx + y • ny)` stay in the ball of radius `δ'` of (B1), the chart and its
unstable coordinates at `E⁺` are continuous. -/
theorem chart_continuousOn {f : (Fin 3 → Pt) → Fin 6 → ℝ} {b₀ d nx ny : Fin 3 → Pt}
    {δ' A η : ℝ}
    (hlip : ∀ b b', ‖b - b₀‖ ≤ δ' → ‖b' - b₀‖ ≤ δ' → ‖f b' - f b‖ ≤ A * ‖b' - b‖)
    (hη : η * (‖d‖ + ‖nx‖ + ‖ny‖) ≤ δ') :
    ContinuousOn (fun w : ℝ × ℝ × ℝ => f (b₀ + w.1 • d + (w.2.1 • nx + w.2.2 • ny)))
        {w | |w.1| ≤ η ∧ |w.2.1| ≤ η ∧ |w.2.2| ≤ η} ∧
      ContinuousOn
        (fun w : ℝ × ℝ × ℝ => (frame (f (b₀ + w.1 • d + (w.2.1 • nx + w.2.2 • ny))
          - Eplus.toVec)).1)
        {w | |w.1| ≤ η ∧ |w.2.1| ≤ η ∧ |w.2.2| ≤ η} := by
  have hf : ContinuousOn f {b | ‖b - b₀‖ ≤ δ'} := by
    have hL : LipschitzOnWith (Real.toNNReal A) f {b | ‖b - b₀‖ ≤ δ'} :=
      LipschitzOnWith.of_dist_le' fun x hx y hy => by
        rw [dist_eq_norm, dist_eq_norm]
        exact hlip y x hy hx
    exact hL.continuousOn
  have hg : Continuous fun w : ℝ × ℝ × ℝ => b₀ + w.1 • d + (w.2.1 • nx + w.2.2 • ny) := by
    fun_prop
  have hmaps : MapsTo (fun w : ℝ × ℝ × ℝ => b₀ + w.1 • d + (w.2.1 • nx + w.2.2 • ny))
      {w | |w.1| ≤ η ∧ |w.2.1| ≤ η ∧ |w.2.2| ≤ η} {b | ‖b - b₀‖ ≤ δ'} := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := hw
    show ‖b₀ + w.1 • d + (w.2.1 • nx + w.2.2 • ny) - b₀‖ ≤ δ'
    have e : b₀ + w.1 • d + (w.2.1 • nx + w.2.2 • ny) - b₀ = w.1 • d + (w.2.1 • nx + w.2.2 • ny) :=
      by abel
    rw [e]
    calc ‖w.1 • d + (w.2.1 • nx + w.2.2 • ny)‖
        ≤ ‖w.1 • d‖ + (‖w.2.1 • nx‖ + ‖w.2.2 • ny‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ = |w.1| * ‖d‖ + (|w.2.1| * ‖nx‖ + |w.2.2| * ‖ny‖) := by
          rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            Real.norm_eq_abs]
      _ ≤ η * ‖d‖ + (η * ‖nx‖ + η * ‖ny‖) := by gcongr
      _ = η * (‖d‖ + ‖nx‖ + ‖ny‖) := by ring
      _ ≤ δ' := hη
  have h1 := hf.comp hg.continuousOn hmaps
  refine ⟨h1, ?_⟩
  have hfr : Continuous fun v : Fin 6 → ℝ => (frame (v - Eplus.toVec)).1 :=
    continuous_fst.comp (frame.continuous.comp (continuous_id.sub continuous_const))
  exact hfr.comp_continuousOn h1

/-! ## (B2) The longitudinal sign on the chart -/

/-- The last stable coordinate of `w` relative to the graph `Φ`, in the adapted frame at `E⁺`. -/
def sgn (Φ : E2 → E4) (w : Fin 6 → ℝ) : ℝ :=
  ((frame (w - Eplus.toVec)).2 - Φ (frame (w - Eplus.toVec)).1) 3

lemma sgn_lip {Φ : E2 → E4} {L : ℝ} (hL : 0 ≤ L) (hΦ : ∀ u v, ‖Φ u - Φ v‖ ≤ L * ‖u - v‖)
    (w w' : Fin 6 → ℝ) :
    |sgn Φ w - sgn Φ w'| ≤ (1 + L) * ‖(frame : (Fin 6 → ℝ) →L[ℝ] E2 × E4)‖ * ‖w - w'‖ := by
  have hfr : frame (w - Eplus.toVec) - frame (w' - Eplus.toVec) = frame (w - w') := by
    rw [← map_sub]; congr 1; abel
  have hn : ‖frame (w - w')‖ ≤ ‖(frame : (Fin 6 → ℝ) →L[ℝ] E2 × E4)‖ * ‖w - w'‖ :=
    (frame : (Fin 6 → ℝ) →L[ℝ] E2 × E4).le_opNorm (w - w')
  have h1 : ‖(frame (w - Eplus.toVec)).2 - (frame (w' - Eplus.toVec)).2‖ ≤ ‖frame (w - w')‖ := by
    rw [← Prod.snd_sub, hfr]; exact norm_snd_le _
  have h2 : ‖(frame (w - Eplus.toVec)).1 - (frame (w' - Eplus.toVec)).1‖ ≤ ‖frame (w - w')‖ := by
    rw [← Prod.fst_sub, hfr]; exact norm_fst_le _
  have h3 := hΦ (frame (w - Eplus.toVec)).1 (frame (w' - Eplus.toVec)).1
  have e : sgn Φ w - sgn Φ w' = (((frame (w - Eplus.toVec)).2 - (frame (w' - Eplus.toVec)).2)
      - (Φ (frame (w - Eplus.toVec)).1 - Φ (frame (w' - Eplus.toVec)).1)) 3 := by
    unfold sgn
    simp only [PiLp.sub_apply]
    ring
  rw [e]
  refine (CollinearSign.abs_three_le_norm _).trans ?_
  refine (norm_sub_le _ _).trans ?_
  have h4 : L * ‖(frame (w - Eplus.toVec)).1 - (frame (w' - Eplus.toVec)).1‖
      ≤ L * ‖frame (w - w')‖ := mul_le_mul_of_nonneg_left h2 hL
  nlinarith [norm_nonneg (frame (w - w'))]

lemma norm_two_dir_le {nx ny : Fin 3 → Pt} {x y x₁ : ℝ} (hx : |x| ≤ x₁) (hy : |y| ≤ x₁) :
    ‖x • nx + y • ny‖ ≤ x₁ * (‖nx‖ + ‖ny‖) := by
  calc ‖x • nx + y • ny‖ ≤ ‖x • nx‖ + ‖y • ny‖ := norm_add_le _ _
    _ = |x| * ‖nx‖ + |y| * ‖ny‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ x₁ * ‖nx‖ + x₁ * ‖ny‖ := by gcongr
    _ = x₁ * (‖nx‖ + ‖ny‖) := by ring

/-- **(B2) The longitudinal sign on the chart.** In the situation of
`LongitudinalSign.sign_of_offset_family` (with all members of the ball near `E⁺` and a global
`L`-Lipschitz graph `Φ` through the reduced state of the base member), there is `ξ₁ > 0` such
that for every `0 < ξ₀ ≤ ξ₁` there are `c₀ > 0`, `x₁ > 0` with
`sgn Φ (𝔅 (ξ₀, x, y)) ≥ c₀` and `sgn Φ (𝔅 (-ξ₀, x, y)) ≤ -c₀` for `|x|, |y| ≤ x₁`, where
`𝔅 (ξ, x, y)` is the chart at `b₀ + ξ • d + (x • nx + y • ny)` and `sgn Φ w` is the last stable
coordinate `((frame (w - E⁺)).2 - Φ (frame (w - E⁺)).1) 3`. -/
theorem chart_sign {Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt} {q p : ℝ → Fin 3 → Pt}
    {a : Fin 3 → Pt} {e : Pt} {α β : Fin 3 → ℝ} {Θ r κ' R Vb δ C C₂ L : ℝ} {Φ : E2 → E4}
    (he : ‖e‖ = 1) (hΘ : 0 ≤ Θ) (hr : 0 < r) (hκ : 0 < κ') (hR : 1 ≤ R)
    (hLR : 4 * lipK 1 κ' (fun _ : Fin 3 => (1 : ℝ)) ≤ R)
    (hθ : 2 * lipK 1 κ' (fun _ : Fin 3 => (1 : ℝ)) / R < 3 / 2)
    (ha : ∀ i, a i = α i • e) (hα : α 0 + α 1 + α 2 = 0) (hβ : β 0 + β 1 + β 2 = 0)
    (hβ₀ : β 0 < β 1) (hβ₁ : β 1 < β 2)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂)
    (hF : FamData Qf Pf q p a (fun i => β i • e) Θ r κ' R Vb δ C C₂)
    (hcone : ∀ b, ‖b - (fun i => β i • e)‖ ≤ δ →
      ‖chart Qf Pf Θ b - Eplus.toVec‖ ≤ CollinearSign.coneRadius)
    (hL : 0 ≤ L) (hLK : L * (2 * CollinearSign.coneK) < 1)
    (hΦ : ∀ u v, ‖Φ u - Φ v‖ ≤ L * ‖u - v‖)
    (hgraph : (frame (chart Qf Pf Θ (fun i => β i • e) - Eplus.toVec)).2
      = Φ (frame (chart Qf Pf Θ (fun i => β i • e) - Eplus.toVec)).1)
    (nx ny : Fin 3 → Pt) :
    ∃ ξ₁ : ℝ, 0 < ξ₁ ∧ ∀ ξ₀ : ℝ, 0 < ξ₀ → ξ₀ ≤ ξ₁ → ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ x₁ : ℝ, 0 < x₁ ∧
      ∀ x y : ℝ, |x| ≤ x₁ → |y| ≤ x₁ →
      c₀ ≤ sgn Φ (chart Qf Pf Θ
        ((fun i => β i • e) + ξ₀ • (fun i => LongitudinalSign.cvec i • e) + (x • nx + y • ny))) ∧
      sgn Φ (chart Qf Pf Θ
        ((fun i => β i • e) + (-ξ₀) • (fun i => LongitudinalSign.cvec i • e) + (x • nx + y • ny))) ≤ -c₀ := by
  obtain ⟨δ', hδ', hδ'δ, K, hK, M, -, hlipc, -⟩ := beam_chart_regular hΘ hr hδ hC hC₂ hF
  obtain ⟨b₀, hb₀d⟩ : ∃ b₀ : Fin 3 → Pt, b₀ = fun i => β i • e := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d : Fin 3 → Pt, d = fun i => LongitudinalSign.cvec i • e := ⟨_, rfl⟩
  rw [← hb₀d, ← hdd]
  rw [← hb₀d] at hF hcone hgraph hlipc
  obtain ⟨Λ, hΛd⟩ : ∃ Λ, Λ = (1 + L) * ‖(frame : (Fin 6 → ℝ) →L[ℝ] E2 × E4)‖ * (K * C) :=
    ⟨_, rfl⟩
  have hΛ : 0 ≤ Λ := by rw [hΛd]; positivity
  -- the estimate between two members of the small ball
  have hdiff : ∀ b b', ‖b - b₀‖ ≤ δ' → ‖b' - b₀‖ ≤ δ' →
      |sgn Φ (chart Qf Pf Θ b') - sgn Φ (chart Qf Pf Θ b)| ≤ Λ * ‖b' - b‖ := by
    intro b b' hb hb'
    have h1 := sgn_lip hL hΦ (chart Qf Pf Θ b') (chart Qf Pf Θ b)
    have h2 := hlipc b b' hb hb'
    have h3 : 0 ≤ (1 + L) * ‖(frame : (Fin 6 → ℝ) →L[ℝ] E2 × E4)‖ := by positivity
    calc _ ≤ (1 + L) * ‖(frame : (Fin 6 → ℝ) →L[ℝ] E2 × E4)‖
          * ‖chart Qf Pf Θ b' - chart Qf Pf Θ b‖ := h1
      _ ≤ (1 + L) * ‖(frame : (Fin 6 → ℝ) →L[ℝ] E2 × E4)‖ * (K * C * ‖b' - b‖) :=
          mul_le_mul_of_nonneg_left h2 h3
      _ = Λ * ‖b' - b‖ := by rw [hΛd]; ring
  have hg0 : 0 < β 1 - β 0 := by linarith
  have hg1 : 0 < β 2 - β 1 := by linarith
  refine ⟨min (δ' / 8) (min ((β 1 - β 0) / 6) ((β 2 - β 1) / 6)),
    lt_min (by positivity) (lt_min (by positivity) (by positivity)), fun ξ₀ hξ₀ hξ₁ => ?_⟩
  have hξa : ξ₀ ≤ δ' / 8 := hξ₁.trans (min_le_left _ _)
  have hξb : ξ₀ ≤ (β 1 - β 0) / 6 := hξ₁.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hξc : ξ₀ ≤ (β 2 - β 1) / 6 := hξ₁.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the two collinear members
  have hsign : ∀ ξ : ℝ, |ξ| = ξ₀ →
      (0 < ξ → 0 < sgn Φ (chart Qf Pf Θ (b₀ + ξ • d))) ∧
      (ξ < 0 → sgn Φ (chart Qf Pf Θ (b₀ + ξ • d)) < 0) := by
    intro ξ hξ
    have hb : ‖b₀ + ξ • d - b₀‖ ≤ δ := by
      rw [add_sub_cancel_left, hdd]
      refine (norm_offset_le he ξ).trans ?_
      linarith
    have hb₀ : ‖b₀ - b₀‖ ≤ δ := by rw [sub_self, norm_zero]; exact hδ.le
    have h := sign_of_offset_family (Qf := Qf) (Pf := Pf) (q := q) (p := p) (a := a) (e := e)
      (α := α) (β := β) (Θ := Θ) (r := r) (κ' := κ') (R := R) (Vb := Vb) (ξ := ξ) (L := L)
      (δ := δ) (C := C) (Φ := Φ) he hΘ hr hκ hR hLR hθ ha hα hβ
      (by rw [hξ]; linarith) (by rw [hξ]; linarith) (by rw [hξ]; linarith)
      (by rw [← hb₀d]; exact hF.2.1)
      (by rw [← hb₀d]; exact hcone b₀ hb₀)
      (by rw [← hb₀d, ← hdd]; exact hcone _ hb)
      hL hLK (hΦ _ _) (by rw [← hb₀d]; exact hgraph)
    rw [← hb₀d, ← hdd] at h
    exact h
  have hsp := (hsign ξ₀ (abs_of_pos hξ₀)).1 hξ₀
  have hsm := (hsign (-ξ₀) (by rw [abs_neg, abs_of_pos hξ₀])).2 (by linarith)
  obtain ⟨c₀, hc₀d⟩ : ∃ c₀, c₀ = min (sgn Φ (chart Qf Pf Θ (b₀ + ξ₀ • d)))
      (-sgn Φ (chart Qf Pf Θ (b₀ + (-ξ₀) • d))) / 2 := ⟨_, rfl⟩
  have hc₀ : 0 < c₀ := by rw [hc₀d]; exact half_pos (lt_min hsp (by linarith))
  have hc₀p : 2 * c₀ ≤ sgn Φ (chart Qf Pf Θ (b₀ + ξ₀ • d)) := by
    rw [hc₀d]; linarith [min_le_left (sgn Φ (chart Qf Pf Θ (b₀ + ξ₀ • d)))
      (-sgn Φ (chart Qf Pf Θ (b₀ + (-ξ₀) • d)))]
  have hc₀m : 2 * c₀ ≤ -sgn Φ (chart Qf Pf Θ (b₀ + (-ξ₀) • d)) := by
    rw [hc₀d]; linarith [min_le_right (sgn Φ (chart Qf Pf Θ (b₀ + ξ₀ • d)))
      (-sgn Φ (chart Qf Pf Θ (b₀ + (-ξ₀) • d)))]
  obtain ⟨N, hNd⟩ : ∃ N, N = ‖nx‖ + ‖ny‖ + 1 := ⟨_, rfl⟩
  have hN : 0 < N := by rw [hNd]; positivity
  have hN' : ‖nx‖ + ‖ny‖ ≤ N := by rw [hNd]; linarith
  refine ⟨c₀, hc₀, min (δ' / (2 * N)) (c₀ / ((Λ + 1) * N)),
    lt_min (by positivity) (by positivity), fun x y hx hy => ?_⟩
  have hh := norm_two_dir_le (nx := nx) (ny := ny) hx hy
  have hx₁ : min (δ' / (2 * N)) (c₀ / ((Λ + 1) * N)) * (‖nx‖ + ‖ny‖)
      ≤ min (δ' / (2 * N)) (c₀ / ((Λ + 1) * N)) * N :=
    mul_le_mul_of_nonneg_left hN' (le_min (by positivity) (by positivity))
  have hA : min (δ' / (2 * N)) (c₀ / ((Λ + 1) * N)) * N ≤ δ' / 2 := by
    calc min (δ' / (2 * N)) (c₀ / ((Λ + 1) * N)) * N ≤ δ' / (2 * N) * N :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hN.le
      _ = δ' / 2 := by field_simp; try ring
  have hB : min (δ' / (2 * N)) (c₀ / ((Λ + 1) * N)) * N ≤ c₀ / (Λ + 1) := by
    calc min (δ' / (2 * N)) (c₀ / ((Λ + 1) * N)) * N ≤ c₀ / ((Λ + 1) * N) * N :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hN.le
      _ = c₀ / (Λ + 1) := by field_simp; try ring
  have hΛc : Λ * (c₀ / (Λ + 1)) ≤ c₀ := by
    have h1 : Λ * c₀ ≤ c₀ * (Λ + 1) := by
      have e : c₀ * (Λ + 1) - Λ * c₀ = c₀ := by ring
      linarith
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    exact h1
  have key : ∀ ξ : ℝ, |ξ| = ξ₀ →
      |sgn Φ (chart Qf Pf Θ (b₀ + ξ • d + (x • nx + y • ny)))
        - sgn Φ (chart Qf Pf Θ (b₀ + ξ • d))| ≤ c₀ := by
    intro ξ hξ
    have hd2 : ‖ξ • d‖ ≤ δ' / 4 := by
      rw [hdd]
      refine (norm_offset_le he ξ).trans ?_
      rw [hξ]; linarith
    have hb : ‖b₀ + ξ • d - b₀‖ ≤ δ' := by
      rw [add_sub_cancel_left]; linarith
    have hb' : ‖b₀ + ξ • d + (x • nx + y • ny) - b₀‖ ≤ δ' := by
      have e1 : b₀ + ξ • d + (x • nx + y • ny) - b₀ = ξ • d + (x • nx + y • ny) := by abel
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      linarith
    have h1 := hdiff _ _ hb hb'
    have e2 : b₀ + ξ • d + (x • nx + y • ny) - (b₀ + ξ • d) = x • nx + y • ny := by abel
    rw [e2] at h1
    have h2 : Λ * ‖x • nx + y • ny‖ ≤ Λ * (c₀ / (Λ + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hΛ
    linarith
  have k1 := key ξ₀ (abs_of_pos hξ₀)
  have k2 := key (-ξ₀) (by rw [abs_neg, abs_of_pos hξ₀])
  rw [abs_le] at k1 k2
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

/-! ## (B3) Bending -/

/-- The bending pair of a reduced vector, `bendP (State.ofVec w)`, as a linear map. -/
def bzLin : (Fin 6 → ℝ) →ₗ[ℝ] ℂ where
  toFun w := EulerBendingNative.bendP (State.ofVec w)
  map_add' u v := by
    simp only [EulerBendingNative.bendP_eq, EulerBendingError.frame, State.ofVec, Pi.add_apply]
    apply Complex.ext
    · simp
    · simp only [Complex.add_im]; ring
  map_smul' c u := by
    simp only [EulerBendingNative.bendP_eq, EulerBendingError.frame, State.ofVec, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    apply Complex.ext
    · simp
    · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

/-- The bending pair as a continuous linear map. -/
def bzL : (Fin 6 → ℝ) →L[ℝ] ℂ := LinearMap.toContinuousLinearMap bzLin

lemma bzL_apply (w : Fin 6 → ℝ) : bzL w = EulerBendingNative.bendP (State.ofVec w) := rfl

lemma bzL_eq (w : Fin 6 → ℝ) : bzL w = EulerBendingError.frame (w 1) (-(w 5)) := rfl

lemma toC_smul_of_one {e : Pt} (he : toC e = 1) (c : ℝ) : toC (c • e) = (c : ℂ) := by
  rw [map_smul, he, Complex.real_smul, mul_one]

/-- A collinear phase point (positions and velocities on the first axis) has reduced
coordinates `y = 0` and `d = 0`. -/
lemma redMap_collinear {e : Pt} (he : toC e = 1) (x v : Fin 3 → ℝ) :
    redMap (((fun k => x k • e), fun k => v k • e) : PS 3) 1 = 0 ∧
    redMap (((fun k => x k • e), fun k => v k • e) : PS 3) 5 = 0 ∧
    redMap (((fun k => x k • e), fun k => v k • e) : PS 3) 3 = 0 := by
  have z1 : jz₁ (fun k => x k • e) = ((b0 * (x 2 - x 0) : ℝ) : ℂ) := by
    unfold jz₁
    rw [toC_smul_of_one he, toC_smul_of_one he]
    push_cast; ring
  have z2 : jz₂ (fun k => x k • e) = ((a0 * x 1 : ℝ) : ℂ) := by
    unfold jz₂
    rw [toC_smul_of_one he]
    push_cast; ring
  have z4 : jz₂ (-fun k => v k • e) = ((a0 * -v 1 : ℝ) : ℂ) := by
    unfold jz₂
    rw [Pi.neg_apply, map_neg, toC_smul_of_one he]
    push_cast; ring
  have z3 : jz₁ (-fun k => v k • e) = ((b0 * (-v 2 - -v 0) : ℝ) : ℂ) := by
    unfold jz₁
    rw [Pi.neg_apply, Pi.neg_apply, map_neg, map_neg, toC_smul_of_one he, toC_smul_of_one he]
    push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · show (jz₂ (fun k => x k • e) / jz₁ (fun k => x k • e)).im = 0
    rw [z1, z2, ← Complex.ofReal_div, Complex.ofReal_im]
  · show (((bigR (jz₁ (fun k => x k • e)) (jz₂ (fun k => x k • e)) : ℝ) : ℂ)
      * jz₂ (-fun k => v k • e) / jz₁ (fun k => x k • e)).im = 0
    rw [z4, z1, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_im]
  · show (((bigR (jz₁ (fun k => x k • e)) (jz₂ (fun k => x k • e)) : ℝ) : ℂ)
      * jz₁ (-fun k => v k • e) / jz₁ (fun k => x k • e)).im = 0
    rw [z3, z1, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_im]

/-- **The linear parts at two base points differ by `O(distance)`.** If a map `B` has at every
base point `b` of a ball the first-order expansion along `Tf b` with remainder `M ‖b' - b‖²`,
then for base points in the ball of a quarter of the radius,
`‖Tf b₂ h - Tf b₁ h‖ ≤ 6 M ‖b₂ - b₁‖ ‖h‖`. -/
lemma lin_diff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {B : (Fin 3 → Pt) → F}
    {Tf : (Fin 3 → Pt) → (Fin 3 → Pt) →ₗ[ℝ] F} {b₀ : Fin 3 → Pt} {δ' M : ℝ}
    (hM : 0 ≤ M)
    (hT : ∀ b b', ‖b - b₀‖ ≤ δ' → ‖b' - b₀‖ ≤ δ' →
      ‖B b' - B b - Tf b (b' - b)‖ ≤ M * ‖b' - b‖ ^ 2)
    {b₁ b₂ : Fin 3 → Pt} (h₁ : ‖b₁ - b₀‖ ≤ δ' / 4) (h₂ : ‖b₂ - b₀‖ ≤ δ' / 4)
    (h : Fin 3 → Pt) :
    ‖Tf b₂ h - Tf b₁ h‖ ≤ 6 * M * ‖b₂ - b₁‖ * ‖h‖ := by
  by_cases hb : b₁ = b₂
  · subst hb
    rw [sub_self, norm_zero]
    positivity
  by_cases hh : h = 0
  · subst hh
    simp
  have hε : 0 < ‖b₂ - b₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hb))
  have ha : 0 < ‖h‖ := norm_pos_iff.mpr hh
  obtain ⟨ε, hεd⟩ : ∃ ε, ε = ‖b₂ - b₁‖ := ⟨_, rfl⟩
  rw [← hεd] at hε ⊢
  obtain ⟨t, htd⟩ : ∃ t, t = ε / ‖h‖ := ⟨_, rfl⟩
  have ht : 0 < t := by rw [htd]; positivity
  obtain ⟨k, hkd⟩ : ∃ k, k = t • h := ⟨_, rfl⟩
  have hk : ‖k‖ = ε := by
    rw [hkd, norm_smul, Real.norm_of_nonneg ht.le, htd, div_mul_cancel₀ _ ha.ne']
  have hδ0 : 0 ≤ δ' := by linarith [norm_nonneg (b₁ - b₀)]
  have hεδ : ε ≤ δ' / 2 := by
    have e1 : b₂ - b₁ = (b₂ - b₀) - (b₁ - b₀) := by abel
    rw [hεd, e1]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hb1 : ‖b₁ - b₀‖ ≤ δ' := by linarith
  have hb2 : ‖b₂ - b₀‖ ≤ δ' := by linarith
  have hb3 : ‖b₂ + k - b₀‖ ≤ δ' := by
    have e1 : b₂ + k - b₀ = (b₂ - b₀) + k := by abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    linarith
  have E1 := hT b₂ (b₂ + k) hb2 hb3
  have E2 := hT b₁ (b₂ + k) hb1 hb3
  have E3 := hT b₁ b₂ hb1 hb2
  have k1 : b₂ + k - b₂ = k := by abel
  have k2 : ‖b₂ + k - b₁‖ ≤ 2 * ε := by
    have e1 : b₂ + k - b₁ = (b₂ - b₁) + k := by abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [hk, ← hεd]; linarith
  rw [k1, hk] at E1
  rw [← hεd] at E3
  have E2' : ‖B (b₂ + k) - B b₁ - Tf b₁ (b₂ + k - b₁)‖ ≤ M * (2 * ε) ^ 2 :=
    E2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) k2 2) hM)
  have hid : Tf b₂ k - Tf b₁ k
      = (B (b₂ + k) - B b₁ - Tf b₁ (b₂ + k - b₁)) - (B b₂ - B b₁ - Tf b₁ (b₂ - b₁))
        - (B (b₂ + k) - B b₂ - Tf b₂ k) := by
    rw [show b₂ + k - b₁ = (b₂ - b₁) + k by abel, map_add]
    abel
  have hT6 : ‖Tf b₂ k - Tf b₁ k‖ ≤ 6 * M * ε ^ 2 := by
    rw [hid]
    calc _ ≤ ‖(B (b₂ + k) - B b₁ - Tf b₁ (b₂ + k - b₁)) - (B b₂ - B b₁ - Tf b₁ (b₂ - b₁))‖
          + ‖B (b₂ + k) - B b₂ - Tf b₂ k‖ := norm_sub_le _ _
      _ ≤ (‖B (b₂ + k) - B b₁ - Tf b₁ (b₂ + k - b₁)‖ + ‖B b₂ - B b₁ - Tf b₁ (b₂ - b₁)‖)
          + ‖B (b₂ + k) - B b₂ - Tf b₂ k‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (M * (2 * ε) ^ 2 + M * ε ^ 2) + M * ε ^ 2 := add_le_add (add_le_add E2' E3) E1
      _ = 6 * M * ε ^ 2 := by ring
  have hsc : Tf b₂ k - Tf b₁ k = t • (Tf b₂ h - Tf b₁ h) := by
    rw [hkd, map_smul, map_smul, smul_sub]
  rw [hsc, norm_smul, Real.norm_of_nonneg ht.le] at hT6
  have e2 : 6 * M * ε ^ 2 = t * (6 * M * ε * ‖h‖) := by
    rw [htd]; field_simp; try ring
  rw [e2] at hT6
  exact le_of_mul_le_mul_left hT6 ht

lemma hasDerivAt_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → F}
    {g' : F} {t Θ : ℝ} (h : HasDerivAt g g' (t + Θ)) : HasDerivAt (fun s => g (s + Θ)) g' t := by
  have h1 := h.scomp t ((hasDerivAt_id t).add_const Θ)
  simpa [Function.comp_def] using h1

lemma sum_pairLap_unit (G : ℝ) (x z : Fin 3 → ℝ) :
    ∑ i, pairLap G (fun _ => 1) x z i = 0 := by
  have h1 := pairLap_symm G (fun _ => (1 : ℝ)) x (fun _ => 1) z
  have h0 : ∀ i, pairLap G (fun _ => (1 : ℝ)) x (fun _ => 1) i = 0 := by
    intro i
    unfold pairLap
    simp
  simp only [one_mul, h0, mul_zero, Finset.sum_const_zero] at h1
  exact h1

lemma const_on_Iic {g : ℝ → ℝ} {T : ℝ} (hg : ∀ t, t ≤ T → HasDerivAt g 0 t) :
    ∀ s t, s ≤ T → t ≤ T → g t = g s := by
  have key : ∀ s t, s ≤ t → t ≤ T → g t = g s := by
    intro s t hst ht
    have h := norm_sub_le_mul_of_deriv_le (f := g) (f' := fun _ => 0) (c := 0) hst
      (fun x hx => hg x (hx.2.trans ht)) (fun x _ => by simp)
    rw [zero_mul] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  intro s t hs ht
  rcases le_total s t with h | h
  · exact key s t h ht
  · exact (key t s h hs).symm

/-- **The linear term in the bending direction does not vanish.** Along the collinear base
solution `(Q, P)` of the beam (first axis `e`, second axis `f`), let `(Y, Y')` be the Jacobi field
with `Y 0 = cx • f`, `cx ≠ 0` of sum zero, velocity tending to zero in the past and zero first
variation of the angular momentum at time `0`. Then the bending pair of the derivative of the
reduction map at the state at time `Θ` in the direction of the field at time `Θ` is nonzero. -/
theorem jacobi_bending_ne_zero {Q P : ℝ → Fin 3 → Pt} {a : Fin 3 → Pt} {e f : Pt}
    {α β cx : Fin 3 → ℝ} {Θ r κ' R Vb : ℝ}
    (he : toC e = 1) (hf : toC f = Complex.I) (hΘ : 0 ≤ Θ) (hr : 0 < r) (hκ : 0 < κ')
    (hR : 1 ≤ R) (hLR : 4 * lipK 1 κ' (fun _ : Fin 3 => (1 : ℝ)) ≤ R)
    (ha : ∀ i, a i = α i • e) (hα : α 0 + α 1 + α 2 = 0) (hα0 : α ≠ 0)
    (hβ : β 0 + β 1 + β 2 = 0)
    (hq : ∀ t, t ≤ Θ → HasDerivAt Q (P t) t ∧ HasDerivAt P (accel 1 (fun _ => 1) (Q t)) t)
    (hlim : Tendsto P atBot (𝓝 a))
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ' * (R + |t|) ≤ ‖Q t j - Q t i‖)
    (hvb : ∀ t, t ≤ 0 → ‖P t - a‖ ≤ Vb)
    (hfree : ∀ t ∈ Icc 0 Θ, ∀ i j, i ≠ j → r ≤ ‖Q t j - Q t i‖)
    (hq0 : Q 0 = fun i => β i • e)
    {Y Y' : ℝ → Fin 3 → Pt}
    (hY : ∀ t, t ≤ Θ → HasDerivAt Y (Y' t) t ∧
      HasDerivAt Y' (accelD 1 (fun _ => 1) (Q t) (Y t)) t)
    (hYl : Tendsto Y' atBot (𝓝 0)) (hY0 : Y 0 = fun k => cx k • f)
    (hcx : cx 0 + cx 1 + cx 2 = 0) (hcx0 : cx ≠ 0)
    (hW : ∑ k, (⟪e, Q 0 k⟫ * ⟪f, Y' 0 k⟫ - ⟪e, P 0 k⟫ * ⟪f, Y 0 k⟫) = 0) :
    bzL (fderiv ℝ redMap ((Q Θ, P Θ) : PS 3) ((Y Θ, Y' Θ) : PS 3)) ≠ 0 := by
  have he1 : ‖e‖ = 1 := norm_eq_one_of_toC he
  have hf1 : ‖f‖ = 1 := by rw [← abs_toC, hf, Complex.norm_I]
  have hef : ⟪e, f⟫ = 0 := inner_eq_zero_of_toC he hf
  have hcol := collinear_preserved (G := 1) (m := fun _ : Fin 3 => (1 : ℝ)) (α := α) (β := β)
    he1 hΘ hr (fun t ht => (hq t ht).1) (fun t ht => (hq t ht).2) zero_le_one
    (fun _ => zero_le_one) hκ hR hsep hfree hlim hvb hLR ha (fun i => by rw [hq0])
  have hasum : ∑ i, (fun _ : Fin 3 => (1 : ℝ)) i * ⟪e, a i⟫ = 0 := by
    simp only [Fin.sum_univ_three, ha, inner_smul_unit he1, one_mul]
    linarith
  have hmom := momentum_half_line (G := 1) (m := fun _ : Fin 3 => (1 : ℝ)) hΘ
    (fun t ht => (hq t ht).1) (fun t ht => (hq t ht).2) hlim e hasum
    (by simp only [Fin.sum_univ_three, hq0, inner_smul_unit he1, one_mul]; linarith)
  -- the shifted data
  obtain ⟨x, hxd⟩ : ∃ x : ℝ → Fin 3 → ℝ, x = fun t k => ⟪e, Q (t + Θ) k⟫ := ⟨_, rfl⟩
  obtain ⟨x', hx'd⟩ : ∃ x' : ℝ → Fin 3 → ℝ, x' = fun t k => ⟪e, P (t + Θ) k⟫ := ⟨_, rfl⟩
  obtain ⟨Ys, hYsd⟩ : ∃ Ys : ℝ → Fin 3 → Pt, Ys = fun t => Y (t + Θ) := ⟨_, rfl⟩
  obtain ⟨Ys', hYs'd⟩ : ∃ Ys' : ℝ → Fin 3 → Pt, Ys' = fun t => Y' (t + Θ) := ⟨_, rfl⟩
  have hQx : ∀ t, t ≤ 0 → Q (t + Θ) = fun k => x t k • e := by
    intro t ht
    funext k
    rw [hxd]
    exact (hcol (t + Θ) (by linarith) k).1
  have hx : ∀ t ≤ 0, HasDerivAt x (x' t) t := by
    intro t ht
    rw [hxd, hx'd]
    exact hasDerivAt_inner_components (f := e)
      (hasDerivAt_shift (g := Q) ((hq (t + Θ) (by linarith)).1))
  have hx' : ∀ t ≤ 0, HasDerivAt x' (fun i => -pairLap 1 (fun _ => 1) (x t) (x t) i) t := by
    intro t ht
    have h := hasDerivAt_inner_components (f := e)
      (hasDerivAt_shift (g := P) ((hq (t + Θ) (by linarith)).2))
    rw [← hx'd] at h
    convert h using 1
    all_goals try rfl
    funext i
    rw [hQx t ht, accel_line 1 _ (x t) he1 i, inner_smul_unit he1]
  have hd : ∀ t ≤ 0, ∀ i j, i ≠ j → x t i ≠ x t j := by
    intro t ht i j hij heq
    have hQe : Q (t + Θ) j = Q (t + Θ) i := by
      rw [hQx t ht]
      show x t j • e = x t i • e
      rw [heq]
    have hz : ‖Q (t + Θ) j - Q (t + Θ) i‖ = 0 := by rw [hQe, sub_self, norm_zero]
    rcases le_total (t + Θ) 0 with h | h
    · have h3 := hsep (t + Θ) h i j hij
      have h4 : 0 < κ' * (R + |t + Θ|) := mul_pos hκ (by linarith [abs_nonneg (t + Θ)])
      linarith
    · have h3 := hfree (t + Θ) ⟨h, by linarith⟩ i j hij
      linarith
  have hxa : Tendsto x' atBot (𝓝 α) := by
    rw [hx'd]
    refine tendsto_pi_nhds.2 fun k => ?_
    have h1 : Tendsto (fun t => P (t + Θ) k) atBot (𝓝 (a k)) :=
      (tendsto_pi_nhds.1 hlim k).comp (tendsto_atBot_add_const_right _ Θ tendsto_id)
    have h2 : Tendsto (fun t => ⟪e, P (t + Θ) k⟫) atBot (𝓝 ⟪e, a k⟫) :=
      tendsto_const_nhds.inner h1
    rw [ha k, inner_smul_unit he1] at h2
    exact h2
  have hY2 : ∀ t ≤ 0, HasDerivAt Ys (Ys' t) t ∧
      HasDerivAt Ys' (accelD 1 (fun _ => 1) (fun k => x t k • e) (Ys t)) t := by
    intro t ht
    rw [hYsd, hYs'd]
    refine ⟨hasDerivAt_shift (g := Y) (hY (t + Θ) (by linarith)).1, ?_⟩
    have h := hasDerivAt_shift (g := Y') (hY (t + Θ) (by linarith)).2
    rw [hQx t ht] at h
    exact h
  have hYsl : Tendsto Ys' atBot (𝓝 0) := by
    rw [hYs'd]
    exact hYl.comp (tendsto_atBot_add_const_right _ Θ tendsto_id)
  have hYs0 : Ys (-Θ) = fun k => cx k • f := by
    rw [hYsd]
    show Y (-Θ + Θ) = _
    rw [neg_add_cancel, hY0]
  have hne : ∃ s ≤ 0, ∃ k, (inner ℝ f (Ys s k) : ℝ) ≠ 0 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hcx0
    refine ⟨-Θ, by linarith, k, ?_⟩
    rw [hYs0]
    show ⟪f, cx k • f⟫ ≠ 0
    rw [inner_smul_unit hf1]
    exact hk
  have hcxs : ∀ t ≤ 0, ∑ k, x t k = 0 := by
    intro t ht
    have h := (hmom (t + Θ) (by linarith)).2
    simp only [Fin.sum_univ_three, one_mul] at h
    rw [hxd, Fin.sum_univ_three]
    exact h
  have hcxs' : ∀ t ≤ 0, ∑ k, x' t k = 0 := by
    intro t ht
    have h := (hmom (t + Θ) (by linarith)).1
    simp only [Fin.sum_univ_three, one_mul] at h
    rw [hx'd, Fin.sum_univ_three]
    exact h
  -- the transverse sums
  have htr : ∀ t ≤ 0, HasDerivAt (fun t => fun k => (inner ℝ f (Ys t k) : ℝ))
      (fun k => (inner ℝ f (Ys' t k) : ℝ)) t ∧
      HasDerivAt (fun t => fun k => (inner ℝ f (Ys' t k) : ℝ))
        (fun i => -pairLap 1 (fun _ => 1) (x t) (fun k => (inner ℝ f (Ys t k) : ℝ)) i) t :=
    fun t ht => hasDerivAt_transverse_part he1 hef (hY2 t ht).1 (hY2 t ht).2
  have hS' : ∀ t ≤ 0, HasDerivAt (fun t => ∑ k, (inner ℝ f (Ys' t k) : ℝ)) 0 t := by
    intro t ht
    have h := HasDerivAt.sum (u := Finset.univ) (A := fun k t => (inner ℝ f (Ys' t k) : ℝ))
      (fun k _ => hasDerivAt_pi.mp (htr t ht).2 k)
    have h0 : ∑ k, -pairLap 1 (fun _ => 1) (x t) (fun k => (inner ℝ f (Ys t k) : ℝ)) k = 0 := by
      rw [Finset.sum_neg_distrib, sum_pairLap_unit, neg_zero]
    rw [h0] at h
    convert h using 1
    all_goals try rfl
  have hcy' : ∀ t ≤ 0, ∑ k, (inner ℝ f (Ys' t k) : ℝ) = 0 := by
    intro t ht
    have hT : Tendsto (fun t => ∑ k, (inner ℝ f (Ys' t k) : ℝ)) atBot (𝓝 0) := by
      have h1 := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun k _ =>
        (tendsto_pi_nhds.mp (tendsto_transverse_part (f := f) hYsl) k)
      simpa using h1
    have hT2 : Tendsto (fun t => ∑ k, (inner ℝ f (Ys' t k) : ℝ)) atBot
        (𝓝 (∑ k, (inner ℝ f (Ys' t k) : ℝ))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_le_atBot t] with s hs
      exact const_on_Iic hS' s t (hs.trans ht) ht
    exact tendsto_nhds_unique hT2 hT
  have hcy : ∀ t ≤ 0, ∑ k, (inner ℝ f (Ys t k) : ℝ) = 0 := by
    have hS : ∀ t ≤ 0, HasDerivAt (fun t => ∑ k, (inner ℝ f (Ys t k) : ℝ)) 0 t := by
      intro t ht
      have h := HasDerivAt.sum (u := Finset.univ) (A := fun k t => (inner ℝ f (Ys t k) : ℝ))
        (fun k _ => hasDerivAt_pi.mp (htr t ht).1 k)
      rw [hcy' t ht] at h
      convert h using 1
      all_goals try rfl
    intro t ht
    rw [const_on_Iic hS (-Θ) t (by linarith) ht, hYs0]
    simp only [Fin.sum_univ_three, inner_smul_unit hf1]
    linarith
  -- the angular momentum condition at time `-Θ`
  have hWs : ∑ k, (x (-Θ) k * (inner ℝ f (Ys' (-Θ) k) : ℝ)
      - x' (-Θ) k * (inner ℝ f (Ys (-Θ) k) : ℝ)) = 0 := by
    rw [hxd, hx'd, hYsd, hYs'd]
    simp only [neg_add_cancel]
    exact hW
  obtain ⟨Dy, Dd, k1, k3, -, hfr1, -⟩ := reduced_bending_plane_ne_zero_unit (G := 1) (x := x)
    (x' := x') (Y := Ys) (Y' := Ys') he hf hx hx' hd hα0 hxa (fun t ht => (hY2 t ht).1)
    (fun t ht => (hY2 t ht).2) hYsl hne hcxs hcxs' hcy hcy' (s₀ := -Θ) (by linarith) hWs 0 le_rfl
  -- the derivative of the reduction map along the field
  have hz : jz₁ (Q Θ) ≠ 0 := jz₁_ne_zero hr (hfree Θ ⟨hΘ, le_rfl⟩ 0 2 (by decide))
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : PS 3, z₀ = (Q Θ, P Θ) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : PS 3, v = (Y Θ, Y' Θ) := ⟨_, rfl⟩
  rw [← hz₀, ← hv]
  have hl : HasDerivAt (fun ε : ℝ => z₀ + ε • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z₀
  have hF : HasFDerivAt redMap (fderiv ℝ redMap z₀) (z₀ + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero, hz₀]
    exact ((contDiffAt_redMap hz).differentiableAt (by norm_num)).hasFDerivAt
  have hg := hF.comp_hasDerivAt (0 : ℝ) hl
  have hg1 : HasDerivAt (fun ε : ℝ => redMap (z₀ + ε • v) 1) (fderiv ℝ redMap z₀ v 1) 0 :=
    hasDerivAt_pi.mp hg 1
  have hg5 : HasDerivAt (fun ε : ℝ => redMap (z₀ + ε • v) 5) (fderiv ℝ redMap z₀ v 5) 0 :=
    hasDerivAt_pi.mp hg 5
  -- the state along the line, in the form of `BendingDerivative`
  have hQΘ : ∀ k, Q Θ k = x 0 k • e := by
    intro k
    have h := congrFun (hQx 0 le_rfl) k
    rw [zero_add] at h
    exact h
  have hPΘ : ∀ k, P Θ k = x' 0 k • e := by
    intro k
    rw [hx'd]
    show P Θ k = ⟪e, P (0 + Θ) k⟫ • e
    rw [zero_add]
    exact (hcol Θ le_rfl k).2
  have hYΘ : ∀ k, Y Θ k = Ys 0 k := fun k => by
    rw [hYsd]; show Y Θ k = Y (0 + Θ) k; rw [zero_add]
  have hY'Θ : ∀ k, Y' Θ k = Ys' 0 k := fun k => by
    rw [hYs'd]; show Y' Θ k = Y' (0 + Θ) k; rw [zero_add]
  have j1 : ∀ ε : ℝ, jz₁ (z₀ + ε • v).1 = jacobiZ₁ (fun ε k => x 0 k • e + ε • Ys 0 k) ε := by
    intro ε
    rw [hz₀, hv]
    show (b0 : ℂ) * (toC (Q Θ 2 + ε • Y Θ 2) - toC (Q Θ 0 + ε • Y Θ 0)) = _
    rw [hQΘ, hQΘ, hYΘ, hYΘ]
    rfl
  have j2 : ∀ ε : ℝ, jz₂ (z₀ + ε • v).1 = jacobiZ₂ (fun ε k => x 0 k • e + ε • Ys 0 k) ε := by
    intro ε
    rw [hz₀, hv]
    show (a0 : ℂ) * toC (Q Θ 1 + ε • Y Θ 1) = _
    rw [hQΘ, hYΘ]
    rfl
  have j4 : ∀ ε : ℝ, jz₂ (-(z₀ + ε • v).2)
      = -jacobiZ₂ (fun ε k => x' 0 k • e + ε • Ys' 0 k) ε := by
    intro ε
    rw [hz₀, hv]
    show (a0 : ℂ) * toC (-(P Θ 1 + ε • Y' Θ 1)) = _
    rw [hPΘ, hY'Θ, map_neg, mul_neg]
    rfl
  have e1 : (fun ε : ℝ => redMap (z₀ + ε • v) 1) = fun ε : ℝ => (toState
      (jacobiZ₁ (fun ε k => x 0 k • e + ε • Ys 0 k) ε)
      (jacobiZ₂ (fun ε k => x 0 k • e + ε • Ys 0 k) ε)
      (jacobiZ₁ (fun ε k => x' 0 k • e + ε • Ys' 0 k) ε)
      (jacobiZ₂ (fun ε k => x' 0 k • e + ε • Ys' 0 k) ε)).y := by
    funext ε
    show (jz₂ (z₀ + ε • v).1 / jz₁ (z₀ + ε • v).1).im = _
    rw [j1, j2]
    rfl
  have e5 : (fun ε : ℝ => redMap (z₀ + ε • v) 5) = fun ε : ℝ => -(toState
      (jacobiZ₁ (fun ε k => x 0 k • e + ε • Ys 0 k) ε)
      (jacobiZ₂ (fun ε k => x 0 k • e + ε • Ys 0 k) ε)
      (jacobiZ₁ (fun ε k => x' 0 k • e + ε • Ys' 0 k) ε)
      (jacobiZ₂ (fun ε k => x' 0 k • e + ε • Ys' 0 k) ε)).d := by
    funext ε
    show (((bigR (jz₁ (z₀ + ε • v).1) (jz₂ (z₀ + ε • v).1) : ℝ) : ℂ)
      * jz₂ (-(z₀ + ε • v).2) / jz₁ (z₀ + ε • v).1).im = _
    rw [j1, j2, j4, mul_neg, neg_div, Complex.neg_im]
    rfl
  rw [e1] at hg1
  rw [e5] at hg5
  have u1 := hg1.unique k1
  have u5 := hg5.unique k3.neg
  rw [bzL_eq, u1, u5, neg_neg]
  exact hfr1

lemma coeff_le {A B Cc D E u v w : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ Cc) (hD : 0 ≤ D)
    (hE : 0 ≤ E) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    A * w + Cc * u + (B + E + D) * v ≤ (A + B + Cc + D + E) * (u + v + w) := by
  nlinarith [mul_nonneg hA hu, mul_nonneg hA hv, mul_nonneg hB hu, mul_nonneg hB hw,
    mul_nonneg hC hv, mul_nonneg hC hw, mul_nonneg hD hu, mul_nonneg hD hw, mul_nonneg hE hu,
    mul_nonneg hE hw]

lemma sq_bound {X a b x y : ℝ} (hX : 0 ≤ X) (h : X ≤ |x| * a + |y| * b) (_ha : 0 ≤ a)
    (_hb : 0 ≤ b) (hy : |y| ≤ 1) : X ^ 2 ≤ 2 * a ^ 2 * x ^ 2 + 2 * b ^ 2 * |y| := by
  have h1 : X ^ 2 ≤ (|x| * a + |y| * b) ^ 2 := pow_le_pow_left₀ hX h 2
  have h2 : (|x| * a + |y| * b) ^ 2 ≤ 2 * (|x| * a) ^ 2 + 2 * (|y| * b) ^ 2 := by
    nlinarith [sq_nonneg (|x| * a - |y| * b)]
  have hy0 := abs_nonneg y
  have h3 : (|y| * b) ^ 2 ≤ b ^ 2 * |y| := by
    have : |y| ^ 2 ≤ |y| := by nlinarith
    calc (|y| * b) ^ 2 = b ^ 2 * |y| ^ 2 := by ring
      _ ≤ b ^ 2 * |y| := mul_le_mul_of_nonneg_left this (by positivity)
  have h4 : (|x| * a) ^ 2 = a ^ 2 * x ^ 2 := by rw [mul_pow, sq_abs]; ring
  nlinarith

lemma two_sq_le (u v : ℝ) : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
  nlinarith [sq_nonneg (u - v)]

lemma coeff_le' {M a b c : ℝ} {ξ x y : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (_hξ : 0 ≤ |ξ|) (_hx : 0 ≤ |x|) (_hy : 0 ≤ |y|) :
    M * (2 * a ^ 2 * x ^ 2 + 2 * b ^ 2 * y ^ 2) + |x| * (6 * M * (|ξ| * c) * a)
        + |y| * (6 * M * (|ξ| * c) * b)
      ≤ (M * (2 * a ^ 2 + 2 * b ^ 2) + 6 * M * c * (a + b))
        * (|ξ| * (|x| + |y|) + x ^ 2 + y ^ 2) := by
  have hx2 := sq_nonneg x
  have hy2 := sq_nonneg y
  have p1 : 0 ≤ M * (2 * a ^ 2) * y ^ 2 := by positivity
  have p2 : 0 ≤ M * (2 * b ^ 2) * x ^ 2 := by positivity
  have p3 : 0 ≤ M * (2 * a ^ 2 + 2 * b ^ 2) * (|ξ| * (|x| + |y|)) := by positivity
  have p4 : 0 ≤ 6 * M * c * (a + b) * (x ^ 2 + y ^ 2) := by positivity
  have p5 : 0 ≤ 6 * M * c * a * (|ξ| * |y|) := by positivity
  have p6 : 0 ≤ 6 * M * c * b * (|ξ| * |x|) := by positivity
  nlinarith

lemma frame_zero : EulerBendingError.frame 0 (-0) = 0 := by
  apply Complex.ext <;> simp [EulerBendingError.frame]

/-- Collinear members stay collinear, so their chart points have zero bending pair. -/
lemma bending_collinear_member {Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt} {q p : ℝ → Fin 3 → Pt}
    {a b₀ : Fin 3 → Pt} {e : Pt} {α β' : Fin 3 → ℝ} {Θ r κ' R Vb δ C C₂ : ℝ}
    (he : toC e = 1) (hΘ : 0 ≤ Θ) (hr : 0 < r) (hκ : 0 < κ') (hR : 1 ≤ R)
    (hLR : 4 * lipK 1 κ' (fun _ : Fin 3 => (1 : ℝ)) ≤ R) (ha : ∀ i, a i = α i • e)
    (hF : FamData Qf Pf q p a b₀ Θ r κ' R Vb δ C C₂) {b : Fin 3 → Pt} (hb : ‖b - b₀‖ ≤ δ)
    (hbcol : b = fun i => β' i • e) :
    bzL (chart Qf Pf Θ b) = 0 := by
  have he1 : ‖e‖ = 1 := norm_eq_one_of_toC he
  obtain ⟨M0, M1, M2, M3, M4, M5, -⟩ := hF.2.1 b hb
  have hcol := collinear_preserved (G := 1) (m := fun _ : Fin 3 => (1 : ℝ)) (α := α) (β := β')
    he1 hΘ hr (fun t ht => (M1 t ht).1) (fun t ht => (M1 t ht).2) zero_le_one
    (fun _ => zero_le_one) hκ hR M3 M5 M2 M4 hLR ha (fun i => by rw [M0, hbcol])
  have hQ : Qf b Θ = fun k => ⟪e, Qf b Θ k⟫ • e := funext fun k => (hcol Θ le_rfl k).1
  have hP : Pf b Θ = fun k => ⟪e, Pf b Θ k⟫ • e := funext fun k => (hcol Θ le_rfl k).2
  have h := redMap_collinear he (fun k => ⟪e, Qf b Θ k⟫) (fun k => ⟪e, Pf b Θ k⟫)
  rw [← hQ, ← hP] at h
  show bzL (redMap ((Qf b Θ, Pf b Θ) : PS 3)) = 0
  rw [bzL_eq, h.1, h.2.1]
  exact frame_zero

set_option maxHeartbeats 1000000 in
/-- **(B3) Bending.** Let `e`, `f` be the coordinate axes of the plane (`toC e = 1`,
`toC f = I`), `b₀ = β • e`, `d = cvec • e`, `nx = cx • f` with `cx ≠ 0` of sum zero, and `ny`
any configuration. Assume that the Jacobi field of the base member with value `nx` at time `0`
(and velocity tending to zero in the past) has zero first variation of the angular momentum
(`hW`, the Wronskian at time `0`). Then there are `Z₀ ≠ 0`, `η > 0` and `Cz ≥ 0` such that for
`|ξ|, |x|, |y| ≤ η` the bending pair `z (w) = bendP (State.ofVec w) = bzL w` of the chart
satisfies `z (𝔅 (ξ, 0, 0)) = 0` and `‖z (𝔅 (ξ, x, y)) - x Z₀‖ ≤ Cz (|ξ| |x| + |y| + x²)`. -/
theorem chart_bending {Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt} {q p : ℝ → Fin 3 → Pt}
    {a : Fin 3 → Pt} {e f : Pt} {α β cx : Fin 3 → ℝ} {Θ r κ' R Vb δ C C₂ : ℝ}
    (he : toC e = 1) (hf : toC f = Complex.I) (hΘ : 0 ≤ Θ) (hr : 0 < r) (hκ : 0 < κ')
    (hR : 1 ≤ R) (hLR : 4 * lipK 1 κ' (fun _ : Fin 3 => (1 : ℝ)) ≤ R)
    (ha : ∀ i, a i = α i • e) (hα : α 0 + α 1 + α 2 = 0) (hα0 : α ≠ 0)
    (hβ : β 0 + β 1 + β 2 = 0) (hδ : 0 < δ) (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂)
    (hF : FamData Qf Pf q p a (fun i => β i • e) Θ r κ' R Vb δ C C₂)
    (hcx : cx 0 + cx 1 + cx 2 = 0) (hcx0 : cx ≠ 0)
    (hW : ∀ Y Y' : ℝ → Fin 3 → Pt,
      (∀ t, t ≤ Θ → HasDerivAt Y (Y' t) t ∧
        HasDerivAt Y' (accelD 1 (fun _ => 1) (Qf (fun i => β i • e) t) (Y t)) t) →
      Tendsto Y' atBot (𝓝 0) → Y 0 = (fun k => cx k • f) →
      ∑ k, (⟪e, Qf (fun i => β i • e) 0 k⟫ * ⟪f, Y' 0 k⟫
        - ⟪e, Pf (fun i => β i • e) 0 k⟫ * ⟪f, Y 0 k⟫) = 0)
    (ny : Fin 3 → Pt) :
    ∃ Z₀ : ℂ, Z₀ ≠ 0 ∧ ∃ η : ℝ, 0 < η ∧ ∃ Cz : ℝ, 0 ≤ Cz ∧
      ∀ ξ x y : ℝ, |ξ| ≤ η → |x| ≤ η → |y| ≤ η →
        bzL (chart Qf Pf Θ ((fun i => β i • e) + ξ • (fun i => LongitudinalSign.cvec i • e)))
          = 0 ∧
        ‖bzL (chart Qf Pf Θ ((fun i => β i • e) + ξ • (fun i => LongitudinalSign.cvec i • e)
            + (x • (fun k => cx k • f) + y • ny))) - (x : ℂ) * Z₀‖
          ≤ Cz * (|ξ| * |x| + |y| + x ^ 2) := by
  have he1 : ‖e‖ = 1 := norm_eq_one_of_toC he
  obtain ⟨δ', hδ', hδ'δ, K, hK, M, hM, -, hexp⟩ := beam_chart_regular hΘ hr hδ hC hC₂ hF
  obtain ⟨b₀, hb₀d⟩ : ∃ b₀ : Fin 3 → Pt, b₀ = fun i => β i • e := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d : Fin 3 → Pt, d = fun i => LongitudinalSign.cvec i • e := ⟨_, rfl⟩
  obtain ⟨nx, hnxd⟩ : ∃ nx : Fin 3 → Pt, nx = fun k => cx k • f := ⟨_, rfl⟩
  rw [← hb₀d, ← hdd, ← hnxd]
  rw [← hb₀d] at hF hW hexp
  rw [← hnxd] at hW
  have hex' : ∀ b, ∃ D : (Fin 3 → Pt) →ₗ[ℝ] PS 3, ‖b - b₀‖ ≤ δ' →
      IsJacobiMap Qf Θ b D ∧
      (∀ b', ‖b' - b₀‖ ≤ δ' →
        ‖chart Qf Pf Θ b' - chart Qf Pf Θ b
          - fderiv ℝ redMap ((Qf b Θ, Pf b Θ) : PS 3) (D (b' - b))‖ ≤ M * ‖b' - b‖ ^ 2) := by
    intro b
    by_cases hb : ‖b - b₀‖ ≤ δ'
    · obtain ⟨D, h1, h2, -⟩ := hexp b hb
      exact ⟨D, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose Df hDf using hex'
  obtain ⟨Tf, hTfd⟩ : ∃ Tf : (Fin 3 → Pt) → (Fin 3 → Pt) →ₗ[ℝ] (Fin 6 → ℝ),
      Tf = fun b => (fderiv ℝ redMap ((Qf b Θ, Pf b Θ) : PS 3)).toLinearMap.comp (Df b) :=
    ⟨_, rfl⟩
  have hTf : ∀ b h, Tf b h = fderiv ℝ redMap ((Qf b Θ, Pf b Θ) : PS 3) (Df b h) := by
    intro b h; rw [hTfd]; rfl
  have hT : ∀ b b', ‖b - b₀‖ ≤ δ' → ‖b' - b₀‖ ≤ δ' →
      ‖chart Qf Pf Θ b' - chart Qf Pf Θ b - Tf b (b' - b)‖ ≤ M * ‖b' - b‖ ^ 2 := by
    intro b b' hb hb'
    rw [hTf]
    exact (hDf b hb).2 b' hb'
  -- the constant `Z₀`
  have hb₀δ : ‖b₀ - b₀‖ ≤ δ := by rw [sub_self, norm_zero]; exact hδ.le
  have hb₀δ' : ‖b₀ - b₀‖ ≤ δ' := by rw [sub_self, norm_zero]; exact hδ'.le
  obtain ⟨M0, M1, M2, M3, M4, M5, -⟩ := hF.2.1 b₀ hb₀δ
  obtain ⟨Y, Y', hY, hY0, hYl⟩ := hF.2.2.2.1 b₀ hb₀δ nx
  have hDY := (hDf b₀ hb₀δ').1 Y Y' hY hYl
  have hZ0 : bzL (Tf b₀ nx) ≠ 0 := by
    rw [hTf, ← hY0, ← hDY]
    exact jacobi_bending_ne_zero (Q := Qf b₀) (P := Pf b₀) (a := a) (e := e) (f := f) (α := α)
      (β := β) (cx := cx) (Θ := Θ) (r := r) (κ' := κ') (R := R) (Vb := Vb)
      he hf hΘ hr hκ hR hLR ha hα hα0 hβ M1 M2 M3 M4 M5 (by rw [M0, hb₀d]) hY hYl
      (by rw [hY0, hnxd]) hcx hcx0 (hW Y Y' hY hYl hY0)
  refine ⟨bzL (Tf b₀ nx), hZ0, ?_⟩
  -- the radius
  obtain ⟨N, hNd⟩ : ∃ N, N = ‖nx‖ + ‖ny‖ + 1 := ⟨_, rfl⟩
  have hN : 1 ≤ N := by rw [hNd]; linarith [norm_nonneg nx, norm_nonneg ny]
  have hN0 : 0 < N := by linarith
  obtain ⟨η, hηd⟩ : ∃ η, η = min 1 (δ' / (8 * N)) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηd]; exact lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := by rw [hηd]; exact min_le_left _ _
  have hηN : η * N ≤ δ' / 8 := by
    have h := mul_le_mul_of_nonneg_right (show η ≤ δ' / (8 * N) by rw [hηd]; exact min_le_right _ _)
      hN0.le
    have e1 : δ' / (8 * N) * N = δ' / 8 := by field_simp; try ring
    linarith
  have hη8 : η ≤ δ' / 8 := by nlinarith
  obtain ⟨Cz, hCzd⟩ : ∃ Cz, Cz = ‖bzL‖ * (2 * M * ‖nx‖ ^ 2 + 2 * M * ‖ny‖ ^ 2
      + 12 * M * ‖nx‖ + ‖Tf b₀ ny‖ + 12 * M * ‖ny‖) := ⟨_, rfl⟩
  have hCz : 0 ≤ Cz := by rw [hCzd]; positivity
  refine ⟨η, hη, Cz, hCz, fun ξ x y hξ hx hy => ?_⟩
  have hdξ : ‖ξ • d‖ ≤ 2 * |ξ| := by rw [hdd]; exact norm_offset_le he1 ξ
  have hbξ4 : ‖b₀ + ξ • d - b₀‖ ≤ δ' / 4 := by rw [add_sub_cancel_left]; linarith
  have hbξ : ‖b₀ + ξ • d - b₀‖ ≤ δ' := by linarith
  -- the collinear member
  have hcol0 : bzL (chart Qf Pf Θ (b₀ + ξ • d)) = 0 := by
    refine bending_collinear_member (α := α) (β' := fun i => β i + ξ * LongitudinalSign.cvec i)
      he hΘ hr hκ hR hLR ha hF (by linarith) ?_
    rw [hb₀d, hdd]
    funext i
    show β i • e + ξ • (LongitudinalSign.cvec i • e) = (β i + ξ * LongitudinalSign.cvec i) • e
    rw [add_smul, smul_smul]
  refine ⟨hcol0, ?_⟩
  -- the expansion at the collinear base point
  have hh : ‖x • nx + y • ny‖ ≤ |x| * ‖nx‖ + |y| * ‖ny‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hhN : ‖x • nx + y • ny‖ ≤ δ' / 8 := by
    have h1 : |x| * ‖nx‖ + |y| * ‖ny‖ ≤ η * N := by
      have a1 := mul_le_mul_of_nonneg_right hx (norm_nonneg nx)
      have a2 := mul_le_mul_of_nonneg_right hy (norm_nonneg ny)
      have a3 : η * (‖nx‖ + ‖ny‖) ≤ η * N :=
        mul_le_mul_of_nonneg_left (by rw [hNd]; linarith) hη.le
      linarith
    linarith
  have hb' : ‖b₀ + ξ • d + (x • nx + y • ny) - b₀‖ ≤ δ' := by
    have e1 : b₀ + ξ • d + (x • nx + y • ny) - b₀ = (b₀ + ξ • d - b₀) + (x • nx + y • ny) := by
      abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    linarith
  have hE := hT (b₀ + ξ • d) (b₀ + ξ • d + (x • nx + y • ny)) hbξ hb'
  have e2 : b₀ + ξ • d + (x • nx + y • ny) - (b₀ + ξ • d) = x • nx + y • ny := by abel
  rw [e2] at hE
  have hb₀4 : ‖b₀ - b₀‖ ≤ δ' / 4 := by rw [sub_self, norm_zero]; linarith
  have hΔx := lin_diff hM hT hb₀4 hbξ4 nx
  have hΔy := lin_diff hM hT hb₀4 hbξ4 ny
  rw [add_sub_cancel_left] at hΔx hΔy
  have hsplit : bzL (chart Qf Pf Θ (b₀ + ξ • d + (x • nx + y • ny))) - (x : ℂ) * bzL (Tf b₀ nx)
      = bzL (chart Qf Pf Θ (b₀ + ξ • d + (x • nx + y • ny)) - chart Qf Pf Θ (b₀ + ξ • d)
          - Tf (b₀ + ξ • d) (x • nx + y • ny))
        + bzL (chart Qf Pf Θ (b₀ + ξ • d))
        + (x : ℂ) * bzL (Tf (b₀ + ξ • d) nx - Tf b₀ nx)
        + (y : ℂ) * bzL (Tf (b₀ + ξ • d) ny - Tf b₀ ny) + (y : ℂ) * bzL (Tf b₀ ny) := by
    simp only [map_add, map_sub, map_smul, Complex.real_smul]
    ring
  rw [hsplit, hcol0, add_zero]
  have n1 : ‖bzL (chart Qf Pf Θ (b₀ + ξ • d + (x • nx + y • ny)) - chart Qf Pf Θ (b₀ + ξ • d)
      - Tf (b₀ + ξ • d) (x • nx + y • ny))‖ ≤ ‖bzL‖ * (M * ‖x • nx + y • ny‖ ^ 2) :=
    (bzL.le_opNorm _).trans (mul_le_mul_of_nonneg_left hE (norm_nonneg _))
  have n2 : ‖(x : ℂ) * bzL (Tf (b₀ + ξ • d) nx - Tf b₀ nx)‖
      ≤ |x| * (‖bzL‖ * (6 * M * (2 * |ξ|) * ‖nx‖)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((bzL.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hΔx.trans ?_) (norm_nonneg _))) (abs_nonneg _)
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdξ (by positivity : 0 ≤ 6 * M))
      (norm_nonneg nx)
    linarith
  have n3 : ‖(y : ℂ) * bzL (Tf (b₀ + ξ • d) ny - Tf b₀ ny)‖
      ≤ |y| * (‖bzL‖ * (6 * M * (2 * |ξ|) * ‖ny‖)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((bzL.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hΔy.trans ?_) (norm_nonneg _))) (abs_nonneg _)
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdξ (by positivity : 0 ≤ 6 * M))
      (norm_nonneg ny)
    linarith
  have n4 : ‖(y : ℂ) * bzL (Tf b₀ ny)‖ ≤ |y| * (‖bzL‖ * ‖Tf b₀ ny‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (bzL.le_opNorm _) (abs_nonneg _)
  -- the quadratic term
  have hξ1 : |ξ| ≤ 1 := hξ.trans hη1
  have hy1 : |y| ≤ 1 := hy.trans hη1
  have hsq : ‖x • nx + y • ny‖ ^ 2 ≤ 2 * ‖nx‖ ^ 2 * x ^ 2 + 2 * ‖ny‖ ^ 2 * |y| :=
    sq_bound (norm_nonneg _) hh (norm_nonneg _) (norm_nonneg _) hy1
  have hbz := norm_nonneg bzL
  have hMn := hM
  calc _ ≤ ‖bzL (chart Qf Pf Θ (b₀ + ξ • d + (x • nx + y • ny)) - chart Qf Pf Θ (b₀ + ξ • d)
          - Tf (b₀ + ξ • d) (x • nx + y • ny))‖
        + ‖(x : ℂ) * bzL (Tf (b₀ + ξ • d) nx - Tf b₀ nx)‖
        + ‖(y : ℂ) * bzL (Tf (b₀ + ξ • d) ny - Tf b₀ ny)‖ + ‖(y : ℂ) * bzL (Tf b₀ ny)‖ :=
        ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl))
    _ ≤ ‖bzL‖ * (M * (2 * ‖nx‖ ^ 2 * x ^ 2 + 2 * ‖ny‖ ^ 2 * |y|))
        + |x| * (‖bzL‖ * (6 * M * (2 * |ξ|) * ‖nx‖))
        + |y| * (‖bzL‖ * (6 * M * (2 * 1) * ‖ny‖)) + |y| * (‖bzL‖ * ‖Tf b₀ ny‖) := by
        refine add_le_add (add_le_add (add_le_add (n1.trans ?_) n2) (n3.trans ?_)) n4
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hM) hbz
        · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hbz) (abs_nonneg _)
          have : 6 * M * (2 * |ξ|) ≤ 6 * M * (2 * 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    _ = ‖bzL‖ * (2 * M * ‖nx‖ ^ 2 * x ^ 2 + 12 * M * ‖nx‖ * (|ξ| * |x|)
        + (2 * M * ‖ny‖ ^ 2 + 12 * M * ‖ny‖ + ‖Tf b₀ ny‖) * |y|) := by ring
    _ ≤ ‖bzL‖ * ((2 * M * ‖nx‖ ^ 2 + 2 * M * ‖ny‖ ^ 2 + 12 * M * ‖nx‖ + ‖Tf b₀ ny‖
          + 12 * M * ‖ny‖) * (|ξ| * |x| + |y| + x ^ 2)) :=
        mul_le_mul_of_nonneg_left (coeff_le (by positivity) (by positivity) (by positivity)
          (norm_nonneg _) (by positivity) (by positivity) (abs_nonneg y) (sq_nonneg x)) hbz
    _ = Cz * (|ξ| * |x| + |y| + x ^ 2) := by rw [hCzd]; ring

/-! ## (B4) Angular momentum -/

/-- The scaled angular momentum `ℓ` of a reduced vector. -/
def ellF (w : Fin 6 → ℝ) : ℝ := (w 3 + w 0 * w 5 - w 1 * w 4) / (1 + w 0 ^ 2 + w 1 ^ 2)

lemma ellF_eq (w : Fin 6 → ℝ) : ellF w = (State.ofVec w).ell := rfl

lemma contDiff_ellF : ContDiff ℝ 2 ellF := by
  have c : ∀ i : Fin 6, ContDiff ℝ 2 (fun w : Fin 6 → ℝ => w i) := fun i => contDiff_apply ℝ ℝ i
  refine ((c 3).add ((c 0).mul (c 5)) |>.sub ((c 1).mul (c 4))).div
    ((contDiff_const.add ((c 0).pow 2)).add ((c 1).pow 2)) fun w => ?_
  have h1 := sq_nonneg (w 0)
  have h2 := sq_nonneg (w 1)
  positivity

/-- **Expansion of a function of the chart along a collinear line.** If `B` has at every base
point of the ball of radius `δ'` the first-order expansion along `Tf b` with remainder
`M ‖b' - b‖²`, then along the line `b₀ + ξ • d` and in the directions `nx`, `ny`,
`‖B (b₀ + ξ d + x nx + y ny) - B (b₀ + ξ d) - x Tf b₀ nx - y Tf b₀ ny‖`
is at most `Cb (|ξ| (|x| + |y|) + x² + y²)` for `|ξ|, |x|, |y| ≤ η`. -/
lemma expansion_assembly {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : (Fin 3 → Pt) → F} {Tf : (Fin 3 → Pt) → (Fin 3 → Pt) →ₗ[ℝ] F}
    {b₀ d nx ny : Fin 3 → Pt} {δ' M : ℝ} (hδ' : 0 < δ') (hM : 0 ≤ M)
    (hT : ∀ b b', ‖b - b₀‖ ≤ δ' → ‖b' - b₀‖ ≤ δ' →
      ‖B b' - B b - Tf b (b' - b)‖ ≤ M * ‖b' - b‖ ^ 2) :
    ∃ η : ℝ, 0 < η ∧ ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ ξ x y : ℝ, |ξ| ≤ η → |x| ≤ η → |y| ≤ η →
      ‖B (b₀ + ξ • d + (x • nx + y • ny)) - B (b₀ + ξ • d)
          - (x • Tf b₀ nx + y • Tf b₀ ny)‖
        ≤ Cb * (|ξ| * (|x| + |y|) + x ^ 2 + y ^ 2) := by
  obtain ⟨N, hNd⟩ : ∃ N, N = ‖d‖ + ‖nx‖ + ‖ny‖ + 1 := ⟨_, rfl⟩
  have hN : 1 ≤ N := by rw [hNd]; linarith [norm_nonneg d, norm_nonneg nx, norm_nonneg ny]
  have hN0 : 0 < N := by linarith
  refine ⟨δ' / (8 * N), by positivity, M * (2 * ‖nx‖ ^ 2 + 2 * ‖ny‖ ^ 2)
    + 6 * M * ‖d‖ * (‖nx‖ + ‖ny‖), by positivity, fun ξ x y hξ hx hy => ?_⟩
  have hηN : δ' / (8 * N) * N = δ' / 8 := by field_simp; try ring
  have hdξ : ‖ξ • d‖ ≤ δ' / 8 := by
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : |ξ| * ‖d‖ ≤ δ' / (8 * N) * N :=
      mul_le_mul hξ (by rw [hNd]; linarith [norm_nonneg nx, norm_nonneg ny]) (norm_nonneg _)
        (by positivity)
    linarith
  have hh : ‖x • nx + y • ny‖ ≤ |x| * ‖nx‖ + |y| * ‖ny‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hh8 : ‖x • nx + y • ny‖ ≤ δ' / 4 := by
    have a1 := mul_le_mul_of_nonneg_right hx (norm_nonneg nx)
    have a2 := mul_le_mul_of_nonneg_right hy (norm_nonneg ny)
    have a3 : δ' / (8 * N) * (‖nx‖ + ‖ny‖) ≤ δ' / (8 * N) * N :=
      mul_le_mul_of_nonneg_left (by rw [hNd]; linarith [norm_nonneg d]) (by positivity)
    linarith
  have hbξ4 : ‖b₀ + ξ • d - b₀‖ ≤ δ' / 4 := by rw [add_sub_cancel_left]; linarith
  have hbξ : ‖b₀ + ξ • d - b₀‖ ≤ δ' := by linarith
  have hb' : ‖b₀ + ξ • d + (x • nx + y • ny) - b₀‖ ≤ δ' := by
    have e1 : b₀ + ξ • d + (x • nx + y • ny) - b₀ = (b₀ + ξ • d - b₀) + (x • nx + y • ny) := by
      abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    linarith
  have hE := hT (b₀ + ξ • d) (b₀ + ξ • d + (x • nx + y • ny)) hbξ hb'
  have e2 : b₀ + ξ • d + (x • nx + y • ny) - (b₀ + ξ • d) = x • nx + y • ny := by abel
  rw [e2] at hE
  have hb₀4 : ‖b₀ - b₀‖ ≤ δ' / 4 := by rw [sub_self, norm_zero]; linarith
  have hΔx := lin_diff hM hT hb₀4 hbξ4 nx
  have hΔy := lin_diff hM hT hb₀4 hbξ4 ny
  rw [add_sub_cancel_left] at hΔx hΔy
  have hsplit : B (b₀ + ξ • d + (x • nx + y • ny)) - B (b₀ + ξ • d)
      - (x • Tf b₀ nx + y • Tf b₀ ny)
      = (B (b₀ + ξ • d + (x • nx + y • ny)) - B (b₀ + ξ • d) - Tf (b₀ + ξ • d) (x • nx + y • ny))
        + x • (Tf (b₀ + ξ • d) nx - Tf b₀ nx) + y • (Tf (b₀ + ξ • d) ny - Tf b₀ ny) := by
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
    abel
  rw [hsplit]
  have hξd : ‖ξ • d‖ = |ξ| * ‖d‖ := by rw [norm_smul, Real.norm_eq_abs]
  rw [hξd] at hΔx hΔy
  have n2 : ‖x • (Tf (b₀ + ξ • d) nx - Tf b₀ nx)‖ ≤ |x| * (6 * M * (|ξ| * ‖d‖) * ‖nx‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hΔx (abs_nonneg _)
  have n3 : ‖y • (Tf (b₀ + ξ • d) ny - Tf b₀ ny)‖ ≤ |y| * (6 * M * (|ξ| * ‖d‖) * ‖ny‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hΔy (abs_nonneg _)
  have hsq : ‖x • nx + y • ny‖ ^ 2 ≤ 2 * ‖nx‖ ^ 2 * x ^ 2 + 2 * ‖ny‖ ^ 2 * y ^ 2 := by
    have h1 : ‖x • nx + y • ny‖ ^ 2 ≤ (|x| * ‖nx‖ + |y| * ‖ny‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hh 2
    have h2 := two_sq_le (|x| * ‖nx‖) (|y| * ‖ny‖)
    have h4 : (|x| * ‖nx‖) ^ 2 = ‖nx‖ ^ 2 * x ^ 2 := by rw [mul_pow, sq_abs]; ring
    have h5 : (|y| * ‖ny‖) ^ 2 = ‖ny‖ ^ 2 * y ^ 2 := by rw [mul_pow, sq_abs]; ring
    linarith
  have n1 : ‖B (b₀ + ξ • d + (x • nx + y • ny)) - B (b₀ + ξ • d)
      - Tf (b₀ + ξ • d) (x • nx + y • ny)‖ ≤ M * (2 * ‖nx‖ ^ 2 * x ^ 2 + 2 * ‖ny‖ ^ 2 * y ^ 2) :=
    hE.trans (mul_le_mul_of_nonneg_left hsq hM)
  calc _ ≤ ‖B (b₀ + ξ • d + (x • nx + y • ny)) - B (b₀ + ξ • d)
          - Tf (b₀ + ξ • d) (x • nx + y • ny)‖ + ‖x • (Tf (b₀ + ξ • d) nx - Tf b₀ nx)‖
          + ‖y • (Tf (b₀ + ξ • d) ny - Tf b₀ ny)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ M * (2 * ‖nx‖ ^ 2 * x ^ 2 + 2 * ‖ny‖ ^ 2 * y ^ 2)
        + |x| * (6 * M * (|ξ| * ‖d‖) * ‖nx‖) + |y| * (6 * M * (|ξ| * ‖d‖) * ‖ny‖) :=
        add_le_add (add_le_add n1 n2) n3
    _ ≤ _ := coeff_le' (by positivity) (by positivity) (by positivity) (by positivity)
        (abs_nonneg ξ) (abs_nonneg x) (abs_nonneg y)

lemma ellF_collinear_member {Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt} {q p : ℝ → Fin 3 → Pt}
    {a b₀ : Fin 3 → Pt} {e : Pt} {α β' : Fin 3 → ℝ} {Θ r κ' R Vb δ C C₂ : ℝ}
    (he : toC e = 1) (hΘ : 0 ≤ Θ) (hr : 0 < r) (hκ : 0 < κ') (hR : 1 ≤ R)
    (hLR : 4 * lipK 1 κ' (fun _ : Fin 3 => (1 : ℝ)) ≤ R) (ha : ∀ i, a i = α i • e)
    (hF : FamData Qf Pf q p a b₀ Θ r κ' R Vb δ C C₂) {b : Fin 3 → Pt} (hb : ‖b - b₀‖ ≤ δ)
    (hbcol : b = fun i => β' i • e) :
    ellF (chart Qf Pf Θ b) = 0 := by
  have he1 : ‖e‖ = 1 := norm_eq_one_of_toC he
  obtain ⟨M0, M1, M2, M3, M4, M5, -⟩ := hF.2.1 b hb
  have hcol := collinear_preserved (G := 1) (m := fun _ : Fin 3 => (1 : ℝ)) (α := α) (β := β')
    he1 hΘ hr (fun t ht => (M1 t ht).1) (fun t ht => (M1 t ht).2) zero_le_one
    (fun _ => zero_le_one) hκ hR M3 M5 M2 M4 hLR ha (fun i => by rw [M0, hbcol])
  have hQ : Qf b Θ = fun k => ⟪e, Qf b Θ k⟫ • e := funext fun k => (hcol Θ le_rfl k).1
  have hP : Pf b Θ = fun k => ⟪e, Pf b Θ k⟫ • e := funext fun k => (hcol Θ le_rfl k).2
  have h := redMap_collinear he (fun k => ⟪e, Qf b Θ k⟫) (fun k => ⟪e, Pf b Θ k⟫)
  rw [← hQ, ← hP] at h
  show ellF (redMap ((Qf b Θ, Pf b Θ) : PS 3)) = 0
  unfold ellF
  rw [h.1, h.2.1, h.2.2]
  simp

/-- **(B4), expansion form.** The scaled angular momentum `ℓ = (State.ofVec w).ell = ellF w`
of the chart vanishes on the collinear line and has, in the transverse directions, the
expansion `ℓ (𝔅 (ξ, x, y)) = x U nx + y U ny + O(|ξ| (|x| + |y|) + x² + y²)`, where
`U h = fderiv ellF (𝔅 b₀) (fderiv redMap (Qf b₀ Θ, Pf b₀ Θ) (D₀ h))` with `D₀` the linear map of
item 7 at the base member. -/
theorem chart_ell_expansion {Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt} {q p : ℝ → Fin 3 → Pt}
    {a : Fin 3 → Pt} {e : Pt} {α β : Fin 3 → ℝ} {Θ r κ' R Vb δ C C₂ : ℝ}
    (he : toC e = 1) (hΘ : 0 ≤ Θ) (hr : 0 < r) (hκ : 0 < κ')
    (hR : 1 ≤ R) (hLR : 4 * lipK 1 κ' (fun _ : Fin 3 => (1 : ℝ)) ≤ R)
    (ha : ∀ i, a i = α i • e) (hδ : 0 < δ) (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂)
    (hF : FamData Qf Pf q p a (fun i => β i • e) Θ r κ' R Vb δ C C₂)
    (nx ny : Fin 3 → Pt) :
    ∃ D₀ : (Fin 3 → Pt) →ₗ[ℝ] PS 3, IsJacobiMap Qf Θ (fun i => β i • e) D₀ ∧
    ∃ η : ℝ, 0 < η ∧ ∃ Cl : ℝ, 0 ≤ Cl ∧
      ∀ ξ x y : ℝ, |ξ| ≤ η → |x| ≤ η → |y| ≤ η →
        ellF (chart Qf Pf Θ ((fun i => β i • e) + ξ • (fun i => LongitudinalSign.cvec i • e)))
          = 0 ∧
        |ellF (chart Qf Pf Θ ((fun i => β i • e) + ξ • (fun i => LongitudinalSign.cvec i • e)
            + (x • nx + y • ny)))
          - (x * fderiv ℝ ellF (chart Qf Pf Θ (fun i => β i • e))
                (fderiv ℝ redMap ((Qf (fun i => β i • e) Θ, Pf (fun i => β i • e) Θ) : PS 3)
                  (D₀ nx))
            + y * fderiv ℝ ellF (chart Qf Pf Θ (fun i => β i • e))
                (fderiv ℝ redMap ((Qf (fun i => β i • e) Θ, Pf (fun i => β i • e) Θ) : PS 3)
                  (D₀ ny)))|
          ≤ Cl * (|ξ| * (|x| + |y|) + x ^ 2 + y ^ 2) := by
  have he1 : ‖e‖ = 1 := norm_eq_one_of_toC he
  obtain ⟨δ', hδ', hδ'δ, K, hK, M, hM, hlipc, hexp⟩ := beam_chart_regular hΘ hr hδ hC hC₂ hF
  obtain ⟨b₀, hb₀d⟩ : ∃ b₀ : Fin 3 → Pt, b₀ = fun i => β i • e := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d : Fin 3 → Pt, d = fun i => LongitudinalSign.cvec i • e := ⟨_, rfl⟩
  rw [← hb₀d, ← hdd]
  rw [← hb₀d] at hF hexp hlipc
  obtain ⟨ρ, hρ, Kφ, hKφ, K₂φ, hK₂φ, -, hdφ, -, htφ⟩ :=
    local_taylor isOpen_univ (contDiff_ellF.contDiffOn) (mem_univ (chart Qf Pf Θ b₀))
  -- the radius
  obtain ⟨δ'', hδ''d⟩ : ∃ δ'', δ'' = min δ' (ρ / (K * C + 1)) := ⟨_, rfl⟩
  have hKC : 0 ≤ K * C := mul_nonneg hK hC
  have hδ'' : 0 < δ'' := by rw [hδ''d]; exact lt_min hδ' (by positivity)
  have hδ''δ' : δ'' ≤ δ' := by rw [hδ''d]; exact min_le_left _ _
  have hin : ∀ b, ‖b - b₀‖ ≤ δ'' → chart Qf Pf Θ b ∈ closedBall (chart Qf Pf Θ b₀) ρ := by
    intro b hb
    rw [mem_closedBall, dist_eq_norm]
    have h1 := hlipc b₀ b (by rw [sub_self, norm_zero]; exact hδ'.le) (hb.trans hδ''δ')
    have h2 : K * C * ‖b - b₀‖ ≤ (K * C + 1) * (ρ / (K * C + 1)) :=
      mul_le_mul (by linarith) (hb.trans (by rw [hδ''d]; exact min_le_right _ _)) (norm_nonneg _)
        (by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at h2
    linarith
  have hex' : ∀ b, ∃ D : (Fin 3 → Pt) →ₗ[ℝ] PS 3, ‖b - b₀‖ ≤ δ' →
      IsJacobiMap Qf Θ b D ∧
      (∀ b', ‖b' - b₀‖ ≤ δ' →
        ‖chart Qf Pf Θ b' - chart Qf Pf Θ b
          - fderiv ℝ redMap ((Qf b Θ, Pf b Θ) : PS 3) (D (b' - b))‖ ≤ M * ‖b' - b‖ ^ 2) := by
    intro b
    by_cases hb : ‖b - b₀‖ ≤ δ'
    · obtain ⟨D, h1, h2, -⟩ := hexp b hb
      exact ⟨D, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose Df hDf using hex'
  obtain ⟨Uf, hUfd⟩ : ∃ Uf : (Fin 3 → Pt) → (Fin 3 → Pt) →ₗ[ℝ] ℝ,
      Uf = fun b => ((fderiv ℝ ellF (chart Qf Pf Θ b)).comp
        (fderiv ℝ redMap ((Qf b Θ, Pf b Θ) : PS 3))).toLinearMap.comp (Df b) := ⟨_, rfl⟩
  have hUf : ∀ b h, Uf b h
      = fderiv ℝ ellF (chart Qf Pf Θ b) (fderiv ℝ redMap ((Qf b Θ, Pf b Θ) : PS 3) (Df b h)) := by
    intro b h; rw [hUfd]; rfl
  have hU : ∀ b b', ‖b - b₀‖ ≤ δ'' → ‖b' - b₀‖ ≤ δ'' →
      ‖ellF (chart Qf Pf Θ b') - ellF (chart Qf Pf Θ b) - Uf b (b' - b)‖
        ≤ (K₂φ * (K * C) ^ 2 + Kφ * M) * ‖b' - b‖ ^ 2 := by
    intro b b' hb hb'
    have hT := (hDf b (hb.trans hδ''δ')).2 b' (hb'.trans hδ''δ')
    have hφ := htφ _ (hin b hb) _ (hin b' hb')
    have hL := hlipc b b' (hb.trans hδ''δ') (hb'.trans hδ''δ')
    obtain ⟨-, hdK⟩ := hdφ _ (hin b hb)
    rw [hUf]
    obtain ⟨err, herr⟩ : ∃ err, err = chart Qf Pf Θ b' - chart Qf Pf Θ b
        - fderiv ℝ redMap ((Qf b Θ, Pf b Θ) : PS 3) (Df b (b' - b)) := ⟨_, rfl⟩
    have hsplit : ellF (chart Qf Pf Θ b') - ellF (chart Qf Pf Θ b)
        - fderiv ℝ ellF (chart Qf Pf Θ b)
          (fderiv ℝ redMap ((Qf b Θ, Pf b Θ) : PS 3) (Df b (b' - b)))
        = (ellF (chart Qf Pf Θ b') - ellF (chart Qf Pf Θ b)
          - fderiv ℝ ellF (chart Qf Pf Θ b) (chart Qf Pf Θ b' - chart Qf Pf Θ b))
          + fderiv ℝ ellF (chart Qf Pf Θ b) err := by
      rw [herr, (fderiv ℝ ellF (chart Qf Pf Θ b)).map_sub
        (chart Qf Pf Θ b' - chart Qf Pf Θ b)
        (fderiv ℝ redMap ((Qf b Θ, Pf b Θ) : PS 3) (Df b (b' - b)))]; abel
    rw [hsplit]
    have h3 : ‖fderiv ℝ ellF (chart Qf Pf Θ b) err‖ ≤ Kφ * (M * ‖b' - b‖ ^ 2) :=
      ((fderiv ℝ ellF (chart Qf Pf Θ b)).le_opNorm err).trans
        (mul_le_mul hdK (by rw [herr]; exact hT) (norm_nonneg _) hKφ)
    have h4 : K₂φ * ‖chart Qf Pf Θ b' - chart Qf Pf Θ b‖ ^ 2 ≤ K₂φ * (K * C * ‖b' - b‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hL 2) hK₂φ
    calc _ ≤ ‖ellF (chart Qf Pf Θ b') - ellF (chart Qf Pf Θ b)
          - fderiv ℝ ellF (chart Qf Pf Θ b) (chart Qf Pf Θ b' - chart Qf Pf Θ b)‖
          + ‖fderiv ℝ ellF (chart Qf Pf Θ b) err‖ := norm_add_le _ _
      _ ≤ K₂φ * (K * C * ‖b' - b‖) ^ 2 + Kφ * (M * ‖b' - b‖ ^ 2) := add_le_add (hφ.trans h4) h3
      _ = (K₂φ * (K * C) ^ 2 + Kφ * M) * ‖b' - b‖ ^ 2 := by ring
  obtain ⟨η, hη, Cb, hCb, hasm⟩ := expansion_assembly (B := fun b => ellF (chart Qf Pf Θ b))
    (Tf := Uf) (b₀ := b₀) (d := d) (nx := nx) (ny := ny) hδ'' (by positivity) hU
  have hb₀δ' : ‖b₀ - b₀‖ ≤ δ' := by rw [sub_self, norm_zero]; exact hδ'.le
  refine ⟨Df b₀, (hDf b₀ hb₀δ').1, min η (δ' / 4), lt_min hη (by positivity), Cb, hCb,
    fun ξ x y hξ hx hy => ?_⟩
  have hdξ : ‖ξ • d‖ ≤ 2 * |ξ| := by rw [hdd]; exact norm_offset_le he1 ξ
  have hcol0 : ellF (chart Qf Pf Θ (b₀ + ξ • d)) = 0 := by
    refine ellF_collinear_member (α := α) (β' := fun i => β i + ξ * LongitudinalSign.cvec i)
      he hΘ hr hκ hR hLR ha hF ?_ ?_
    · rw [add_sub_cancel_left]
      have : |ξ| ≤ δ' / 4 := hξ.trans (min_le_right _ _)
      linarith
    · rw [hb₀d, hdd]
      funext i
      show β i • e + ξ • (LongitudinalSign.cvec i • e) = (β i + ξ * LongitudinalSign.cvec i) • e
      rw [add_smul, smul_smul]
  refine ⟨hcol0, ?_⟩
  have h := hasm ξ x y (hξ.trans (min_le_left _ _)) (hx.trans (min_le_left _ _))
    (hy.trans (min_le_left _ _))
  rw [hcol0, sub_zero, hUf, hUf, Real.norm_eq_abs, smul_eq_mul, smul_eq_mul] at h
  exact h

/-- The positive factor between the derivative of `ℓ` and the first variation of the angular
momentum at a collinear configuration `x`. -/
def ellCoeff (x : Fin 3 → ℝ) : ℝ :=
  bigR (J₁ x : ℂ) (J₂ x : ℂ) * (Complex.normSq (J₁ x : ℂ))⁻¹ / (1 + (J₂ x / J₁ x) ^ 2)

lemma ellCoeff_pos {x : Fin 3 → ℝ} (hX : J₁ x ≠ 0) : 0 < ellCoeff x := by
  have hZ : (J₁ x : ℂ) ≠ 0 := by exact_mod_cast hX
  have h1 := bigR_pos (J₂ x : ℂ) hZ
  have h2 : 0 < Complex.normSq (J₁ x : ℂ) := Complex.normSq_pos.mpr hZ
  unfold ellCoeff
  positivity

/-- Jacobi coordinates preserve the inner ℝ product of configurations with centre of mass `0`. -/
lemma jacobi_inner {u v : Fin 3 → ℝ} (hu : u 0 + u 1 + u 2 = 0) (hv : v 0 + v 1 + v 2 = 0) :
    J₁ u * J₁ v + J₂ u * J₂ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  unfold J₁ J₂
  linear_combination ((u 2 - u 0) * (v 2 - v 0)) * b0_sq + (u 1 * v 1) * a0_sq
    + (1 / 2 * v 1) * hu - (1 / 2 * (u 0 + u 2)) * hv

set_option maxHeartbeats 1000000 in
/-- **The derivative of `ℓ` along a Jacobi field is the first variation of the angular
momentum.** Along the collinear base solution, for a Jacobi field `(Y, Y')` (velocity tending
to zero in the past, transverse part of sum zero at time `0`), the derivative of
`ellF ∘ redMap` at the state at time `Θ` in the direction of the field at time `Θ` is
`-ellCoeff x` times the Wronskian of the motion and the transverse part of the field at
time `0`, where `x = ⟪e, Q Θ ·⟫` and `ellCoeff x > 0`. -/
theorem ell_derivative_eq {Q P : ℝ → Fin 3 → Pt} {a : Fin 3 → Pt} {e f : Pt}
    {α β : Fin 3 → ℝ} {Θ r κ' R Vb : ℝ}
    (he : toC e = 1) (hf : toC f = Complex.I) (hΘ : 0 ≤ Θ) (hr : 0 < r) (hκ : 0 < κ')
    (hR : 1 ≤ R) (hLR : 4 * lipK 1 κ' (fun _ : Fin 3 => (1 : ℝ)) ≤ R)
    (ha : ∀ i, a i = α i • e) (hα : α 0 + α 1 + α 2 = 0) (hβ : β 0 + β 1 + β 2 = 0)
    (hq : ∀ t, t ≤ Θ → HasDerivAt Q (P t) t ∧ HasDerivAt P (accel 1 (fun _ => 1) (Q t)) t)
    (hlim : Tendsto P atBot (𝓝 a))
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ' * (R + |t|) ≤ ‖Q t j - Q t i‖)
    (hvb : ∀ t, t ≤ 0 → ‖P t - a‖ ≤ Vb)
    (hfree : ∀ t ∈ Icc 0 Θ, ∀ i j, i ≠ j → r ≤ ‖Q t j - Q t i‖)
    (hq0 : Q 0 = fun i => β i • e)
    {Y Y' : ℝ → Fin 3 → Pt}
    (hY : ∀ t, t ≤ Θ → HasDerivAt Y (Y' t) t ∧
      HasDerivAt Y' (accelD 1 (fun _ => 1) (Q t) (Y t)) t)
    (hYl : Tendsto Y' atBot (𝓝 0)) (hY0 : ∑ k, ⟪f, Y 0 k⟫ = 0) :
    J₁ (fun k => ⟪e, Q Θ k⟫) ≠ 0 ∧
    fderiv ℝ ellF (redMap ((Q Θ, P Θ) : PS 3))
        (fderiv ℝ redMap ((Q Θ, P Θ) : PS 3) ((Y Θ, Y' Θ) : PS 3))
      = -ellCoeff (fun k => ⟪e, Q Θ k⟫)
        * ∑ k, (⟪e, Q 0 k⟫ * ⟪f, Y' 0 k⟫ - ⟪e, P 0 k⟫ * ⟪f, Y 0 k⟫) := by
  have he1 : ‖e‖ = 1 := norm_eq_one_of_toC he
  have hf1 : ‖f‖ = 1 := by rw [← abs_toC, hf, Complex.norm_I]
  have hef : ⟪e, f⟫ = 0 := inner_eq_zero_of_toC he hf
  have hcol := collinear_preserved (G := 1) (m := fun _ : Fin 3 => (1 : ℝ)) (α := α) (β := β)
    he1 hΘ hr (fun t ht => (hq t ht).1) (fun t ht => (hq t ht).2) zero_le_one
    (fun _ => zero_le_one) hκ hR hsep hfree hlim hvb hLR ha (fun i => by rw [hq0])
  have hasum : ∑ i, (fun _ : Fin 3 => (1 : ℝ)) i * ⟪e, a i⟫ = 0 := by
    simp only [Fin.sum_univ_three, ha, inner_smul_unit he1, one_mul]
    linarith
  have hmom := momentum_half_line (G := 1) (m := fun _ : Fin 3 => (1 : ℝ)) hΘ
    (fun t ht => (hq t ht).1) (fun t ht => (hq t ht).2) hlim e hasum
    (by simp only [Fin.sum_univ_three, hq0, inner_smul_unit he1, one_mul]; linarith)
  -- the line motion and the transverse part of the field, for `t ≤ Θ`
  obtain ⟨xl, hxld⟩ : ∃ xl : ℝ → Fin 3 → ℝ, xl = fun t k => ⟪e, Q t k⟫ := ⟨_, rfl⟩
  obtain ⟨xl', hxl'd⟩ : ∃ xl' : ℝ → Fin 3 → ℝ, xl' = fun t k => ⟪e, P t k⟫ := ⟨_, rfl⟩
  have hQx : ∀ t, t ≤ Θ → Q t = fun k => xl t k • e := by
    intro t ht; funext k; rw [hxld]; exact (hcol t ht k).1
  have hx : ∀ t, t ≤ Θ → HasDerivAt xl (xl' t) t := by
    intro t ht
    rw [hxld, hxl'd]
    exact hasDerivAt_inner_components (f := e) (hq t ht).1
  have hx' : ∀ t, t ≤ Θ →
      HasDerivAt xl' (fun i => -pairLap 1 (fun _ => 1) (xl t) (xl t) i) t := by
    intro t ht
    have h := hasDerivAt_inner_components (f := e) (hq t ht).2
    rw [← hxl'd] at h
    convert h using 1
    all_goals try rfl
    funext i
    rw [hQx t ht, accel_line 1 _ (xl t) he1 i, inner_smul_unit he1]
  have htr : ∀ t, t ≤ Θ → HasDerivAt (fun t => fun k => (inner ℝ f (Y t k) : ℝ))
      (fun k => (inner ℝ f (Y' t k) : ℝ)) t ∧
      HasDerivAt (fun t => fun k => (inner ℝ f (Y' t k) : ℝ))
        (fun i => -pairLap 1 (fun _ => 1) (xl t) (fun k => (inner ℝ f (Y t k) : ℝ)) i) t := by
    intro t ht
    have h2 := (hY t ht).2
    rw [hQx t ht] at h2
    exact hasDerivAt_transverse_part he1 hef (hY t ht).1 h2
  -- the transverse sums
  have hS' : ∀ t, t ≤ Θ → HasDerivAt (fun t => ∑ k, (inner ℝ f (Y' t k) : ℝ)) 0 t := by
    intro t ht
    have h := HasDerivAt.sum (u := Finset.univ) (A := fun k t => (inner ℝ f (Y' t k) : ℝ))
      (fun k _ => hasDerivAt_pi.mp (htr t ht).2 k)
    have h0 : ∑ k, -pairLap 1 (fun _ => 1) (xl t) (fun k => (inner ℝ f (Y t k) : ℝ)) k = 0 := by
      rw [Finset.sum_neg_distrib, sum_pairLap_unit, neg_zero]
    rw [h0] at h
    convert h using 1
    all_goals try rfl
  have hcy' : ∀ t, t ≤ Θ → ∑ k, (inner ℝ f (Y' t k) : ℝ) = 0 := by
    intro t ht
    have hT : Tendsto (fun t => ∑ k, (inner ℝ f (Y' t k) : ℝ)) atBot (𝓝 0) := by
      have h1 := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun k _ =>
        (tendsto_pi_nhds.mp (tendsto_transverse_part (f := f) hYl) k)
      simpa using h1
    have hT2 : Tendsto (fun t => ∑ k, (inner ℝ f (Y' t k) : ℝ)) atBot
        (𝓝 (∑ k, (inner ℝ f (Y' t k) : ℝ))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_le_atBot t] with s hs
      exact const_on_Iic hS' s t (hs.trans ht) ht
    exact tendsto_nhds_unique hT2 hT
  have hcy : ∀ t, t ≤ Θ → ∑ k, (inner ℝ f (Y t k) : ℝ) = 0 := by
    have hS : ∀ t, t ≤ Θ → HasDerivAt (fun t => ∑ k, (inner ℝ f (Y t k) : ℝ)) 0 t := by
      intro t ht
      have h := HasDerivAt.sum (u := Finset.univ) (A := fun k t => (inner ℝ f (Y t k) : ℝ))
        (fun k _ => hasDerivAt_pi.mp (htr t ht).1 k)
      rw [hcy' t ht] at h
      convert h using 1
      all_goals try rfl
    intro t ht
    rw [const_on_Iic hS 0 t hΘ ht]
    exact hY0
  -- the Wronskian is constant
  have hWc : ∀ t, t ≤ Θ → HasDerivAt (fun t => wronskian (fun _ => (1 : ℝ)) (xl t) (xl' t)
      (fun k => (inner ℝ f (Y t k) : ℝ)) (fun k => (inner ℝ f (Y' t k) : ℝ))) 0 t := fun t ht =>
    hasDerivAt_wronskian (G := 1) (x' := xl') (y' := fun t k => (inner ℝ f (Y' t k) : ℝ))
      (hx t ht) (hx' t ht) (htr t ht).1 (htr t ht).2
  have hW := const_on_Iic hWc 0 Θ hΘ le_rfl
  simp only [wronskian, one_mul] at hW
  -- the base point
  obtain ⟨x, hxd⟩ : ∃ x : Fin 3 → ℝ, x = fun k => ⟪e, Q Θ k⟫ := ⟨_, rfl⟩
  obtain ⟨x', hx'd⟩ : ∃ x' : Fin 3 → ℝ, x' = fun k => ⟪e, P Θ k⟫ := ⟨_, rfl⟩
  rw [← hxd]
  have hQΘ : Q Θ = fun k => x k • e := by funext k; rw [hxd]; exact (hcol Θ le_rfl k).1
  have hPΘ : P Θ = fun k => x' k • e := by funext k; rw [hx'd]; exact (hcol Θ le_rfl k).2
  have hX : J₁ x ≠ 0 := by
    intro h0
    have h1 := hfree Θ ⟨hΘ, le_rfl⟩ 0 2 (by decide)
    have h2 : x 2 = x 0 := by
      unfold J₁ at h0
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h b0_pos.ne'
      · linarith
    have h3 : Q Θ 2 = Q Θ 0 := by rw [hQΘ]; show x 2 • e = x 0 • e; rw [h2]
    rw [h3, sub_self, norm_zero] at h1
    linarith
  refine ⟨hX, ?_⟩
  have hz : jz₁ (Q Θ) ≠ 0 := jz₁_ne_zero hr (hfree Θ ⟨hΘ, le_rfl⟩ 0 2 (by decide))
  -- Jacobi vectors of the base state
  have z1 : jz₁ (Q Θ) = ((J₁ x : ℝ) : ℂ) := by
    rw [hQΘ]; unfold jz₁ J₁; rw [toC_smul_of_one he, toC_smul_of_one he]; push_cast; ring
  have z2 : jz₂ (Q Θ) = ((J₂ x : ℝ) : ℂ) := by
    rw [hQΘ]; unfold jz₂ J₂; rw [toC_smul_of_one he]; push_cast; ring
  have z4 : jz₂ (-P Θ) = ((-J₂ x' : ℝ) : ℂ) := by
    rw [hPΘ]; unfold jz₂ J₂; rw [Pi.neg_apply, map_neg, toC_smul_of_one he]; push_cast; ring
  -- the line through the base state
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : PS 3, z₀ = (Q Θ, P Θ) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : PS 3, v = (Y Θ, Y' Θ) := ⟨_, rfl⟩
  rw [← hz₀, ← hv]
  have hl : HasDerivAt (fun ε : ℝ => z₀ + ε • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z₀
  have hF : HasFDerivAt redMap (fderiv ℝ redMap z₀) (z₀ + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero, hz₀]
    exact ((contDiffAt_redMap hz).differentiableAt (by norm_num)).hasFDerivAt
  have hg := hF.comp_hasDerivAt (0 : ℝ) hl
  have hgi : ∀ i, HasDerivAt (fun ε : ℝ => redMap (z₀ + ε • v) i) (fderiv ℝ redMap z₀ v i) 0 :=
    fun i => hasDerivAt_pi.mp hg i
  -- the derivative by the chain rule
  have hE : HasDerivAt (fun ε : ℝ => ellF (redMap (z₀ + ε • v)))
      (fderiv ℝ ellF (redMap z₀) (fderiv ℝ redMap z₀ v)) 0 := by
    have hd : HasFDerivAt ellF (fderiv ℝ ellF (redMap z₀)) (redMap (z₀ + (0 : ℝ) • v)) := by
      rw [zero_smul, add_zero]
      exact ((contDiff_ellF.differentiable (by norm_num)) (redMap z₀)).hasFDerivAt
    exact hd.comp_hasDerivAt (0 : ℝ) hg
  -- values at `ε = 0`
  have g0 : redMap (z₀ + (0 : ℝ) • v) = redMap z₀ := by rw [zero_smul, add_zero]
  have hcolz := redMap_collinear he x x'
  rw [← hQΘ, ← hPΘ, ← hz₀] at hcolz
  obtain ⟨v1, v5, v3⟩ := hcolz
  have v0 : redMap z₀ 0 = J₂ x / J₁ x := by
    rw [hz₀]
    show (jz₂ (Q Θ) / jz₁ (Q Θ)).re = _
    rw [z1, z2, ← Complex.ofReal_div, Complex.ofReal_re]
  have v4 : redMap z₀ 4 = -(bigR (J₁ x : ℂ) (J₂ x : ℂ) * J₂ x' / J₁ x) := by
    rw [hz₀]
    show (((bigR (jz₁ (Q Θ)) (jz₂ (Q Θ)) : ℝ) : ℂ) * jz₂ (-P Θ) / jz₁ (Q Θ)).re = _
    rw [z1, z2, z4, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
    ring
  -- the derivative by components
  have hden : (1 + redMap z₀ 0 ^ 2 + redMap z₀ 1 ^ 2) ≠ 0 := by positivity
  have hE2 : HasDerivAt (fun ε : ℝ => ellF (redMap (z₀ + ε • v)))
      (((fderiv ℝ redMap z₀ v 3 + (fderiv ℝ redMap z₀ v 0 * redMap z₀ 5
          + redMap z₀ 0 * fderiv ℝ redMap z₀ v 5)
          - (fderiv ℝ redMap z₀ v 1 * redMap z₀ 4 + redMap z₀ 1 * fderiv ℝ redMap z₀ v 4))
          * (1 + redMap z₀ 0 ^ 2 + redMap z₀ 1 ^ 2)
        - (redMap z₀ 3 + redMap z₀ 0 * redMap z₀ 5 - redMap z₀ 1 * redMap z₀ 4)
          * (0 + (↑2 * redMap z₀ 0 ^ (2 - 1) * fderiv ℝ redMap z₀ v 0)
            + ↑2 * redMap z₀ 1 ^ (2 - 1) * fderiv ℝ redMap z₀ v 1))
        / (1 + redMap z₀ 0 ^ 2 + redMap z₀ 1 ^ 2) ^ 2) 0 := by
    have h := (((hgi 3).fun_add ((hgi 0).fun_mul (hgi 5))).fun_sub
      ((hgi 1).fun_mul (hgi 4))).fun_div
      (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hgi 0).fun_pow 2)).fun_add ((hgi 1).fun_pow 2))
      (by rw [g0]; exact hden)
    rw [g0] at h
    exact h
  have hEq := hE.unique hE2
  -- the derivatives of `y`, `b`, `d` along the line
  obtain ⟨k1, k2, k3⟩ := hasDerivAt_bending_variation he hf x x' (Y Θ) (Y' Θ) hX
  have j1 : ∀ ε : ℝ, jz₁ (z₀ + ε • v).1 = jacobiZ₁ (fun ε k => x k • e + ε • Y Θ k) ε := by
    intro ε
    rw [hz₀, hv]
    show (b0 : ℂ) * (toC (Q Θ 2 + ε • Y Θ 2) - toC (Q Θ 0 + ε • Y Θ 0)) = _
    rw [hQΘ]
    rfl
  have j2 : ∀ ε : ℝ, jz₂ (z₀ + ε • v).1 = jacobiZ₂ (fun ε k => x k • e + ε • Y Θ k) ε := by
    intro ε
    rw [hz₀, hv]
    show (a0 : ℂ) * toC (Q Θ 1 + ε • Y Θ 1) = _
    rw [hQΘ]
    rfl
  have j3 : ∀ ε : ℝ, jz₁ (-(z₀ + ε • v).2)
      = -jacobiZ₁ (fun ε k => x' k • e + ε • Y' Θ k) ε := by
    intro ε
    rw [hz₀, hv]
    show (b0 : ℂ) * (toC (-(P Θ 2 + ε • Y' Θ 2)) - toC (-(P Θ 0 + ε • Y' Θ 0))) = _
    rw [hPΘ, map_neg, map_neg]
    show _ = -((b0 : ℂ) * (toC (x' 2 • e + ε • Y' Θ 2) - toC (x' 0 • e + ε • Y' Θ 0)))
    ring
  have j4 : ∀ ε : ℝ, jz₂ (-(z₀ + ε • v).2)
      = -jacobiZ₂ (fun ε k => x' k • e + ε • Y' Θ k) ε := by
    intro ε
    rw [hz₀, hv]
    show (a0 : ℂ) * toC (-(P Θ 1 + ε • Y' Θ 1)) = _
    rw [hPΘ, map_neg, mul_neg]
    rfl
  have e1 : (fun ε : ℝ => redMap (z₀ + ε • v) 1) = fun ε : ℝ => (toState
      (jacobiZ₁ (fun ε k => x k • e + ε • Y Θ k) ε)
      (jacobiZ₂ (fun ε k => x k • e + ε • Y Θ k) ε)
      (jacobiZ₁ (fun ε k => x' k • e + ε • Y' Θ k) ε)
      (jacobiZ₂ (fun ε k => x' k • e + ε • Y' Θ k) ε)).y := by
    funext ε
    show (jz₂ (z₀ + ε • v).1 / jz₁ (z₀ + ε • v).1).im = _
    rw [j1, j2]
    rfl
  have e3 : (fun ε : ℝ => redMap (z₀ + ε • v) 3) = fun ε : ℝ => -(toState
      (jacobiZ₁ (fun ε k => x k • e + ε • Y Θ k) ε)
      (jacobiZ₂ (fun ε k => x k • e + ε • Y Θ k) ε)
      (jacobiZ₁ (fun ε k => x' k • e + ε • Y' Θ k) ε)
      (jacobiZ₂ (fun ε k => x' k • e + ε • Y' Θ k) ε)).b := by
    funext ε
    show (((bigR (jz₁ (z₀ + ε • v).1) (jz₂ (z₀ + ε • v).1) : ℝ) : ℂ)
      * jz₁ (-(z₀ + ε • v).2) / jz₁ (z₀ + ε • v).1).im = _
    rw [j1, j2, j3, mul_neg, neg_div, Complex.neg_im]
    rfl
  have e5 : (fun ε : ℝ => redMap (z₀ + ε • v) 5) = fun ε : ℝ => -(toState
      (jacobiZ₁ (fun ε k => x k • e + ε • Y Θ k) ε)
      (jacobiZ₂ (fun ε k => x k • e + ε • Y Θ k) ε)
      (jacobiZ₁ (fun ε k => x' k • e + ε • Y' Θ k) ε)
      (jacobiZ₂ (fun ε k => x' k • e + ε • Y' Θ k) ε)).d := by
    funext ε
    show (((bigR (jz₁ (z₀ + ε • v).1) (jz₂ (z₀ + ε • v).1) : ℝ) : ℂ)
      * jz₂ (-(z₀ + ε • v).2) / jz₁ (z₀ + ε • v).1).im = _
    rw [j1, j2, j4, mul_neg, neg_div, Complex.neg_im]
    rfl
  have hg1 := hgi 1
  have hg3 := hgi 3
  have hg5 := hgi 5
  rw [e1] at hg1
  rw [e3] at hg3
  rw [e5] at hg5
  have u1 := hg1.unique k1
  have u3 := hg3.unique k2.neg
  have u5 := hg5.unique k3.neg
  rw [hEq, u1, u3, u5, v1, v3, v5, v0, v4]
  -- the Wronskian at time `Θ` in Jacobi coordinates
  have hWΘ := hW
  rw [hxld, hxl'd] at hWΘ
  try simp only at hWΘ
  rw [← hWΘ]
  have hsx : x 0 + x 1 + x 2 = 0 := by
    have h := (hmom Θ le_rfl).2
    simp only [Fin.sum_univ_three, one_mul] at h
    rw [hxd]; exact h
  have hsx' : x' 0 + x' 1 + x' 2 = 0 := by
    have h := (hmom Θ le_rfl).1
    simp only [Fin.sum_univ_three, one_mul] at h
    rw [hx'd]; exact h
  have hsy : (inner ℝ f (Y Θ 0) : ℝ) + inner ℝ f (Y Θ 1) + inner ℝ f (Y Θ 2) = 0 := by
    have h := hcy Θ le_rfl
    simp only [Fin.sum_univ_three] at h
    exact h
  have hsy' : (inner ℝ f (Y' Θ 0) : ℝ) + inner ℝ f (Y' Θ 1) + inner ℝ f (Y' Θ 2) = 0 := by
    have h := hcy' Θ le_rfl
    simp only [Fin.sum_univ_three] at h
    exact h
  have ji1 := jacobi_inner (u := x) (v := fun k => (inner ℝ f (Y' Θ k) : ℝ)) hsx hsy'
  have ji2 := jacobi_inner (u := x') (v := fun k => (inner ℝ f (Y Θ k) : ℝ)) hsx' hsy
  have hxe : ∀ k, ⟪e, Q Θ k⟫ = x k := fun k => by rw [hxd]
  have hx'e : ∀ k, ⟪e, P Θ k⟫ = x' k := fun k => by rw [hx'd]
  have hWJ : ∑ k, (⟪e, Q Θ k⟫ * ⟪f, Y' Θ k⟫ - ⟪e, P Θ k⟫ * ⟪f, Y Θ k⟫)
      = (J₁ x * J₁ (fun k => (inner ℝ f (Y' Θ k) : ℝ)) + J₂ x * J₂ (fun k => (inner ℝ f (Y' Θ k) : ℝ)))
        - (J₁ x' * J₁ (fun k => (inner ℝ f (Y Θ k) : ℝ))
          + J₂ x' * J₂ (fun k => (inner ℝ f (Y Θ k) : ℝ))) := by
    simp only [Fin.sum_univ_three, hxe, hx'e]
    rw [ji1, ji2]
    ring
  rw [hWJ]
  have hn : Complex.normSq (J₁ x : ℂ) = J₁ x * J₁ x := Complex.normSq_ofReal _
  unfold ellCoeff
  rw [hn]
  have hR0 := bigR_pos (J₂ x : ℂ) (show (J₁ x : ℂ) ≠ 0 by exact_mod_cast hX)
  have hd1 : 1 + (J₂ x / J₁ x) ^ 2 ≠ 0 := by positivity
  field_simp
  try ring

/-- **(B4) Angular momentum on the chart.** In the situation of `chart_bending`, with
`nx = cx • f` and `ny = cy • f` (`cx`, `cy` of sum zero), assume that the Jacobi field of the
base member with value `nx` at time `0` has zero first variation of the angular momentum (`hWx`)
and the one with value `ny` has nonzero first variation (`hWy`). Then there are `G₀ ≠ 0`
(`G₀ = -ellCoeff x * W(ny)` with `ellCoeff x > 0`), `η > 0` and `Cl ≥ 0` such that for
`|ξ|, |x|, |y| ≤ η` the scaled angular momentum `ℓ = (State.ofVec w).ell = ellF w` of the chart
satisfies `ℓ (𝔅 (ξ, 0, 0)) = 0` and `|ℓ (𝔅 (ξ, x, y)) - y G₀| ≤ Cl (|ξ| (|x| + |y|) + x² + y²)`. -/
theorem chart_ell {Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt} {q p : ℝ → Fin 3 → Pt}
    {a : Fin 3 → Pt} {e f : Pt} {α β cx cy : Fin 3 → ℝ} {Θ r κ' R Vb δ C C₂ : ℝ}
    (he : toC e = 1) (hf : toC f = Complex.I) (hΘ : 0 ≤ Θ) (hr : 0 < r) (hκ : 0 < κ')
    (hR : 1 ≤ R) (hLR : 4 * lipK 1 κ' (fun _ : Fin 3 => (1 : ℝ)) ≤ R)
    (ha : ∀ i, a i = α i • e) (hα : α 0 + α 1 + α 2 = 0)
    (hβ : β 0 + β 1 + β 2 = 0) (hδ : 0 < δ) (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂)
    (hF : FamData Qf Pf q p a (fun i => β i • e) Θ r κ' R Vb δ C C₂)
    (hcx : cx 0 + cx 1 + cx 2 = 0) (hcy : cy 0 + cy 1 + cy 2 = 0)
    (hWx : ∀ Y Y' : ℝ → Fin 3 → Pt,
      (∀ t, t ≤ Θ → HasDerivAt Y (Y' t) t ∧
        HasDerivAt Y' (accelD 1 (fun _ => 1) (Qf (fun i => β i • e) t) (Y t)) t) →
      Tendsto Y' atBot (𝓝 0) → Y 0 = (fun k => cx k • f) →
      ∑ k, (⟪e, Qf (fun i => β i • e) 0 k⟫ * ⟪f, Y' 0 k⟫
        - ⟪e, Pf (fun i => β i • e) 0 k⟫ * ⟪f, Y 0 k⟫) = 0)
    (hWy : ∀ Y Y' : ℝ → Fin 3 → Pt,
      (∀ t, t ≤ Θ → HasDerivAt Y (Y' t) t ∧
        HasDerivAt Y' (accelD 1 (fun _ => 1) (Qf (fun i => β i • e) t) (Y t)) t) →
      Tendsto Y' atBot (𝓝 0) → Y 0 = (fun k => cy k • f) →
      ∑ k, (⟪e, Qf (fun i => β i • e) 0 k⟫ * ⟪f, Y' 0 k⟫
        - ⟪e, Pf (fun i => β i • e) 0 k⟫ * ⟪f, Y 0 k⟫) ≠ 0) :
    ∃ G₀ : ℝ, G₀ ≠ 0 ∧ ∃ η : ℝ, 0 < η ∧ ∃ Cl : ℝ, 0 ≤ Cl ∧
      ∀ ξ x y : ℝ, |ξ| ≤ η → |x| ≤ η → |y| ≤ η →
        ellF (chart Qf Pf Θ ((fun i => β i • e) + ξ • (fun i => LongitudinalSign.cvec i • e)))
          = 0 ∧
        |ellF (chart Qf Pf Θ ((fun i => β i • e) + ξ • (fun i => LongitudinalSign.cvec i • e)
            + (x • (fun k => cx k • f) + y • (fun k => cy k • f)))) - y * G₀|
          ≤ Cl * (|ξ| * (|x| + |y|) + x ^ 2 + y ^ 2) := by
  have hf1 : ‖f‖ = 1 := by rw [← abs_toC, hf, Complex.norm_I]
  obtain ⟨D₀, hD₀, η, hη, Cl, hCl, hexp⟩ := chart_ell_expansion he hΘ hr hκ hR hLR ha hδ hC hC₂
    hF (fun k => cx k • f) (fun k => cy k • f)
  obtain ⟨b₀, hb₀d⟩ : ∃ b₀ : Fin 3 → Pt, b₀ = fun i => β i • e := ⟨_, rfl⟩
  rw [← hb₀d] at hF hWx hWy hD₀ hexp ⊢
  have hb₀δ : ‖b₀ - b₀‖ ≤ δ := by rw [sub_self, norm_zero]; exact hδ.le
  obtain ⟨M0, M1, M2, M3, M4, M5, -⟩ := hF.2.1 b₀ hb₀δ
  have hval : ∀ c : Fin 3 → ℝ, c 0 + c 1 + c 2 = 0 → ∃ Y Y' : ℝ → Fin 3 → Pt,
      (∀ t, t ≤ Θ → HasDerivAt Y (Y' t) t ∧
        HasDerivAt Y' (accelD 1 (fun _ => 1) (Qf b₀ t) (Y t)) t) ∧
      Tendsto Y' atBot (𝓝 0) ∧ Y 0 = (fun k => c k • f) ∧
      fderiv ℝ ellF (chart Qf Pf Θ b₀)
        (fderiv ℝ redMap ((Qf b₀ Θ, Pf b₀ Θ) : PS 3) (D₀ (fun k => c k • f)))
      = -ellCoeff (fun k => ⟪e, Qf b₀ Θ k⟫)
        * ∑ k, (⟪e, Qf b₀ 0 k⟫ * ⟪f, Y' 0 k⟫ - ⟪e, Pf b₀ 0 k⟫ * ⟪f, Y 0 k⟫) ∧
      J₁ (fun k => ⟪e, Qf b₀ Θ k⟫) ≠ 0 := by
    intro c hc
    obtain ⟨Y, Y', hY, hY0, hYl⟩ := hF.2.2.2.1 b₀ hb₀δ (fun k => c k • f)
    have hDY := hD₀ Y Y' hY hYl
    have hs : ∑ k, ⟪f, Y 0 k⟫ = 0 := by
      rw [hY0]
      simp only [Fin.sum_univ_three, inner_smul_unit hf1]
      exact hc
    obtain ⟨hX, hEq⟩ := ell_derivative_eq (Q := Qf b₀) (P := Pf b₀) (a := a) (e := e) (f := f)
      (α := α) (β := β) (Θ := Θ) (r := r) (κ' := κ') (R := R) (Vb := Vb)
      he hf hΘ hr hκ hR hLR ha hα hβ M1 M2 M3 M4 M5 (by rw [M0, hb₀d]) hY hYl hs
    refine ⟨Y, Y', hY, hYl, hY0, ?_, hX⟩
    rw [← hY0, ← hDY]
    exact hEq
  obtain ⟨Yx, Yx', hYx, hYxl, hYx0, hUx, -⟩ := hval cx hcx
  obtain ⟨Yy, Yy', hYy, hYyl, hYy0, hUy, hX⟩ := hval cy hcy
  rw [hWx Yx Yx' hYx hYxl hYx0, mul_zero] at hUx
  refine ⟨-ellCoeff (fun k => ⟪e, Qf b₀ Θ k⟫)
      * ∑ k, (⟪e, Qf b₀ 0 k⟫ * ⟪f, Yy' 0 k⟫ - ⟪e, Pf b₀ 0 k⟫ * ⟪f, Yy 0 k⟫),
    mul_ne_zero (neg_ne_zero.mpr (ellCoeff_pos hX).ne') (hWy Yy Yy' hYy hYyl hYy0),
    η, hη, Cl, hCl, fun ξ x y hξ hx hy => ?_⟩
  obtain ⟨h1, h2⟩ := hexp ξ x y hξ hx hy
  rw [hUx, hUy, mul_zero, zero_add] at h2
  exact ⟨h1, h2⟩

/-! ## The adapted chart: the derivative of `ℓ` along the beam -/

lemma hasFDerivAt_of_quadratic {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {L : E →L[ℝ] F} {b : E} {ε M : ℝ}
    (hε : 0 < ε)
    (h : ∀ b', ‖b' - b‖ < ε → ‖g b' - g b - L (b' - b)‖ ≤ M * ‖b' - b‖ ^ 2) :
    HasFDerivAt g L b := by
  refine hasFDerivAt_iff_isLittleO.2 ?_
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  refine Metric.eventually_nhds_iff.2 ⟨min ε (c / (|M| + 1)), lt_min hε (by positivity),
    fun b' hb' => ?_⟩
  rw [dist_eq_norm] at hb'
  have h1 := h b' (hb'.trans_le (min_le_left _ _))
  have h2 : ‖b' - b‖ ≤ c / (|M| + 1) := hb'.le.trans (min_le_right _ _)
  have h3 : M * ‖b' - b‖ ^ 2 ≤ (|M| + 1) * ‖b' - b‖ * ‖b' - b‖ := by
    have := le_abs_self M
    nlinarith [norm_nonneg (b' - b), sq_nonneg ‖b' - b‖]
  have h4 : (|M| + 1) * ‖b' - b‖ ≤ c := by
    rw [le_div_iff₀ (by positivity)] at h2; linarith
  calc ‖g b' - g b - L (b' - b)‖ ≤ (|M| + 1) * ‖b' - b‖ * ‖b' - b‖ := h1.trans h3
    _ ≤ c * ‖b' - b‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)

/-- **The scaled angular momentum of the chart is differentiable** on a ball, with a uniform
quadratic Taylor remainder, and its derivative at a member is the derivative of
`ellF ∘ redMap` applied to the Jacobi map of item 7. -/
theorem ell_chart_deriv {Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt} {q p : ℝ → Fin 3 → Pt}
    {a b₀ : Fin 3 → Pt} {Θ r κ' R Vb δ C C₂ : ℝ} (hΘ : 0 ≤ Θ) (hr : 0 < r) (hδ : 0 < δ)
    (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂) (hF : FamData Qf Pf q p a b₀ Θ r κ' R Vb δ C C₂) :
    ∃ r' > 0, r' ≤ δ ∧ ∃ M' ≥ 0,
      (∀ b b', ‖b - b₀‖ ≤ r' → ‖b' - b₀‖ ≤ r' →
        |ellF (chart Qf Pf Θ b') - ellF (chart Qf Pf Θ b)
          - fderiv ℝ (fun b => ellF (chart Qf Pf Θ b)) b (b' - b)| ≤ M' * ‖b' - b‖ ^ 2) ∧
      ∀ b, ‖b - b₀‖ ≤ r' → ∃ D : (Fin 3 → Pt) →ₗ[ℝ] PS 3, IsJacobiMap Qf Θ b D ∧
        ∀ h, fderiv ℝ (fun b => ellF (chart Qf Pf Θ b)) b h
          = fderiv ℝ ellF (chart Qf Pf Θ b) (fderiv ℝ redMap ((Qf b Θ, Pf b Θ) : PS 3) (D h)) := by
  obtain ⟨δ', hδ', hδ'δ, K, hK, M, hM, hlipc, hexp⟩ := beam_chart_regular hΘ hr hδ hC hC₂ hF
  obtain ⟨ρ, hρ, Kφ, hKφ, K₂φ, hK₂φ, -, hdφ, -, htφ⟩ :=
    local_taylor isOpen_univ (contDiff_ellF.contDiffOn) (mem_univ (chart Qf Pf Θ b₀))
  obtain ⟨δ'', hδ''d⟩ : ∃ δ'', δ'' = min δ' (ρ / (K * C + 1)) := ⟨_, rfl⟩
  have hKC : 0 ≤ K * C := mul_nonneg hK hC
  have hδ'' : 0 < δ'' := by rw [hδ''d]; exact lt_min hδ' (by positivity)
  have hδ''δ' : δ'' ≤ δ' := by rw [hδ''d]; exact min_le_left _ _
  have hin : ∀ b, ‖b - b₀‖ ≤ δ'' → chart Qf Pf Θ b ∈ closedBall (chart Qf Pf Θ b₀) ρ := by
    intro b hb
    rw [mem_closedBall, dist_eq_norm]
    have h1 := hlipc b₀ b (by rw [sub_self, norm_zero]; exact hδ'.le) (hb.trans hδ''δ')
    have h2 : K * C * ‖b - b₀‖ ≤ (K * C + 1) * (ρ / (K * C + 1)) :=
      mul_le_mul (by linarith) (hb.trans (by rw [hδ''d]; exact min_le_right _ _)) (norm_nonneg _)
        (by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at h2
    linarith
  have hex' : ∀ b, ∃ D : (Fin 3 → Pt) →ₗ[ℝ] PS 3, ‖b - b₀‖ ≤ δ' →
      IsJacobiMap Qf Θ b D ∧
      (∀ b', ‖b' - b₀‖ ≤ δ' →
        ‖chart Qf Pf Θ b' - chart Qf Pf Θ b
          - fderiv ℝ redMap ((Qf b Θ, Pf b Θ) : PS 3) (D (b' - b))‖ ≤ M * ‖b' - b‖ ^ 2) := by
    intro b
    by_cases hb : ‖b - b₀‖ ≤ δ'
    · obtain ⟨D, h1, h2, -⟩ := hexp b hb
      exact ⟨D, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose Df hDf using hex'
  obtain ⟨Uf, hUfd⟩ : ∃ Uf : (Fin 3 → Pt) → (Fin 3 → Pt) →L[ℝ] ℝ,
      Uf = fun b => (fderiv ℝ ellF (chart Qf Pf Θ b)).comp
        ((fderiv ℝ redMap ((Qf b Θ, Pf b Θ) : PS 3)).comp
          (LinearMap.toContinuousLinearMap (Df b))) := ⟨_, rfl⟩
  have hUf : ∀ b h, Uf b h
      = fderiv ℝ ellF (chart Qf Pf Θ b) (fderiv ℝ redMap ((Qf b Θ, Pf b Θ) : PS 3) (Df b h)) := by
    intro b h; rw [hUfd]; rfl
  have hU : ∀ b b', ‖b - b₀‖ ≤ δ'' → ‖b' - b₀‖ ≤ δ'' →
      ‖ellF (chart Qf Pf Θ b') - ellF (chart Qf Pf Θ b) - Uf b (b' - b)‖
        ≤ (K₂φ * (K * C) ^ 2 + Kφ * M) * ‖b' - b‖ ^ 2 := by
    intro b b' hb hb'
    have hT := (hDf b (hb.trans hδ''δ')).2 b' (hb'.trans hδ''δ')
    have hφ := htφ _ (hin b hb) _ (hin b' hb')
    have hL := hlipc b b' (hb.trans hδ''δ') (hb'.trans hδ''δ')
    obtain ⟨-, hdK⟩ := hdφ _ (hin b hb)
    rw [hUf]
    obtain ⟨err, herr⟩ : ∃ err, err = chart Qf Pf Θ b' - chart Qf Pf Θ b
        - fderiv ℝ redMap ((Qf b Θ, Pf b Θ) : PS 3) (Df b (b' - b)) := ⟨_, rfl⟩
    have hsplit : ellF (chart Qf Pf Θ b') - ellF (chart Qf Pf Θ b)
        - fderiv ℝ ellF (chart Qf Pf Θ b)
          (fderiv ℝ redMap ((Qf b Θ, Pf b Θ) : PS 3) (Df b (b' - b)))
        = (ellF (chart Qf Pf Θ b') - ellF (chart Qf Pf Θ b)
          - fderiv ℝ ellF (chart Qf Pf Θ b) (chart Qf Pf Θ b' - chart Qf Pf Θ b))
          + fderiv ℝ ellF (chart Qf Pf Θ b) err := by
      rw [herr, (fderiv ℝ ellF (chart Qf Pf Θ b)).map_sub
        (chart Qf Pf Θ b' - chart Qf Pf Θ b)
        (fderiv ℝ redMap ((Qf b Θ, Pf b Θ) : PS 3) (Df b (b' - b)))]; abel
    rw [hsplit]
    have h3 : ‖fderiv ℝ ellF (chart Qf Pf Θ b) err‖ ≤ Kφ * (M * ‖b' - b‖ ^ 2) :=
      ((fderiv ℝ ellF (chart Qf Pf Θ b)).le_opNorm err).trans
        (mul_le_mul hdK (by rw [herr]; exact hT) (norm_nonneg _) hKφ)
    have h4 : K₂φ * ‖chart Qf Pf Θ b' - chart Qf Pf Θ b‖ ^ 2 ≤ K₂φ * (K * C * ‖b' - b‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hL 2) hK₂φ
    calc _ ≤ ‖ellF (chart Qf Pf Θ b') - ellF (chart Qf Pf Θ b)
          - fderiv ℝ ellF (chart Qf Pf Θ b) (chart Qf Pf Θ b' - chart Qf Pf Θ b)‖
          + ‖fderiv ℝ ellF (chart Qf Pf Θ b) err‖ := norm_add_le _ _
      _ ≤ K₂φ * (K * C * ‖b' - b‖) ^ 2 + Kφ * (M * ‖b' - b‖ ^ 2) := add_le_add (hφ.trans h4) h3
      _ = (K₂φ * (K * C) ^ 2 + Kφ * M) * ‖b' - b‖ ^ 2 := by ring
  -- the derivative on the open ball
  have hfd : ∀ b, ‖b - b₀‖ < δ'' → fderiv ℝ (fun b => ellF (chart Qf Pf Θ b)) b = Uf b := by
    intro b hb
    refine (hasFDerivAt_of_quadratic (ε := δ'' - ‖b - b₀‖) (M := K₂φ * (K * C) ^ 2 + Kφ * M)
      (by linarith) fun b' hb' => ?_).fderiv
    refine hU b b' hb.le ?_
    have e1 : b' - b₀ = (b' - b) + (b - b₀) := by abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    linarith
  refine ⟨δ'' / 2, by positivity, by linarith [min_le_left δ' (ρ / (K * C + 1))],
    K₂φ * (K * C) ^ 2 + Kφ * M, by positivity, fun b b' hb hb' => ?_, fun b hb => ?_⟩
  · rw [hfd b (by linarith)]
    have h := hU b b' (by linarith) (by linarith)
    rwa [Real.norm_eq_abs] at h
  · refine ⟨Df b, (hDf b (by linarith)).1, fun h => ?_⟩
    rw [hfd b (by linarith), hUf]

/-- The derivative of `ℓ ∘ 𝔅` at the member `b` in the transverse direction `c • f`. -/
def wfun (Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt) (Θ : ℝ) (f : Pt) (b : Fin 3 → Pt)
    (c : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ (fun b => ellF (chart Qf Pf Θ b)) b (fun k => c k • f)

/-- `wfun` is linear in the coefficient vector. -/
lemma wfun_add_smul (Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt) (Θ : ℝ) (f : Pt) (b : Fin 3 → Pt)
    (c c' : Fin 3 → ℝ) (s : ℝ) :
    wfun Qf Pf Θ f b (fun k => c k + s * c' k) = wfun Qf Pf Θ f b c + s * wfun Qf Pf Θ f b c' := by
  unfold wfun
  have e : (fun k => (c k + s * c' k) • f) = (fun k => c k • f) + s • (fun k => c' k • f) := by
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, add_smul, mul_smul]
  rw [e, map_add, map_smul, smul_eq_mul]

lemma wfun_smul (Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt) (Θ : ℝ) (f : Pt) (b : Fin 3 → Pt)
    (c : Fin 3 → ℝ) (s : ℝ) :
    wfun Qf Pf Θ f b (fun k => s * c k) = s * wfun Qf Pf Θ f b c := by
  unfold wfun
  have e : (fun k => (s * c k) • f) = s • (fun k => c k • f) := by
    funext k
    simp only [Pi.smul_apply, mul_smul]
  rw [e, map_smul, smul_eq_mul]

lemma norm_coeff_smul_le {f : Pt} (hf : ‖f‖ = 1) (c : Fin 3 → ℝ) :
    ‖(fun k => c k • f : Fin 3 → Pt)‖ ≤ ‖c‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg c)).2 fun k => ?_
  rw [norm_smul, hf, mul_one]
  exact norm_le_pi_norm c k

/-- **(R1) `wfun` is Lipschitz along the collinear line.** -/
theorem wfun_lip {Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt} {q p : ℝ → Fin 3 → Pt}
    {a b₀ d : Fin 3 → Pt} {f : Pt} {Θ r κ' R Vb δ C C₂ : ℝ} (hΘ : 0 ≤ Θ) (hr : 0 < r)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂) (hf : ‖f‖ = 1) (hd : ‖d‖ ≤ 2)
    (hF : FamData Qf Pf q p a b₀ Θ r κ' R Vb δ C C₂) :
    ∃ η > 0, ∃ Mw ≥ 0, ∀ ξ ξ' : ℝ, |ξ| ≤ η → |ξ'| ≤ η → ∀ c : Fin 3 → ℝ,
      |wfun Qf Pf Θ f (b₀ + ξ • d) c - wfun Qf Pf Θ f (b₀ + ξ' • d) c|
        ≤ Mw * |ξ - ξ'| * ‖c‖ := by
  obtain ⟨r', hr', -, M', hM', hT, -⟩ := ell_chart_deriv hΘ hr hδ hC hC₂ hF
  refine ⟨r' / 8, by positivity, 12 * M', by positivity, fun ξ ξ' hξ hξ' c => ?_⟩
  have hb : ∀ ξ : ℝ, |ξ| ≤ r' / 8 → ‖b₀ + ξ • d - b₀‖ ≤ r' / 4 := by
    intro ξ hξ
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have := mul_le_mul hξ hd (norm_nonneg _) (by positivity)
    linarith
  have h := lin_diff (B := fun b => ellF (chart Qf Pf Θ b))
    (Tf := fun b => (fderiv ℝ (fun b => ellF (chart Qf Pf Θ b)) b).toLinearMap) hM'
    (fun b b' hb hb' => by have h1 := hT b b' hb hb'; rw [← Real.norm_eq_abs] at h1; exact h1)
    (hb ξ' hξ') (hb ξ hξ) (fun k => c k • f)
  have e1 : b₀ + ξ • d - (b₀ + ξ' • d) = (ξ - ξ') • d := by rw [sub_smul]; abel
  rw [e1, norm_smul, Real.norm_eq_abs] at h
  have h2 : ‖(fun k => c k • f : Fin 3 → Pt)‖ ≤ ‖c‖ := norm_coeff_smul_le hf c
  rw [← Real.norm_eq_abs]
  calc ‖wfun Qf Pf Θ f (b₀ + ξ • d) c - wfun Qf Pf Θ f (b₀ + ξ' • d) c‖
      ≤ 6 * M' * (|ξ - ξ'| * ‖d‖) * ‖(fun k => c k • f : Fin 3 → Pt)‖ := h
    _ ≤ 6 * M' * (|ξ - ξ'| * 2) * ‖c‖ := by gcongr
    _ = 12 * M' * |ξ - ξ'| * ‖c‖ := by ring

/-- **`wfun` at the base member is `-ellCoeff` times the Wronskian.** -/
theorem wfun_eq_wronskian {Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt} {q p : ℝ → Fin 3 → Pt}
    {a : Fin 3 → Pt} {e f : Pt} {α β c : Fin 3 → ℝ} {Θ r κ' R Vb δ C C₂ : ℝ}
    (he : toC e = 1) (hf : toC f = Complex.I) (hΘ : 0 ≤ Θ) (hr : 0 < r) (hκ : 0 < κ')
    (hR : 1 ≤ R) (hLR : 4 * lipK 1 κ' (fun _ : Fin 3 => (1 : ℝ)) ≤ R)
    (ha : ∀ i, a i = α i • e) (hα : α 0 + α 1 + α 2 = 0)
    (hβ : β 0 + β 1 + β 2 = 0) (hδ : 0 < δ) (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂)
    (hF : FamData Qf Pf q p a (fun i => β i • e) Θ r κ' R Vb δ C C₂)
    (hc : c 0 + c 1 + c 2 = 0) {Y Y' : ℝ → Fin 3 → Pt}
    (hY : ∀ t, t ≤ Θ → HasDerivAt Y (Y' t) t ∧
      HasDerivAt Y' (accelD 1 (fun _ => 1) (Qf (fun i => β i • e) t) (Y t)) t)
    (hYl : Tendsto Y' atBot (𝓝 0)) (hY0 : Y 0 = fun k => c k • f) :
    J₁ (fun k => ⟪e, Qf (fun i => β i • e) Θ k⟫) ≠ 0 ∧
    wfun Qf Pf Θ f (fun i => β i • e) c
      = -ellCoeff (fun k => ⟪e, Qf (fun i => β i • e) Θ k⟫)
        * ∑ k, (⟪e, Qf (fun i => β i • e) 0 k⟫ * ⟪f, Y' 0 k⟫
          - ⟪e, Pf (fun i => β i • e) 0 k⟫ * ⟪f, Y 0 k⟫) := by
  have hf1 : ‖f‖ = 1 := by rw [← abs_toC, hf, Complex.norm_I]
  obtain ⟨b₀, hb₀d⟩ : ∃ b₀ : Fin 3 → Pt, b₀ = fun i => β i • e := ⟨_, rfl⟩
  rw [← hb₀d] at hF hY ⊢
  obtain ⟨r', hr', -, M', -, -, hD⟩ := ell_chart_deriv hΘ hr hδ hC hC₂ hF
  have hb₀δ : ‖b₀ - b₀‖ ≤ δ := by rw [sub_self, norm_zero]; exact hδ.le
  obtain ⟨M0, M1, M2, M3, M4, M5, -⟩ := hF.2.1 b₀ hb₀δ
  obtain ⟨D, hDJ, hDe⟩ := hD b₀ (by rw [sub_self, norm_zero]; exact hr'.le)
  have hDY := hDJ Y Y' hY hYl
  have hs : ∑ k, ⟪f, Y 0 k⟫ = 0 := by
    rw [hY0]
    simp only [Fin.sum_univ_three, inner_smul_unit hf1]
    exact hc
  obtain ⟨hX, hEq⟩ := ell_derivative_eq (Q := Qf b₀) (P := Pf b₀) (a := a) (e := e) (f := f)
    (α := α) (β := β) (Θ := Θ) (r := r) (κ' := κ') (R := R) (Vb := Vb)
    he hf hΘ hr hκ hR hLR ha hα hβ M1 M2 M3 M4 M5 (by rw [M0, hb₀d]) hY hYl hs
  refine ⟨hX, ?_⟩
  unfold wfun
  rw [hDe, ← hY0, ← hDY]
  exact hEq

/-- **(R2) Base directions.** A linear functional on the coefficient vectors of sum zero that is
not identically zero there has a nonzero kernel vector and a vector where it does not vanish. -/
lemma exists_cx_cy {w : (Fin 3 → ℝ) → ℝ}
    (hlin : ∀ c c' : Fin 3 → ℝ, ∀ s : ℝ, w (fun k => c k + s * c' k) = w c + s * w c')
    (hnd : ∃ c : Fin 3 → ℝ, c 0 + c 1 + c 2 = 0 ∧ w c ≠ 0) :
    ∃ cx cy : Fin 3 → ℝ, cx 0 + cx 1 + cx 2 = 0 ∧ cy 0 + cy 1 + cy 2 = 0 ∧ cx ≠ 0 ∧
      w cx = 0 ∧ w cy ≠ 0 := by
  obtain ⟨c, hc, hwc⟩ := hnd
  let u₁ : Fin 3 → ℝ := ![1, -1, 0]
  let u₂ : Fin 3 → ℝ := ![0, 1, -1]
  have hw0 : w 0 = 0 := by
    have h := hlin 0 0 1
    have e : (fun k => (0 : Fin 3 → ℝ) k + 1 * (0 : Fin 3 → ℝ) k) = 0 := by funext k; simp
    rw [e] at h
    linarith
  -- `c = c 0 • u₁ - c 2 • u₂`
  have hcu : c = fun k => (fun k => c 0 * u₁ k) k + (-c 2) * u₂ k := by
    funext k
    fin_cases k
    · show c 0 = c 0 * 1 + -c 2 * 0; ring
    · show c 1 = c 0 * (-1) + -c 2 * 1; linarith
    · show c 2 = c 0 * 0 + -c 2 * (-1); ring
  have hsm : ∀ (s : ℝ) (v : Fin 3 → ℝ), w (fun k => s * v k) = s * w v := by
    intro s v
    have h := hlin 0 v s
    have e : (fun k => (0 : Fin 3 → ℝ) k + s * v k) = fun k => s * v k := by funext k; simp
    rw [e, hw0, zero_add] at h
    exact h
  have hwc' : w c = c 0 * w u₁ + -c 2 * w u₂ := by
    conv_lhs => rw [hcu]
    rw [hlin, hsm]
  have hne : w u₁ ≠ 0 ∨ w u₂ ≠ 0 := by
    by_contra h
    push_neg at h
    rw [h.1, h.2] at hwc'
    exact hwc (by rw [hwc']; ring)
  refine ⟨fun k => (fun k => w u₂ * u₁ k) k + (-w u₁) * u₂ k,
    if w u₁ ≠ 0 then u₁ else u₂, ?_, ?_, ?_, ?_, ?_⟩
  · show w u₂ * 1 + -w u₁ * 0 + (w u₂ * (-1) + -w u₁ * 1) + (w u₂ * 0 + -w u₁ * (-1)) = 0
    ring
  · split_ifs
    · show (1 : ℝ) + -1 + 0 = 0; norm_num
    · show (0 : ℝ) + 1 + -1 = 0; norm_num
  · intro h0
    have h1 := congrFun h0 0
    have h2 := congrFun h0 2
    simp only [Pi.zero_apply] at h1 h2
    change w u₂ * 1 + -w u₁ * 0 = 0 at h1
    change w u₂ * 0 + -w u₁ * (-1) = 0 at h2
    rcases hne with h | h
    · exact h (by linarith)
    · exact h (by linarith)
  · rw [hlin, hsm]; ring
  · split_ifs with h
    · exact h
    · rcases hne with h' | h'
      · exact absurd h' h
      · exact h'

/-! ## (R3) The adapted chart -/

/-- The slope `ρ(ξ) = -w_ξ(cx) / w_ξ(cy)` that removes the linear term in `x` of `ℓ`. -/
def rhoF (Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt) (Θ : ℝ) (f : Pt) (b₀ d : Fin 3 → Pt)
    (cx cy : Fin 3 → ℝ) (ξ : ℝ) : ℝ :=
  -wfun Qf Pf Θ f (b₀ + ξ • d) cx / wfun Qf Pf Θ f (b₀ + ξ • d) cy

/-- The configuration of the adapted chart. -/
def adPoint (Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt) (Θ : ℝ) (f : Pt) (b₀ d : Fin 3 → Pt)
    (cx cy : Fin 3 → ℝ) (ξ x y : ℝ) : Fin 3 → Pt :=
  b₀ + ξ • d + (x • (fun k => (cx k + rhoF Qf Pf Θ f b₀ d cx cy ξ * cy k) • f)
    + y • (fun k => cy k • f))

/-- The adapted chart `𝔅(ξ, x, y)`. -/
def adChart (Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt) (Θ : ℝ) (f : Pt) (b₀ d : Fin 3 → Pt)
    (cx cy : Fin 3 → ℝ) (ξ x y : ℝ) : Fin 6 → ℝ :=
  chart Qf Pf Θ (adPoint Qf Pf Θ f b₀ d cx cy ξ x y)

lemma adPoint_zero (Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt) (Θ : ℝ) (f : Pt) (b₀ d : Fin 3 → Pt)
    (cx cy : Fin 3 → ℝ) (ξ : ℝ) : adPoint Qf Pf Θ f b₀ d cx cy ξ 0 0 = b₀ + ξ • d := by
  unfold adPoint
  rw [zero_smul, zero_smul, add_zero, add_zero]

/-- The two transverse directions of the adapted chart, with their norms. -/
lemma adPoint_sub (Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt) (Θ : ℝ) (f : Pt) (b₀ d : Fin 3 → Pt)
    (cx cy : Fin 3 → ℝ) (ξ x y : ℝ) :
    adPoint Qf Pf Θ f b₀ d cx cy ξ x y - (b₀ + ξ • d)
      = x • (fun k => (cx k + rhoF Qf Pf Θ f b₀ d cx cy ξ * cy k) • f)
        + y • (fun k => cy k • f) := by
  unfold adPoint; abel

lemma norm_dir_le {f : Pt} (hf : ‖f‖ = 1) (cx cy : Fin 3 → ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (x y : ℝ) :
    ‖x • (fun k => (cx k + ρ * cy k) • f : Fin 3 → Pt) + y • (fun k => cy k • f)‖
      ≤ (|x| + |y|) * (‖cx‖ + ‖cy‖) := by
  have h1 : ‖(fun k => (cx k + ρ * cy k) • f : Fin 3 → Pt)‖ ≤ ‖cx‖ + ‖cy‖ := by
    refine (norm_coeff_smul_le hf _).trans ?_
    have e : (fun k => cx k + ρ * cy k) = cx + ρ • cy := by funext k; rfl
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_right hρ (norm_nonneg cy)
    linarith
  have h2 : ‖(fun k => cy k • f : Fin 3 → Pt)‖ ≤ ‖cx‖ + ‖cy‖ :=
    (norm_coeff_smul_le hf cy).trans (by linarith [norm_nonneg cx])
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have := mul_le_mul_of_nonneg_left h1 (abs_nonneg x)
  have := mul_le_mul_of_nonneg_left h2 (abs_nonneg y)
  linarith

/-- Properties of a quotient `-wx/wy` of two Lipschitz functions with `wx 0 = 0 ≠ wy 0`. -/
lemma rho_props {wx wy : ℝ → ℝ} {η₀ A : ℝ} (hη₀ : 0 < η₀) (hA : 0 ≤ A)
    (hx : ∀ ξ ξ', |ξ| ≤ η₀ → |ξ'| ≤ η₀ → |wx ξ - wx ξ'| ≤ A * |ξ - ξ'|)
    (hy : ∀ ξ ξ', |ξ| ≤ η₀ → |ξ'| ≤ η₀ → |wy ξ - wy ξ'| ≤ A * |ξ - ξ'|)
    (hx0 : wx 0 = 0) (hy0 : wy 0 ≠ 0) :
    ∃ η > 0, η ≤ η₀ ∧ ∃ Cρ ≥ 0,
      (∀ ξ, |ξ| ≤ η → |wy 0| / 2 ≤ |wy ξ| ∧ 0 < wy 0 * wy ξ ∧
        |-wx ξ / wy ξ| ≤ Cρ * |ξ| ∧ |-wx ξ / wy ξ| ≤ 1) ∧
      ContinuousOn wy (Icc (-η) η) ∧ ContinuousOn (fun ξ => -wx ξ / wy ξ) (Icc (-η) η) := by
  have hg : 0 < |wy 0| := abs_pos.mpr hy0
  obtain ⟨η, hηd⟩ : ∃ η, η = min η₀ (|wy 0| / (2 * (A + 1))) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηd]; exact lt_min hη₀ (by positivity)
  have hηη₀ : η ≤ η₀ := by rw [hηd]; exact min_le_left _ _
  have hηg : η * (2 * (A + 1)) ≤ |wy 0| := by
    have h := min_le_right η₀ (|wy 0| / (2 * (A + 1)))
    rw [← hηd, le_div_iff₀ (by positivity)] at h
    exact h
  have h0 : |(0 : ℝ)| ≤ η₀ := by rw [abs_zero]; exact hη₀.le
  have key : ∀ ξ, |ξ| ≤ η → |wy 0| / 2 ≤ |wy ξ| ∧ 0 < wy 0 * wy ξ ∧
      |-wx ξ / wy ξ| ≤ 2 * A / |wy 0| * |ξ| ∧ |-wx ξ / wy ξ| ≤ 1 := by
    intro ξ hξ
    have hξ0 : |ξ| ≤ η₀ := hξ.trans hηη₀
    have h1 := hy ξ 0 hξ0 h0
    have h2 := hx ξ 0 hξ0 h0
    rw [sub_zero] at h1 h2
    rw [hx0, sub_zero] at h2
    have hAξ : A * |ξ| ≤ |wy 0| / 2 * (A / (A + 1)) := by
      have : A * |ξ| ≤ A * η := mul_le_mul_of_nonneg_left hξ hA
      have e : |wy 0| / 2 * (A / (A + 1)) = A * (|wy 0| / (2 * (A + 1))) := by
        field_simp; try ring
      rw [e]
      refine this.trans (mul_le_mul_of_nonneg_left ?_ hA)
      rw [le_div_iff₀ (by positivity)]; exact hηg
    have hAA : A / (A + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hAξ' : A * |ξ| ≤ |wy 0| / 2 := by
      have := mul_le_mul_of_nonneg_left hAA (by positivity : 0 ≤ |wy 0| / 2)
      linarith
    have hwy : |wy 0| / 2 ≤ |wy ξ| := by
      have := abs_sub_abs_le_abs_sub (wy 0) (wy ξ)
      rw [abs_sub_comm] at this
      linarith
    have hwy0 : 0 < |wy ξ| := by linarith
    refine ⟨hwy, ?_, ?_, ?_⟩
    · have e : wy 0 * wy ξ = wy 0 * wy 0 + wy 0 * (wy ξ - wy 0) := by ring
      have h3 : |wy 0 * (wy ξ - wy 0)| ≤ |wy 0| * (|wy 0| / 2) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h1.trans hAξ') (abs_nonneg _)
      have h4 : wy 0 * wy 0 = |wy 0| * |wy 0| := by rw [← abs_mul, abs_mul_self]
      rw [e, h4]
      have := neg_abs_le (wy 0 * (wy ξ - wy 0))
      nlinarith
    · rw [abs_div, abs_neg, div_le_iff₀ hwy0]
      calc |wx ξ| ≤ A * |ξ| := h2
        _ = 2 * A / |wy 0| * |ξ| * (|wy 0| / 2) := by field_simp; try ring
        _ ≤ 2 * A / |wy 0| * |ξ| * |wy ξ| := mul_le_mul_of_nonneg_left hwy (by positivity)
    · rw [abs_div, abs_neg, div_le_one hwy0]
      linarith
  have hcy : ContinuousOn wy (Icc (-η) η) := by
    have hL : LipschitzOnWith (Real.toNNReal A) wy (Icc (-η) η) :=
      LipschitzOnWith.of_dist_le' fun u hu v hv => by
        rw [Real.dist_eq, Real.dist_eq]
        exact hy u v ((abs_le.mpr hu).trans hηη₀) ((abs_le.mpr hv).trans hηη₀)
    exact hL.continuousOn
  have hcx : ContinuousOn wx (Icc (-η) η) := by
    have hL : LipschitzOnWith (Real.toNNReal A) wx (Icc (-η) η) :=
      LipschitzOnWith.of_dist_le' fun u hu v hv => by
        rw [Real.dist_eq, Real.dist_eq]
        exact hx u v ((abs_le.mpr hu).trans hηη₀) ((abs_le.mpr hv).trans hηη₀)
    exact hL.continuousOn
  refine ⟨η, hη, hηη₀, 2 * A / |wy 0|, by positivity, key, hcy, ?_⟩
  exact hcx.neg.div hcy fun ξ hξ => by
    have := (key ξ (abs_le.mpr hξ)).1
    intro h0
    rw [h0, abs_zero] at this
    linarith

/-- **(e) The energy relation is positive at positive energy.** For a member `b` of the ball
with centre of mass `0`, `G` of the chart point is `N r h` (`Reduced.toState_G`), so it is
positive when the physical energy `h` (in Jacobi vectors, `Reduced.energy`; reversing the
velocities does not change it) is positive. -/
theorem chart_G_pos {Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt} {q p : ℝ → Fin 3 → Pt}
    {a b₀ : Fin 3 → Pt} {e : Pt} {α : Fin 3 → ℝ} {Θ r κ' R Vb δ C C₂ : ℝ}
    (hΘ : 0 ≤ Θ) (hr : 0 < r) (ha : ∀ i, a i = α i • e) (hα : α 0 + α 1 + α 2 = 0)
    (hF : FamData Qf Pf q p a b₀ Θ r κ' R Vb δ C C₂) {b : Fin 3 → Pt} (hb : ‖b - b₀‖ ≤ δ)
    (hb0 : b 0 + b 1 + b 2 = 0)
    (hE : 0 < energy (jacobiZ₁ (Qf b) Θ) (jacobiZ₂ (Qf b) Θ)
      (jacobiZ₁ (fun u i => -Pf b u i) Θ) (jacobiZ₂ (fun u i => -Pf b u i) Θ)) :
    0 < (State.ofVec (chart Qf Pf Θ b)).G := by
  obtain ⟨M0, M1, M2, -, -, M5, -⟩ := hF.2.1 b hb
  -- the centre of mass at time `Θ`
  have hcm : ∀ c : Pt, ∑ i, (fun _ : Fin 3 => (1 : ℝ)) i * ⟪c, Qf b Θ i⟫ = 0 := by
    intro c
    have hA : ∑ i, (fun _ : Fin 3 => (1 : ℝ)) i * ⟪c, a i⟫ = 0 := by
      simp only [Fin.sum_univ_three, ha, inner_smul_right, one_mul]
      have : α 0 * ⟪c, e⟫ + α 1 * ⟪c, e⟫ + α 2 * ⟪c, e⟫ = (α 0 + α 1 + α 2) * ⟪c, e⟫ := by ring
      rw [this, hα, zero_mul]
    have h0 : ∑ i, (fun _ : Fin 3 => (1 : ℝ)) i * ⟪c, Qf b 0 i⟫ = 0 := by
      simp only [Fin.sum_univ_three, M0, one_mul]
      rw [← inner_add_right, ← inner_add_right, hb0, inner_zero_right]
    exact (momentum_half_line (G := 1) (m := fun _ : Fin 3 => (1 : ℝ)) hΘ
      (fun t ht => (M1 t ht).1) (fun t ht => (M1 t ht).2) M2 c hA h0 Θ le_rfl).2
  have hsum : Qf b Θ 0 + Qf b Θ 1 + Qf b Θ 2 = 0 := by
    have h := hcm (Qf b Θ 0 + Qf b Θ 1 + Qf b Θ 2)
    simp only [Fin.sum_univ_three, one_mul] at h
    rw [← inner_add_right, ← inner_add_right] at h
    exact inner_self_eq_zero.mp h
  have hsC : toC (Qf b Θ 0) + toC (Qf b Θ 1) + toC (Qf b Θ 2) = 0 := by
    rw [← map_add, ← map_add, hsum, map_zero]
  have ha2 : (a0 : ℂ) * a0 = 3 / 2 := by
    rw [← Complex.ofReal_mul, ← sq, a0_sq]; norm_num
  have hb2 : (b0 : ℂ) * b0 = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← sq, b0_sq]; norm_num
  have hne : ∀ i j : Fin 3, i ≠ j → toC (Qf b Θ j) - toC (Qf b Θ i) ≠ 0 := by
    intro i j hij h0
    have h1 := M5 Θ ⟨hΘ, le_rfl⟩ i j hij
    have h2 : Qf b Θ j - Qf b Θ i = 0 := toC_injective (by rw [map_sub, h0, map_zero])
    rw [h2, norm_zero] at h1
    linarith
  have h0 : jacobiZ₁ (Qf b) Θ ≠ 0 := by
    intro h
    unfold jacobiZ₁ at h
    rcases mul_eq_zero.mp h with h' | h'
    · exact b0_pos.ne' (Complex.ofReal_eq_zero.mp h')
    · exact hne 0 2 (by decide) h'
  have hA : (a0 : ℂ) * jacobiZ₂ (Qf b) Θ + b0 * jacobiZ₁ (Qf b) Θ ≠ 0 := by
    have e : (a0 : ℂ) * jacobiZ₂ (Qf b) Θ + b0 * jacobiZ₁ (Qf b) Θ
        = toC (Qf b Θ 1) - toC (Qf b Θ 0) := by
      unfold jacobiZ₁ jacobiZ₂
      linear_combination (toC (Qf b Θ 1)) * ha2 + (toC (Qf b Θ 2) - toC (Qf b Θ 0)) * hb2
        + (1 / 2 : ℂ) * hsC
    rw [e]; exact hne 0 1 (by decide)
  have hB : (a0 : ℂ) * jacobiZ₂ (Qf b) Θ - b0 * jacobiZ₁ (Qf b) Θ ≠ 0 := by
    have e : (a0 : ℂ) * jacobiZ₂ (Qf b) Θ - b0 * jacobiZ₁ (Qf b) Θ
        = toC (Qf b Θ 1) - toC (Qf b Θ 2) := by
      unfold jacobiZ₁ jacobiZ₂
      linear_combination (toC (Qf b Θ 1)) * ha2 - (toC (Qf b Θ 2) - toC (Qf b Θ 0)) * hb2
        + (1 / 2 : ℂ) * hsC
    rw [e]; exact hne 2 1 (by decide)
  show 0 < (revState (Qf b) (Pf b) Θ).G
  unfold revState
  rw [toState_G _ _ h0 hA hB]
  have hN := (toState (jacobiZ₁ (Qf b) Θ) (jacobiZ₂ (Qf b) Θ)
    (jacobiZ₁ (fun u i => -Pf b u i) Θ) (jacobiZ₂ (fun u i => -Pf b u i) Θ)).N_pos
  have hS := size_pos (jacobiZ₂ (Qf b) Θ) h0
  positivity

lemma adPoint_split (Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt) (Θ : ℝ) (f : Pt)
    (b₀ d : Fin 3 → Pt) (cx cy : Fin 3 → ℝ) (ξ x y : ℝ) :
    adPoint Qf Pf Θ f b₀ d cx cy ξ x y = b₀ + ξ • d + (x • (fun k => cx k • f)
      + (x * rhoF Qf Pf Θ f b₀ d cx cy ξ + y) • (fun k => cy k • f)) := by
  unfold adPoint
  congr 1
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_smul, ← add_smul]
  congr 1
  ring

set_option maxHeartbeats 4000000 in
/-- **(R3) The adapted chart.** In the situation of `chart_bending` and `chart_sign`
(`b₀ = β • e`, `d = cvec • e`, first axis `e`, second axis `f`), assume that the derivative
`w₀ = wfun Qf Pf Θ f b₀` of `ℓ ∘ 𝔅` is not identically zero on the transverse coefficient
vectors of sum zero (`hnd`). Then there are coefficient vectors `cx ≠ 0`, `cy` of sum zero with
`w₀ cx = 0 ≠ w₀ cy`, a box radius `η`, the bending constant `Z₀ ≠ 0` and constants such that,
with `ρ = rhoF … cx cy` and `𝔅 = adChart … cx cy`:
`ρ 0 = 0`, `ρ` is continuous and `|ρ ξ| ≤ Cρ |ξ|`;
(a) `𝔅` and its unstable coordinates are continuous on the box;
(b) `g ξ = wfun … (b₀ + ξ • d) cy` is continuous, `|g ξ| ≥ |g 0| / 2`, `g 0 * g ξ > 0`, and
`|ℓ (𝔅 (ξ, x, y)) - y g ξ| ≤ Cl (x² + y²)`;
(c) `‖bzL (𝔅 (ξ, x, y)) - x Z₀‖ ≤ Cz (|ξ| |x| + |y| + x²)`;
(d) strict signs of `sgn Φ` on the collinear line for `0 < ξ ≤ ξ₁`, the Lipschitz bound
`|sgn Φ (𝔅 (ξ, x, y)) - sgn Φ (𝔅 (ξ, 0, 0))| ≤ LΛ (|x| + |y|)`, and the uniform signs at
`±ξ₀`;
(e) `𝔅 (0, 0, 0)` is the base chart point, and `G > 0` at every chart point of positive energy. -/
theorem adapted_chart {Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt} {q p : ℝ → Fin 3 → Pt}
    {a : Fin 3 → Pt} {e f : Pt} {α β : Fin 3 → ℝ} {Θ r κ' R Vb δ C C₂ L : ℝ} {Φ : E2 → E4}
    (he : toC e = 1) (hf : toC f = Complex.I) (hΘ : 0 ≤ Θ) (hr : 0 < r) (hκ : 0 < κ')
    (hR : 1 ≤ R) (hLR : 4 * lipK 1 κ' (fun _ : Fin 3 => (1 : ℝ)) ≤ R)
    (hθ : 2 * lipK 1 κ' (fun _ : Fin 3 => (1 : ℝ)) / R < 3 / 2)
    (ha : ∀ i, a i = α i • e) (hα : α 0 + α 1 + α 2 = 0) (hα0 : α ≠ 0)
    (hβ : β 0 + β 1 + β 2 = 0) (hβ₀ : β 0 < β 1) (hβ₁ : β 1 < β 2)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂)
    (hF : FamData Qf Pf q p a (fun i => β i • e) Θ r κ' R Vb δ C C₂)
    (hcone : ∀ b, ‖b - (fun i => β i • e)‖ ≤ δ →
      ‖chart Qf Pf Θ b - Eplus.toVec‖ ≤ CollinearSign.coneRadius)
    (hL : 0 ≤ L) (hLK : L * (2 * CollinearSign.coneK) < 1)
    (hΦ : ∀ u v, ‖Φ u - Φ v‖ ≤ L * ‖u - v‖)
    (hgraph : (frame (chart Qf Pf Θ (fun i => β i • e) - Eplus.toVec)).2
      = Φ (frame (chart Qf Pf Θ (fun i => β i • e) - Eplus.toVec)).1)
    (hnd : ∃ c : Fin 3 → ℝ, c 0 + c 1 + c 2 = 0 ∧ wfun Qf Pf Θ f (fun i => β i • e) c ≠ 0) :
    ∃ cx cy : Fin 3 → ℝ, cx 0 + cx 1 + cx 2 = 0 ∧ cy 0 + cy 1 + cy 2 = 0 ∧ cx ≠ 0 ∧
      wfun Qf Pf Θ f (fun i => β i • e) cx = 0 ∧ wfun Qf Pf Θ f (fun i => β i • e) cy ≠ 0 ∧
    ∃ η : ℝ, 0 < η ∧ ∃ Z₀ : ℂ, Z₀ ≠ 0 ∧ ∃ Cρ Cl Cz LΛ : ℝ, 0 ≤ Cρ ∧ 0 ≤ Cl ∧ 0 ≤ Cz ∧
      0 ≤ LΛ ∧ ∃ ξ₁ : ℝ, 0 < ξ₁ ∧ ξ₁ ≤ η ∧
    -- the slope
    (rhoF Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e) cx cy 0 = 0 ∧
      ContinuousOn (rhoF Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e)
        cx cy) (Icc (-η) η) ∧
      ∀ ξ, |ξ| ≤ η → |rhoF Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e)
        cx cy ξ| ≤ Cρ * |ξ|) ∧
    -- (a) continuity
    ContinuousOn (fun w : ℝ × ℝ × ℝ => adChart Qf Pf Θ f (fun i => β i • e)
        (fun i => LongitudinalSign.cvec i • e) cx cy w.1 w.2.1 w.2.2)
      {w | |w.1| ≤ η ∧ |w.2.1| ≤ η ∧ |w.2.2| ≤ η} ∧
    ContinuousOn (fun w : ℝ × ℝ × ℝ => (frame (adChart Qf Pf Θ f (fun i => β i • e)
        (fun i => LongitudinalSign.cvec i • e) cx cy w.1 w.2.1 w.2.2 - Eplus.toVec)).1)
      {w | |w.1| ≤ η ∧ |w.2.1| ≤ η ∧ |w.2.2| ≤ η} ∧
    -- (b) angular momentum
    ContinuousOn (fun ξ => wfun Qf Pf Θ f
      ((fun i => β i • e) + ξ • (fun i => LongitudinalSign.cvec i • e)) cy) (Icc (-η) η) ∧
    (∀ ξ, |ξ| ≤ η →
      |wfun Qf Pf Θ f (fun i => β i • e) cy| / 2
        ≤ |wfun Qf Pf Θ f ((fun i => β i • e) + ξ • (fun i => LongitudinalSign.cvec i • e)) cy| ∧
      0 < wfun Qf Pf Θ f (fun i => β i • e) cy
        * wfun Qf Pf Θ f ((fun i => β i • e) + ξ • (fun i => LongitudinalSign.cvec i • e)) cy) ∧
    (∀ ξ x y : ℝ, |ξ| ≤ η → |x| ≤ η → |y| ≤ η →
      |ellF (adChart Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e)
          cx cy ξ x y)
        - y * wfun Qf Pf Θ f ((fun i => β i • e) + ξ • (fun i => LongitudinalSign.cvec i • e)) cy|
        ≤ Cl * (x ^ 2 + y ^ 2)) ∧
    -- (c) bending
    (∀ ξ x y : ℝ, |ξ| ≤ η → |x| ≤ η → |y| ≤ η →
      ‖bzL (adChart Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e)
          cx cy ξ x y) - (x : ℂ) * Z₀‖ ≤ Cz * (|ξ| * |x| + |y| + x ^ 2)) ∧
    -- (d) longitudinal sign
    (∀ ξ, 0 < ξ → ξ ≤ ξ₁ →
      0 < sgn Φ (adChart Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e)
        cx cy ξ 0 0) ∧
      sgn Φ (adChart Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e)
        cx cy (-ξ) 0 0) < 0) ∧
    (∀ ξ x y : ℝ, |ξ| ≤ η → |x| ≤ η → |y| ≤ η →
      |sgn Φ (adChart Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e)
          cx cy ξ x y)
        - sgn Φ (adChart Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e)
          cx cy ξ 0 0)| ≤ LΛ * (|x| + |y|)) ∧
    (∀ ξ₀, 0 < ξ₀ → ξ₀ ≤ ξ₁ → ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ x₁ : ℝ, 0 < x₁ ∧ x₁ ≤ η ∧
      ∀ x y : ℝ, |x| ≤ x₁ → |y| ≤ x₁ →
        c₀ ≤ sgn Φ (adChart Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e)
          cx cy ξ₀ x y) ∧
        sgn Φ (adChart Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e)
          cx cy (-ξ₀) x y) ≤ -c₀) ∧
    -- (e) the base point and the energy relation
    adChart Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e) cx cy 0 0 0
      = chart Qf Pf Θ (fun i => β i • e) ∧
    (∀ ξ x y : ℝ, |ξ| ≤ η → |x| ≤ η → |y| ≤ η →
      0 < energy
        (jacobiZ₁ (Qf (adPoint Qf Pf Θ f (fun i => β i • e)
          (fun i => LongitudinalSign.cvec i • e) cx cy ξ x y)) Θ)
        (jacobiZ₂ (Qf (adPoint Qf Pf Θ f (fun i => β i • e)
          (fun i => LongitudinalSign.cvec i • e) cx cy ξ x y)) Θ)
        (jacobiZ₁ (fun u i => -Pf (adPoint Qf Pf Θ f (fun i => β i • e)
          (fun i => LongitudinalSign.cvec i • e) cx cy ξ x y) u i) Θ)
        (jacobiZ₂ (fun u i => -Pf (adPoint Qf Pf Θ f (fun i => β i • e)
          (fun i => LongitudinalSign.cvec i • e) cx cy ξ x y) u i) Θ) →
      0 < (State.ofVec (adChart Qf Pf Θ f (fun i => β i • e)
        (fun i => LongitudinalSign.cvec i • e) cx cy ξ x y)).G) := by
  have he1 : ‖e‖ = 1 := norm_eq_one_of_toC he
  have hf1 : ‖f‖ = 1 := by rw [← abs_toC, hf, Complex.norm_I]
  obtain ⟨b₀, hb₀d⟩ : ∃ b₀ : Fin 3 → Pt, b₀ = fun i => β i • e := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d : Fin 3 → Pt, d = fun i => LongitudinalSign.cvec i • e := ⟨_, rfl⟩
  rw [← hb₀d, ← hdd]
  rw [← hb₀d] at hF hcone hgraph hnd
  have hd2 : ‖d‖ ≤ 2 := by
    have h := norm_offset_le he1 1
    rw [one_smul, abs_one, mul_one, ← hdd] at h
    exact h
  have hξd : ∀ ξ : ℝ, ‖ξ • d‖ ≤ 2 * |ξ| := fun ξ => by rw [hdd]; exact norm_offset_le he1 ξ
  -- the base directions
  obtain ⟨cx, cy, hcx, hcy, hcx0, hwx0, hwy0⟩ :=
    exists_cx_cy (w := wfun Qf Pf Θ f b₀) (wfun_add_smul Qf Pf Θ f b₀) hnd
  refine ⟨cx, cy, hcx, hcy, hcx0, hwx0, hwy0, ?_⟩
  have hb0d : ∀ ξ : ℝ, ξ = 0 → b₀ + ξ • d = b₀ := fun ξ h => by rw [h, zero_smul, add_zero]
  -- the slope
  obtain ⟨ηw, hηw, Mw, hMw, hwl⟩ := wfun_lip (b₀ := b₀) (d := d) (f := f) hΘ hr hδ hC hC₂ hf1 hd2 hF
  obtain ⟨ηρ, hηρ, hηρw, Cρ, hCρ, hkey, hgc, hρc⟩ := rho_props
    (wx := fun ξ => wfun Qf Pf Θ f (b₀ + ξ • d) cx) (wy := fun ξ => wfun Qf Pf Θ f (b₀ + ξ • d) cy)
    (A := Mw * (‖cx‖ + ‖cy‖)) hηw (by positivity)
    (fun ξ ξ' hξ hξ' => (hwl ξ ξ' hξ hξ' cx).trans (by
      have h1 := abs_nonneg (ξ - ξ')
      have h2 := norm_nonneg cy
      have h4 : Mw * (‖cx‖ + ‖cy‖) * |ξ - ξ'|
          = Mw * |ξ - ξ'| * ‖cx‖ + Mw * |ξ - ξ'| * ‖cy‖ := by ring
      rw [h4]
      linarith [mul_nonneg (mul_nonneg hMw h1) h2]))
    (fun ξ ξ' hξ hξ' => (hwl ξ ξ' hξ hξ' cy).trans (by
      have h1 := abs_nonneg (ξ - ξ')
      have h2 := norm_nonneg cx
      have h4 : Mw * (‖cx‖ + ‖cy‖) * |ξ - ξ'|
          = Mw * |ξ - ξ'| * ‖cx‖ + Mw * |ξ - ξ'| * ‖cy‖ := by ring
      rw [h4]
      linarith [mul_nonneg (mul_nonneg hMw h1) h2]))
    (by rw [hb0d 0 rfl]; exact hwx0) (by rw [hb0d 0 rfl]; exact hwy0)
  simp only [hb0d 0 rfl] at hkey
  have hρ : ∀ ξ, rhoF Qf Pf Θ f b₀ d cx cy ξ
      = -wfun Qf Pf Θ f (b₀ + ξ • d) cx / wfun Qf Pf Θ f (b₀ + ξ • d) cy := fun ξ => rfl
  -- the regularity data
  obtain ⟨δ', hδ', hδ'δ, K, hK, M, -, hlipc, -⟩ := beam_chart_regular hΘ hr hδ hC hC₂ hF
  obtain ⟨r', hr', hr'δ, M', hM', hT, -⟩ := ell_chart_deriv hΘ hr hδ hC hC₂ hF
  -- the bending data
  obtain ⟨Z₀, hZ₀, ηb, hηb, Cz₀, hCz₀, hbend⟩ := chart_bending (cx := cx) he hf hΘ hr hκ hR hLR
    ha hα hα0 hβ hδ hC hC₂ (by rw [← hb₀d]; exact hF) hcx hcx0
    (fun Y Y' hY hYl hY0 => by
      obtain ⟨hX, hEq⟩ := wfun_eq_wronskian (c := cx) he hf hΘ hr hκ hR hLR ha hα hβ hδ hC hC₂
        (by rw [← hb₀d]; exact hF) hcx hY hYl hY0
      have hw : wfun Qf Pf Θ f (fun i => β i • e) cx = 0 := by rw [← hb₀d]; exact hwx0
      rw [hw] at hEq
      have hc := ellCoeff_pos hX
      rcases mul_eq_zero.mp hEq.symm with h | h
      · exact absurd h (neg_ne_zero.mpr hc.ne')
      · exact h)
    (fun k => cy k • f)
  rw [← hb₀d, ← hdd] at hbend
  -- radii
  obtain ⟨N, hNd⟩ : ∃ N, N = ‖cx‖ + ‖cy‖ := ⟨_, rfl⟩
  have hN : 0 ≤ N := by rw [hNd]; positivity
  obtain ⟨ρ0, hρ0d⟩ : ∃ ρ0, ρ0 = min r' δ' := ⟨_, rfl⟩
  have hρ0 : 0 < ρ0 := by rw [hρ0d]; exact lt_min hr' hδ'
  have hρ0r : ρ0 ≤ r' := by rw [hρ0d]; exact min_le_left _ _
  have hρ0δ : ρ0 ≤ δ' := by rw [hρ0d]; exact min_le_right _ _
  obtain ⟨η, hηd⟩ : ∃ η, η = min (min ηρ (ηb / 2)) (ρ0 / (4 * (N + 1))) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηd]; exact lt_min (lt_min hηρ (by positivity)) (by positivity)
  have hηρ' : η ≤ ηρ := by rw [hηd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hηb : η ≤ ηb / 2 := by rw [hηd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hηN : η * (4 * (N + 1)) ≤ ρ0 := by
    have h := min_le_right (min ηρ (ηb / 2)) (ρ0 / (4 * (N + 1)))
    rw [← hηd, le_div_iff₀ (by positivity)] at h
    exact h
  -- the points of the box are in the balls
  have hbξ : ∀ ξ : ℝ, |ξ| ≤ η → ‖b₀ + ξ • d - b₀‖ ≤ ρ0 / 2 := by
    intro ξ hξ
    rw [add_sub_cancel_left]
    refine (hξd ξ).trans ?_
    have h1 : η * 4 ≤ η * (4 * (N + 1)) := mul_le_mul_of_nonneg_left (by linarith) hη.le
    linarith
  have hbox : ∀ ξ x y : ℝ, |ξ| ≤ η → |x| ≤ η → |y| ≤ η →
      ‖adPoint Qf Pf Θ f b₀ d cx cy ξ x y - (b₀ + ξ • d)‖ ≤ (|x| + |y|) * N ∧
      ‖adPoint Qf Pf Θ f b₀ d cx cy ξ x y - b₀‖ ≤ ρ0 := by
    intro ξ x y hξ hx hy
    have h1 : ‖adPoint Qf Pf Θ f b₀ d cx cy ξ x y - (b₀ + ξ • d)‖ ≤ (|x| + |y|) * N := by
      rw [adPoint_sub, hNd]
      exact norm_dir_le hf1 cx cy (hkey ξ (hξ.trans hηρ')).2.2.2 x y
    refine ⟨h1, ?_⟩
    have e1 : adPoint Qf Pf Θ f b₀ d cx cy ξ x y - b₀
        = (adPoint Qf Pf Θ f b₀ d cx cy ξ x y - (b₀ + ξ • d)) + (b₀ + ξ • d - b₀) := by abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have h2 := hbξ ξ hξ
    have h3 : (|x| + |y|) * N ≤ (2 * η) * N := mul_le_mul_of_nonneg_right (by linarith) hN
    have e1 : (2 * η) * N = 2 * (η * N) := by ring
    have e2 : η * (4 * (N + 1)) = 4 * (η * N) + 4 * η := by ring
    have h4 : 0 ≤ η * N := mul_nonneg hη.le hN
    have h1' : η * 4 ≤ η * (4 * (N + 1)) := mul_le_mul_of_nonneg_left (by linarith) hη.le
    linarith
  have hρ1 : ∀ ξ, |ξ| ≤ η → |rhoF Qf Pf Θ f b₀ d cx cy ξ| ≤ 1 :=
    fun ξ hξ => (hkey ξ (hξ.trans hηρ')).2.2.2
  -- the collinear members
  have hcol : ∀ ξ : ℝ, |ξ| ≤ η → ellF (chart Qf Pf Θ (b₀ + ξ • d)) = 0 := by
    intro ξ hξ
    refine ellF_collinear_member (α := α) (β' := fun i => β i + ξ * LongitudinalSign.cvec i)
      he hΘ hr hκ hR hLR ha hF ?_ ?_
    · have := hbξ ξ hξ; linarith
    · rw [hb₀d, hdd]
      funext i
      show β i • e + ξ • (LongitudinalSign.cvec i • e) = (β i + ξ * LongitudinalSign.cvec i) • e
      rw [add_smul, smul_smul]
  -- the sign data
  obtain ⟨Λ, hΛd⟩ : ∃ Λ, Λ = (1 + L) * ‖(frame : (Fin 6 → ℝ) →L[ℝ] E2 × E4)‖ * (K * C) :=
    ⟨_, rfl⟩
  have hΛ : 0 ≤ Λ := by rw [hΛd]; positivity
  have hKC' : 0 ≤ K * C := mul_nonneg hK hC
  have hsl : ∀ ξ x y : ℝ, |ξ| ≤ η → |x| ≤ η → |y| ≤ η →
      |sgn Φ (adChart Qf Pf Θ f b₀ d cx cy ξ x y) - sgn Φ (adChart Qf Pf Θ f b₀ d cx cy ξ 0 0)|
        ≤ Λ * N * (|x| + |y|) := by
    intro ξ x y hξ hx hy
    obtain ⟨h1, h2⟩ := hbox ξ x y hξ hx hy
    have h3 := sgn_lip hL hΦ (adChart Qf Pf Θ f b₀ d cx cy ξ x y)
      (adChart Qf Pf Θ f b₀ d cx cy ξ 0 0)
    have h4 := hlipc (b₀ + ξ • d) (adPoint Qf Pf Θ f b₀ d cx cy ξ x y)
      (by have := hbξ ξ hξ; linarith) (h2.trans hρ0δ)
    unfold adChart at h3 ⊢
    rw [adPoint_zero] at h3 ⊢
    have h5 : 0 ≤ (1 + L) * ‖(frame : (Fin 6 → ℝ) →L[ℝ] E2 × E4)‖ := by positivity
    calc _ ≤ (1 + L) * ‖(frame : (Fin 6 → ℝ) →L[ℝ] E2 × E4)‖
          * ‖chart Qf Pf Θ (adPoint Qf Pf Θ f b₀ d cx cy ξ x y) - chart Qf Pf Θ (b₀ + ξ • d)‖ :=
          h3
      _ ≤ (1 + L) * ‖(frame : (Fin 6 → ℝ) →L[ℝ] E2 × E4)‖
          * (K * C * ((|x| + |y|) * N)) :=
          mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h1 hKC')) h5
      _ = Λ * N * (|x| + |y|) := by rw [hΛd]; ring
  -- (b) the angular momentum
  have hwne : ∀ ξ : ℝ, |ξ| ≤ η → wfun Qf Pf Θ f (b₀ + ξ • d) cy ≠ 0 := by
    intro ξ hξ h0
    have h1 := (hkey ξ (hξ.trans hηρ')).1
    rw [h0, abs_zero] at h1
    have h2 : 0 < |wfun Qf Pf Θ f b₀ cy| := abs_pos.mpr hwy0
    linarith
  have hell : ∀ ξ x y : ℝ, |ξ| ≤ η → |x| ≤ η → |y| ≤ η →
      |ellF (adChart Qf Pf Θ f b₀ d cx cy ξ x y) - y * wfun Qf Pf Θ f (b₀ + ξ • d) cy|
        ≤ 2 * M' * N ^ 2 * (x ^ 2 + y ^ 2) := by
    intro ξ x y hξ hx hy
    obtain ⟨h1, h2⟩ := hbox ξ x y hξ hx hy
    have hbξ' : ‖b₀ + ξ • d - b₀‖ ≤ r' := (hbξ ξ hξ).trans (by linarith)
    have hE := hT (b₀ + ξ • d) (adPoint Qf Pf Θ f b₀ d cx cy ξ x y) hbξ' (h2.trans hρ0r)
    rw [hcol ξ hξ, sub_zero, adPoint_sub] at hE
    rw [adPoint_sub] at h1
    have hlin : fderiv ℝ (fun b => ellF (chart Qf Pf Θ b)) (b₀ + ξ • d)
        (x • (fun k => (cx k + rhoF Qf Pf Θ f b₀ d cx cy ξ * cy k) • f)
          + y • (fun k => cy k • f)) = y * wfun Qf Pf Θ f (b₀ + ξ • d) cy := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have e1 : fderiv ℝ (fun b => ellF (chart Qf Pf Θ b)) (b₀ + ξ • d)
          (fun k => (cx k + rhoF Qf Pf Θ f b₀ d cx cy ξ * cy k) • f)
          = wfun Qf Pf Θ f (b₀ + ξ • d) (fun k => cx k + rhoF Qf Pf Θ f b₀ d cx cy ξ * cy k) :=
        rfl
      have e2 : fderiv ℝ (fun b => ellF (chart Qf Pf Θ b)) (b₀ + ξ • d) (fun k => cy k • f)
          = wfun Qf Pf Θ f (b₀ + ξ • d) cy := rfl
      rw [e1, e2, wfun_add_smul, hρ ξ]
      have hne := hwne ξ hξ
      field_simp
      ring
    rw [hlin] at hE
    have h3 : ‖x • (fun k => (cx k + rhoF Qf Pf Θ f b₀ d cx cy ξ * cy k) • f)
        + y • (fun k => cy k • f)‖ ^ 2 ≤ ((|x| + |y|) * N) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h4 : ((|x| + |y|) * N) ^ 2 ≤ 2 * N ^ 2 * (x ^ 2 + y ^ 2) := by
      have := two_sq_le |x| |y|
      rw [sq_abs, sq_abs] at this
      calc ((|x| + |y|) * N) ^ 2 = N ^ 2 * (|x| + |y|) ^ 2 := by ring
        _ ≤ N ^ 2 * (2 * x ^ 2 + 2 * y ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = 2 * N ^ 2 * (x ^ 2 + y ^ 2) := by ring
    show |ellF (chart Qf Pf Θ (adPoint Qf Pf Θ f b₀ d cx cy ξ x y)) - _| ≤ _
    calc _ ≤ M' * ‖x • (fun k => (cx k + rhoF Qf Pf Θ f b₀ d cx cy ξ * cy k) • f)
          + y • (fun k => cy k • f)‖ ^ 2 := hE
      _ ≤ M' * (2 * N ^ 2 * (x ^ 2 + y ^ 2)) :=
          mul_le_mul_of_nonneg_left (h3.trans h4) hM'
      _ = 2 * M' * N ^ 2 * (x ^ 2 + y ^ 2) := by ring
  -- (a) continuity
  have hρcont : ContinuousOn (rhoF Qf Pf Θ f b₀ d cx cy) (Icc (-η) η) :=
    hρc.mono (Icc_subset_Icc (by linarith) hηρ')
  have hchart : ContinuousOn (chart Qf Pf Θ) {b | ‖b - b₀‖ ≤ δ'} := by
    have hL : LipschitzOnWith (Real.toNNReal (K * C)) (chart Qf Pf Θ) {b | ‖b - b₀‖ ≤ δ'} :=
      LipschitzOnWith.of_dist_le' fun x hx y hy => by
        rw [dist_eq_norm, dist_eq_norm]
        exact hlipc y x hy hx
    exact hL.continuousOn
  have hP4 : Continuous fun v : ℝ × ℝ × ℝ × ℝ => b₀ + v.1 • d
      + (v.2.1 • (fun k => (cx k + v.2.2.2 * cy k) • f) + v.2.2.1 • (fun k => cy k • f)) := by
    refine (continuous_const.add (continuous_fst.smul continuous_const)).add
      (((continuous_snd.fst).smul ?_).add ((continuous_snd.snd.fst).smul continuous_const))
    refine continuous_pi fun k => ?_
    exact (continuous_const.add ((continuous_snd.snd.snd).mul continuous_const)).smul
      continuous_const
  have hin4 : ContinuousOn (fun w : ℝ × ℝ × ℝ =>
      ((w.1, w.2.1, w.2.2, rhoF Qf Pf Θ f b₀ d cx cy w.1) : ℝ × ℝ × ℝ × ℝ))
      {w | |w.1| ≤ η ∧ |w.2.1| ≤ η ∧ |w.2.2| ≤ η} := by
    refine continuous_fst.continuousOn.prodMk (continuous_snd.fst.continuousOn.prodMk
      (continuous_snd.snd.continuousOn.prodMk (hρcont.comp continuous_fst.continuousOn ?_)))
    intro w hw
    exact abs_le.mp hw.1
  have hadp : ContinuousOn (fun w : ℝ × ℝ × ℝ => adPoint Qf Pf Θ f b₀ d cx cy w.1 w.2.1 w.2.2)
      {w | |w.1| ≤ η ∧ |w.2.1| ≤ η ∧ |w.2.2| ≤ η} := hP4.comp_continuousOn hin4
  have hA : ContinuousOn (fun w : ℝ × ℝ × ℝ => adChart Qf Pf Θ f b₀ d cx cy w.1 w.2.1 w.2.2)
      {w | |w.1| ≤ η ∧ |w.2.1| ≤ η ∧ |w.2.2| ≤ η} :=
    hchart.comp hadp fun w hw => by
      have := (hbox w.1 w.2.1 w.2.2 hw.1 hw.2.1 hw.2.2).2
      show ‖adPoint Qf Pf Θ f b₀ d cx cy w.1 w.2.1 w.2.2 - b₀‖ ≤ δ'
      linarith
  have hfr : Continuous fun v : Fin 6 → ℝ => (frame (v - Eplus.toVec)).1 :=
    continuous_fst.comp (frame.continuous.comp (continuous_id.sub continuous_const))
  -- the strict signs on the collinear line
  have hg0 : 0 < β 1 - β 0 := by linarith
  have hg1 : 0 < β 2 - β 1 := by linarith
  obtain ⟨ξ₁, hξ₁d⟩ : ∃ ξ₁, ξ₁ = min η (min ((β 1 - β 0) / 6) ((β 2 - β 1) / 6)) := ⟨_, rfl⟩
  have hξ₁ : 0 < ξ₁ := by
    rw [hξ₁d]; exact lt_min hη (lt_min (by positivity) (by positivity))
  have hξ₁η : ξ₁ ≤ η := by rw [hξ₁d]; exact min_le_left _ _
  have hsign : ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₁ →
      0 < sgn Φ (adChart Qf Pf Θ f b₀ d cx cy ξ 0 0) ∧
      sgn Φ (adChart Qf Pf Θ f b₀ d cx cy (-ξ) 0 0) < 0 := by
    intro ξ hξ hξξ₁
    have ha' : ξ ≤ (β 1 - β 0) / 6 := hξξ₁.trans (by
      rw [hξ₁d]; exact (min_le_right _ _).trans (min_le_left _ _))
    have hb' : ξ ≤ (β 2 - β 1) / 6 := hξξ₁.trans (by
      rw [hξ₁d]; exact (min_le_right _ _).trans (min_le_right _ _))
    have h4η : 4 * η ≤ ρ0 := by
      have h1 : η * 4 ≤ η * (4 * (N + 1)) := mul_le_mul_of_nonneg_left (by linarith) hη.le
      linarith
    have hone : ∀ ξ' : ℝ, |ξ'| = ξ →
        (0 < ξ' → 0 < sgn Φ (chart Qf Pf Θ (b₀ + ξ' • d))) ∧
        (ξ' < 0 → sgn Φ (chart Qf Pf Θ (b₀ + ξ' • d)) < 0) := by
      intro ξ' hξ'
      have hb : ‖b₀ + ξ' • d - b₀‖ ≤ δ := by
        rw [add_sub_cancel_left]
        refine (hξd ξ').trans ?_
        rw [hξ']; linarith
      have hb₀ : ‖b₀ - b₀‖ ≤ δ := by rw [sub_self, norm_zero]; exact hδ.le
      have h := sign_of_offset_family (Qf := Qf) (Pf := Pf) (q := q) (p := p) (a := a) (e := e)
        (α := α) (β := β) (Θ := Θ) (r := r) (κ' := κ') (R := R) (Vb := Vb) (ξ := ξ') (L := L)
        (δ := δ) (C := C) (Φ := Φ) he1 hΘ hr hκ hR hLR hθ ha hα hβ
        (by rw [hξ']; linarith) (by rw [hξ']; linarith) (by rw [hξ']; linarith)
        (by rw [← hb₀d]; exact hF.2.1)
        (by rw [← hb₀d]; exact hcone b₀ hb₀)
        (by rw [← hb₀d, ← hdd]; exact hcone _ hb)
        hL hLK (hΦ _ _) (by rw [← hb₀d]; exact hgraph)
      rw [← hb₀d, ← hdd] at h
      exact h
    unfold adChart
    rw [adPoint_zero, adPoint_zero]
    exact ⟨(hone ξ (abs_of_pos hξ)).1 hξ,
      (hone (-ξ) (by rw [abs_neg, abs_of_pos hξ])).2 (by linarith)⟩
  -- the sum of the configuration
  have hS : ∀ (g : Fin 3 → ℝ) (v : Pt), g 0 + g 1 + g 2 = 0 →
      (fun k => g k • v : Fin 3 → Pt) 0 + (fun k => g k • v : Fin 3 → Pt) 1
        + (fun k => g k • v : Fin 3 → Pt) 2 = 0 := by
    intro g v h
    show g 0 • v + g 1 • v + g 2 • v = 0
    rw [← add_smul, ← add_smul, h, zero_smul]
  have hsum3 : ∀ (A B U V : Fin 3 → Pt) (s t w : ℝ),
      (A + s • B + (t • U + w • V)) 0 + (A + s • B + (t • U + w • V)) 1
        + (A + s • B + (t • U + w • V)) 2
      = (A 0 + A 1 + A 2) + s • (B 0 + B 1 + B 2) + (t • (U 0 + U 1 + U 2)
        + w • (V 0 + V 1 + V 2)) := by
    intro A B U V s t w
    simp only [Pi.add_apply, Pi.smul_apply, smul_add]
    abel
  have hpsum : ∀ ξ x y : ℝ, adPoint Qf Pf Θ f b₀ d cx cy ξ x y 0
      + adPoint Qf Pf Θ f b₀ d cx cy ξ x y 1 + adPoint Qf Pf Θ f b₀ d cx cy ξ x y 2 = 0 := by
    intro ξ x y
    obtain ⟨ρv, hρv⟩ : ∃ ρv, ρv = rhoF Qf Pf Θ f b₀ d cx cy ξ := ⟨_, rfl⟩
    have hA0 : b₀ 0 + b₀ 1 + b₀ 2 = 0 := by rw [hb₀d]; exact hS β e hβ
    have hB0 : d 0 + d 1 + d 2 = 0 := by
      rw [hdd]
      refine hS (fun i => LongitudinalSign.cvec i) e ?_
      simp only [LongitudinalSign.cvec_0, LongitudinalSign.cvec_1, LongitudinalSign.cvec_2]
      norm_num
    have hU0 : (fun k => (cx k + ρv * cy k) • f : Fin 3 → Pt) 0
        + (fun k => (cx k + ρv * cy k) • f : Fin 3 → Pt) 1
        + (fun k => (cx k + ρv * cy k) • f : Fin 3 → Pt) 2 = 0 :=
      hS (fun k => cx k + ρv * cy k) f (by linear_combination hcx + ρv * hcy)
    have hV0 := hS cy f hcy
    unfold adPoint
    rw [← hρv, hsum3, hA0, hB0, hU0, hV0]
    simp
  refine ⟨η, hη, Z₀, hZ₀, Cρ, 2 * M' * N ^ 2, Cz₀ * (1 + Cρ), Λ * N, hCρ, by positivity,
    by positivity, by positivity, ξ₁, hξ₁, hξ₁η, ⟨?_, hρcont, fun ξ hξ => ?_⟩, hA,
    hfr.comp_continuousOn hA, hgc.mono (Icc_subset_Icc (by linarith) hηρ'),
    fun ξ hξ => ⟨(hkey ξ (hξ.trans hηρ')).1, (hkey ξ (hξ.trans hηρ')).2.1⟩, hell, ?_, hsign,
    fun ξ x y hξ hx hy => (hsl ξ x y hξ hx hy).trans_eq (by ring), ?_, ?_, ?_⟩
  · rw [hρ 0, hb0d 0 rfl, hwx0, neg_zero, zero_div]
  · exact (hkey ξ (hξ.trans hηρ')).2.2.1
  · -- (c) bending
    intro ξ x y hξ hx hy
    have hρξ := hkey ξ (hξ.trans hηρ')
    have hρle : |x * rhoF Qf Pf Θ f b₀ d cx cy ξ + y| ≤ Cρ * (|ξ| * |x|) + |y| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have h1 : |rhoF Qf Pf Θ f b₀ d cx cy ξ| ≤ Cρ * |ξ| := hρξ.2.2.1
      have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg x)
      have e1 : |x| * (Cρ * |ξ|) = Cρ * (|ξ| * |x|) := by ring
      linarith
    have hy' : |x * rhoF Qf Pf Θ f b₀ d cx cy ξ + y| ≤ ηb := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have := mul_le_mul (le_refl |x|) (hρ1 ξ hξ) (abs_nonneg _) (abs_nonneg x)
      linarith
    have h := (hbend ξ x (x * rhoF Qf Pf Θ f b₀ d cx cy ξ + y) (by linarith) (by linarith)
      hy').2
    unfold adChart
    rw [adPoint_split]
    refine h.trans ?_
    have hc0 : 0 ≤ Cρ * (|y| + x ^ 2) := mul_nonneg hCρ (by positivity)
    have hc1 : |ξ| * |x| + |x * rhoF Qf Pf Θ f b₀ d cx cy ξ + y| + x ^ 2
        ≤ (1 + Cρ) * (|ξ| * |x| + |y| + x ^ 2) := by
      have e1 : (1 + Cρ) * (|ξ| * |x| + |y| + x ^ 2)
          = |ξ| * |x| + Cρ * (|ξ| * |x|) + |y| + x ^ 2 + Cρ * (|y| + x ^ 2) := by ring
      linarith
    calc Cz₀ * (|ξ| * |x| + |x * rhoF Qf Pf Θ f b₀ d cx cy ξ + y| + x ^ 2)
        ≤ Cz₀ * ((1 + Cρ) * (|ξ| * |x| + |y| + x ^ 2)) := mul_le_mul_of_nonneg_left hc1 hCz₀
      _ = Cz₀ * (1 + Cρ) * (|ξ| * |x| + |y| + x ^ 2) := by ring
  · -- (d) the uniform signs
    intro ξ₀ hξ₀ hξ₀₁
    obtain ⟨hsp, hsm⟩ := hsign ξ₀ hξ₀ hξ₀₁
    obtain ⟨c₀, hc₀d⟩ : ∃ c₀, c₀ = min (sgn Φ (adChart Qf Pf Θ f b₀ d cx cy ξ₀ 0 0))
        (-sgn Φ (adChart Qf Pf Θ f b₀ d cx cy (-ξ₀) 0 0)) / 2 := ⟨_, rfl⟩
    have hc₀ : 0 < c₀ := by rw [hc₀d]; exact half_pos (lt_min hsp (by linarith))
    have hc₀p : 2 * c₀ ≤ sgn Φ (adChart Qf Pf Θ f b₀ d cx cy ξ₀ 0 0) := by
      rw [hc₀d]; linarith [min_le_left (sgn Φ (adChart Qf Pf Θ f b₀ d cx cy ξ₀ 0 0))
        (-sgn Φ (adChart Qf Pf Θ f b₀ d cx cy (-ξ₀) 0 0))]
    have hc₀m : 2 * c₀ ≤ -sgn Φ (adChart Qf Pf Θ f b₀ d cx cy (-ξ₀) 0 0) := by
      rw [hc₀d]; linarith [min_le_right (sgn Φ (adChart Qf Pf Θ f b₀ d cx cy ξ₀ 0 0))
        (-sgn Φ (adChart Qf Pf Θ f b₀ d cx cy (-ξ₀) 0 0))]
    have hΛN : 0 ≤ Λ * N := mul_nonneg hΛ hN
    obtain ⟨x₁, hx₁d⟩ : ∃ x₁, x₁ = min η (c₀ / (2 * (Λ * N) + 1)) := ⟨_, rfl⟩
    have hx₁ : 0 < x₁ := by rw [hx₁d]; exact lt_min hη (by positivity)
    have hx₁η : x₁ ≤ η := by rw [hx₁d]; exact min_le_left _ _
    have hx₁c : x₁ * (2 * (Λ * N) + 1) ≤ c₀ := by
      have h := min_le_right η (c₀ / (2 * (Λ * N) + 1))
      rw [← hx₁d, le_div_iff₀ (by positivity)] at h
      exact h
    refine ⟨c₀, hc₀, x₁, hx₁, hx₁η, fun x y hx hy => ?_⟩
    have hξη : |ξ₀| ≤ η := by rw [abs_of_pos hξ₀]; linarith
    have hξη' : |-ξ₀| ≤ η := by rw [abs_neg]; exact hξη
    have hb : Λ * N * (|x| + |y|) ≤ c₀ := by
      have h1 := mul_le_mul_of_nonneg_left (show |x| + |y| ≤ 2 * x₁ by linarith) hΛN
      have e1 : x₁ * (2 * (Λ * N) + 1) = Λ * N * (2 * x₁) + x₁ := by ring
      linarith
    have k1 := hsl ξ₀ x y hξη (hx.trans hx₁η) (hy.trans hx₁η)
    have k2 := hsl (-ξ₀) x y hξη' (hx.trans hx₁η) (hy.trans hx₁η)
    rw [abs_le] at k1 k2
    constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
  · -- (e) the base point
    unfold adChart
    rw [adPoint_zero, zero_smul, add_zero]
  · intro ξ x y hξ hx hy hE
    exact chart_G_pos (b := adPoint Qf Pf Θ f b₀ d cx cy ξ x y) hΘ hr ha hα hF
      (by have := (hbox ξ x y hξ hx hy).2; linarith) (hpsum ξ x y) hE

/-! ## Non-degeneracy of the derivative of `ℓ` (the Lagrangian argument) -/

/-- **Far-field bounds for a solution of a linear equation with decaying coefficients**, the
linear version of `FarOffset.far_internal`: if `e'' = f` with `‖f t‖ ≤ L ‖e t‖ / (R - t)³`,
`e' → 0` at `-∞`, `4 L ≤ R` and the a-priori linear growth bound, then `e` is bounded by
`2 ‖e 0‖` and `‖e' t‖ ≤ L ‖e 0‖ / (R - t)²`. -/
theorem linear_far {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e e' f : ℝ → E}
    {L R : ℝ} (hLk : 0 ≤ L) (hR : 1 ≤ R) (hL : 4 * L ≤ R)
    (he : ∀ t, t ≤ 0 → HasDerivAt e (e' t) t) (he' : ∀ t, t ≤ 0 → HasDerivAt e' (f t) t)
    (hf : ∀ t, t ≤ 0 → ‖f t‖ ≤ L * ‖e t‖ * ((R - t) ^ 3)⁻¹)
    (hlim : Tendsto e' atBot (𝓝 0))
    (hwb : ∀ s, s ≤ 0 → ‖e s‖ ≤ (1 + |s|) * (2 * ‖e 0‖)) :
    (∀ t, t ≤ 0 → ‖e' t‖ ≤ L * ‖e 0‖ * ((R - t) ^ 2)⁻¹) ∧ (∀ t, t ≤ 0 → ‖e t‖ ≤ 2 * ‖e 0‖) := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  obtain ⟨β, hβ⟩ : ∃ β, β = ‖e 0‖ := ⟨_, rfl⟩
  rw [← hβ] at hwb ⊢
  have hβ0 : 0 ≤ β := by rw [hβ]; exact norm_nonneg _
  have h2Lβ : 0 ≤ 2 * L * β := by positivity
  have hacc : ∀ x, x ≤ 0 → ∀ B, ‖e x‖ ≤ B → ‖f x‖ ≤ L * B * ((R - x) ^ 3)⁻¹ := by
    intro x hx B hB
    have hpos : 0 < R - x := by linarith
    exact (hf x hx).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hLk) (by positivity))
  have hp1 : ∀ t, t ≤ 0 → ‖e' t‖ ≤ 2 * L * β * (R - t)⁻¹ := fun t ht =>
    FarOffset.tail_sq (W := e') h2Lβ hR0 he' (fun x hx => by
      have hpos : 0 < R - x := by linarith
      have h1 : ‖e x‖ ≤ (R - x) * (2 * β) := by
        refine (hwb x hx).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        rw [abs_of_nonpos hx]; linarith
      refine (hacc x hx _ h1).trans (le_of_eq ?_)
      have : R - x ≠ 0 := hpos.ne'
      field_simp; try ring) hlim ht
  have hA : ∀ t, t ≤ 0 → ‖e t‖ ≤ 2 * (1 + 2 * L) * β := by
    intro t0 ht0
    have hcont : ContinuousOn (fun s => ‖e s‖) (Icc t0 0) := fun s hs =>
      ((he s hs.2).continuousAt.norm).continuousWithinAt
    obtain ⟨σ, hσ, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ht0) hcont
    obtain ⟨N, hN⟩ : ∃ N, N = ‖e σ‖ := ⟨_, rfl⟩
    have hN0 : 0 ≤ N := by rw [hN]; exact norm_nonneg _
    have hmax' : ∀ x, x ∈ Icc t0 0 → ‖e x‖ ≤ N := fun x hx => by
      rw [hN]; exact hmax hx
    have hRt : 0 < R - t0 := by linarith
    obtain ⟨c, hc⟩ : ∃ c, c = 2 * L * β * (R - t0)⁻¹ := ⟨_, rfl⟩
    have hLN : 0 ≤ L * N / 2 := div_nonneg (mul_nonneg hLk hN0) (by norm_num)
    have hv : ∀ x, x ∈ Icc t0 0 → ‖e' x‖ ≤ c + L * N / 2 * ((R - x) ^ 2)⁻¹ := by
      intro x hx
      have key := norm_sub_le_of_norm_deriv_le (f := e') (f' := f)
        (B := fun y => L * N / 2 * ((R - y) ^ 2)⁻¹) (B' := fun y => L * N * ((R - y) ^ 3)⁻¹) hx.1
        (fun y hy => he' y (hy.2.trans hx.2))
        (fun y hy => FarOffset.hasDerivAt_half_inv_sq (by linarith [hy.2, hx.2] : 0 < R - y).ne')
        (fun y hy => hacc y (hy.2.trans hx.2) N (hmax' y ⟨hy.1, hy.2.trans hx.2⟩))
      try simp only at key
      have h0 := hp1 t0 ht0
      rw [← hc] at h0
      have h1 : 0 ≤ L * N / 2 * ((R - t0) ^ 2)⁻¹ := mul_nonneg hLN (by positivity)
      have h2 : ‖e' x‖ ≤ ‖e' t0‖ + ‖e' x - e' t0‖ := by
        calc ‖e' x‖ = ‖e' t0 + (e' x - e' t0)‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      linarith
    have key := norm_sub_le_of_norm_deriv_le (f := e) (f' := e')
      (B := fun y => c * y + L * N / 2 * (R - y)⁻¹)
      (B' := fun y => c + L * N / 2 * ((R - y) ^ 2)⁻¹)
      hσ.2 (fun y hy => he y hy.2)
      (fun y hy => FarOffset.hasDerivAt_lin_inv (by linarith [hy.2] : 0 < R - y).ne')
      (fun y hy => hv y ⟨hσ.1.trans hy.1, hy.2⟩)
    try simp only at key
    rw [mul_zero, zero_add, sub_zero] at key
    have hinv : (R - t0)⁻¹ * (-σ) ≤ 1 := by
      rw [inv_mul_le_iff₀ hRt]; linarith [hσ.1]
    have h1 : c * (-σ) ≤ 2 * L * β := by
      rw [hc, mul_assoc]; exact mul_le_of_le_one_right h2Lβ hinv
    have h2 : 0 ≤ L * N / 2 * (R - σ)⁻¹ :=
      mul_nonneg hLN (inv_nonneg.2 (by linarith [hσ.2]))
    have h3 : L * N / 2 * R⁻¹ ≤ N / 8 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hR0]
      have := mul_le_mul_of_nonneg_right hL hN0
      linarith
    have h4 : N ≤ β + ‖e 0 - e σ‖ := by
      rw [hN, hβ]
      calc ‖e σ‖ = ‖e 0 - (e 0 - e σ)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    have h5 := hmax' t0 ⟨le_rfl, ht0⟩
    linarith
  have hB : ∀ B, 0 ≤ B → (∀ s, s ≤ 0 → ‖e s‖ ≤ B) →
      (∀ t, t ≤ 0 → ‖e' t‖ ≤ L * B / 2 * ((R - t) ^ 2)⁻¹) ∧
      (∀ s t, s ≤ t → t ≤ 0 → ‖e t - e s‖
        ≤ L * B / 2 * (R - t)⁻¹ - L * B / 2 * (R - s)⁻¹) := by
    intro B hB0 hBd
    have hv : ∀ t, t ≤ 0 → ‖e' t‖ ≤ L * B / 2 * ((R - t) ^ 2)⁻¹ := fun t ht =>
      FarOffset.tail_cubic (W := e') (mul_nonneg hLk hB0) hR0 he'
        (fun x hx => hacc x hx B (hBd x hx)) hlim ht
    exact ⟨hv, fun s t hst ht => FarOffset.pos_cauchy (Z := e) hR0 he hv hst ht⟩
  obtain ⟨S, hS⟩ : ∃ S, S = sSup ((fun s => ‖e s‖) '' Iic 0) := ⟨_, rfl⟩
  have hbdd : BddAbove ((fun s => ‖e s‖) '' Iic 0) :=
    ⟨2 * (1 + 2 * L) * β, by rintro _ ⟨s, hs, rfl⟩; exact hA s hs⟩
  have hSle : ∀ s, s ≤ 0 → ‖e s‖ ≤ S := fun s hs => by
    rw [hS]; exact le_csSup hbdd ⟨s, hs, rfl⟩
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hSle 0 le_rfl)
  have hSβ : S ≤ β + S / 8 := by
    conv_lhs => rw [hS]
    refine csSup_le ⟨_, 0, Set.mem_Iic.2 le_rfl, rfl⟩ ?_
    rintro _ ⟨s, hs', rfl⟩
    have hs : s ≤ 0 := hs'
    have h1 := (hB S hS0 hSle).2 s 0 hs le_rfl
    rw [sub_zero] at h1
    have h2 : 0 ≤ L * S / 2 * (R - s)⁻¹ :=
      mul_nonneg (div_nonneg (mul_nonneg hLk hS0) (by norm_num)) (inv_nonneg.2 (by linarith))
    have h3 : L * S / 2 * R⁻¹ ≤ S / 8 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hR0]
      have := mul_le_mul_of_nonneg_right hL hS0
      linarith
    have h4 : ‖e s‖ ≤ β + ‖e 0 - e s‖ := by
      rw [hβ]
      calc ‖e s‖ = ‖e 0 - (e 0 - e s)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    show ‖e s‖ ≤ β + S / 8
    linarith
  have hS2 : S ≤ 2 * β := by linarith
  have hfin := hB (2 * β) (by linarith) (fun s hs => (hSle s hs).trans hS2)
  have e1 : L * (2 * β) / 2 = L * β := by ring
  rw [e1] at hfin
  exact ⟨hfin.1, fun t ht => (hSle t ht).trans hS2⟩

/-- The symplectic form of two solutions of the transverse equation is constant. -/
lemma hasDerivAt_omega {x y y' z z' : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hy : HasDerivAt y (y' t) t)
    (hy' : HasDerivAt y' (fun i => -pairLap 1 (fun _ => 1) (x t) (y t) i) t)
    (hz : HasDerivAt z (z' t) t)
    (hz' : HasDerivAt z' (fun i => -pairLap 1 (fun _ => 1) (x t) (z t) i) t) :
    HasDerivAt (fun t => ∑ k, (y t k * z' t k - y' t k * z t k)) 0 t := by
  have h : HasDerivAt (fun t => ∑ k, (y t k * z' t k - y' t k * z t k))
      (∑ k, ((y' t k * z' t k + y t k * (-pairLap 1 (fun _ => 1) (x t) (z t) k))
        - ((-pairLap 1 (fun _ => 1) (x t) (y t) k) * z t k + y' t k * z' t k))) t :=
    HasDerivAt.fun_sum fun k _ =>
      ((hasDerivAt_pi.mp hy k).fun_mul (hasDerivAt_pi.mp hz' k)).fun_sub
        ((hasDerivAt_pi.mp hy' k).fun_mul (hasDerivAt_pi.mp hz k))
  have hsym := pairLap_symm 1 (fun _ => (1 : ℝ)) (x t) (y t) (z t)
  simp only [one_mul] at hsym
  have h0 : ∑ k, ((y' t k * z' t k + y t k * (-pairLap 1 (fun _ => 1) (x t) (z t) k))
        - ((-pairLap 1 (fun _ => 1) (x t) (y t) k) * z t k + y' t k * z' t k)) = 0 := by
    have e1 : ∑ k, ((y' t k * z' t k + y t k * (-pairLap 1 (fun _ => 1) (x t) (z t) k))
        - ((-pairLap 1 (fun _ => 1) (x t) (y t) k) * z t k + y' t k * z' t k))
        = ∑ k, z t k * pairLap 1 (fun _ => 1) (x t) (y t) k
          - ∑ k, y t k * pairLap 1 (fun _ => 1) (x t) (z t) k := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1, hsym, sub_self]
  rw [h0] at h
  exact h

lemma tendsto_inv_sq_sub (R : ℝ) :
    Tendsto (fun t : ℝ => ((R - t) ^ 2)⁻¹) atBot (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => R - t) atBot atTop := by
    have h := tendsto_atTop_add_const_left _ R tendsto_neg_atBot_atTop
    simpa [sub_eq_add_neg] using h
  exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp h1)

set_option maxHeartbeats 4000000 in
/-- **Non-degeneracy.** In the situation of `adapted_chart` (only the hypotheses used here are
kept), the derivative `w₀ = wfun Qf Pf Θ f b₀` of `ℓ ∘ 𝔅` is not identically zero on the
transverse coefficient vectors of sum zero. Proof: the transverse Jacobi fields of the family
span a Lagrangian subspace (their symplectic form vanishes, by the far-field bounds
`linear_far`); if `w₀` vanished on it, the family field with value `β` at time `0` would have
the initial data of the infinitesimal rotation `x`, whose velocity does not tend to zero
(`TransverseJacobi.not_rotation_past`). -/
theorem nondegenerate {Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt} {q p : ℝ → Fin 3 → Pt}
    {a : Fin 3 → Pt} {e f : Pt} {α β : Fin 3 → ℝ} {Θ r κ' R Vb δ C C₂ : ℝ}
    (he : toC e = 1) (hf : toC f = Complex.I) (hΘ : 0 ≤ Θ) (hr : 0 < r) (hκ : 0 < κ')
    (hR : 1 ≤ R) (hLR : 4 * lipK 1 κ' (fun _ : Fin 3 => (1 : ℝ)) ≤ R)
    (ha : ∀ i, a i = α i • e) (hα : α 0 + α 1 + α 2 = 0) (hα0 : α ≠ 0)
    (hβ : β 0 + β 1 + β 2 = 0) (hβ₀ : β 0 < β 1)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂)
    (hF : FamData Qf Pf q p a (fun i => β i • e) Θ r κ' R Vb δ C C₂) :
    ∃ c : Fin 3 → ℝ, c 0 + c 1 + c 2 = 0 ∧ wfun Qf Pf Θ f (fun i => β i • e) c ≠ 0 := by
  have he1 : ‖e‖ = 1 := norm_eq_one_of_toC he
  have hf1 : ‖f‖ = 1 := by rw [← abs_toC, hf, Complex.norm_I]
  have hef : ⟪e, f⟫ = 0 := inner_eq_zero_of_toC he hf
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  obtain ⟨b₀, hb₀d⟩ : ∃ b₀ : Fin 3 → Pt, b₀ = fun i => β i • e := ⟨_, rfl⟩
  have hb₀δ : ‖b₀ - b₀‖ ≤ δ := by rw [sub_self, norm_zero]; exact hδ.le
  rw [← hb₀d] at hF ⊢
  obtain ⟨M0, M1, M2, M3, M4, M5, -⟩ := hF.2.1 b₀ hb₀δ
  have hG : (0 : ℝ) ≤ 1 := zero_le_one
  have hm : ∀ j : Fin 3, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) j := fun _ => zero_le_one
  have hcol := collinear_preserved (G := 1) (m := fun _ : Fin 3 => (1 : ℝ)) (α := α) (β := β)
    he1 hΘ hr (fun t ht => (M1 t ht).1) (fun t ht => (M1 t ht).2) hG hm hκ hR M3 M5 M2 M4 hLR
    ha (fun i => by rw [M0, hb₀d])
  have hasum : ∑ i, (fun _ : Fin 3 => (1 : ℝ)) i * ⟪e, a i⟫ = 0 := by
    simp only [Fin.sum_univ_three, ha, inner_smul_unit he1, one_mul]
    linarith
  have hmom := momentum_half_line (G := 1) (m := fun _ : Fin 3 => (1 : ℝ)) hΘ
    (fun t ht => (M1 t ht).1) (fun t ht => (M1 t ht).2) M2 e hasum
    (by rw [M0, hb₀d]; simp only [Fin.sum_univ_three, inner_smul_unit he1, one_mul]; linarith)
  -- the line motion on `t ≤ 0`
  obtain ⟨x, hxd⟩ : ∃ x : ℝ → Fin 3 → ℝ, x = fun t k => ⟪e, Qf b₀ t k⟫ := ⟨_, rfl⟩
  obtain ⟨x', hx'd⟩ : ∃ x' : ℝ → Fin 3 → ℝ, x' = fun t k => ⟪e, Pf b₀ t k⟫ := ⟨_, rfl⟩
  have hQx : ∀ t, t ≤ Θ → Qf b₀ t = fun k => x t k • e := by
    intro t ht; funext k; rw [hxd]; exact (hcol t ht k).1
  have hx : ∀ t ≤ 0, HasDerivAt x (x' t) t := by
    intro t ht
    rw [hxd, hx'd]
    exact hasDerivAt_inner_components (f := e) (M1 t (ht.trans hΘ)).1
  have hx' : ∀ t ≤ 0, HasDerivAt x' (fun i => -pairLap 1 (fun _ => 1) (x t) (x t) i) t := by
    intro t ht
    have h := hasDerivAt_inner_components (f := e) (M1 t (ht.trans hΘ)).2
    rw [← hx'd] at h
    convert h using 1
    all_goals try rfl
    funext i
    rw [hQx t (ht.trans hΘ), accel_line 1 _ (x t) he1 i, inner_smul_unit he1]
  have hd : ∀ t ≤ 0, ∀ i j, i ≠ j → x t i ≠ x t j := by
    intro t ht i j hij heq
    have hQe : Qf b₀ t j = Qf b₀ t i := by
      rw [hQx t (ht.trans hΘ)]
      show x t j • e = x t i • e
      rw [heq]
    have h3 := M3 t ht i j hij
    rw [hQe, sub_self, norm_zero] at h3
    have h4 : 0 < κ' * (R + |t|) := mul_pos hκ (by linarith [abs_nonneg t])
    linarith
  have hxa : Tendsto x' atBot (𝓝 α) := by
    rw [hx'd]
    refine tendsto_pi_nhds.2 fun k => ?_
    have h2 : Tendsto (fun t => ⟪e, Pf b₀ t k⟫) atBot (𝓝 ⟪e, a k⟫) :=
      tendsto_const_nhds.inner (tendsto_pi_nhds.1 M2 k)
    rw [ha k, inner_smul_unit he1] at h2
    exact h2
  have hx0 : x 0 = β := by
    funext k; rw [hxd]; show ⟪e, Qf b₀ 0 k⟫ = β k; rw [M0, hb₀d, inner_smul_unit he1]
  have hx'0 : x' 0 0 + x' 0 1 + x' 0 2 = 0 := by
    have h := (hmom 0 hΘ).1
    simp only [Fin.sum_univ_three, one_mul] at h
    rw [hx'd]; exact h
  -- the transverse fields of the family
  obtain ⟨Lk, hLkd⟩ : ∃ Lk, Lk = lipK 1 κ' (fun _ : Fin 3 => (1 : ℝ)) := ⟨_, rfl⟩
  have hLk : 0 ≤ Lk := by rw [hLkd]; exact lipK_nonneg hG hm hκ
  have hfield : ∀ c : Fin 3 → ℝ, c 0 + c 1 + c 2 = 0 → ∃ y y' : ℝ → Fin 3 → ℝ, ∃ A : ℝ,
      0 ≤ A ∧
      (∀ t ≤ 0, HasDerivAt y (y' t) t ∧
        HasDerivAt y' (fun i => -pairLap 1 (fun _ => 1) (x t) (y t) i) t) ∧
      y 0 = c ∧ Tendsto y' atBot (𝓝 0) ∧
      (∀ t ≤ 0, ∀ k, |y t k| ≤ A ∧ |y' t k| ≤ A * ((R - t) ^ 2)⁻¹) ∧
      y' 0 0 + y' 0 1 + y' 0 2 = 0 ∧
      J₁ (fun k => ⟪e, Qf b₀ Θ k⟫) ≠ 0 ∧
      wfun Qf Pf Θ f b₀ c = -ellCoeff (fun k => ⟪e, Qf b₀ Θ k⟫)
        * ∑ k, (β k * y' 0 k - x' 0 k * c k) := by
    intro c hc
    obtain ⟨Y, Y', hY, hY0, hYl⟩ := hF.2.2.2.1 b₀ hb₀δ (fun k => c k • f)
    obtain ⟨hX, hEq⟩ := wfun_eq_wronskian (c := c) he hf hΘ hr hκ hR hLR ha hα hβ hδ hC hC₂
      (by rw [← hb₀d]; exact hF) hc (by rw [← hb₀d]; exact hY) hYl hY0
    rw [← hb₀d] at hX hEq
    have hjb := jacobi_bounds (G := 1) (m := fun _ : Fin 3 => (1 : ℝ)) (q := Qf b₀) (Y := Y)
      (Y' := Y') hG hm hκ hR M3 hLR (fun t ht => (hY t (ht.trans hΘ)).1)
      (fun t ht => (hY t (ht.trans hΘ)).2) hYl
    have hfar := linear_far (e := Y) (e' := Y')
      (f := fun t => accelD 1 (fun _ => 1) (Qf b₀ t) (Y t)) hLk hR (by rw [hLkd]; exact hLR)
      (fun t ht => (hY t (ht.trans hΘ)).1) (fun t ht => (hY t (ht.trans hΘ)).2)
      (fun t ht => by
        have h := norm_accelD_sol_le (G := 1) (m := fun _ : Fin 3 => (1 : ℝ)) hG hm hκ hR0
          (x := Qf b₀ t) (w := Y t) (M3 t ht)
        rw [abs_of_nonpos ht, ← sub_eq_add_neg, ← hLkd] at h
        exact h)
      hYl (fun s hs => by have h := hjb.1 s hs; linarith)
    refine ⟨fun t k => ⟪f, Y t k⟫, fun t k => ⟪f, Y' t k⟫, (2 + Lk) * ‖Y 0‖, by positivity,
      fun t ht => ?_, ?_, tendsto_transverse_part hYl, fun t ht k => ?_, ?_, hX, ?_⟩
    · have h2 := (hY t (ht.trans hΘ)).2
      rw [hQx t (ht.trans hΘ)] at h2
      exact hasDerivAt_transverse_part he1 hef (hY t (ht.trans hΘ)).1 h2
    · funext k; show ⟪f, Y 0 k⟫ = c k; rw [hY0]; exact inner_smul_unit hf1 (c k)
    · have hc1 : ∀ v : Pt, |⟪f, v⟫| ≤ ‖v‖ := fun v => by
        have := abs_real_inner_le_norm f v
        rwa [hf1, one_mul] at this
      have hpos : 0 < R - t := by linarith
      constructor
      · refine (hc1 _).trans ((norm_le_pi_norm (Y t) k).trans ((hfar.2 t ht).trans ?_))
        have := norm_nonneg (Y 0)
        nlinarith
      · refine (hc1 _).trans ((norm_le_pi_norm (Y' t) k).trans ((hfar.1 t ht).trans ?_))
        have h0 : 0 ≤ ((R - t) ^ 2)⁻¹ := by positivity
        have := norm_nonneg (Y 0)
        have h1 : Lk * ‖Y 0‖ ≤ (2 + Lk) * ‖Y 0‖ := by nlinarith
        exact mul_le_mul_of_nonneg_right h1 h0
    · -- the transverse velocities have sum zero
      have hS' : ∀ t, t ≤ 0 → HasDerivAt (fun t => ∑ k, (inner ℝ f (Y' t k) : ℝ)) 0 t := by
        intro t ht
        have h2 := (hY t (ht.trans hΘ)).2
        rw [hQx t (ht.trans hΘ)] at h2
        have htr := hasDerivAt_transverse_part he1 hef (hY t (ht.trans hΘ)).1 h2
        have h := HasDerivAt.sum (u := Finset.univ) (A := fun k t => (inner ℝ f (Y' t k) : ℝ))
          (fun k _ => hasDerivAt_pi.mp htr.2 k)
        have h0 : ∑ k, -pairLap 1 (fun _ => 1) (x t) (fun k => (inner ℝ f (Y t k) : ℝ)) k = 0 := by
          rw [Finset.sum_neg_distrib, sum_pairLap_unit, neg_zero]
        rw [h0] at h
        convert h using 1
        all_goals try rfl
      have hT : Tendsto (fun t => ∑ k, (inner ℝ f (Y' t k) : ℝ)) atBot (𝓝 0) := by
        have h1 := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun k _ =>
          (tendsto_pi_nhds.mp (tendsto_transverse_part (f := f) hYl) k)
        simpa using h1
      have hT2 : Tendsto (fun t => ∑ k, (inner ℝ f (Y' t k) : ℝ)) atBot
          (𝓝 (∑ k, (inner ℝ f (Y' 0 k) : ℝ))) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_le_atBot 0] with s hs
        exact const_on_Iic hS' s 0 hs le_rfl
      have h := tendsto_nhds_unique hT2 hT
      simp only [Fin.sum_univ_three] at h
      exact h
    · rw [hEq]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hY0, hx'd]
      show ⟪e, Qf b₀ 0 k⟫ * ⟪f, Y' 0 k⟫ - ⟪e, Pf b₀ 0 k⟫ * ⟪f, c k • f⟫
        = β k * ⟪f, Y' 0 k⟫ - ⟪e, Pf b₀ 0 k⟫ * c k
      rw [M0, hb₀d, inner_smul_unit he1, inner_smul_unit hf1]
  -- the symplectic form of two family fields vanishes
  have homega : ∀ (y y' z z' : ℝ → Fin 3 → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      (∀ t ≤ 0, HasDerivAt y (y' t) t ∧
        HasDerivAt y' (fun i => -pairLap 1 (fun _ => 1) (x t) (y t) i) t) →
      (∀ t ≤ 0, ∀ k, |y t k| ≤ A ∧ |y' t k| ≤ A * ((R - t) ^ 2)⁻¹) →
      (∀ t ≤ 0, HasDerivAt z (z' t) t ∧
        HasDerivAt z' (fun i => -pairLap 1 (fun _ => 1) (x t) (z t) i) t) →
      (∀ t ≤ 0, ∀ k, |z t k| ≤ B ∧ |z' t k| ≤ B * ((R - t) ^ 2)⁻¹) →
      ∑ k, (y 0 k * z' 0 k - y' 0 k * z 0 k) = 0 := by
    intro y y' z z' A B hA hB hy hyb hz hzb
    have hd0 : ∀ t, t ≤ 0 → HasDerivAt (fun t => ∑ k, (y t k * z' t k - y' t k * z t k)) 0 t :=
      fun t ht => hasDerivAt_omega (hy t ht).1 (hy t ht).2 (hz t ht).1 (hz t ht).2
    have hbound : ∀ t, t ≤ 0 → |∑ k, (y 0 k * z' 0 k - y' 0 k * z 0 k)|
        ≤ 6 * (A * B) * ((R - t) ^ 2)⁻¹ := by
      intro t ht
      have hc := const_on_Iic hd0 t 0 ht le_rfl
      try simp only at hc
      rw [hc]
      have hk : ∀ k, |y t k * z' t k - y' t k * z t k| ≤ 2 * (A * B) * ((R - t) ^ 2)⁻¹ := by
        intro k
        obtain ⟨h1, h2⟩ := hyb t ht k
        obtain ⟨h3, h4⟩ := hzb t ht k
        have h0 : 0 ≤ ((R - t) ^ 2)⁻¹ := by positivity
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul]
        have a1 := mul_le_mul h1 h4 (abs_nonneg _) hA
        have a2 := mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
        have e1 : A * (B * ((R - t) ^ 2)⁻¹) = A * B * ((R - t) ^ 2)⁻¹ := by ring
        have e2 : A * ((R - t) ^ 2)⁻¹ * B = A * B * ((R - t) ^ 2)⁻¹ := by ring
        linarith
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h0 : 0 ≤ A * B * ((R - t) ^ 2)⁻¹ := by positivity
      norm_num
      linarith
    have hlim := (tendsto_inv_sq_sub R).const_mul (6 * (A * B))
    rw [mul_zero] at hlim
    have h := ge_of_tendsto hlim (by
      filter_upwards [eventually_le_atBot 0] with t ht
      exact hbound t ht)
    exact abs_nonpos_iff.mp h
  -- the contradiction
  by_contra hcon
  push_neg at hcon
  obtain ⟨yb, yb', Ab, hAb, hyb, hyb0, hybl, hybb, hybs, hX, hwb⟩ := hfield β hβ
  have hκ0 := ellCoeff_pos hX
  -- for every family field, `∑ β y'(0) = ∑ x'(0) c`
  have hW : ∀ c : Fin 3 → ℝ, c 0 + c 1 + c 2 = 0 →
      ∑ k, (yb' 0 k - x' 0 k) * c k = 0 := by
    intro c hc
    obtain ⟨y, y', A, hA, hy, hy0, -, hyb2, -, -, hw⟩ := hfield c hc
    have h1 : ∑ k, (β k * y' 0 k - x' 0 k * c k) = 0 := by
      have h2 := hcon c hc
      rw [hw] at h2
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h (neg_ne_zero.mpr hκ0.ne')
      · exact h
    have h3 := homega yb yb' y y' Ab A hAb hA hyb hybb hy hyb2
    rw [hyb0, hy0] at h3
    simp only [Fin.sum_univ_three] at h1 h3 ⊢
    linarith
  have hsum : (yb' 0 0 - x' 0 0) + (yb' 0 1 - x' 0 1) + (yb' 0 2 - x' 0 2) = 0 := by
    linarith
  have h := hW (fun k => yb' 0 k - x' 0 k) hsum
  simp only [Fin.sum_univ_three] at h
  have hv : yb' 0 = x' 0 := by
    have s0 := sq_nonneg (yb' 0 0 - x' 0 0)
    have s1 := sq_nonneg (yb' 0 1 - x' 0 1)
    have s2 := sq_nonneg (yb' 0 2 - x' 0 2)
    have e0 : yb' 0 0 - x' 0 0 = 0 := by nlinarith
    have e1 : yb' 0 1 - x' 0 1 = 0 := by nlinarith
    have e2 : yb' 0 2 - x' 0 2 = 0 := by nlinarith
    funext k
    fin_cases k
    · show yb' 0 0 = x' 0 0; linarith
    · show yb' 0 1 = x' 0 1; linarith
    · show yb' 0 2 = x' 0 2; linarith
  have hβne : β ≠ 0 := fun h0 => by
    have h1 := congrFun h0 0
    have h2 := congrFun h0 1
    simp only [Pi.zero_apply] at h1 h2
    linarith
  exact not_rotation_past (G := 1) (m := fun _ => 1) hx hx' (fun t ht => (hyb t ht).1)
    (fun t ht => (hyb t ht).2) hd hα0 hxa hybl (Or.inl (by rw [hyb0]; exact hβne)) 0 le_rfl 1
    ⟨by rw [hyb0, one_smul, hx0], by rw [hv, one_smul]⟩

/-- **The adapted chart without the non-degeneracy hypothesis.** `adapted_chart` with `hnd`
supplied by `nondegenerate`. -/
theorem adapted_chart' {Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt} {q p : ℝ → Fin 3 → Pt}
    {a : Fin 3 → Pt} {e f : Pt} {α β : Fin 3 → ℝ} {Θ r κ' R Vb δ C C₂ L : ℝ} {Φ : E2 → E4}
    (he : toC e = 1) (hf : toC f = Complex.I) (hΘ : 0 ≤ Θ) (hr : 0 < r) (hκ : 0 < κ')
    (hR : 1 ≤ R) (hLR : 4 * lipK 1 κ' (fun _ : Fin 3 => (1 : ℝ)) ≤ R)
    (hθ : 2 * lipK 1 κ' (fun _ : Fin 3 => (1 : ℝ)) / R < 3 / 2)
    (ha : ∀ i, a i = α i • e) (hα : α 0 + α 1 + α 2 = 0) (hα0 : α ≠ 0)
    (hβ : β 0 + β 1 + β 2 = 0) (hβ₀ : β 0 < β 1) (hβ₁ : β 1 < β 2)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂)
    (hF : FamData Qf Pf q p a (fun i => β i • e) Θ r κ' R Vb δ C C₂)
    (hcone : ∀ b, ‖b - (fun i => β i • e)‖ ≤ δ →
      ‖chart Qf Pf Θ b - Eplus.toVec‖ ≤ CollinearSign.coneRadius)
    (hL : 0 ≤ L) (hLK : L * (2 * CollinearSign.coneK) < 1)
    (hΦ : ∀ u v, ‖Φ u - Φ v‖ ≤ L * ‖u - v‖)
    (hgraph : (frame (chart Qf Pf Θ (fun i => β i • e) - Eplus.toVec)).2
      = Φ (frame (chart Qf Pf Θ (fun i => β i • e) - Eplus.toVec)).1) :
    ∃ cx cy : Fin 3 → ℝ, cx 0 + cx 1 + cx 2 = 0 ∧ cy 0 + cy 1 + cy 2 = 0 ∧ cx ≠ 0 ∧
      wfun Qf Pf Θ f (fun i => β i • e) cx = 0 ∧ wfun Qf Pf Θ f (fun i => β i • e) cy ≠ 0 ∧
    ∃ η : ℝ, 0 < η ∧ ∃ Z₀ : ℂ, Z₀ ≠ 0 ∧ ∃ Cρ Cl Cz LΛ : ℝ, 0 ≤ Cρ ∧ 0 ≤ Cl ∧ 0 ≤ Cz ∧
      0 ≤ LΛ ∧ ∃ ξ₁ : ℝ, 0 < ξ₁ ∧ ξ₁ ≤ η ∧
    -- the slope
    (rhoF Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e) cx cy 0 = 0 ∧
      ContinuousOn (rhoF Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e)
        cx cy) (Icc (-η) η) ∧
      ∀ ξ, |ξ| ≤ η → |rhoF Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e)
        cx cy ξ| ≤ Cρ * |ξ|) ∧
    -- (a) continuity
    ContinuousOn (fun w : ℝ × ℝ × ℝ => adChart Qf Pf Θ f (fun i => β i • e)
        (fun i => LongitudinalSign.cvec i • e) cx cy w.1 w.2.1 w.2.2)
      {w | |w.1| ≤ η ∧ |w.2.1| ≤ η ∧ |w.2.2| ≤ η} ∧
    ContinuousOn (fun w : ℝ × ℝ × ℝ => (frame (adChart Qf Pf Θ f (fun i => β i • e)
        (fun i => LongitudinalSign.cvec i • e) cx cy w.1 w.2.1 w.2.2 - Eplus.toVec)).1)
      {w | |w.1| ≤ η ∧ |w.2.1| ≤ η ∧ |w.2.2| ≤ η} ∧
    -- (b) angular momentum
    ContinuousOn (fun ξ => wfun Qf Pf Θ f
      ((fun i => β i • e) + ξ • (fun i => LongitudinalSign.cvec i • e)) cy) (Icc (-η) η) ∧
    (∀ ξ, |ξ| ≤ η →
      |wfun Qf Pf Θ f (fun i => β i • e) cy| / 2
        ≤ |wfun Qf Pf Θ f ((fun i => β i • e) + ξ • (fun i => LongitudinalSign.cvec i • e)) cy| ∧
      0 < wfun Qf Pf Θ f (fun i => β i • e) cy
        * wfun Qf Pf Θ f ((fun i => β i • e) + ξ • (fun i => LongitudinalSign.cvec i • e)) cy) ∧
    (∀ ξ x y : ℝ, |ξ| ≤ η → |x| ≤ η → |y| ≤ η →
      |ellF (adChart Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e)
          cx cy ξ x y)
        - y * wfun Qf Pf Θ f ((fun i => β i • e) + ξ • (fun i => LongitudinalSign.cvec i • e)) cy|
        ≤ Cl * (x ^ 2 + y ^ 2)) ∧
    -- (c) bending
    (∀ ξ x y : ℝ, |ξ| ≤ η → |x| ≤ η → |y| ≤ η →
      ‖bzL (adChart Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e)
          cx cy ξ x y) - (x : ℂ) * Z₀‖ ≤ Cz * (|ξ| * |x| + |y| + x ^ 2)) ∧
    -- (d) longitudinal sign
    (∀ ξ, 0 < ξ → ξ ≤ ξ₁ →
      0 < sgn Φ (adChart Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e)
        cx cy ξ 0 0) ∧
      sgn Φ (adChart Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e)
        cx cy (-ξ) 0 0) < 0) ∧
    (∀ ξ x y : ℝ, |ξ| ≤ η → |x| ≤ η → |y| ≤ η →
      |sgn Φ (adChart Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e)
          cx cy ξ x y)
        - sgn Φ (adChart Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e)
          cx cy ξ 0 0)| ≤ LΛ * (|x| + |y|)) ∧
    (∀ ξ₀, 0 < ξ₀ → ξ₀ ≤ ξ₁ → ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ x₁ : ℝ, 0 < x₁ ∧ x₁ ≤ η ∧
      ∀ x y : ℝ, |x| ≤ x₁ → |y| ≤ x₁ →
        c₀ ≤ sgn Φ (adChart Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e)
          cx cy ξ₀ x y) ∧
        sgn Φ (adChart Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e)
          cx cy (-ξ₀) x y) ≤ -c₀) ∧
    -- (e) the base point and the energy relation
    adChart Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e) cx cy 0 0 0
      = chart Qf Pf Θ (fun i => β i • e) ∧
    (∀ ξ x y : ℝ, |ξ| ≤ η → |x| ≤ η → |y| ≤ η →
      0 < energy
        (jacobiZ₁ (Qf (adPoint Qf Pf Θ f (fun i => β i • e)
          (fun i => LongitudinalSign.cvec i • e) cx cy ξ x y)) Θ)
        (jacobiZ₂ (Qf (adPoint Qf Pf Θ f (fun i => β i • e)
          (fun i => LongitudinalSign.cvec i • e) cx cy ξ x y)) Θ)
        (jacobiZ₁ (fun u i => -Pf (adPoint Qf Pf Θ f (fun i => β i • e)
          (fun i => LongitudinalSign.cvec i • e) cx cy ξ x y) u i) Θ)
        (jacobiZ₂ (fun u i => -Pf (adPoint Qf Pf Θ f (fun i => β i • e)
          (fun i => LongitudinalSign.cvec i • e) cx cy ξ x y) u i) Θ) →
      0 < (State.ofVec (adChart Qf Pf Θ f (fun i => β i • e)
        (fun i => LongitudinalSign.cvec i • e) cx cy ξ x y)).G) := by
  exact adapted_chart he hf hΘ hr hκ hR hLR hθ ha hα hα0 hβ hβ₀ hβ₁ hδ hC hC₂ hF hcone hL hLK
    hΦ hgraph (nondegenerate he hf hΘ hr hκ hR hLR ha hα hα0 hβ hβ₀ hδ hC hC₂ hF)

end

end CollinearScattering.BeamChart
