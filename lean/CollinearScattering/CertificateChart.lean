import CollinearScattering.RestPoints
import CollinearScattering.TimeChange

/-!
# Certificates with segments in the regularized chart

On the segments that the code computes in the
Levi-Civita chart (`numerics/validated/lc.py`) the flow rows enclose the derivative of the map
"flow for a fixed regularized time". This map differs from the map at fixed reduced time by a
rank-one term along the field, so the code's linear system holds for `w(t_i) + c_i f(x_i)` rather
than for the Lean variation `w(t_i)`, and its end row is the cone condition for `w(T) + c f(x_N)`.

* `admissible_of_certificate'`: `Reduced.admissible_of_certificate` with the end premise of `hnd`
  weakened to "for every real `c`, the cone condition holds for `w(T) + c • fieldVec (x N)`".
  The proof supplies it because `t ↦ w t + c • fieldVec (Q t)` is again a solution of the
  variational equation (the velocity of a solution is one) that is bounded in the future, so
  `variation_forward` puts it in the stable cone.
* The Levi-Civita chart of lc.py for the pair 23 (`fieldLC`, `GLC`, `fromLC`, `thetaLC`), and
  - `segment_of_timeChange`: a curve moving along `fieldVec` up to a positive speed factor gives a
    solution piece of `fieldVec` of length `∫ θ`;
  - `regular_fromLC23`, `Gvec_fromLC23`: the image of a point with `ξ, E1, L+ ≠ 0` is regular, and
    `Gvec ∘ fromLC = 2 m'² G_R / (|E1|² |ξ|²)`;
  - `lc_segment`: a solution of the regularized field gives the hypotheses `hseg`, `hregγ` for its
    piece, under the two named hypotheses `ChartIdentity pair23` and `FirstIntegralGLC`, which
    are proved in `ChartIdentities.lean`.
-/

namespace CollinearScattering.CertificateChart

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
open CollinearScattering.Reduced

/-- The original premise of `hnd` implies the weakened one: take `c = 0`. -/
lemma cone_of_forall_cone {X₂ Y₂ : Type*} [NormedAddCommGroup X₂] [NormedAddCommGroup Y₂]
    [NormedSpace ℝ X₂] [NormedSpace ℝ Y₂]
    (W₂ : (Fin 6 → ℝ) ≃L[ℝ] X₂ × Y₂) (L₂ : ℝ) (v f : Fin 6 → ℝ)
    (h : ∀ c : ℝ, ‖(W₂ (v + c • f)).1‖ ≤ L₂ * ‖(W₂ (v + c • f)).2‖) :
    ‖(W₂ v).1‖ ≤ L₂ * ‖(W₂ v).2‖ := by
  simpa using h 0

/-- **A certificate with regularized segments gives an admissible connecting orbit.** The same
statement as `Reduced.admissible_of_certificate`, except that the end premise of `hnd` is the cone
condition at the Euler end, `‖(W₂ v).1‖ ≤ L₂ * ‖(W₂ v).2‖`, for every vector
`v = w T + c • fieldVec (x N)`, `c` real, instead of only for `v = w T`. -/
theorem admissible_of_certificate'
    {X₁ Y₁ X₂ Y₂ Ps Pf : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [CompleteSpace Y₂]
    [NormedAddCommGroup Ps] [InnerProductSpace ℝ Ps]
    [NormedAddCommGroup Pf] [InnerProductSpace ℝ Pf]
    -- the Lagrange collision point: adapted coordinates and derivative bounds on a ball
    {W₁ : (Fin 6 → ℝ) ≃L[ℝ] X₁ × Y₁} {gu₁ : X₁ × Y₁ → X₁} {gs₁ : X₁ × Y₁ → Y₁}
    (hc₁ : Conjugate fieldVec Lminus.toVec W₁ gu₁ gs₁)
    {A₁ : X₁ →L[ℝ] X₁} {D₁ : Y₁ →L[ℝ] Y₁} {Du₁ : X₁ × Y₁ → (X₁ × Y₁ →L[ℝ] X₁)}
    {Ds₁ : X₁ × Y₁ → (X₁ × Y₁ →L[ℝ] Y₁)} {a₁ b₁ ℓ₁ ρ₁ L₁ : ℝ}
    (hd₁ : RestData gu₁ gs₁ A₁ D₁ Du₁ Ds₁ a₁ b₁ ℓ₁ ρ₁)
    (hL₁ : 0 < L₁) (hL₁a : ℓ₁ < (b₁ - ℓ₁) * L₁) (hL₁b : ℓ₁ * L₁ < a₁ - ℓ₁)
    -- the Euler ejection point
    {W₂ : (Fin 6 → ℝ) ≃L[ℝ] X₂ × Y₂} {gu₂ : X₂ × Y₂ → X₂} {gs₂ : X₂ × Y₂ → Y₂}
    (hc₂ : Conjugate fieldVec Eplus.toVec W₂ gu₂ gs₂)
    {A₂ : X₂ →L[ℝ] X₂} {D₂ : Y₂ →L[ℝ] Y₂} {Du₂ : X₂ × Y₂ → (X₂ × Y₂ →L[ℝ] X₂)}
    {Ds₂ : X₂ × Y₂ → (X₂ × Y₂ →L[ℝ] Y₂)} {a₂ b₂ ℓ₂ ρ₂ L₂ : ℝ}
    (hd₂ : RestData gu₂ gs₂ A₂ D₂ Du₂ Ds₂ a₂ b₂ ℓ₂ ρ₂)
    (hL₂ : 0 < L₂) (hL₂a : ℓ₂ < (a₂ - ℓ₂) * L₂) (hL₂b : ℓ₂ * L₂ < b₂ - ℓ₂)
    -- the nodes, the solution pieces between them, and the two end conditions
    (x : ℕ → Fin 6 → ℝ) (d : ℕ → ℝ) (γ : ℕ → ℝ → Fin 6 → ℝ) (N : ℕ)
    (hseg : ∀ i < N, 0 ≤ d i ∧ Glue.SolOn fieldVec (γ i) (Icc 0 (d i)) ∧ γ i 0 = x i ∧
      γ i (d i) = x (i + 1))
    {u₁ : ℝ → X₁} {s₁ : ℝ → Y₁}
    (o₁ : Cone.BackwardOrbit gu₁ gs₁ (Metric.closedBall (0 : X₁ × Y₁) ρ₁) u₁ s₁ 0)
    (hbase₁ : ‖u₁ 0‖ + ℓ₁ * ρ₁ / a₁ ≤ ρ₁) (hx₀ : x 0 = Lminus.toVec + W₁.symm (u₁ 0, s₁ 0))
    {u₂ : ℝ → X₂} {s₂ : ℝ → Y₂}
    (o₂ : Cone.ForwardOrbit gu₂ gs₂ (Metric.closedBall (0 : X₂ × Y₂) ρ₂) u₂ s₂ 0)
    (hbase₂ : ‖s₂ 0‖ + ℓ₂ * ρ₂ / b₂ ≤ ρ₂) (hxN : x N = Eplus.toVec + W₂.symm (u₂ 0, s₂ 0))
    -- no collision of body 2 on any piece
    (hreg₁ : ∀ z ∈ Metric.closedBall (0 : X₁ × Y₁) ρ₁,
      (State.ofVec (Lminus.toVec + W₁.symm z)).Regular)
    (hreg₂ : ∀ z ∈ Metric.closedBall (0 : X₂ × Y₂) ρ₂,
      (State.ofVec (Eplus.toVec + W₂.symm z)).Regular)
    (hregγ : ∀ i < N, ∀ t ∈ Icc 0 (d i), (State.ofVec (γ i t)).Regular)
    -- slow approach: the last node lies in a cone around the slow stable directions
    (πp : Y₂ →L[ℝ] Ps) (πr : Y₂ →L[ℝ] Pf) (Ap : Ps →L[ℝ] Ps) (Ar : Pf →L[ℝ] Pf)
    (hcp : ∀ y, πp (D₂ y) = Ap (πp y)) (hcr : ∀ y, πr (D₂ y) = Ar (πr y))
    (hnp : ∀ y, ‖πp y‖ ≤ ‖y‖) (hnr : ∀ y, ‖πr y‖ ≤ ‖y‖)
    (hsum : ∀ y, ‖y‖ ≤ ‖πp y‖ + ‖πr y‖)
    {μ ν σ : ℝ} (hAp : ∀ x, -μ * ‖x‖ ^ 2 ≤ ⟪x, Ap x⟫) (hAr : ∀ y, ⟪y, Ar y⟫ ≤ -ν * ‖y‖ ^ 2)
    (hσ : 0 < σ)
    (hgap : ℓ₂ * max 1 L₂ * (1 + σ ^ 2) ≤ (ν - μ - 2 * (ℓ₂ * max 1 L₂)) * σ)
    (hrate : μ + ℓ₂ * max 1 L₂ * (1 + σ) < 1)
    (hslow : ‖πr (s₂ 0)‖ ≤ σ * ‖πp (s₂ 0)‖) (hp0 : πp (s₂ 0) ≠ 0)
    -- transversality: the linearized boundary value problem has only the zero solution
    (Λ₁ Λ₂ : (ℝ → Fin 6 → ℝ) →ₗ[ℝ] ℝ)
    (hnd : ∀ Q w : ℝ → Fin 6 → ℝ,
      (∀ i < N, ∀ t ∈ Icc 0 (d i), Q (∑ j ∈ Finset.range i, d j + t) = γ i t) →
      (∀ t ∈ Icc 0 (∑ j ∈ Finset.range N, d j),
        HasDerivAt w (fderiv ℝ fieldVec (Q t) (w t)) t) →
      (∀ t ∈ Icc 0 (∑ j ∈ Finset.range N, d j), fderiv ℝ Gvec (Q t) (w t) = 0) →
      ‖(W₁ (w 0)).2‖ ≤ L₁ * ‖(W₁ (w 0)).1‖ →
      (∀ c : ℝ,
        ‖(W₂ (w (∑ j ∈ Finset.range N, d j) + c • fieldVec (x N))).1‖
          ≤ L₂ * ‖(W₂ (w (∑ j ∈ Finset.range N, d j) + c • fieldVec (x N))).2‖) →
      Λ₁ w = 0 → Λ₂ w = 0 → ∀ t ∈ Icc 0 (∑ j ∈ Finset.range N, d j), w t = 0) :
    ∃ (Q : ℝ → Fin 6 → ℝ) (ψ : ℝ → ℝ),
      IsConnecting (fun t => State.ofVec (Q t)) ψ
        ((∫ τ in Ioi 0, Q τ 3) + ∫ τ in Iic 0, Q τ 3) ∧
      Transversal (fun t => State.ofVec (Q t)) ∧
      SlowApproach (fun t => State.ofVec (Q t)) ∧
      (∀ t ≤ 0, Q t = Lminus.toVec + W₁.symm (u₁ t, s₁ t)) ∧
      (∀ i < N, ∀ t ∈ Icc 0 (d i), Q (∑ j ∈ Finset.range i, d j + t) = γ i t) ∧
      (∀ t, ∑ j ∈ Finset.range N, d j ≤ t →
        Q t = Eplus.toVec + W₂.symm (u₂ (t - ∑ j ∈ Finset.range N, d j),
          s₂ (t - ∑ j ∈ Finset.range N, d j))) := by
  obtain ⟨Q, ψ, hconn, hpast, hpieces, hfut, hcone₂⟩ :=
    isConnecting_of_certificate hc₁ hd₁.hyp hL₁ hL₁a hL₁b hc₂ hd₂.hyp hL₂ hL₂a hL₂b x d γ N hseg
      o₁ hbase₁ hx₀ o₂ hbase₂ hxN hreg₁ hreg₂ hregγ
  have hT0 : 0 ≤ ∑ j ∈ Finset.range N, d j :=
    Finset.sum_nonneg fun j hj => (hseg j (Finset.mem_range.mp hj)).1
  refine ⟨Q, ψ, hconn, ?_, ?_, hpast, hpieces, hfut⟩
  · -- transversality
    apply transversal_of_separating Λ₁ Λ₂
    intro w hw h1 h2
    obtain ⟨hv, hm, hp⟩ := hw
    have hv' : ∀ t, HasDerivAt w (fderiv ℝ fieldVec (Q t) (w t)) t := fun t => by
      have h := hv t
      simp only [State.toVec_ofVec] at h
      exact h
    have hcw : Continuous w := continuous_iff_continuousAt.mpr fun t => (hv' t).continuousAt
    obtain ⟨R₁, hR₁⟩ := bounded_of_tendsto_atBot hcw hm 0
    obtain ⟨R₂, hR₂⟩ := bounded_of_tendsto_atTop hcw hp (∑ j ∈ Finset.range N, d j)
    have hx₁ : ∀ t ≤ 0, W₁ (Q t - Lminus.toVec) ∈ Metric.closedBall (0 : X₁ × Y₁) ρ₁ := by
      intro t ht
      rw [hpast t ht, add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply]
      exact o₁.mem t ht
    have hx₂ : ∀ t ≥ ∑ j ∈ Finset.range N, d j,
        W₂ (Q t - Eplus.toVec) ∈ Metric.closedBall (0 : X₂ × Y₂) ρ₂ := by
      intro t ht
      rw [hfut t ht, add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply]
      exact o₂.mem _ (by linarith)
    obtain ⟨hk₁, hz₁⟩ := variation_backward hc₁ hd₁ hL₁ hL₁a hL₁b hx₁ (fun t _ => hv' t) hR₁
    obtain ⟨_, hz₂⟩ := variation_forward hc₂ hd₂ hL₂ hL₂a hL₂b hx₂ (fun t _ => hv' t) hR₂
    -- the velocity `fieldVec (Q t)` solves the variational equation and tends to zero
    have hQd : ∀ t, HasDerivAt Q (fieldVec (Q t)) t := fun t => by
      have h := hconn.sol.hasDerivAt_toVec t
      simp only [State.toVec_ofVec] at h
      exact h
    have hregQ : ∀ t, (State.ofVec (Q t)).Regular := fun t => hconn.sol.reg t
    have hfd : ∀ t, HasDerivAt (fun t => fieldVec (Q t))
        (fderiv ℝ fieldVec (Q t) (fieldVec (Q t))) t := fun t =>
      (differentiableAt_fieldVec (hregQ t)).hasFDerivAt.comp_hasDerivAt t (hQd t)
    have hQlim : Tendsto Q atTop (𝓝 Eplus.toVec) := by
      have h := hconn.right.tendsto_toVec
      simp only [State.toVec_ofVec] at h
      exact h
    have hflim : Tendsto (fun t => fieldVec (Q t)) atTop (𝓝 0) := by
      have hcE : ContinuousAt fieldVec Eplus.toVec :=
        (differentiableAt_fieldVec (w := Eplus.toVec) Eplus_regular).continuousAt
      have h := hcE.tendsto.comp hQlim
      rw [fieldVec_Eplus] at h
      exact h
    -- the end premise of `hnd` for every `c`
    have hQT : Q (∑ j ∈ Finset.range N, d j) = x N := by
      rw [hfut _ le_rfl, sub_self, hxN]
    have hk₂ : ∀ c : ℝ,
        ‖(W₂ (w (∑ j ∈ Finset.range N, d j) + c • fieldVec (x N))).1‖
          ≤ L₂ * ‖(W₂ (w (∑ j ∈ Finset.range N, d j) + c • fieldVec (x N))).2‖ := by
      intro c
      have hvc : ∀ t, HasDerivAt (fun t => w t + c • fieldVec (Q t))
          (fderiv ℝ fieldVec (Q t) (w t + c • fieldVec (Q t))) t := fun t => by
        rw [map_add, _root_.map_smul]
        exact (hv' t).add ((hfd t).const_smul c)
      have hcv : Continuous fun t => w t + c • fieldVec (Q t) :=
        continuous_iff_continuousAt.mpr fun t => (hvc t).continuousAt
      have hlv : Tendsto (fun t => w t + c • fieldVec (Q t)) atTop (𝓝 0) := by
        have h := hp.add (hflim.const_smul c)
        simpa using h
      obtain ⟨R, hR⟩ := bounded_of_tendsto_atTop hcv hlv (∑ j ∈ Finset.range N, d j)
      have h := (variation_forward hc₂ hd₂ hL₂ hL₂a hL₂b hx₂ (fun t _ => hvc t) hR).1
      simp only [hQT] at h
      exact h
    have htan : ∀ t ∈ Icc 0 (∑ j ∈ Finset.range N, d j), fderiv ℝ Gvec (Q t) (w t) = 0 := by
      intro t _
      have h := tangent_of_decay_past hconn hv hm t
      simp only [State.toVec_ofVec] at h
      exact h
    have hmid := hnd Q w hpieces (fun t _ => hv' t) htan hk₁ hk₂ h1 h2
    intro t
    rcases le_total t 0 with ht | ht
    · exact hz₁ (hmid 0 ⟨le_rfl, hT0⟩) t ht
    · rcases le_total t (∑ j ∈ Finset.range N, d j) with ht' | ht'
      · exact hmid t ⟨ht, ht'⟩
      · exact hz₂ (hmid _ ⟨hT0, le_rfl⟩) t ht'
  · -- slow approach
    rintro ⟨C, hC⟩
    have hδ : 0 ≤ ℓ₂ * max 1 L₂ :=
      mul_nonneg hd₂.hℓ (le_trans zero_le_one (le_max_left _ _))
    have hN : ∀ t ≥ 0, ‖gs₂ (u₂ t, s₂ t) - D₂ (s₂ t)‖ ≤ ℓ₂ * max 1 L₂ * ‖s₂ t‖ := by
      intro t ht
      have hz := o₂.mem t ht
      have h3 : ‖(gs₂ (u₂ t, s₂ t) - D₂ (s₂ t)) - (gs₂ 0 - D₂ (0 : X₂ × Y₂).2)‖
          ≤ ℓ₂ * ‖(u₂ t, s₂ t) - 0‖ :=
        hd₂.hyp.hNs _ hz _ (Metric.mem_closedBall_self hd₂.hρ)
      have h4 : gs₂ 0 - D₂ (0 : X₂ × Y₂).2 = 0 := hd₂.hyp.hNs0
      rw [h4, sub_zero, sub_zero] at h3
      have h5 : ‖(u₂ t, s₂ t)‖ ≤ max 1 L₂ * ‖s₂ t‖ := by
        rw [Prod.norm_def]
        refine max_le ?_ ?_
        · exact le_trans (hcone₂ t ht)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
        · calc ‖s₂ t‖ = 1 * ‖s₂ t‖ := (one_mul _).symm
            _ ≤ max 1 L₂ * ‖s₂ t‖ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      calc ‖gs₂ (u₂ t, s₂ t) - D₂ (s₂ t)‖ ≤ ℓ₂ * ‖(u₂ t, s₂ t)‖ := h3
        _ ≤ ℓ₂ * (max 1 L₂ * ‖s₂ t‖) := mul_le_mul_of_nonneg_left h5 hd₂.hℓ
        _ = ℓ₂ * max 1 L₂ * ‖s₂ t‖ := by ring
    have hnot := Cone.not_fast_of_slow_cone (u := u₂) (s := s₂) (gs := gs₂) (D := D₂) o₂.ds hδ hN
      πp πr Ap Ar hcp hcr hnp hnr hsum hAp hAr hσ hgap hrate hslow hp0
    apply hnot
    refine ⟨‖(W₂ : (Fin 6 → ℝ) →L[ℝ] X₂ × Y₂)‖
      * (C * Real.exp (-(∑ j ∈ Finset.range N, d j))), fun τ hτ => ?_⟩
    have h6 := hC (∑ j ∈ Finset.range N, d j + τ) (by linarith)
    have h7 : (State.ofVec (Q (∑ j ∈ Finset.range N, d j + τ))).toVec - Eplus.toVec
        = W₂.symm (u₂ τ, s₂ τ) := by
      rw [State.toVec_ofVec, hfut _ (by linarith), add_sub_cancel_left, add_sub_cancel_left]
    try simp only at h6
    rw [h7] at h6
    have h8 : ‖(u₂ τ, s₂ τ)‖
        ≤ ‖(W₂ : (Fin 6 → ℝ) →L[ℝ] X₂ × Y₂)‖ * ‖W₂.symm (u₂ τ, s₂ τ)‖ := by
      have := (W₂ : (Fin 6 → ℝ) →L[ℝ] X₂ × Y₂).le_opNorm (W₂.symm (u₂ τ, s₂ τ))
      simpa using this
    have h9 : Real.exp (-(∑ j ∈ Finset.range N, d j + τ))
        = Real.exp (-(∑ j ∈ Finset.range N, d j)) * Real.exp (-τ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc ‖s₂ τ‖ ≤ ‖(u₂ τ, s₂ τ)‖ := norm_snd_le (u₂ τ, s₂ τ)
      _ ≤ ‖(W₂ : (Fin 6 → ℝ) →L[ℝ] X₂ × Y₂)‖ * ‖W₂.symm (u₂ τ, s₂ τ)‖ := h8
      _ ≤ ‖(W₂ : (Fin 6 → ℝ) →L[ℝ] X₂ × Y₂)‖
            * (C * Real.exp (-(∑ j ∈ Finset.range N, d j + τ))) :=
          mul_le_mul_of_nonneg_left h6 (ContinuousLinearMap.opNorm_nonneg _)
      _ = ‖(W₂ : (Fin 6 → ℝ) →L[ℝ] X₂ × Y₂)‖
            * (C * Real.exp (-(∑ j ∈ Finset.range N, d j))) * Real.exp (-τ) := by
          rw [h9]; ring

/-! ## The Levi-Civita chart

`numerics/validated/lc.py`. The code's state in the regular chart is
`(Re ξ, Im ξ, Re ω, Im ω, Re ν, Im ν, φ)` (lc.py); `φ` does not enter the other six equations
(lc.py, `D φ = |ξ|² Im ν`), so the six-dimensional part is autonomous and is all that is
translated here. All chains in `numerics/validated/runs/*.npz` use the pair index 1 in
their regular block, i.e. pair 23 (`PAIR_IDS = (13, 23, 12)`, krawczyk.py). -/

section chart

open Complex

/-- A pair matrix `c` (lc.py): `(Z1', Z2') = c (Z1, Z2)`. -/
structure PairMatrix where
  c11 : ℝ
  c12 : ℝ
  c21 : ℝ
  c22 : ℝ

/-- `S3 = √3/2` (lc.py). -/
noncomputable def S3 : ℝ := √3 / 2

/-- The matrix of the pair 23, `[[1/2, -S3], [-S3, -1/2]]` (lc.py). -/
noncomputable def pair23 : PairMatrix := ⟨1 / 2, -S3, -S3, -1 / 2⟩

/-- `ξ = x[0] + i x[1]` (lc.py). -/
def xi (y : Fin 6 → ℝ) : ℂ := ⟨y 0, y 1⟩
/-- `ω = x[2] + i x[3]` (lc.py). -/
def om (y : Fin 6 → ℝ) : ℂ := ⟨y 2, y 3⟩
/-- `ν = x[4] + i x[5]` (lc.py). -/
def nu (y : Fin 6 → ℝ) : ℂ := ⟨y 4, y 5⟩

/-- Three complex numbers as a vector of six real coordinates (real and imaginary parts). -/
def vecC (u v w : ℂ) : Fin 6 → ℝ := ![u.re, u.im, v.re, v.im, w.re, w.im]

/-- `L+ = a0 + b0 ξ²` (lc.py). -/
noncomputable def Lp (y : Fin 6 → ℝ) : ℂ := (Reduced.a0 : ℂ) + (Reduced.b0 : ℂ) * xi y ^ 2
/-- `L- = a0 - b0 ξ²` (lc.py). -/
noncomputable def Lm (y : Fin 6 → ℝ) : ℂ := (Reduced.a0 : ℂ) - (Reduced.b0 : ℂ) * xi y ^ 2

/-- `W = (1/|L+| + 1/|L-|)/2 - |ν|²/4` (lc.py). -/
noncomputable def Wlc (y : Fin 6 → ℝ) : ℝ :=
  (1 / ‖Lp y‖ + 1 / ‖Lm y‖) / 2 - normSq (nu y) / 4

/-- `L+/|L+|³` (lc.py). -/
noncomputable def wp (y : Fin 6 → ℝ) : ℂ := Lp y / ((‖Lp y‖ ^ 3 : ℝ) : ℂ)
/-- `L- / |L-|³` (lc.py). -/
noncomputable def wm (y : Fin 6 → ℝ) : ℂ := Lm y / ((‖Lm y‖ ^ 3 : ℝ) : ℂ)

/-- **The regularized field** (lc.py, `field_lc`, without the last row `D φ`):
`D ξ = ω - |ξ|² ξ ν / 2`,
`D ω = ξ W - (i/2) |ξ|² Im(ν) ω - (b0/2) |ξ|² conj(ξ) (L+/|L+|³ - L- / |L-|³)`,
`D ν = |ξ|² ((3/2) ν Re(ν) - ν² - a0 (L+/|L+|³ + L- / |L-|³))`. -/
noncomputable def fieldLC (y : Fin 6 → ℝ) : Fin 6 → ℝ :=
  vecC (om y - (1 / 2 : ℂ) * (normSq (xi y) : ℂ) * xi y * nu y)
    (xi y * (Wlc y : ℂ) - (I / 2) * (normSq (xi y) : ℂ) * ((nu y).im : ℂ) * om y
      - ((Reduced.b0 / 2 : ℝ) : ℂ) * (normSq (xi y) : ℂ) * (starRingEnd ℂ) (xi y) * (wp y - wm y))
    ((normSq (xi y) : ℂ) * ((3 / 2 : ℂ) * nu y * ((nu y).re : ℂ) - nu y ^ 2
      - (Reduced.a0 : ℂ) * (wp y + wm y)))

/-- **The energy relation of the regular chart** (lc.py, `G_lc`):
`G_R = |ω|² - b0/2 - |ξ|² ((1/|L+| + 1/|L-|)/2 - |ν|²/4)`. -/
noncomputable def GLC (y : Fin 6 → ℝ) : ℝ := normSq (om y) - Reduced.b0 / 2 - normSq (xi y) * Wlc y

/-- `E1 = c11 ξ² + c12` (lc.py). -/
def E1 (c : PairMatrix) (y : Fin 6 → ℝ) : ℂ := (c.c11 : ℂ) * xi y ^ 2 + c.c12
/-- `E2 = c21 ξ² + c22` (lc.py). -/
def E2 (c : PairMatrix) (y : Fin 6 → ℝ) : ℂ := (c.c21 : ℂ) * xi y ^ 2 + c.c22
/-- `m' = (1 + |ξ|⁴)^(3/4)` (lc.py); `|ξ|⁴ = (normSq ξ)²`. -/
noncomputable def mPrime (y : Fin 6 → ℝ) : ℝ := (1 + normSq (xi y) ^ 2) ^ (3 / 4 : ℝ)

/-- **The chart map from the regular chart to the chart of red.py** (lc.py, `from_lc`,
without the angle): `ζ = E2/E1`, `β_j = m' (2 c_j1 ω / conj ξ + c_j2 ν) / E1`. The result is in
the coordinate order of `Reduced.State.toVec` (`x, y, a, b, c, d` = `ζ, β₁, β₂`). -/
noncomputable def fromLC (c : PairMatrix) (y : Fin 6 → ℝ) : Fin 6 → ℝ :=
  vecC (E2 c y / E1 c y)
    ((mPrime y : ℂ) * (2 * (c.c11 : ℂ) * om y / (starRingEnd ℂ) (xi y) + (c.c12 : ℂ) * nu y)
      / E1 c y)
    ((mPrime y : ℂ) * (2 * (c.c21 : ℂ) * om y / (starRingEnd ℂ) (xi y) + (c.c22 : ℂ) * nu y)
      / E1 c y)

/-- **The change of time** (lc.py, `theta_lc`): `dτ/ds = |ξ|² / (1 + |ξ|⁴)^(3/4)`, with `τ`
the time of red.py (the Lean time of `fieldVec`) and `s` the regularized time. -/
noncomputable def thetaLC (y : Fin 6 → ℝ) : ℝ := normSq (xi y) / (1 + normSq (xi y) ^ 2) ^ (3 / 4 : ℝ)

/-- **Chart identity** (proved as `chartIdentity_pair23` in `ChartIdentities.lean`). Along a solution of the regularized
field on the energy surface `G_R = 0`, away from `ξ = 0`, `E1 = 0`, `L± = 0`, the image under the
chart map moves along `fieldVec` multiplied by `dτ/ds`. -/
def ChartIdentity (c : PairMatrix) : Prop :=
  ∀ (y : ℝ → Fin 6 → ℝ) (s : ℝ), HasDerivAt y (fieldLC (y s)) s → GLC (y s) = 0 →
    xi (y s) ≠ 0 → E1 c (y s) ≠ 0 → Lp (y s) ≠ 0 → Lm (y s) ≠ 0 →
    HasDerivAt (fun s => fromLC c (y s)) (thetaLC (y s) • Reduced.fieldVec (fromLC c (y s))) s

/-- **`G_R` is a first integral of the regularized field** (proved as `firstIntegralGLC` in
`ChartIdentities.lean`). -/
def FirstIntegralGLC : Prop :=
  ∀ (y : ℝ → Fin 6 → ℝ) (s : ℝ), HasDerivAt y (fieldLC (y s)) s → Lp (y s) ≠ 0 → Lm (y s) ≠ 0 →
    HasDerivAt (fun s => GLC (y s)) 0 s

end chart

/-- **A curve that moves along `fieldVec` up to a positive speed factor gives a solution piece.**
If `x(s) = Φ(y(s))` satisfies `x' = θ(y(s)) • fieldVec (x s)` on an open interval `J` containing
`[s₀, s₁]`, with `θ ∘ y` continuous and positive, then with `d = ∫_{s₀}^{s₁} θ(y σ) dσ` there is a
solution `γ` of `fieldVec` on `[0, d]` from `Φ(y s₀)` to `Φ(y s₁)` whose points are points of
`Φ ∘ y` on `[s₀, s₁]`. -/
theorem segment_of_timeChange {Φ : (Fin 6 → ℝ) → Fin 6 → ℝ} {θ : (Fin 6 → ℝ) → ℝ}
    {y : ℝ → Fin 6 → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hc : Convex ℝ J) {s₀ s₁ : ℝ}
    (hs : s₀ ≤ s₁) (hsub : Icc s₀ s₁ ⊆ J)
    (hθc : ContinuousOn (fun s => θ (y s)) J) (hθp : ∀ s ∈ J, 0 < θ (y s))
    (hcurve : ∀ s ∈ J, HasDerivAt (fun s => Φ (y s)) (θ (y s) • fieldVec (Φ (y s))) s) :
    ∃ γ : ℝ → Fin 6 → ℝ, 0 ≤ ∫ σ in s₀..s₁, θ (y σ) ∧
      Glue.SolOn fieldVec γ (Icc 0 (∫ σ in s₀..s₁, θ (y σ))) ∧
      γ 0 = Φ (y s₀) ∧ γ (∫ σ in s₀..s₁, θ (y σ)) = Φ (y s₁) ∧
      ∀ t ∈ Icc 0 (∫ σ in s₀..s₁, θ (y σ)), ∃ s ∈ Icc s₀ s₁, γ t = Φ (y s) := by
  have hs₀ : s₀ ∈ J := hsub (left_mem_Icc.mpr hs)
  have hs₁ : s₁ ∈ J := hsub (right_mem_Icc.mpr hs)
  have hR : ContinuousOn (fun s => (θ (y s))⁻¹) J := hθc.inv₀ fun s hs => (hθp s hs).ne'
  have hpos : ∀ s ∈ J, 0 < (θ (y s))⁻¹ := fun s hs => inv_pos.mpr (hθp s hs)
  have hx : ∀ s ∈ J, HasDerivAt (fun s => Φ (y s))
      (((θ (y s))⁻¹)⁻¹ • fieldVec (Φ (y s))) s := fun s hs => by
    rw [inv_inv]; exact hcurve s hs
  obtain ⟨τ, γ, hmono, hτ0, hτd, hγx, hγd⟩ :=
    exists_time_change (F := fieldVec) hJ hc hs₀ hR hpos hx
  have hτd' : ∀ s ∈ J, HasDerivAt τ (θ (y s)) s := fun s hs => by
    have h := hτd s hs
    rw [inv_inv] at h
    exact h
  -- the length of the piece
  have hint : ∫ σ in s₀..s₁, θ (y σ) = τ s₁ := by
    have huI : uIcc s₀ s₁ ⊆ J := by rw [uIcc_of_le hs]; exact hsub
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs' => hτd' s (huI hs'))
      ((hθc.mono huI).intervalIntegrable), hτ0, sub_zero]
  rw [hint]
  have hτc : ContinuousOn τ (Icc s₀ s₁) := fun s hs' =>
    (hτd' s (hsub hs')).continuousAt.continuousWithinAt
  have hcover : ∀ t ∈ Icc 0 (τ s₁), ∃ s ∈ Icc s₀ s₁, τ s = t := by
    intro t ht
    rw [← hτ0] at ht
    obtain ⟨s, hs', hst⟩ := intermediate_value_Icc hs hτc ht
    exact ⟨s, hs', hst⟩
  refine ⟨γ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hτ0]
    exact hmono.monotoneOn hs₀ hs₁ hs
  · intro t ht
    obtain ⟨s, hs', rfl⟩ := hcover t ht
    exact (hγd s (hsub hs')).hasDerivWithinAt
  · rw [← hτ0]; exact hγx s₀ hs₀
  · exact hγx s₁ hs₁
  · intro t ht
    obtain ⟨s, hs', rfl⟩ := hcover t ht
    exact ⟨s, hs', hγx s (hsub hs')⟩


section chartfacts

open Complex

lemma ofVec_vecC_ζ (u v w : ℂ) : (State.ofVec (vecC u v w)).ζ = u :=
  Complex.ext (by simp [State.ζ, State.ofVec, vecC]) (by simp [State.ζ, State.ofVec, vecC])

lemma a0_eq : Reduced.a0 = √3 * Reduced.b0 := by
  rw [Reduced.a0, Reduced.b0, ← Real.sqrt_mul (by norm_num)]
  norm_num

lemma sqrt3_sq_C : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- For the pair 23: `a0 E2 + b0 E1 = -L+`. -/
lemma pair23_P (y : Fin 6 → ℝ) :
    (Reduced.a0 : ℂ) * E2 pair23 y + (Reduced.b0 : ℂ) * E1 pair23 y = -Lp y := by
  simp only [E1, E2, pair23, Lp, S3, a0_eq]
  push_cast
  linear_combination (-(xi y ^ 2) * (Reduced.b0 : ℂ) / 2) * sqrt3_sq_C

/-- For the pair 23: `a0 E2 - b0 E1 = -2 b0 ξ²`. -/
lemma pair23_M (y : Fin 6 → ℝ) :
    (Reduced.a0 : ℂ) * E2 pair23 y - (Reduced.b0 : ℂ) * E1 pair23 y
      = -2 * (Reduced.b0 : ℂ) * xi y ^ 2 := by
  simp only [E1, E2, pair23, S3, a0_eq]
  push_cast
  linear_combination (-(xi y ^ 2) * (Reduced.b0 : ℂ) / 2) * sqrt3_sq_C

/-- **No collision of body 2 in the image of the chart.** For the pair 23, a point with `ξ ≠ 0`,
`E1 ≠ 0` and `L+ ≠ 0` is mapped to a regular state: `P = |L+|²/|E1|²`, `M = 2|ξ|⁴/|E1|²`. -/
theorem regular_fromLC23 {y : Fin 6 → ℝ} (hxi : xi y ≠ 0) (hE : E1 pair23 y ≠ 0)
    (hLp : Lp y ≠ 0) : (State.ofVec (fromLC pair23 y)).Regular := by
  have hζ : (State.ofVec (fromLC pair23 y)).ζ = E2 pair23 y / E1 pair23 y := ofVec_vecC_ζ _ _ _
  constructor
  · rw [State.P_eq, hζ]
    have e : (Reduced.a0 : ℂ) * (E2 pair23 y / E1 pair23 y) + Reduced.b0 = -Lp y / E1 pair23 y := by
      rw [← pair23_P]; field_simp
    rw [e]
    exact Complex.normSq_pos.mpr (div_ne_zero (neg_ne_zero.mpr hLp) hE)
  · rw [State.M_eq, hζ]
    have e : (Reduced.a0 : ℂ) * (E2 pair23 y / E1 pair23 y) - Reduced.b0
        = -2 * (Reduced.b0 : ℂ) * xi y ^ 2 / E1 pair23 y := by
      rw [← pair23_M]; field_simp; try ring
    rw [e]
    have hb : (Reduced.b0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Reduced.b0_pos.ne'
    exact Complex.normSq_pos.mpr
      (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb) (pow_ne_zero 2 hxi)) hE)

lemma thetaLC_eq (y : Fin 6 → ℝ) :
    thetaLC y = (y 0 * y 0 + y 1 * y 1) / (1 + (y 0 * y 0 + y 1 * y 1) ^ 2) ^ (3 / 4 : ℝ) := by
  simp [thetaLC, xi, Complex.normSq_mk]

lemma thetaLC_pos {y : Fin 6 → ℝ} (hxi : xi y ≠ 0) : 0 < thetaLC y := by
  unfold thetaLC
  exact div_pos (Complex.normSq_pos.mpr hxi)
    (Real.rpow_pos_of_pos (by positivity) _)

end chartfacts

/-- **The regularized segments give solution pieces of `fieldVec`** (modulo the two
named hypotheses `ChartIdentity pair23` and `FirstIntegralGLC`). Let `y` solve the regularized
field of lc.py on an open interval `J ⊇ [s₀, s₁]` of regularized time, with `G_R(y s₀) = 0` (the
node condition of the code) and `ξ, E1, L+, L-` nonzero on `J`. Then with the length
`d = ∫_{s₀}^{s₁} thetaLC (y σ) dσ` there is a solution `γ` of `fieldVec` on `[0, d]` from
`fromLC pair23 (y s₀)` to `fromLC pair23 (y s₁)`, regular at every point: these are the
hypotheses `hseg` and `hregγ` of `admissible_of_certificate` for this piece, with nodes
`x i = fromLC pair23 (y s₀)`, `x (i+1) = fromLC pair23 (y s₁)` and `d i = d`. -/
theorem lc_segment (hchart : ChartIdentity pair23) (hfi : FirstIntegralGLC)
    {y : ℝ → Fin 6 → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hc : Convex ℝ J) {s₀ s₁ : ℝ}
    (hs : s₀ ≤ s₁) (hsub : Icc s₀ s₁ ⊆ J)
    (hy : ∀ s ∈ J, HasDerivAt y (fieldLC (y s)) s) (hG0 : GLC (y s₀) = 0)
    (hxi : ∀ s ∈ J, xi (y s) ≠ 0) (hE : ∀ s ∈ J, E1 pair23 (y s) ≠ 0)
    (hLp : ∀ s ∈ J, Lp (y s) ≠ 0) (hLm : ∀ s ∈ J, Lm (y s) ≠ 0) :
    ∃ γ : ℝ → Fin 6 → ℝ, 0 ≤ ∫ σ in s₀..s₁, thetaLC (y σ) ∧
      Glue.SolOn fieldVec γ (Icc 0 (∫ σ in s₀..s₁, thetaLC (y σ))) ∧
      γ 0 = fromLC pair23 (y s₀) ∧ γ (∫ σ in s₀..s₁, thetaLC (y σ)) = fromLC pair23 (y s₁) ∧
      ∀ t ∈ Icc 0 (∫ σ in s₀..s₁, thetaLC (y σ)), (State.ofVec (γ t)).Regular := by
  have hs₀ : s₀ ∈ J := hsub (left_mem_Icc.mpr hs)
  -- `G_R` vanishes on all of `J`
  have hGd : ∀ s ∈ J, HasDerivAt (fun s => GLC (y s)) 0 s := fun s hs' =>
    hfi y s (hy s hs') (hLp s hs') (hLm s hs')
  have hGJ : ∀ s ∈ J, GLC (y s) = 0 := by
    intro s hs'
    have key : ∀ a b, a ∈ J → b ∈ J → a ≤ b → GLC (y b) = GLC (y a) := by
      intro a b ha hb hab
      have hsubab : Icc a b ⊆ J := hc.ordConnected.out ha hb
      exact constant_of_has_deriv_right_zero (f := fun s => GLC (y s))
        (fun u hu => (hGd u (hsubab hu)).continuousAt.continuousWithinAt)
        (fun u hu => (hGd u (hsubab (Ico_subset_Icc_self hu))).hasDerivWithinAt) b
        (right_mem_Icc.mpr hab)
    rcases le_total s₀ s with h | h
    · rw [key s₀ s hs₀ hs' h, hG0]
    · rw [← key s s₀ hs' hs₀ h, hG0]
  -- the speed factor is continuous and positive
  have hyc : ∀ s ∈ J, ContinuousAt y s := fun s hs' => (hy s hs').continuousAt
  have hθc : ContinuousOn (fun s => thetaLC (y s)) J := by
    intro s hs'
    have e : (fun s => thetaLC (y s)) = fun s =>
        (y s 0 * y s 0 + y s 1 * y s 1) / (1 + (y s 0 * y s 0 + y s 1 * y s 1) ^ 2) ^ (3 / 4 : ℝ) :=
      funext fun s => thetaLC_eq (y s)
    rw [e]
    have h0 : ContinuousAt (fun s => y s 0) s := ((continuous_apply 0).continuousAt).comp (hyc s hs')
    have h1 : ContinuousAt (fun s => y s 1) s := ((continuous_apply 1).continuousAt).comp (hyc s hs')
    have hn : ContinuousAt (fun s => y s 0 * y s 0 + y s 1 * y s 1) s := (h0.mul h0).add (h1.mul h1)
    refine ContinuousAt.continuousWithinAt (hn.div ((continuousAt_const.add (hn.pow 2)).rpow_const
      (Or.inr (by norm_num))) ?_)
    exact (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hθp : ∀ s ∈ J, 0 < thetaLC (y s) := fun s hs' => thetaLC_pos (hxi s hs')
  have hcurve : ∀ s ∈ J, HasDerivAt (fun s => fromLC pair23 (y s))
      (thetaLC (y s) • fieldVec (fromLC pair23 (y s))) s := fun s hs' =>
    hchart y s (hy s hs') (hGJ s hs') (hxi s hs') (hE s hs') (hLp s hs') (hLm s hs')
  obtain ⟨γ, hd, hsol, h0, h1, hpts⟩ := segment_of_timeChange hJ hc hs hsub hθc hθp hcurve
  refine ⟨γ, hd, hsol, h0, h1, fun t ht => ?_⟩
  obtain ⟨s, hs', hγ⟩ := hpts t ht
  rw [hγ]
  exact regular_fromLC23 (hxi s (hsub hs')) (hE s (hsub hs')) (hLp s (hsub hs'))

section energy

open Complex

lemma S3_sq : S3 ^ 2 = 3 / 4 := by
  unfold S3; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num

lemma ofVec_vecC_β₁ (u v w : ℂ) : (State.ofVec (vecC u v w)).β₁ = v :=
  Complex.ext (by simp [State.β₁, State.ofVec, vecC]) (by simp [State.β₁, State.ofVec, vecC])

lemma ofVec_vecC_β₂ (u v w : ℂ) : (State.ofVec (vecC u v w)).β₂ = w := rfl

/-- For the pair 23: `|E1|² + |E2|² = 1 + |ξ|⁴` (the pair matrix is orthogonal). -/
lemma normSq_E1_add_E2 (y : Fin 6 → ℝ) :
    normSq (E1 pair23 y) + normSq (E2 pair23 y) = 1 + normSq (xi y) ^ 2 := by
  simp only [E1, E2, pair23, xi, sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination ((y 0 * y 0 + y 1 * y 1) * (y 0 * y 0 + y 1 * y 1) + 1) * S3_sq

/-- For the pair 23: `|2 c11 Ω + c12 ν|² + |2 c21 Ω + c22 ν|² = 4|Ω|² + |ν|²`. -/
lemma normSq_pair23 (Ω ν : ℂ) :
    normSq (2 * (pair23.c11 : ℂ) * Ω + (pair23.c12 : ℂ) * ν)
      + normSq (2 * (pair23.c21 : ℂ) * Ω + (pair23.c22 : ℂ) * ν) = 4 * normSq Ω + normSq ν := by
  simp only [pair23, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  linear_combination (4 * (Ω.re * Ω.re + Ω.im * Ω.im) + (ν.re * ν.re + ν.im * ν.im)) * S3_sq

/-- For the pair 23: `L- = -2 b0 E1`. -/
lemma pair23_Lm (y : Fin 6 → ℝ) : Lm y = -2 * (Reduced.b0 : ℂ) * E1 pair23 y := by
  simp only [Lm, E1, pair23, S3, a0_eq]
  push_cast
  ring

lemma two_b0 : 2 * Reduced.b0 = √2 := by
  rw [← Real.sqrt_sq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) Reduced.b0_pos.le)]
  congr 1
  rw [mul_pow, Reduced.b0_sq]
  norm_num

lemma mPrime_sq (y : Fin 6 → ℝ) :
    mPrime y ^ 2 = (1 + normSq (xi y) ^ 2) * √(1 + normSq (xi y) ^ 2) := by
  have hpos : 0 < 1 + normSq (xi y) ^ 2 := by positivity
  rw [mPrime, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le, Real.sqrt_eq_rpow]
  rw [show ((3 / 4 : ℝ) * ((2 : ℕ) : ℝ)) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos,
    Real.rpow_one]

/-- **The energy relations of the two charts** (pair 23): away from `ξ = 0`, `E1 = 0`, `L+ = 0`,
`Gvec (fromLC y) * (|E1|² |ξ|²) = 2 m'² G_R(y)`. So the node condition `G_R = 0` of the code is the
Lean condition `Gvec = 0` at the image node. -/
theorem Gvec_fromLC23 {y : Fin 6 → ℝ} (hxi : xi y ≠ 0) (hE : E1 pair23 y ≠ 0) (hLp : Lp y ≠ 0) :
    Gvec (fromLC pair23 y) * (normSq (E1 pair23 y) * normSq (xi y)) = 2 * mPrime y ^ 2 * GLC y := by
  set q := normSq (xi y) with hqdef
  set e := normSq (E1 pair23 y) with hedef
  have hq : 0 < q := Complex.normSq_pos.mpr hxi
  have he : 0 < e := Complex.normSq_pos.mpr hE
  set st := State.ofVec (fromLC pair23 y) with hst
  have hζ : st.ζ = E2 pair23 y / E1 pair23 y := ofVec_vecC_ζ _ _ _
  -- the energy in complex form
  have hG : Gvec (fromLC pair23 y)
      = (normSq st.β₁ + normSq st.β₂) / 2 - st.N * st.rN * (Reduced.b0 + st.iP + st.iM) := by
    simp only [Gvec, State.G, State.β₁, State.β₂, Complex.normSq_mk, ← hst]
    ring
  -- the velocities
  have hβ : normSq st.β₁ + normSq st.β₂
      = mPrime y ^ 2 * (4 * (normSq (om y) / q) + normSq (nu y)) / e := by
    rw [hst]
    unfold fromLC
    rw [ofVec_vecC_β₁, ofVec_vecC_β₂]
    simp only [Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal]
    have h := normSq_pair23 (om y / (starRingEnd ℂ) (xi y)) (nu y)
    rw [Complex.normSq_div, Complex.normSq_conj] at h
    have e1 : 2 * (pair23.c11 : ℂ) * om y / (starRingEnd ℂ) (xi y)
        = 2 * (pair23.c11 : ℂ) * (om y / (starRingEnd ℂ) (xi y)) := by ring
    have e2 : 2 * (pair23.c21 : ℂ) * om y / (starRingEnd ℂ) (xi y)
        = 2 * (pair23.c21 : ℂ) * (om y / (starRingEnd ℂ) (xi y)) := by ring
    rw [e1, e2]
    rw [← hqdef] at h
    rw [← h]
    ring
  -- the size
  have hN : st.N = (1 + q ^ 2) / e := by
    rw [State.N_eq, hζ, Complex.normSq_div, ← hedef]
    have h := normSq_E1_add_E2 y
    rw [← hedef, ← hqdef] at h
    field_simp
    linarith
  have hrN : st.rN = √(1 + q ^ 2) / √e := by
    rw [State.rN, hN, Real.sqrt_div' _ he.le]
  -- the two distances of body 2
  have hP : st.P = normSq (Lp y) / e := by
    rw [State.P_eq, hζ]
    have e' : (Reduced.a0 : ℂ) * (E2 pair23 y / E1 pair23 y) + Reduced.b0 = -Lp y / E1 pair23 y := by
      rw [← pair23_P]; field_simp
    rw [e', Complex.normSq_div, Complex.normSq_neg]
  have hiP : st.iP = √e / ‖Lp y‖ := by
    rw [State.iP, hP, Real.sqrt_div' _ he.le, Complex.norm_def, inv_div]
  have hM : st.M = 2 * q ^ 2 / e := by
    rw [State.M_eq, hζ]
    have e' : (Reduced.a0 : ℂ) * (E2 pair23 y / E1 pair23 y) - Reduced.b0
        = -2 * (Reduced.b0 : ℂ) * xi y ^ 2 / E1 pair23 y := by
      rw [← pair23_M]; field_simp; try ring
    rw [e', Complex.normSq_div, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_neg,
      Complex.normSq_ofReal, map_pow, ← hedef, ← hqdef]
    have h2 : normSq (2 : ℂ) = 4 := by simp [Complex.normSq_apply]; norm_num
    rw [h2, show Reduced.b0 * Reduced.b0 = 1 / 2 by rw [← sq, Reduced.b0_sq]]
    ring
  have hiM : st.iM = √e / (√2 * q) := by
    rw [State.iM, hM, Real.sqrt_div' _ he.le, Real.sqrt_mul (by norm_num), Real.sqrt_sq hq.le,
      inv_div]
  -- the energy relation of the regular chart
  have hLm : ‖Lm y‖ = √2 * √e := by
    have h1 : ‖(-2 : ℂ)‖ = 2 := by simp
    have h2 : ‖(Reduced.b0 : ℂ)‖ = Reduced.b0 := Complex.norm_of_nonneg Reduced.b0_pos.le
    have h3 : ‖E1 pair23 y‖ = √e := by rw [Complex.norm_def, hedef]
    rw [pair23_Lm, norm_mul, norm_mul, h1, h2, h3, ← two_b0]
  have hlp : 0 < ‖Lp y‖ := norm_pos_iff.mpr hLp
  have hse : 0 < √e := Real.sqrt_pos.mpr he
  have hr2 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hb0 : Reduced.b0 = 1 / √2 := by
    have h2b : 2 * Reduced.b0 ≠ 0 := (mul_pos (by norm_num) Reduced.b0_pos).ne'
    rw [← two_b0, eq_div_iff h2b]
    linear_combination 2 * Reduced.b0_sq
  rw [hG, hβ, hN, hrN, hiP, hiM, GLC, Wlc, hLm, mPrime_sq, hb0]
  field_simp
  try ring

/-- The code's node condition gives the Lean node condition. -/
theorem Gvec_fromLC23_eq_zero {y : Fin 6 → ℝ} (hxi : xi y ≠ 0) (hE : E1 pair23 y ≠ 0)
    (hLp : Lp y ≠ 0) (hG : GLC y = 0) : Gvec (fromLC pair23 y) = 0 := by
  have h := Gvec_fromLC23 hxi hE hLp
  rw [hG, mul_zero] at h
  have hpos : 0 < normSq (E1 pair23 y) * normSq (xi y) :=
    mul_pos (Complex.normSq_pos.mpr hE) (Complex.normSq_pos.mpr hxi)
  exact (mul_eq_zero.mp h).resolve_right hpos.ne'

end energy

end CollinearScattering.CertificateChart
