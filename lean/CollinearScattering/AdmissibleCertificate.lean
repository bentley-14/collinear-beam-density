import CollinearScattering.EnergyTangency

/-!
# A boundary-value certificate gives an admissible connecting orbit

`AdmissibleRotations` (`DensityStatement.lean`) asks three things of a connecting orbit: that it
is one (`IsConnecting`), that it is transversal (`Transversal`: the decaying solutions of the
variational equation are spanned by two of them), and that it does not approach the Euler point
at the rate `exp(-t)` (`SlowApproach`). `ThreeBodyCertificate.lean` proves the first from the
data of a boundary-value certificate. This file proves the other two, so that the output of the
computer-assisted part is, in the exact sense of the Lean statement, an admissible rotation.

* `transversal_of_separating`: if two linear functionals vanish together only on the zero
  decaying variation, the orbit is transversal. (No lower bound for the dimension is needed.)
* `admissible_of_certificate`: the hypotheses of `isConnecting_of_certificate` in derivative form
  (`RestData` at the two rest points), together with
  - a cone around the slow stable directions at the last node, and
  - the statement that the linearized boundary value problem along the certified pieces, with the
    cone conditions at the two ends, tangency to the collision manifold (`DG · w = 0`, which the
    boundary value system of the code imposes at every node and which Lean proves for decaying
    variations, `tangent_of_decay_past`) and the two extra conditions, has only the zero solution,
  give a connecting orbit that is transversal and approaches slowly.

The hypotheses of `admissible_of_certificate`
are statements about the reduced field on two balls and along finitely many solution pieces,
which is what the interval computation checks.
-/

namespace CollinearScattering.Reduced

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

section linear

variable {q : ℝ → State}

/-- The zero curve is a decaying variation. -/
lemma DecayingVariation.zero (q : ℝ → State) : DecayingVariation q (fun _ => 0) := by
  refine ⟨fun t => ?_, tendsto_const_nhds, tendsto_const_nhds⟩
  simp only [map_zero]
  exact hasDerivAt_const t 0

/-- Decaying variations form a linear space. -/
lemma DecayingVariation.sub_comb {w w₁ w₂ : ℝ → Fin 6 → ℝ} (hw : DecayingVariation q w)
    (h₁ : DecayingVariation q w₁) (h₂ : DecayingVariation q w₂) (c₁ c₂ : ℝ) :
    DecayingVariation q (fun t => w t - (c₁ • w₁ t + c₂ • w₂ t)) := by
  obtain ⟨hv, hm, hp⟩ := hw
  obtain ⟨hv₁, hm₁, hp₁⟩ := h₁
  obtain ⟨hv₂, hm₂, hp₂⟩ := h₂
  refine ⟨fun t => ?_, ?_, ?_⟩
  · have h := (hv t).sub (((hv₁ t).const_smul c₁).add ((hv₂ t).const_smul c₂))
    have e : fderiv ℝ fieldVec (q t).toVec (w t - (c₁ • w₁ t + c₂ • w₂ t))
        = fderiv ℝ fieldVec (q t).toVec (w t) - (c₁ • fderiv ℝ fieldVec (q t).toVec (w₁ t)
          + c₂ • fderiv ℝ fieldVec (q t).toVec (w₂ t)) := by
      rw [map_sub, map_add, _root_.map_smul, _root_.map_smul]
    show HasDerivAt (fun t => w t - (c₁ • w₁ t + c₂ • w₂ t))
      (fderiv ℝ fieldVec (q t).toVec (w t - (c₁ • w₁ t + c₂ • w₂ t))) t
    rw [e]
    exact h
  · have h := hm.sub ((hm₁.const_smul c₁).add (hm₂.const_smul c₂))
    simpa using h
  · have h := hp.sub ((hp₁.const_smul c₁).add (hp₂.const_smul c₂))
    simpa using h

private lemma cramer_one (a b c d e f : ℝ) (h : a * d - b * c ≠ 0) :
    e - ((e * d - f * c) / (a * d - b * c) * a + (a * f - b * e) / (a * d - b * c) * c) = 0 := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, sub_eq_zero, eq_div_iff h]
  ring

private lemma cramer_two (a b c d e f : ℝ) (h : a * d - b * c ≠ 0) :
    f - ((e * d - f * c) / (a * d - b * c) * b + (a * f - b * e) / (a * d - b * c) * d) = 0 := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, sub_eq_zero, eq_div_iff h]
  ring

lemma comb_of_separating {Λ₁ Λ₂ : (ℝ → Fin 6 → ℝ) →ₗ[ℝ] ℝ}
    (hinj : ∀ w, DecayingVariation q w → Λ₁ w = 0 → Λ₂ w = 0 → ∀ t, w t = 0)
    {w w₁ w₂ : ℝ → Fin 6 → ℝ} (hw : DecayingVariation q w) (h₁ : DecayingVariation q w₁)
    (h₂ : DecayingVariation q w₂) (c₁ c₂ : ℝ)
    (e₁ : Λ₁ w - (c₁ * Λ₁ w₁ + c₂ * Λ₁ w₂) = 0) (e₂ : Λ₂ w - (c₁ * Λ₂ w₁ + c₂ * Λ₂ w₂) = 0) :
    ∀ t, w t = c₁ • w₁ t + c₂ • w₂ t := by
  have hfun : (fun t => w t - (c₁ • w₁ t + c₂ • w₂ t)) = w - (c₁ • w₁ + c₂ • w₂) := rfl
  have hz := hinj _ (hw.sub_comb h₁ h₂ c₁ c₂)
    (by rw [hfun, map_sub, map_add, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul]; exact e₁)
    (by rw [hfun, map_sub, map_add, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul]; exact e₂)
  intro t
  exact sub_eq_zero.mp (hz t)

/-- **Transversality from two separating functionals.** If the only decaying variation on which
both `Λ₁` and `Λ₂` vanish is zero, the decaying variations are spanned by two of them. -/
theorem transversal_of_separating (Λ₁ Λ₂ : (ℝ → Fin 6 → ℝ) →ₗ[ℝ] ℝ)
    (hinj : ∀ w, DecayingVariation q w → Λ₁ w = 0 → Λ₂ w = 0 → ∀ t, w t = 0) :
    Transversal q := by
  have hzero := DecayingVariation.zero q
  by_cases h1 : ∃ w₁ w₂, DecayingVariation q w₁ ∧ DecayingVariation q w₂ ∧
      Λ₁ w₁ * Λ₂ w₂ - Λ₂ w₁ * Λ₁ w₂ ≠ 0
  · obtain ⟨w₁, w₂, hw₁, hw₂, hdet⟩ := h1
    refine ⟨w₁, w₂, hw₁, hw₂, fun w hw => ?_⟩
    exact ⟨(Λ₁ w * Λ₂ w₂ - Λ₂ w * Λ₁ w₂) / (Λ₁ w₁ * Λ₂ w₂ - Λ₂ w₁ * Λ₁ w₂),
      (Λ₁ w₁ * Λ₂ w - Λ₂ w₁ * Λ₁ w) / (Λ₁ w₁ * Λ₂ w₂ - Λ₂ w₁ * Λ₁ w₂),
      comb_of_separating hinj hw hw₁ hw₂ _ _
        (cramer_one (Λ₁ w₁) (Λ₂ w₁) (Λ₁ w₂) (Λ₂ w₂) (Λ₁ w) (Λ₂ w) hdet)
        (cramer_two (Λ₁ w₁) (Λ₂ w₁) (Λ₁ w₂) (Λ₂ w₂) (Λ₁ w) (Λ₂ w) hdet)⟩
  · push_neg at h1
    by_cases h2 : ∃ w₁, DecayingVariation q w₁ ∧ Λ₁ w₁ ≠ 0
    · obtain ⟨w₁, hw₁, hne⟩ := h2
      refine ⟨w₁, fun _ => 0, hw₁, hzero, fun w hw => ⟨Λ₁ w / Λ₁ w₁, 0, ?_⟩⟩
      have hdet := h1 w₁ w hw₁ hw
      refine comb_of_separating hinj hw hw₁ hzero _ _ ?_ ?_
      · rw [div_mul_cancel₀ _ hne]; ring
      · have h3 : Λ₁ w / Λ₁ w₁ * Λ₂ w₁ = Λ₂ w := by
          rw [div_mul_eq_mul_div, div_eq_iff hne]
          linarith
        rw [h3]; ring
    · push_neg at h2
      by_cases h3 : ∃ w₁, DecayingVariation q w₁ ∧ Λ₂ w₁ ≠ 0
      · obtain ⟨w₁, hw₁, hne⟩ := h3
        refine ⟨w₁, fun _ => 0, hw₁, hzero, fun w hw => ⟨Λ₂ w / Λ₂ w₁, 0, ?_⟩⟩
        refine comb_of_separating hinj hw hw₁ hzero _ _ ?_ ?_
        · rw [h2 w hw, h2 w₁ hw₁]; ring
        · rw [div_mul_cancel₀ _ hne]; ring
      · push_neg at h3
        refine ⟨fun _ => 0, fun _ => 0, hzero, hzero, fun w hw => ⟨0, 0, ?_⟩⟩
        have hz := hinj w hw (h2 w hw) (h3 w hw)
        intro t
        rw [hz t]
        simp

end linear

/-- **A boundary-value certificate gives an admissible connecting orbit.** See the header. -/
theorem admissible_of_certificate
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
      ‖(W₂ (w (∑ j ∈ Finset.range N, d j))).1‖
        ≤ L₂ * ‖(W₂ (w (∑ j ∈ Finset.range N, d j))).2‖ →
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
    obtain ⟨hk₂, hz₂⟩ := variation_forward hc₂ hd₂ hL₂ hL₂a hL₂b hx₂ (fun t _ => hv' t) hR₂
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
    simp only at h6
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

/-- The rotation of an admissible connecting orbit is an admissible rotation. -/
theorem mem_admissibleRotations {Q : ℝ → Fin 6 → ℝ} {ψ : ℝ → ℝ} {Δ : ℝ}
    (h : IsConnecting (fun t => State.ofVec (Q t)) ψ Δ)
    (ht : Transversal (fun t => State.ofVec (Q t)))
    (hs : SlowApproach (fun t => State.ofVec (Q t))) : Δ ∈ AdmissibleRotations :=
  ⟨_, ψ, h, ht, hs⟩

end CollinearScattering.Reduced
