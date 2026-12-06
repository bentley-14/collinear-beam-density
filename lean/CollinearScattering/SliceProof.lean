import CollinearScattering.MatchingStatements

/-!
# Proof of the slice statement (S3 of `MatchingStatements.lean`)

`slice : SliceStatement`. The outcome map vanishes off the members, so near a member (where the
outcome has distinct components, hence is nonzero) every point is a member. Outcomes are always
centred, so the injective derivative `D` maps onto the centred triples (dimension four). The
derivative of the shape ratio is onto `ℂ` on centred triples and kills the infinitesimal
rotation `D (0, 1)`, which gives a linear right inverse `R` on the `E3` factor; the slice is
`s₀ + R z`.
-/

open Set Filter Topology Metric

namespace CollinearScattering.MatchingSpine

open CollinearScattering CollinearScattering.Reduced CollinearScattering.EjectionFamily
open CollinearScattering.FullImage CollinearScattering.OutcomeChart

noncomputable section

/-- Off the members the outcome map is zero. -/
lemma Out_of_not_member {ΨL : LagrangeFrame.E3 → LagrangeFrame.E3} {s : LagrangeFrame.E3}
    {χ : ℝ} (h : ¬ ∃ q p, IsMember ΨL s χ q p) : Out ΨL s χ = 0 := by
  have hE : Ej ΨL s χ = (0, 0) := by
    unfold Ej
    rw [dif_neg]
    rintro ⟨x, hx⟩
    exact h ⟨x.1, x.2, hx⟩
  funext i
  show limUnder atTop (fun t => (Ej ΨL s χ).2 t i) = 0
  rw [hE]
  exact (tendsto_const_nhds (x := (0 : Pt))).limUnder_eq

/-- A nonzero outcome comes from a member. -/
lemma member_of_Out_ne {ΨL : LagrangeFrame.E3 → LagrangeFrame.E3} {s : LagrangeFrame.E3}
    {χ : ℝ} (h : Out ΨL s χ ≠ 0) : ∃ q p, IsMember ΨL s χ q p := by
  by_contra hc
  exact h (Out_of_not_member hc)

/-- Outcomes are centred everywhere. -/
lemma Out_sum {ΨL : LagrangeFrame.E3 → LagrangeFrame.E3} (s : LagrangeFrame.E3) (χ : ℝ) :
    Out ΨL s χ 0 + Out ΨL s χ 1 + Out ΨL s χ 2 = 0 := by
  by_cases h : ∃ q p, IsMember ΨL s χ q p
  · obtain ⟨q, p, hm⟩ := h
    have := (Ej_isEjection hm).2.1
    rwa [Fin.sum_univ_three] at this
  · rw [Out_of_not_member h]
    simp

/-- Members have positive energy at the box point. -/
lemma Gvec_pos_of_member {ΨL : LagrangeFrame.E3 → LagrangeFrame.E3} {s : LagrangeFrame.E3}
    {χ : ℝ} {q p : ℝ → Fin 3 → Pt} (h : IsMember ΨL s χ q p) : 0 < Gvec (boxPt ΨL s) := by
  obtain ⟨ψ, b, hej, hb, hd⟩ := h.ejection
  obtain ⟨ts, hts, hred, -⟩ := h.entrance
  rw [← hred, LagrangeSide.redVec_negV, LagrangeSide.Gvec_revLin]
  exact hej.G_pos hb hd hts

lemma ratio_rot (φ : ℝ) (b : Fin 3 → Pt) : ratio (fun i => rot φ (b i)) = ratio b := by
  unfold ratio
  rw [z₁_rot, z₂_rot]
  exact mul_div_mul_left _ _ (Complex.exp_ne_zero _)

/-- The coordinate projections of a triple. -/
abbrev pr3 (i : Fin 3) : (Fin 3 → Pt) →L[ℝ] Pt := ContinuousLinearMap.proj i

/-- `z₁` as a continuous linear map. -/
def Z1L : (Fin 3 → Pt) →L[ℝ] ℂ :=
  toCL.comp (pr3 1 - pr3 0)

/-- `z₂` as a continuous linear map. -/
def Z2L : (Fin 3 → Pt) →L[ℝ] ℂ :=
  toCL.comp (pr3 2 - pr3 0)

lemma Z1L_apply (b : Fin 3 → Pt) : Z1L b = z₁ b := rfl

lemma Z2L_apply (b : Fin 3 → Pt) : Z2L b = z₂ b := rfl

lemma ratio_eq : ratio = fun b => Z2L b * (Z1L b)⁻¹ := by
  funext b
  rw [Z1L_apply, Z2L_apply, ratio, div_eq_mul_inv]

lemma differentiableAt_ratio {b : Fin 3 → Pt} (hb : z₁ b ≠ 0) : DifferentiableAt ℝ ratio b := by
  rw [ratio_eq]
  exact Z2L.differentiableAt.mul (Z1L.differentiableAt.inv hb)

/-- The derivative of the ratio along a direction with `z₁ v = 0`. -/
lemma fderiv_ratio_apply {b v : Fin 3 → Pt} (hb : z₁ b ≠ 0) (hv : z₁ v = 0) :
    fderiv ℝ ratio b v = z₂ v / z₁ b := by
  have hΦ := (differentiableAt_ratio hb).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => b + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add b
  have h1 : HasDerivAt (fun t : ℝ => ratio (b + t • v)) (fderiv ℝ ratio b v) 0 := by
    have hb0 : b + (0 : ℝ) • v = b := by simp
    have hΦ' : HasFDerivAt ratio (fderiv ℝ ratio b) (b + (0 : ℝ) • v) := by rwa [hb0]
    exact hΦ'.comp_hasDerivAt (x := (0 : ℝ)) (f := fun t : ℝ => b + t • v) hline
  have heq : (fun t : ℝ => ratio (b + t • v)) = fun t : ℝ => ratio b + (t : ℂ) * (z₂ v / z₁ b) := by
    funext t
    have e1 : z₁ (b + t • v) = z₁ b := by
      rw [← Z1L_apply, map_add, map_smul, Z1L_apply, Z1L_apply, hv, smul_zero, add_zero]
    have e2 : z₂ (b + t • v) = z₂ b + (t : ℂ) * z₂ v := by
      rw [← Z2L_apply, map_add, map_smul, Z2L_apply, Z2L_apply, Complex.real_smul]
    rw [ratio, e1, e2, ratio]
    field_simp
  have h2 : HasDerivAt (fun t : ℝ => ratio b + (t : ℂ) * (z₂ v / z₁ b)) (z₂ v / z₁ b) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (z₂ v / z₁ b)).const_add (ratio b)
    simpa using this
  rw [heq] at h1
  exact h1.unique h2

/-- The sum map on triples. -/
def sumL : (Fin 3 → Pt) →L[ℝ] Pt :=
  pr3 0 + pr3 1 + pr3 2

lemma sumL_apply (v : Fin 3 → Pt) : sumL v = v 0 + v 1 + v 2 := rfl

lemma sumL_surjective : Function.Surjective sumL := by
  intro u
  refine ⟨fun i => if i = 0 then u else 0, ?_⟩
  simp [sumL_apply]

lemma finrank_ker_sumL :
    Module.finrank ℝ (LinearMap.ker (sumL : (Fin 3 → Pt) →ₗ[ℝ] Pt)) = 4 := by
  have h := LinearMap.finrank_range_add_finrank_ker (sumL : (Fin 3 → Pt) →ₗ[ℝ] Pt)
  have hr : LinearMap.range (sumL : (Fin 3 → Pt) →ₗ[ℝ] Pt) = ⊤ :=
    LinearMap.range_eq_top.mpr sumL_surjective
  rw [hr, finrank_top, Module.finrank_pi_fintype] at h
  simp only [finrank_euclideanSpace_fin, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  omega

lemma toC_surjective : Function.Surjective toC := by
  have hd : Module.finrank ℝ Pt = Module.finrank ℝ ℂ := by
    rw [finrank_euclideanSpace_fin, Complex.finrank_real_complex]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp toC_injective

/-- **S3.** -/
theorem slice : SliceStatement := by
  intro ℓL LL ρL ΦL ΨL _hBox s₀ χ₀ q p hm hlt hreg
  obtain ⟨D, hD, hinj⟩ := hreg
  set F : LagrangeFrame.E3 × ℝ → (Fin 3 → Pt) := fun z => Out ΨL z.1 z.2 with hF
  set b := Out ΨL s₀ χ₀ with hbdef
  have hej := Ej_isEjection hm
  have hb10 : b 1 ≠ b 0 := hej.2.2.1 1 0 (by decide)
  have hz1 : z₁ b ≠ 0 := z₁_ne_zero hb10
  have hbne : b ≠ 0 := fun h0 => hb10 (by rw [h0]; rfl)
  have hΦ := (differentiableAt_ratio hz1).hasFDerivAt
  set Φ' := fderiv ℝ ratio b with hΦ'def
  set L := Φ'.comp D with hLdef
  -- the derivative maps into the centred triples
  have hsumD : sumL.comp D = 0 := by
    have h1 := sumL.hasFDerivAt.comp (s₀, χ₀) hD
    have h2 : HasFDerivAt (sumL ∘ F) (0 : LagrangeFrame.E3 × ℝ →L[ℝ] Pt) (s₀, χ₀) := by
      have e : sumL ∘ F = fun _ => (0 : Pt) := by
        funext z
        simp only [Function.comp_apply, sumL_apply, hF]
        exact Out_sum z.1 z.2
      rw [e]
      exact hasFDerivAt_const _ _
    exact h1.unique h2
  have hrange : LinearMap.range (D : LagrangeFrame.E3 × ℝ →ₗ[ℝ] (Fin 3 → Pt))
      = LinearMap.ker (sumL : (Fin 3 → Pt) →ₗ[ℝ] Pt) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x, rfl⟩
      show sumL (D x) = 0
      have := congrArg (fun f => f x) hsumD
      simpa using this
    · rw [finrank_ker_sumL, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod,
        finrank_euclideanSpace_fin, Module.finrank_self]
  -- the rotation direction is in the kernel of `L`
  have hL01 : L ((0 : LagrangeFrame.E3), (1 : ℝ)) = 0 := by
    have hline : HasDerivAt (fun α : ℝ => ((s₀, χ₀ + α) : LagrangeFrame.E3 × ℝ))
        ((0 : LagrangeFrame.E3), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) s₀).prodMk ((hasDerivAt_id (0 : ℝ)).const_add χ₀)
    have hpt : ((s₀, χ₀ + 0) : LagrangeFrame.E3 × ℝ) = (s₀, χ₀) := by simp
    have hD' : HasFDerivAt F D ((s₀, χ₀ + 0) : LagrangeFrame.E3 × ℝ) := by rwa [hpt]
    have h1 := hD'.comp_hasDerivAt (x := (0 : ℝ)) hline
    have hpt2 : F ((s₀, χ₀ + 0) : LagrangeFrame.E3 × ℝ) = b := by simp [hF, hbdef]
    have hΦ2 : HasFDerivAt ratio Φ' (F ((s₀, χ₀ + 0) : LagrangeFrame.E3 × ℝ)) := by
      rwa [hpt2]
    have h2 := hΦ2.comp_hasDerivAt (x := (0 : ℝ)) h1
    have hc : (ratio ∘ F ∘ fun α : ℝ => ((s₀, χ₀ + α) : LagrangeFrame.E3 × ℝ))
        = fun _ => ratio b := by
      funext α
      simp only [Function.comp_apply, hF]
      rw [Out_rotate hm α, ratio_rot]
    rw [hc] at h2
    exact h2.unique (hasDerivAt_const _ _)
  -- `L` is onto `ℂ` on the `E3` factor
  have hsurj : ∀ w : ℂ, ∃ e : LagrangeFrame.E3, L (e, 0) = w := by
    intro w
    obtain ⟨u, hu⟩ := toC_surjective (w * z₁ b)
    set v : Fin 3 → Pt := ![-(1 / 3 : ℝ) • u, -(1 / 3 : ℝ) • u, (2 / 3 : ℝ) • u] with hvdef
    have hv1 : z₁ v = 0 := by
      show toC (v 1 - v 0) = 0
      simp [hvdef]
    have hv2 : z₂ v = w * z₁ b := by
      show toC (v 2 - v 0) = _
      have : v 2 - v 0 = u := by
        simp only [hvdef, Matrix.cons_val]
        module
      rw [this, hu]
    have hvker : v ∈ LinearMap.ker (sumL : (Fin 3 → Pt) →ₗ[ℝ] Pt) := by
      show sumL v = 0
      rw [sumL_apply]
      simp only [hvdef, Matrix.cons_val]
      module
    rw [← hrange] at hvker
    obtain ⟨x, hx⟩ := hvker
    refine ⟨x.1, ?_⟩
    have hsplit : ((x.1, (0 : ℝ)) : LagrangeFrame.E3 × ℝ) = x - x.2 • ((0 : LagrangeFrame.E3), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_sub, map_smul, hL01, smul_zero, sub_zero]
    show Φ' (D x) = w
    have hx' : D x = v := hx
    rw [hx', hΦ'def, fderiv_ratio_apply hz1 hv1, hv2]
    field_simp
  obtain ⟨e₁, he₁⟩ := hsurj 1
  obtain ⟨e₂, he₂⟩ := hsurj Complex.I
  set R : (Fin 2 → ℝ) →L[ℝ] LagrangeFrame.E3 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight e₁ +
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight e₂
    with hRdef
  have hRapp : ∀ z, R z = z 0 • e₁ + z 1 • e₂ := fun z => rfl
  refine ⟨fun z => s₀ + R z, continuous_const.add R.continuous, ?_⟩
  intro η hη
  -- the composite maps
  set ℓ : (Fin 2 → ℝ) → LagrangeFrame.E3 × ℝ := fun z => (s₀ + R z, χ₀) with hℓdef
  have hℓ : HasFDerivAt ℓ (R.prod (0 : (Fin 2 → ℝ) →L[ℝ] ℝ)) 0 := by
    have := ((hasFDerivAt_const s₀ (0 : Fin 2 → ℝ)).add R.hasFDerivAt).prodMk
      (hasFDerivAt_const χ₀ (0 : Fin 2 → ℝ))
    simpa [hℓdef] using this
  have hℓ0 : ℓ 0 = (s₀, χ₀) := by simp [hℓdef]
  have hD0 : HasFDerivAt F D (ℓ 0) := by rwa [hℓ0]
  have hG := hD0.comp (0 : Fin 2 → ℝ) hℓ
  have hG0 : (F ∘ ℓ) 0 = b := by simp [hℓ0, hF, hbdef, Function.comp_apply]
  have hΦ0 : HasFDerivAt ratio Φ' ((F ∘ ℓ) 0) := by rwa [hG0]
  have hf := hΦ0.comp (0 : Fin 2 → ℝ) hG
  have hf' : ∀ z : Fin 2 → ℝ,
      (Φ'.comp (D.comp (R.prod (0 : (Fin 2 → ℝ) →L[ℝ] ℝ)))) z = ⟨z 0, z 1⟩ := by
    intro z
    have hs : ((R z, (0 : ℝ)) : LagrangeFrame.E3 × ℝ)
        = z 0 • ((e₁, (0 : ℝ)) : LagrangeFrame.E3 × ℝ) + z 1 • (e₂, (0 : ℝ)) := by
      ext <;> simp [hRapp]
    have : (Φ'.comp (D.comp (R.prod (0 : (Fin 2 → ℝ) →L[ℝ] ℝ)))) z = L (R z, 0) := rfl
    rw [this, hs, map_add, map_smul, map_smul, he₁, he₂]
    apply Complex.ext <;> simp
  -- eventual estimates
  have hlo := hf.isLittleO.bound hη
  have hcont : Tendsto (F ∘ ℓ) (𝓝 0) (𝓝 b) := by
    have := hG.continuousAt.tendsto
    rwa [hG0] at this
  have hball1 := hcont.eventually (Metric.ball_mem_nhds b hη)
  have hball2 := hcont.eventually (Metric.ball_mem_nhds b (norm_pos_iff.mpr hbne))
  have hLs : Tendsto (fun z : Fin 2 → ℝ => ‖s₀ + R z‖ + ℓL * ρL / LagrangeFrame.bL) (𝓝 0)
      (𝓝 (‖s₀‖ + ℓL * ρL / LagrangeFrame.bL)) := by
    have hc : Continuous (fun z : Fin 2 → ℝ => ‖s₀ + R z‖ + ℓL * ρL / LagrangeFrame.bL) := by
      fun_prop
    have := hc.tendsto 0
    simpa using this
  have hadm := hLs.eventually (gt_mem_nhds hlt)
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.mp (hlo.and (hball1.and (hball2.and hadm)))
  refine ⟨ε / 2, half_pos hε, fun z hz => ?_⟩
  have hzε : dist z 0 < ε := by rw [dist_zero_right]; linarith
  obtain ⟨hz1', hz2', hz3', hz4'⟩ := hall hzε
  have hO : Out ΨL (s₀ + R z) χ₀ = (F ∘ ℓ) z := rfl
  have hne : Out ΨL (s₀ + R z) χ₀ ≠ 0 := by
    intro h0
    rw [hO] at h0
    rw [h0, dist_comm, dist_zero_right] at hz3'
    exact lt_irrefl _ hz3'
  obtain ⟨q', p', hm'⟩ := member_of_Out_ne hne
  refine ⟨⟨hz4'.le, Gvec_pos_of_member hm'⟩, ⟨q', p', hm'⟩, ?_, ?_⟩
  · rw [hO, ← dist_eq_norm]
    exact (Metric.mem_ball.mp hz2').le
  · have h := hz1'
    have e : (ratio ∘ F ∘ ℓ) 0 = ratio b := congrArg ratio hG0
    rw [sub_zero, hf', e] at h
    exact h

end

end CollinearScattering.MatchingSpine
