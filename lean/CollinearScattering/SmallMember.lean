/-
Proof of `FullImage.SmallMemberStatement`: a hyperbolic Lagrange ejection, after a similarity,
is a member of the family with stable coordinate as small as we like.

The forward box orbit of the reversed reduced vector (from `LagrangeSide.entrance_data`) is
followed for a time `σ` before entering: its stable coordinate decays like `exp (-c σ)` by the
box estimate, and the later point still lies on the stable graph (`Box.Ψuniq` applied to the
shifted orbit). The physical entrance time is found from the intermediate value theorem for
the reduced clock `θ`, and the similarity normalizes `|Z₁| = 1` with `χ = arg Z₁`.
-/
import CollinearScattering.TangentSpine

open Filter Topology Set

namespace CollinearScattering.SmallMember

open CollinearScattering.EjectionFamily CollinearScattering.FullImage Reduced GlobalGluing
  LagrangeEjection LagrangeSide

noncomputable section

/-- A forward orbit stays a forward orbit when started later. -/
lemma fwd_shift {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {gu : X × Y → X} {gs : X × Y → Y}
    {B : Set (X × Y)}
    {f : ℝ → X} {g : ℝ → Y} {a d : ℝ} (hd : 0 ≤ d)
    (o : Cone.ForwardOrbit gu gs B (fun τ => f (τ + a)) (fun τ => g (τ + a)) 0) :
    Cone.ForwardOrbit gu gs B (fun τ => f (τ + (d + a))) (fun τ => g (τ + (d + a))) 0 := by
  have e : ∀ τ : ℝ, τ + (d + a) = τ + d + a := fun τ => by ring
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have h := HasDerivAt.comp_add_const t d (o.du (t + d) (by linarith))
    simp only [e]
    exact h
  · have h := HasDerivAt.comp_add_const t d (o.ds (t + d) (by linarith))
    simp only [e]
    exact h
  · have h := o.mem (t + d) (by linarith)
    simp only [e]
    exact h

lemma unit_eq (Z : ℂ) (hZ : Z ≠ 0) :
    (((‖Z‖)⁻¹ : ℝ) : ℂ) * Z = Complex.exp (Z.arg * Complex.I) := by
  have hz := Complex.norm_mul_exp_arg_mul_I Z
  have hn : ((‖Z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hZ).ne'
  have h : (((‖Z‖)⁻¹ : ℝ) : ℂ) * ((‖Z‖ : ℂ) * Complex.exp (Z.arg * Complex.I))
      = Complex.exp (Z.arg * Complex.I) := by
    push_cast
    field_simp
  rw [hz] at h
  exact h

theorem smallMember : SmallMemberStatement := by
  intro q p b ψ h hb hdist ℓL LL ρL ΦL ΨL hBL ε hε
  obtain ⟨h', hb', hd', hred, -, -, -⟩ := rotate_to_lagrange0 h
  obtain ⟨θ, y, τs, ts, sL, hts0, -, -, hθts, -, hbot, hθd, hy, -, -, hfo, hsL, -, -, -, hadm,
    -, -⟩ := entrance_data h' (hb' hb) (hd' hdist) hBL one_pos
  have hadm' := hadm
  rw [hsL] at hadm'
  obtain ⟨-, -, hsd⟩ := hBL.Ψuniq _ _ hfo hadm'
  have hc : 0 < LagrangeFrame.bL - ℓL - ℓL * LL := by have := hBL.hLs2; linarith
  -- choose the delay `σ`
  have h1 : Tendsto (fun σ : ℝ => -(LagrangeFrame.bL - ℓL - ℓL * LL) * σ) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc)
  have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul ‖sL‖
  rw [mul_zero] at h2
  obtain ⟨σ, hσ0, hσε⟩ := ((eventually_ge_atTop 0).and (h2.eventually (gt_mem_nhds hε))).exists
  have hσε' : ‖sL‖ * Real.exp (-(LagrangeFrame.bL - ℓL - ℓL * LL) * σ) < ε := hσε
  have hexp : Real.exp (-(LagrangeFrame.bL - ℓL - ℓL * LL) * σ) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hc.le) hσ0)
  -- the stable coordinate after the delay
  set S : LagrangeFrame.E3 :=
    (LagrangeFrame.frame (revLin (y (-(σ + τs))) - Lminus.toVec)).2 with hSdef
  have hS : ‖S‖ ≤ ‖sL‖ * Real.exp (-(LagrangeFrame.bL - ℓL - ℓL * LL) * σ) := by
    have := hsd σ hσ0
    rw [hsL]
    exact this
  have hSε : ‖S‖ < ε := hS.trans_lt hσε'
  have hSadm : ‖S‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL := by
    have : ‖S‖ ≤ ‖sL‖ := hS.trans (mul_le_of_le_one_right (norm_nonneg _) hexp)
    linarith
  -- the later point is on the stable graph
  have o' := fwd_shift (f := fun τ => (LagrangeFrame.frame (revLin (y (-τ)) - Lminus.toVec)).1)
    (g := fun τ => (LagrangeFrame.frame (revLin (y (-τ)) - Lminus.toVec)).2) (a := τs) hσ0 hfo
  have key := hBL.Ψuniq _ _ o' (by simp only [zero_add]; exact hSadm)
  have hU := key.1
  simp only [zero_add] at hU
  have hframe : LagrangeFrame.frame (revLin (y (-(σ + τs))) - Lminus.toVec) = (ΨL S, S) :=
    Prod.ext hU rfl
  -- the physical entrance time
  obtain ⟨t₀, ht₀le, ht₀mem⟩ :=
    ((hbot.eventually (eventually_le_atBot (-(σ + τs)))).and (Ioo_mem_nhdsGT hts0)).exists
  have ht₀ : 0 < t₀ := ht₀mem.1
  have hcont : ContinuousOn θ (Icc t₀ ts) := fun x hx =>
    (hθd x (by linarith [hx.1])).continuousAt.continuousWithinAt
  obtain ⟨t', ht'mem, ht'θ⟩ := intermediate_value_Icc ht₀mem.2.le hcont
    (show -(σ + τs) ∈ Icc (θ t₀) (θ ts) from ⟨ht₀le, by rw [hθts]; linarith⟩)
  have ht'0 : 0 < t' := by linarith [ht'mem.1]
  have hredt : redVec q (negV p) t' = revLin (y (-(σ + τs))) := by
    rw [redVec_negV, ← hred t', ← hy t' ht'0, ht'θ]
  -- the similarity
  have hN := h.newtonAt hb ht'0
  have hZ0 := hN.Z₁_ne_zero
  obtain ⟨r, hr⟩ : ∃ r, r = ‖jacobiZ₁ q t'‖ := ⟨_, rfl⟩
  have hrpos : 0 < r := by rw [hr]; exact norm_pos_iff.2 hZ0
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = (√r)⁻¹ := ⟨_, rfl⟩
  have hμ : 0 < μ := by rw [hμdef]; exact inv_pos.2 (Real.sqrt_pos.2 hrpos)
  have hμ0 : μ ≠ 0 := hμ.ne'
  have hμ2 : μ ^ 2 = r⁻¹ := by rw [hμdef, inv_pow, Real.sq_sqrt hrpos.le]
  have hsim := h.similarity (s := μ ^ 2) (u := μ⁻¹ ^ 3) (by positivity) (by positivity)
  have hG1 : (μ ^ 2) ^ 3 * (μ⁻¹ ^ 3) ^ 2 * 1 = 1 := by field_simp
  have hk : μ ^ 2 * μ⁻¹ ^ 3 = μ⁻¹ := by field_simp
  rw [hG1, hk] at hsim
  have ht : μ⁻¹ ^ 3 * (μ ^ 3 * t') = t' := by field_simp
  have hmem : IsMember ΨL S (jacobiZ₁ q t').arg (fun t i => μ ^ 2 • q ((μ⁻¹) ^ 3 * t) i)
      (fun t i => μ⁻¹ • p ((μ⁻¹) ^ 3 * t) i) := by
    refine ⟨⟨ψ, fun i => μ⁻¹ • b i, hsim, ?_, ?_⟩,
      ⟨μ ^ 3 * t', mul_pos (pow_pos hμ 3) ht'0, ?_, ?_⟩⟩
    · rw [← Finset.smul_sum, hb, smul_zero]
    · intro i j hij e
      exact hdist i j hij (smul_right_injective Pt (inv_ne_zero hμ0) e)
    · have e : negV (fun t i => μ⁻¹ • p (μ⁻¹ ^ 3 * t) i)
          = fun t i => μ⁻¹ • negV p (μ⁻¹ ^ 3 * t) i := by
        funext t i
        show -(μ⁻¹ • p (μ⁻¹ ^ 3 * t) i) = μ⁻¹ • -(p (μ⁻¹ ^ 3 * t) i)
        rw [smul_neg]
      rw [e, redVec_scale hμ, ht, hredt]
      unfold boxPt
      rw [← hframe, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]
    · rw [jacobiZ₁_scale, ht, hμ2, hr]
      exact unit_eq _ hZ0
  exact ⟨S, (jacobiZ₁ q t').arg, μ, hμ, hSε, hmem, Out_eq hmem hsim⟩

end

end CollinearScattering.SmallMember
