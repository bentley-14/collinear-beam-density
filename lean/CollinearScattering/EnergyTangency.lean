import CollinearScattering.Variations
import CollinearScattering.PassageEnergy

/-!
# Decaying variations are tangent to the collision manifold

The collision manifold is `G = 0`, and along solutions `G' = c G` with `c = 3 v - 2 Re β₁`
(`IsSol.hasDerivAt_G`). This file proves the linearized statement: along a solution on the
collision manifold, for every solution `w` of the variational equation, the number
`g = DG(Q) · w` satisfies the same law `g' = c g` (`hasDerivAt_dG_variation`). Since `c < 0` at
the Lagrange collision point and `c > 0` at the Euler ejection point, a variation that tends to
zero at both ends of a connecting orbit has `g = 0`: it is tangent to the collision manifold
(`DecayingVariation.tangent`).

This is the condition `dG · ξ = 0` that the boundary value system of the computer-assisted part
imposes at every node.

The proof differentiates the identity `DG · F = c G` and uses the symmetry of the second
derivative of `G`; `G` is twice continuously differentiable away from the collisions of body 2.
-/

namespace CollinearScattering.Reduced

open Set Filter Topology

/-- The energy function on `ℝ⁶`. -/
noncomputable def Gvec (w : Fin 6 → ℝ) : ℝ := (State.ofVec w).G

/-- The factor of the energy law, `c = 3 v - 2 Re β₁`, on `ℝ⁶`. -/
noncomputable def cvec (w : Fin 6 → ℝ) : ℝ := 3 * (State.ofVec w).v - 2 * (State.ofVec w).a

lemma State.toVec_ofVec (w : Fin 6 → ℝ) : (State.ofVec w).toVec = w := by
  funext i
  fin_cases i <;> rfl

/-- The energy function is twice continuously differentiable away from collisions of body 2. -/
theorem contDiffAt_Gvec {w : Fin 6 → ℝ} (h : (State.ofVec w).Regular) : ContDiffAt ℝ 2 Gvec w := by
  obtain ⟨hP, hM⟩ := h
  have hN0 : (State.ofVec w).N ≠ 0 := (State.N_pos _).ne'
  have dx : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).x) w :=
    (contDiff_apply ℝ ℝ 0).contDiffAt
  have dy : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).y) w :=
    (contDiff_apply ℝ ℝ 1).contDiffAt
  have da : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).a) w :=
    (contDiff_apply ℝ ℝ 2).contDiffAt
  have db : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).b) w :=
    (contDiff_apply ℝ ℝ 3).contDiffAt
  have dc : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).c) w :=
    (contDiff_apply ℝ ℝ 4).contDiffAt
  have dd : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).d) w :=
    (contDiff_apply ℝ ℝ 5).contDiffAt
  have dN : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).N) w :=
    (contDiffAt_const.add (dx.pow 2)).add (dy.pow 2)
  have dP : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).P) w :=
    (((contDiffAt_const.mul dx).add contDiffAt_const).pow 2).add ((contDiffAt_const.mul dy).pow 2)
  have dM : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).M) w :=
    (((contDiffAt_const.mul dx).sub contDiffAt_const).pow 2).add ((contDiffAt_const.mul dy).pow 2)
  have drN : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).rN) w := dN.sqrt hN0
  have diP : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).iP) w :=
    (dP.sqrt hP.ne').inv (Real.sqrt_pos.mpr hP).ne'
  have diM : ContDiffAt ℝ 2 (fun u : Fin 6 → ℝ => (State.ofVec u).iM) w :=
    (dM.sqrt hM.ne').inv (Real.sqrt_pos.mpr hM).ne'
  have h1 := ((((da.pow 2).add (db.pow 2)).add (dc.pow 2)).add (dd.pow 2)).div_const 2
  exact h1.sub ((dN.mul drN).mul ((contDiffAt_const.add diP).add diM))

/-- The factor of the energy law is differentiable everywhere. -/
theorem differentiableAt_cvec (w : Fin 6 → ℝ) : DifferentiableAt ℝ cvec w := by
  have hN0 : (State.ofVec w).N ≠ 0 := (State.N_pos _).ne'
  have dx : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).x) w :=
    differentiableAt_apply 0 w
  have dy : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).y) w :=
    differentiableAt_apply 1 w
  have da : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).a) w :=
    differentiableAt_apply 2 w
  have dc : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).c) w :=
    differentiableAt_apply 4 w
  have dd : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).d) w :=
    differentiableAt_apply 5 w
  have dN : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).N) w :=
    ((differentiableAt_const (1 : ℝ)).add (dx.pow 2)).add (dy.pow 2)
  have dv : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).v) w := by
    have h1 := ((da.add (dx.mul dc)).add (dy.mul dd)).mul (dN.inv hN0)
    simp only [State.v, div_eq_mul_inv]
    exact h1
  exact (dv.const_mul 3).sub (da.const_mul 2)

/-- The derivative of the energy function, evaluated on a vector. -/
theorem fderiv_Gvec_apply {x : Fin 6 → ℝ} (h : (State.ofVec x).Regular) (v : Fin 6 → ℝ) :
    fderiv ℝ Gvec x v = (State.ofVec x).Gdot (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  have hd : DifferentiableAt ℝ Gvec x := (contDiffAt_Gvec h).differentiableAt (by norm_num)
  have e : x + (0 : ℝ) • v = x := by simp
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hd' : HasFDerivAt Gvec (fderiv ℝ Gvec x) (x + (0 : ℝ) • v) := by
    rw [e]; exact hd.hasFDerivAt
  have h1c : HasDerivAt (Gvec ∘ fun t : ℝ => x + t • v) (fderiv ℝ Gvec x v) 0 :=
    hd'.comp_hasDerivAt 0 hline
  have h1 : HasDerivAt (fun t : ℝ => (State.ofVec (x + t • v)).G) (fderiv ℝ Gvec x v) 0 := h1c
  have hc : ∀ i : Fin 6, HasDerivAt (fun t : ℝ => (x + t • v) i) (v i) 0 := fun i =>
    (hasDerivAt_pi.mp hline) i
  have hreg : (State.ofVec (x + (0 : ℝ) • v)).Regular := by rw [e]; exact h
  have h2 := hasDerivAt_G_of_components (q := fun t : ℝ => State.ofVec (x + t • v)) (t := 0)
    (hc 0) (hc 1) (hc 2) (hc 3) (hc 4) (hc 5) hreg.1 hreg.2
  have h3 := h1.unique h2
  simp only [e] at h3
  exact h3

/-- The energy law as an identity between functions on the regular set. -/
theorem fderiv_Gvec_field {x : Fin 6 → ℝ} (h : (State.ofVec x).Regular) :
    fderiv ℝ Gvec x (fieldVec x) = cvec x * Gvec x := by
  rw [fderiv_Gvec_apply h]
  exact State.Gdot_field _ h.1 h.2

/-- Regular points form a neighbourhood of each of them. -/
lemma eventually_regular {x : Fin 6 → ℝ} (h : (State.ofVec x).Regular) :
    ∀ᶠ y in 𝓝 x, (State.ofVec y).Regular := by
  have cP : Continuous fun y : Fin 6 → ℝ => (State.ofVec y).P := by
    simp only [State.P, State.ofVec]; fun_prop
  have cM : Continuous fun y : Fin 6 → ℝ => (State.ofVec y).M := by
    simp only [State.M, State.ofVec]; fun_prop
  filter_upwards [cP.continuousAt.eventually (lt_mem_nhds h.1),
    cM.continuousAt.eventually (lt_mem_nhds h.2)] with y h1 h2
  exact ⟨h1, h2⟩

/-- **The linearized energy law.** Along a solution on the collision manifold, `g = DG(Q) · w`
satisfies `g' = c g` for every solution `w` of the variational equation. -/
theorem hasDerivAt_dG_variation {Q w : ℝ → Fin 6 → ℝ} {t : ℝ}
    (hQ : HasDerivAt Q (fieldVec (Q t)) t)
    (hw : HasDerivAt w (fderiv ℝ fieldVec (Q t) (w t)) t)
    (hreg : (State.ofVec (Q t)).Regular) (hG : Gvec (Q t) = 0) :
    HasDerivAt (fun τ => fderiv ℝ Gvec (Q τ) (w τ)) (cvec (Q t) * fderiv ℝ Gvec (Q t) (w t)) t := by
  have hev := eventually_regular hreg
  have hG2 := contDiffAt_Gvec hreg
  -- first and second derivatives of `G` near `Q t`
  have hG1 : ∀ᶠ y in 𝓝 (Q t), HasFDerivAt Gvec (fderiv ℝ Gvec y) y :=
    hev.mono fun y hy => ((contDiffAt_Gvec hy).differentiableAt (by norm_num)).hasFDerivAt
  have hD2 : HasFDerivAt (fderiv ℝ Gvec) (fderiv ℝ (fderiv ℝ Gvec) (Q t)) (Q t) :=
    ((hG2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hsym := second_derivative_symmetric_of_eventually_of_real hG1 hD2
  have hF : HasFDerivAt fieldVec (fderiv ℝ fieldVec (Q t)) (Q t) :=
    (differentiableAt_fieldVec hreg).hasFDerivAt
  have hc : HasFDerivAt cvec (fderiv ℝ cvec (Q t)) (Q t) := (differentiableAt_cvec _).hasFDerivAt
  have hGd : HasFDerivAt Gvec (fderiv ℝ Gvec (Q t)) (Q t) :=
    (hG2.differentiableAt (by norm_num)).hasFDerivAt
  -- the identity `DG · F - c G = 0` near `Q t`, differentiated
  have hid : (fun y => fderiv ℝ Gvec y (fieldVec y) - cvec y * Gvec y) =ᶠ[𝓝 (Q t)] fun _ => 0 :=
    hev.mono fun y hy => by
      show fderiv ℝ Gvec y (fieldVec y) - cvec y * Gvec y = 0
      rw [fderiv_Gvec_field hy, sub_self]
  have h0 : HasFDerivAt (fun y => fderiv ℝ Gvec y (fieldVec y) - cvec y * Gvec y)
      (0 : (Fin 6 → ℝ) →L[ℝ] ℝ) (Q t) :=
    (hasFDerivAt_const (0 : ℝ) (Q t)).congr_of_eventuallyEq hid
  have h1 := (hD2.clm_apply hF).sub (hc.mul hGd)
  have huniq := h1.unique h0
  have hval := congrArg (fun L : (Fin 6 → ℝ) →L[ℝ] ℝ => L (w t)) huniq
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, smul_eq_mul, hG, zero_mul,
    add_zero] at hval
  -- the derivative along the curve
  have h2 := (hD2.comp_hasDerivAt t hQ).clm_apply hw
  have h3 : (fderiv ℝ (fderiv ℝ Gvec) (Q t) (fieldVec (Q t))) (w t)
      = (fderiv ℝ (fderiv ℝ Gvec) (Q t) (w t)) (fieldVec (Q t)) := hsym _ _
  have h4 : (fderiv ℝ (fderiv ℝ Gvec) (Q t) (fieldVec (Q t))) (w t)
      + (fderiv ℝ Gvec (Q t)) (fderiv ℝ fieldVec (Q t) (w t))
      = cvec (Q t) * fderiv ℝ Gvec (Q t) (w t) := by
    rw [h3]
    linarith
  rw [← h4]
  exact h2

/-- **Variations that decay in the past are tangent to the collision manifold.** Along a
connecting orbit, a solution `w` of the variational equation that tends to zero as `t → -∞`
satisfies `DG(q t) · w t = 0` for all `t`. (At the Lagrange collision point the factor of the
energy law is `-√6 < 0`, so a nonzero value would grow without bound backward in time.) -/
theorem tangent_of_decay_past {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (hq : IsConnecting q ψ Δ)
    {w : ℝ → Fin 6 → ℝ} (hv : IsVariation q w) (hm : Tendsto w atBot (𝓝 0)) (t : ℝ) :
    fderiv ℝ Gvec (q t).toVec (w t) = 0 := by
  have hreg : ∀ u, (State.ofVec (q u).toVec).Regular := fun u => hq.sol.reg u
  have hG0 : ∀ u, Gvec (q u).toVec = 0 := fun u => hq.G_eq_zero u
  have hgd : ∀ u, HasDerivAt (fun u => fderiv ℝ Gvec (q u).toVec (w u))
      ((3 * (q u).v - 2 * (q u).a) * fderiv ℝ Gvec (q u).toVec (w u)) u := fun u =>
    hasDerivAt_dG_variation (Q := fun u => (q u).toVec) (hq.sol.hasDerivAt_toVec u) (hv u)
      (hreg u) (hG0 u)
  -- φ = g², with φ' = 2 c φ
  have hφd : ∀ u, HasDerivAt (fun u => (fderiv ℝ Gvec (q u).toVec (w u)) ^ 2)
      (2 * (3 * (q u).v - 2 * (q u).a) * (fderiv ℝ Gvec (q u).toVec (w u)) ^ 2) u := by
    intro u
    have h1 := (hgd u).pow 2
    convert h1 using 1
    all_goals try rfl
    norm_num
    ring
  -- g tends to 0 in the past
  have hDG : Tendsto (fun u => fderiv ℝ Gvec (q u).toVec) atBot
      (𝓝 (fderiv ℝ Gvec Lminus.toVec)) := by
    have hc : ContinuousAt (fderiv ℝ Gvec) Lminus.toVec :=
      ((contDiffAt_Gvec (w := Lminus.toVec)
        (show (State.ofVec Lminus.toVec).Regular from Lminus_regular)).fderiv_right (m := 1)
        (by norm_num)).continuousAt
    exact hc.tendsto.comp hq.left.tendsto_toVec
  have hg0 : Tendsto (fun u => fderiv ℝ Gvec (q u).toVec (w u)) atBot (𝓝 0) := by
    have hev : Continuous fun p : ((Fin 6 → ℝ) →L[ℝ] ℝ) × (Fin 6 → ℝ) => p.1 p.2 :=
      isBoundedBilinearMap_apply.continuous
    have h1 := (hev.tendsto (fderiv ℝ Gvec Lminus.toVec, (0 : Fin 6 → ℝ))).comp
      (hDG.prodMk_nhds hm)
    simpa [Function.comp_def] using h1
  have hφ0 : Tendsto (fun u => (fderiv ℝ Gvec (q u).toVec (w u)) ^ 2) atBot (𝓝 0) := by
    have h1 := hg0.pow 2
    simpa using h1
  -- the factor is negative far in the past
  have hc_lim : Tendsto (fun u => 3 * (q u).v - 2 * (q u).a) atBot
      (𝓝 (3 * Lminus.v - 2 * Lminus.a)) :=
    (hq.left.tendsto_v.const_mul 3).sub (hq.left.2.2.1.const_mul 2)
  have hlim_neg : 3 * Lminus.v - 2 * Lminus.a < 0 := by
    rw [Lminus_v]
    simp only [Lminus]
    have : (0 : ℝ) < √6 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hc_neg : ∀ᶠ u in atBot, 3 * (q u).v - 2 * (q u).a < 0 :=
    hc_lim.eventually (eventually_lt_nhds hlim_neg)
  obtain ⟨T0, hT0⟩ := eventually_atBot.mp hc_neg
  have hanti : AntitoneOn (fun u => (fderiv ℝ Gvec (q u).toVec (w u)) ^ 2) (Set.Iic T0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic T0)
    · exact fun u _ => (hφd u).continuousAt.continuousWithinAt
    · exact fun u _ => (hφd u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Iic] at hu
      rw [(hφd u).deriv]
      have h1 := hT0 u (le_of_lt hu)
      have h2 : 0 ≤ (fderiv ℝ Gvec (q u).toVec (w u)) ^ 2 := sq_nonneg _
      nlinarith
  have hzero : ∀ u ≤ T0, fderiv ℝ Gvec (q u).toVec (w u) = 0 := by
    intro u hu
    have h1 : ∀ᶠ r in atBot, (fderiv ℝ Gvec (q u).toVec (w u)) ^ 2
        ≤ (fderiv ℝ Gvec (q r).toVec (w r)) ^ 2 := by
      filter_upwards [eventually_le_atBot u] with r hr
      exact hanti (Set.mem_Iic.mpr (le_trans hr hu)) (Set.mem_Iic.mpr hu) hr
    have h2 : (fderiv ℝ Gvec (q u).toVec (w u)) ^ 2 = 0 :=
      le_antisymm (ge_of_tendsto hφ0 h1) (sq_nonneg _)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h2
  by_cases ht : t ≤ T0
  · exact hzero t ht
  · push_neg at ht
    -- after `T0`: the scalar linear equation with zero initial value
    have hsol := scalar_linear_ode (g := fun τ => fderiv ℝ Gvec (q (T0 + τ)).toVec (w (T0 + τ)))
      (μ := fun τ => 3 * (q (T0 + τ)).v - 2 * (q (T0 + τ)).a) (T := t - T0) (by linarith)
      ((hq.sol.continuous_factor.comp (continuous_const.add continuous_id)).continuousOn)
      (fun τ _ => by
        have h1 := (hgd (T0 + τ)).comp_const_add T0 τ
        exact h1)
    simp only [add_zero, hzero T0 le_rfl, zero_mul] at hsol
    have e : T0 + (t - T0) = t := by ring
    rw [e] at hsol
    exact hsol

end CollinearScattering.Reduced
