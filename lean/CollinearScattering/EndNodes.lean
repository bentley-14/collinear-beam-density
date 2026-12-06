import CollinearScattering.EnergyJoin
import CollinearScattering.ThreeBodyCertificate
import CollinearScattering.PassageEnergy

/-!
# The end conditions of the boundary value system, through the energy relation

At the Lagrange end the unstable manifold has dimension three in a six-dimensional space, so the
first node has to satisfy three graph equations. The code imposes two of them and the energy
relation `G = 0`. At the Euler end the stable manifold has dimension four: two graph equations,
of which the code imposes one, the other again being replaced by `G = 0`. The certificate theorem of `AdmissibleCertificate.lean` asks
that the end nodes lie on the manifolds. This file proves that the first form implies the second.

* `scalar_zero_past`, `scalar_zero_future`: a solution of `g' = c g` on a half-line that tends to
  zero, where `c` has the sign that makes zero repelling in the direction of the limit, vanishes.
* `Gvec_eq_zero_of_tendsto_atBot`, `Gvec_eq_zero_of_tendsto_atTop`: an orbit of the reduced field
  on a half-line that converges to a point of the collision manifold where the factor
  `c = 3 v - 2 Re β₁` is negative (past) or positive (future) lies on the collision manifold.
* `G_Eplus`, `cvec_Lminus_neg`, `cvec_Eplus_pos`: the two rest points qualify.
* `Gvec_eq_zero_of_backwardOrbit`, `Gvec_eq_zero_of_forwardOrbit`: hence the local unstable
  manifold of the Lagrange point and the local stable manifold of the Euler point lie in `G = 0`.
* `eq_of_Gvec_zero_on_line`: two points of the collision manifold on a line are equal, if the
  derivative of `G` along the line does not vanish between them (Rolle).
* `first_node_on_manifold`, `last_node_on_manifold`, `exact_form_of_code_form`: the system of the
  code implies the hypotheses `hseg`, `hx₀`, `hxN` of the certificate theorem.
-/

namespace CollinearScattering.Reduced

open Set Filter Topology

/-! ## The scalar equation on a half-line -/

/-- A solution of `g' = c g` on a past half-line that tends to zero in the past, with `c ≤ 0`
far in the past, vanishes. -/
theorem scalar_zero_past {g c : ℝ → ℝ} {T : ℝ} (hg : ∀ t ≤ T, HasDerivAt g (c t * g t) t)
    (hcc : ContinuousOn c (Iic T)) (hneg : ∀ᶠ t in atBot, c t ≤ 0)
    (h0 : Tendsto g atBot (𝓝 0)) : ∀ t ≤ T, g t = 0 := by
  obtain ⟨T1, hT1⟩ := eventually_atBot.mp hneg
  have hT0T : min T1 T ≤ T := min_le_right _ _
  have hT0 : ∀ u ≤ min T1 T, c u ≤ 0 := fun u hu => hT1 u (le_trans hu (min_le_left _ _))
  have hφd : ∀ u ≤ T, HasDerivAt (fun u => g u ^ 2) (2 * c u * g u ^ 2) u := by
    intro u hu
    have h1 := (hg u hu).pow 2
    convert h1 using 1
    all_goals try rfl
    norm_num
    ring
  have hφ0 : Tendsto (fun u => g u ^ 2) atBot (𝓝 0) := by
    have h1 := h0.pow 2
    simpa using h1
  have hanti : AntitoneOn (fun u => g u ^ 2) (Iic (min T1 T)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic _)
    · exact fun u hu => (hφd u (le_trans hu hT0T)).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Iic] at hu
      exact (hφd u (le_trans hu.le hT0T)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Iic] at hu
      rw [(hφd u (le_trans hu.le hT0T)).deriv]
      have h1 := hT0 u hu.le
      have h2 : 0 ≤ g u ^ 2 := sq_nonneg _
      nlinarith
  have hzero : ∀ u ≤ min T1 T, g u = 0 := by
    intro u hu
    have h1 : ∀ᶠ r in atBot, g u ^ 2 ≤ g r ^ 2 := by
      filter_upwards [eventually_le_atBot u] with r hr
      exact hanti (mem_Iic.mpr (le_trans hr hu)) (mem_Iic.mpr hu) hr
    have h2 : g u ^ 2 = 0 := le_antisymm (ge_of_tendsto hφ0 h1) (sq_nonneg _)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h2
  intro t ht
  by_cases htT : t ≤ min T1 T
  · exact hzero t htT
  · push_neg at htT
    have hμ : ContinuousOn (fun τ => c (min T1 T + τ)) (Icc 0 (t - min T1 T)) := by
      have h1 : ContinuousOn (fun τ : ℝ => min T1 T + τ) (Icc 0 (t - min T1 T)) :=
        (continuous_const.add continuous_id).continuousOn
      exact hcc.comp h1 (fun τ hτ => mem_Iic.mpr (by linarith [hτ.2]))
    have hsol := scalar_linear_ode (g := fun τ => g (min T1 T + τ))
      (μ := fun τ => c (min T1 T + τ)) (T := t - min T1 T) (by linarith) hμ
      (fun τ hτ => by
        have h1 := (hg (min T1 T + τ) (by linarith [hτ.2])).comp_const_add (min T1 T) τ
        exact h1)
    simp only [add_zero, hzero (min T1 T) le_rfl, zero_mul] at hsol
    have e : min T1 T + (t - min T1 T) = t := by ring
    rw [e] at hsol
    exact hsol

/-- The same in the future: a solution of `g' = c g` on a future half-line that tends to zero,
with `c ≥ 0` far in the future, vanishes. -/
theorem scalar_zero_future {g c : ℝ → ℝ} {T : ℝ} (hg : ∀ t ≥ T, HasDerivAt g (c t * g t) t)
    (hcc : ContinuousOn c (Ici T)) (hpos : ∀ᶠ t in atTop, 0 ≤ c t)
    (h0 : Tendsto g atTop (𝓝 0)) : ∀ t ≥ T, g t = 0 := by
  have key := scalar_zero_past (g := fun t => g (-t)) (c := fun t => -c (-t)) (T := -T)
    (fun t ht => by
      have h2 := (hg (-t) (by linarith)).scomp t (hasDerivAt_neg t)
      have h1 : HasDerivAt (fun t => g (-t)) (-(c (-t) * g (-t))) t := by simpa [Function.comp_def] using h2
      convert h1 using 1
      all_goals try rfl
      ring)
    (by
      have h1 : ContinuousOn (fun t : ℝ => -t) (Iic (-T)) := continuous_neg.continuousOn
      exact (hcc.comp h1 (fun t ht => mem_Ici.mpr (by have := mem_Iic.mp ht; linarith))).neg)
    (by
      filter_upwards [tendsto_neg_atBot_atTop.eventually hpos] with t ht
      linarith)
    (h0.comp tendsto_neg_atBot_atTop)
  intro t ht
  have h := key (-t) (by linarith)
  simpa using h

/-! ## Orbits that converge to a point of the collision manifold -/

lemma hasDerivAt_Gvec_along {Q : ℝ → Fin 6 → ℝ} {t : ℝ} (hsol : HasDerivAt Q (fieldVec (Q t)) t)
    (hreg : (State.ofVec (Q t)).Regular) :
    HasDerivAt (fun t => Gvec (Q t)) (cvec (Q t) * Gvec (Q t)) t := by
  have h1 : HasFDerivAt Gvec (fderiv ℝ Gvec (Q t)) (Q t) :=
    ((contDiffAt_Gvec hreg).differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasDerivAt (Gvec ∘ Q) (fderiv ℝ Gvec (Q t) (fieldVec (Q t))) t :=
    h1.comp_hasDerivAt t hsol
  rw [fderiv_Gvec_field hreg] at h2
  exact h2

lemma continuous_cvec : Continuous cvec :=
  continuous_iff_continuousAt.mpr fun x => (differentiableAt_cvec x).continuousAt

/-- An orbit on a past half-line that converges, in the past, to a point of the collision
manifold where the factor of the energy law is negative, lies on the collision manifold. -/
theorem Gvec_eq_zero_of_tendsto_atBot {Q : ℝ → Fin 6 → ℝ} {p : Fin 6 → ℝ} {T : ℝ}
    (hsol : ∀ t ≤ T, HasDerivAt Q (fieldVec (Q t)) t)
    (hreg : ∀ t ≤ T, (State.ofVec (Q t)).Regular)
    (hlim : Tendsto Q atBot (𝓝 p)) (hp : (State.ofVec p).Regular) (hGp : Gvec p = 0)
    (hc : cvec p < 0) : ∀ t ≤ T, Gvec (Q t) = 0 := by
  have hQc : ContinuousOn Q (Iic T) := fun t ht => (hsol t ht).continuousAt.continuousWithinAt
  refine scalar_zero_past (g := fun t => Gvec (Q t)) (c := fun t => cvec (Q t))
    (fun t ht => hasDerivAt_Gvec_along (hsol t ht) (hreg t ht))
    (continuous_cvec.comp_continuousOn hQc) ?_ ?_
  · have h1 : Tendsto (fun t => cvec (Q t)) atBot (𝓝 (cvec p)) :=
      (continuous_cvec.tendsto p).comp hlim
    filter_upwards [h1.eventually (eventually_lt_nhds hc)] with t ht
    exact ht.le
  · have h1 : Tendsto (fun t => Gvec (Q t)) atBot (𝓝 (Gvec p)) :=
      ((contDiffAt_Gvec hp).continuousAt.tendsto).comp hlim
    rwa [hGp] at h1

/-- An orbit on a future half-line that converges to a point of the collision manifold where the
factor of the energy law is positive lies on the collision manifold. -/
theorem Gvec_eq_zero_of_tendsto_atTop {Q : ℝ → Fin 6 → ℝ} {p : Fin 6 → ℝ} {T : ℝ}
    (hsol : ∀ t ≥ T, HasDerivAt Q (fieldVec (Q t)) t)
    (hreg : ∀ t ≥ T, (State.ofVec (Q t)).Regular)
    (hlim : Tendsto Q atTop (𝓝 p)) (hp : (State.ofVec p).Regular) (hGp : Gvec p = 0)
    (hc : 0 < cvec p) : ∀ t ≥ T, Gvec (Q t) = 0 := by
  have hQc : ContinuousOn Q (Ici T) := fun t ht => (hsol t ht).continuousAt.continuousWithinAt
  refine scalar_zero_future (g := fun t => Gvec (Q t)) (c := fun t => cvec (Q t))
    (fun t ht => hasDerivAt_Gvec_along (hsol t ht) (hreg t ht))
    (continuous_cvec.comp_continuousOn hQc) ?_ ?_
  · have h1 : Tendsto (fun t => cvec (Q t)) atTop (𝓝 (cvec p)) :=
      (continuous_cvec.tendsto p).comp hlim
    filter_upwards [h1.eventually (eventually_gt_nhds hc)] with t ht
    exact ht.le
  · have h1 : Tendsto (fun t => Gvec (Q t)) atTop (𝓝 (Gvec p)) :=
      ((contDiffAt_Gvec hp).continuousAt.tendsto).comp hlim
    rwa [hGp] at h1

/-! ## The two rest points -/

/-- The Euler ejection point lies on the collision manifold. -/
theorem G_Eplus : Eplus.G = 0 := by
  have h5 : (√(5 * √2) : ℝ) ^ 2 = 5 * √2 := Real.sq_sqrt (by positivity)
  simp only [State.G, Eplus_N, Eplus_rN, Eplus_iP, Eplus_iM, b0_eq]
  simp only [Eplus]
  linear_combination (1 / 2 : ℝ) * h5

/-- At the Lagrange collision point the factor of the energy law is `-√6`. -/
theorem cvec_Lminus_neg : cvec Lminus.toVec < 0 := by
  show 3 * Lminus.v - 2 * Lminus.a < 0
  rw [Lminus_v]
  simp only [Lminus]
  have : (0 : ℝ) < √6 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- At the Euler ejection point the factor of the energy law is `√(5√2)`. -/
theorem cvec_Eplus_pos : 0 < cvec Eplus.toVec := by
  show 0 < 3 * Eplus.v - 2 * Eplus.a
  rw [Eplus_v]
  simp only [Eplus]
  have : (0 : ℝ) < √(5 * √2) := Real.sqrt_pos.mpr (by positivity)
  linarith

section manifolds

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {W : (Fin 6 → ℝ) ≃L[ℝ] X × Y} {gu : X × Y → X} {gs : X × Y → Y}
  {A : X →L[ℝ] X} {D : Y →L[ℝ] Y} {a b ℓ ρ L : ℝ} {u : ℝ → X} {s : ℝ → Y}

/-- **The local unstable manifold of the Lagrange collision point lies in the collision
manifold.** -/
theorem Gvec_eq_zero_of_backwardOrbit (hc : Conjugate fieldVec Lminus.toVec W gu gs)
    (h : Perron.Hyp A D (fun z => gu z - A z.1) (fun z => gs z - D z.2) a b ℓ ρ)
    (hL : 0 < L) (hLa : ℓ < (b - ℓ) * L) (hLb : ℓ * L < a - ℓ)
    (o : Cone.BackwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u s 0)
    (hbase : ‖u 0‖ + ℓ * ρ / a ≤ ρ)
    (hreg : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ,
      (State.ofVec (Lminus.toVec + W.symm z)).Regular) :
    Gvec (Lminus.toVec + W.symm (u 0, s 0)) = 0 := by
  obtain ⟨Φ, -, hΦ, -, -⟩ := Perron.exists_unstable_manifold_of_fderiv h hL hLa hLb
  obtain ⟨-, hcone, hdec⟩ := hΦ u s o hbase
  have hκ : 0 < a - ℓ - ℓ * L := by linarith
  have hu : Tendsto u atBot (𝓝 0) :=
    tendsto_zero_atBot_of_exp_bound hκ (fun t ht => by simpa using hdec t ht)
  have hs : Tendsto s atBot (𝓝 0) := by
    refine tendsto_zero_atBot_of_exp_bound (C := L * ‖u 0‖) hκ (fun t ht => ?_)
    have h3 := hcone t ht
    have h4 := hdec t ht
    simp only [sub_zero] at h4
    calc ‖s t‖ ≤ L * ‖u t‖ := h3
      _ ≤ L * (‖u 0‖ * Real.exp ((a - ℓ - ℓ * L) * t)) := mul_le_mul_of_nonneg_left h4 hL.le
      _ = L * ‖u 0‖ * Real.exp ((a - ℓ - ℓ * L) * t) := by ring
  exact Gvec_eq_zero_of_tendsto_atBot (Q := fun t => Lminus.toVec + W.symm (u t, s t))
    (p := Lminus.toVec) (T := 0)
    (fun t ht => hasDerivAt_of_coordinates hc (o.du t ht) (o.ds t ht))
    (fun t ht => hreg _ (o.mem t ht))
    (tendsto_of_coordinates hu hs)
    (show (State.ofVec Lminus.toVec).Regular from Lminus_regular)
    (show (State.ofVec Lminus.toVec).G = 0 from G_Lminus) cvec_Lminus_neg 0 le_rfl

/-- **The local stable manifold of the Euler ejection point lies in the collision manifold.** -/
theorem Gvec_eq_zero_of_forwardOrbit (hc : Conjugate fieldVec Eplus.toVec W gu gs)
    (h : Perron.Hyp A D (fun z => gu z - A z.1) (fun z => gs z - D z.2) a b ℓ ρ)
    (hL : 0 < L) (hLa : ℓ < (a - ℓ) * L) (hLb : ℓ * L < b - ℓ)
    (o : Cone.ForwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u s 0)
    (hbase : ‖s 0‖ + ℓ * ρ / b ≤ ρ)
    (hreg : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ,
      (State.ofVec (Eplus.toVec + W.symm z)).Regular) :
    Gvec (Eplus.toVec + W.symm (u 0, s 0)) = 0 := by
  obtain ⟨Ψ, -, hΨ, -, -⟩ := Perron.exists_stable_manifold_of_fderiv h hL hLa hLb
  obtain ⟨-, hcone, hdec⟩ := hΨ u s o hbase
  have hκ : 0 < b - ℓ - ℓ * L := by linarith
  have hs : Tendsto s atTop (𝓝 0) :=
    tendsto_zero_atTop_of_exp_bound hκ (fun t ht => hdec t ht)
  have hu : Tendsto u atTop (𝓝 0) := by
    refine tendsto_zero_atTop_of_exp_bound (C := L * ‖s 0‖) hκ (fun t ht => ?_)
    have h3 := hcone t ht
    have h4 := hdec t ht
    calc ‖u t‖ ≤ L * ‖s t‖ := h3
      _ ≤ L * (‖s 0‖ * Real.exp (-(b - ℓ - ℓ * L) * t)) := mul_le_mul_of_nonneg_left h4 hL.le
      _ = L * ‖s 0‖ * Real.exp (-(b - ℓ - ℓ * L) * t) := by ring
  exact Gvec_eq_zero_of_tendsto_atTop (Q := fun t => Eplus.toVec + W.symm (u t, s t))
    (p := Eplus.toVec) (T := 0)
    (fun t ht => hasDerivAt_of_coordinates hc (o.du t ht) (o.ds t ht))
    (fun t ht => hreg _ (o.mem t ht))
    (tendsto_of_coordinates hu hs)
    (show (State.ofVec Eplus.toVec).Regular from Eplus_regular)
    (show (State.ofVec Eplus.toVec).G = 0 from G_Eplus) cvec_Eplus_pos 0 le_rfl

end manifolds

/-! ## Two points of the collision manifold on a line -/

/-- **Two points of the collision manifold on a line.** If `G` vanishes at `y` and at
`y + τ e`, and the derivative of `G` in the direction `e` does not vanish between them, then
`τ = 0`. -/
theorem eq_of_Gvec_zero_on_line {y e : Fin 6 → ℝ} {τ : ℝ} (hy : Gvec y = 0)
    (hx' : Gvec (y + τ • e) = 0)
    (hreg : ∀ σ ∈ Icc (min 0 τ) (max 0 τ), (State.ofVec (y + σ • e)).Regular)
    (hmono : ∀ σ ∈ Icc (min 0 τ) (max 0 τ), fderiv ℝ Gvec (y + σ • e) e ≠ 0) : τ = 0 := by
  have hd : ∀ σ ∈ Icc (min 0 τ) (max 0 τ),
      HasDerivAt (fun σ : ℝ => Gvec (y + σ • e)) (fderiv ℝ Gvec (y + σ • e) e) σ := by
    intro σ hσ
    have h1 : HasFDerivAt Gvec (fderiv ℝ Gvec (y + σ • e)) (y + σ • e) :=
      ((contDiffAt_Gvec (hreg σ hσ)).differentiableAt (by norm_num)).hasFDerivAt
    have h3 : HasDerivAt (fun σ : ℝ => y + σ • e) e σ := by
      have h4 := ((hasDerivAt_id σ).smul_const e).const_add y
      simpa using h4
    have h2 : HasDerivAt (Gvec ∘ fun σ : ℝ => y + σ • e) (fderiv ℝ Gvec (y + σ • e) e) σ :=
      h1.comp_hasDerivAt σ h3
    exact h2
  by_contra hne
  have hlt : min 0 τ < max 0 τ := min_lt_max.mpr (Ne.symm hne)
  have h1 : Gvec (y + (0 : ℝ) • e) = 0 := by rw [zero_smul, add_zero]; exact hy
  have hends : (fun σ : ℝ => Gvec (y + σ • e)) (min 0 τ)
      = (fun σ : ℝ => Gvec (y + σ • e)) (max 0 τ) := by
    rcases le_total 0 τ with h | h
    · simp only [min_eq_left h, max_eq_right h, h1, hx']
    · simp only [min_eq_right h, max_eq_left h, h1, hx']
  obtain ⟨σ, hσ, hzero⟩ := exists_hasDerivAt_eq_zero hlt
    (fun σ hσ => (hd σ hσ).continuousAt.continuousWithinAt) hends
    (fun σ hσ => hd σ ⟨hσ.1.le, hσ.2.le⟩)
  exact hmono σ ⟨hσ.1.le, hσ.2.le⟩ hzero

/-! ## The end nodes -/

section nodes

variable {X₁ Y₁ X₂ Y₂ : Type*}
  [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
  [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
  [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [CompleteSpace Y₂]
  {W₁ : (Fin 6 → ℝ) ≃L[ℝ] X₁ × Y₁} {gu₁ : X₁ × Y₁ → X₁} {gs₁ : X₁ × Y₁ → Y₁}
  {A₁ : X₁ →L[ℝ] X₁} {D₁ : Y₁ →L[ℝ] Y₁} {a₁ b₁ ℓ₁ ρ₁ L₁ : ℝ} {u₁ : ℝ → X₁} {s₁ : ℝ → Y₁}
  {W₂ : (Fin 6 → ℝ) ≃L[ℝ] X₂ × Y₂} {gu₂ : X₂ × Y₂ → X₂} {gs₂ : X₂ × Y₂ → Y₂}
  {A₂ : X₂ →L[ℝ] X₂} {D₂ : Y₂ →L[ℝ] Y₂} {a₂ b₂ ℓ₂ ρ₂ L₂ : ℝ} {u₂ : ℝ → X₂} {s₂ : ℝ → Y₂}

/-- **The first node lies on the unstable manifold.** If the first node is on the collision
manifold and differs from a point of the local unstable manifold of the Lagrange point by a
multiple of a vector `e` along which `G` is strictly monotone, it is that point. In the code,
`e` is the stable direction whose graph equation is replaced by the energy relation. -/
theorem first_node_on_manifold (hc : Conjugate fieldVec Lminus.toVec W₁ gu₁ gs₁)
    (h : Perron.Hyp A₁ D₁ (fun z => gu₁ z - A₁ z.1) (fun z => gs₁ z - D₁ z.2) a₁ b₁ ℓ₁ ρ₁)
    (hL : 0 < L₁) (hLa : ℓ₁ < (b₁ - ℓ₁) * L₁) (hLb : ℓ₁ * L₁ < a₁ - ℓ₁)
    (o : Cone.BackwardOrbit gu₁ gs₁ (Metric.closedBall (0 : X₁ × Y₁) ρ₁) u₁ s₁ 0)
    (hbase : ‖u₁ 0‖ + ℓ₁ * ρ₁ / a₁ ≤ ρ₁)
    (hreg : ∀ z ∈ Metric.closedBall (0 : X₁ × Y₁) ρ₁,
      (State.ofVec (Lminus.toVec + W₁.symm z)).Regular)
    {x₀ e : Fin 6 → ℝ} {τ : ℝ} (hG : Gvec x₀ = 0)
    (hx : x₀ = Lminus.toVec + W₁.symm (u₁ 0, s₁ 0) + τ • e)
    (hregl : ∀ σ ∈ Icc (min 0 τ) (max 0 τ),
      (State.ofVec (Lminus.toVec + W₁.symm (u₁ 0, s₁ 0) + σ • e)).Regular)
    (hmono : ∀ σ ∈ Icc (min 0 τ) (max 0 τ),
      fderiv ℝ Gvec (Lminus.toVec + W₁.symm (u₁ 0, s₁ 0) + σ • e) e ≠ 0) :
    x₀ = Lminus.toVec + W₁.symm (u₁ 0, s₁ 0) := by
  have hτ : τ = 0 := eq_of_Gvec_zero_on_line
    (Gvec_eq_zero_of_backwardOrbit hc h hL hLa hLb o hbase hreg) (by rw [← hx]; exact hG)
    hregl hmono
  rw [hx, hτ, zero_smul, add_zero]

/-- **The last node lies on the stable manifold.** The same at the Euler ejection point. -/
theorem last_node_on_manifold (hc : Conjugate fieldVec Eplus.toVec W₂ gu₂ gs₂)
    (h : Perron.Hyp A₂ D₂ (fun z => gu₂ z - A₂ z.1) (fun z => gs₂ z - D₂ z.2) a₂ b₂ ℓ₂ ρ₂)
    (hL : 0 < L₂) (hLa : ℓ₂ < (a₂ - ℓ₂) * L₂) (hLb : ℓ₂ * L₂ < b₂ - ℓ₂)
    (o : Cone.ForwardOrbit gu₂ gs₂ (Metric.closedBall (0 : X₂ × Y₂) ρ₂) u₂ s₂ 0)
    (hbase : ‖s₂ 0‖ + ℓ₂ * ρ₂ / b₂ ≤ ρ₂)
    (hreg : ∀ z ∈ Metric.closedBall (0 : X₂ × Y₂) ρ₂,
      (State.ofVec (Eplus.toVec + W₂.symm z)).Regular)
    {xN e : Fin 6 → ℝ} {τ : ℝ} (hG : Gvec xN = 0)
    (hx : xN = Eplus.toVec + W₂.symm (u₂ 0, s₂ 0) + τ • e)
    (hregl : ∀ σ ∈ Icc (min 0 τ) (max 0 τ),
      (State.ofVec (Eplus.toVec + W₂.symm (u₂ 0, s₂ 0) + σ • e)).Regular)
    (hmono : ∀ σ ∈ Icc (min 0 τ) (max 0 τ),
      fderiv ℝ Gvec (Eplus.toVec + W₂.symm (u₂ 0, s₂ 0) + σ • e) e ≠ 0) :
    xN = Eplus.toVec + W₂.symm (u₂ 0, s₂ 0) := by
  have hτ : τ = 0 := eq_of_Gvec_zero_on_line
    (Gvec_eq_zero_of_forwardOrbit hc h hL hLa hLb o hbase hreg) (by rw [← hx]; exact hG)
    hregl hmono
  rw [hx, hτ, zero_smul, add_zero]

/-- **The system of the code implies the exact form of the certificate.** Hypotheses: every
node is on the collision manifold; every piece starts at its node and ends at a point that
agrees with the next node in all coordinates but one (`drop i`), along which `G` is strictly
monotone between the two points; the first node differs from a point of the unstable manifold of
the Lagrange point, and the last node from a point of the stable manifold of the Euler point,
by a multiple of a vector along which `G` is strictly monotone. Conclusion: the three hypotheses
`hseg`, `hx₀`, `hxN` of `admissible_of_certificate`. -/
theorem exact_form_of_code_form
    (hc₁ : Conjugate fieldVec Lminus.toVec W₁ gu₁ gs₁)
    (h₁ : Perron.Hyp A₁ D₁ (fun z => gu₁ z - A₁ z.1) (fun z => gs₁ z - D₁ z.2) a₁ b₁ ℓ₁ ρ₁)
    (hL₁ : 0 < L₁) (hL₁a : ℓ₁ < (b₁ - ℓ₁) * L₁) (hL₁b : ℓ₁ * L₁ < a₁ - ℓ₁)
    (hc₂ : Conjugate fieldVec Eplus.toVec W₂ gu₂ gs₂)
    (h₂ : Perron.Hyp A₂ D₂ (fun z => gu₂ z - A₂ z.1) (fun z => gs₂ z - D₂ z.2) a₂ b₂ ℓ₂ ρ₂)
    (hL₂ : 0 < L₂) (hL₂a : ℓ₂ < (a₂ - ℓ₂) * L₂) (hL₂b : ℓ₂ * L₂ < b₂ - ℓ₂)
    (x : ℕ → Fin 6 → ℝ) (d : ℕ → ℝ) (γ : ℕ → ℝ → Fin 6 → ℝ) (N : ℕ) (drop : ℕ → Fin 6)
    (hG : ∀ i ≤ N, Gvec (x i) = 0)
    (hseg : ∀ i < N, 0 ≤ d i ∧ Glue.SolOn fieldVec (γ i) (Icc 0 (d i)) ∧ γ i 0 = x i ∧
      (∀ j, j ≠ drop i → γ i (d i) j = x (i + 1) j) ∧
      (∀ τ ∈ Icc (min (γ i (d i) (drop i)) (x (i + 1) (drop i)))
          (max (γ i (d i) (drop i)) (x (i + 1) (drop i))),
        (State.ofVec (Function.update (γ i (d i)) (drop i) τ)).Regular ∧
        fderiv ℝ Gvec (Function.update (γ i (d i)) (drop i) τ) (Pi.single (drop i) 1) ≠ 0))
    (hregγ : ∀ i < N, ∀ t ∈ Icc 0 (d i), (State.ofVec (γ i t)).Regular)
    (o₁ : Cone.BackwardOrbit gu₁ gs₁ (Metric.closedBall (0 : X₁ × Y₁) ρ₁) u₁ s₁ 0)
    (hbase₁ : ‖u₁ 0‖ + ℓ₁ * ρ₁ / a₁ ≤ ρ₁)
    (hreg₁ : ∀ z ∈ Metric.closedBall (0 : X₁ × Y₁) ρ₁,
      (State.ofVec (Lminus.toVec + W₁.symm z)).Regular)
    {e₁ : Fin 6 → ℝ} {τ₁ : ℝ} (hx₀ : x 0 = Lminus.toVec + W₁.symm (u₁ 0, s₁ 0) + τ₁ • e₁)
    (hline₁ : ∀ σ ∈ Icc (min 0 τ₁) (max 0 τ₁),
      (State.ofVec (Lminus.toVec + W₁.symm (u₁ 0, s₁ 0) + σ • e₁)).Regular ∧
      fderiv ℝ Gvec (Lminus.toVec + W₁.symm (u₁ 0, s₁ 0) + σ • e₁) e₁ ≠ 0)
    (o₂ : Cone.ForwardOrbit gu₂ gs₂ (Metric.closedBall (0 : X₂ × Y₂) ρ₂) u₂ s₂ 0)
    (hbase₂ : ‖s₂ 0‖ + ℓ₂ * ρ₂ / b₂ ≤ ρ₂)
    (hreg₂ : ∀ z ∈ Metric.closedBall (0 : X₂ × Y₂) ρ₂,
      (State.ofVec (Eplus.toVec + W₂.symm z)).Regular)
    {e₂ : Fin 6 → ℝ} {τ₂ : ℝ} (hxN : x N = Eplus.toVec + W₂.symm (u₂ 0, s₂ 0) + τ₂ • e₂)
    (hline₂ : ∀ σ ∈ Icc (min 0 τ₂) (max 0 τ₂),
      (State.ofVec (Eplus.toVec + W₂.symm (u₂ 0, s₂ 0) + σ • e₂)).Regular ∧
      fderiv ℝ Gvec (Eplus.toVec + W₂.symm (u₂ 0, s₂ 0) + σ • e₂) e₂ ≠ 0) :
    (∀ i < N, 0 ≤ d i ∧ Glue.SolOn fieldVec (γ i) (Icc 0 (d i)) ∧ γ i 0 = x i ∧
      γ i (d i) = x (i + 1)) ∧
    x 0 = Lminus.toVec + W₁.symm (u₁ 0, s₁ 0) ∧
    x N = Eplus.toVec + W₂.symm (u₂ 0, s₂ 0) := by
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · obtain ⟨hd, hsol, h0, hagree, hl⟩ := hseg i hi
    refine ⟨hd, hsol, h0, ?_⟩
    exact piece_joins hd hsol (hregγ i hi) (by rw [h0]; exact hG i hi.le) hagree
      (hG (i + 1) (Nat.succ_le_of_lt hi)) (fun τ hτ => (hl τ hτ).1) (fun τ hτ => (hl τ hτ).2)
  · exact first_node_on_manifold hc₁ h₁ hL₁ hL₁a hL₁b o₁ hbase₁ hreg₁ (hG 0 (Nat.zero_le N)) hx₀
      (fun σ hσ => (hline₁ σ hσ).1) (fun σ hσ => (hline₁ σ hσ).2)
  · exact last_node_on_manifold hc₂ h₂ hL₂ hL₂a hL₂b o₂ hbase₂ hreg₂ (hG N le_rfl) hxN
      (fun σ hσ => (hline₂ σ hσ).1) (fun σ hσ => (hline₂ σ hσ).2)

end nodes

end CollinearScattering.Reduced
