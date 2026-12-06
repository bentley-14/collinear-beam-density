import CollinearScattering.ShadowingSymmetry

/-!
# Time reversal: direct connections

In forward time the shadowing statement is about *direct
connections*: orbits of the collision manifold from the Euler collision point to the Lagrange
ejection point, transversal and not in the strong unstable manifold of the Euler point. The
computer-assisted part and `DensityStatement.lean` work with the time-reversed orbits, from the
Lagrange collision point to the Euler ejection point. This file proves that the two pictures
carry the same set of rotations:

* reversing time and velocities turns an admissible connecting orbit with rotation `Δ` into an
  admissible direct connection with rotation `-Δ`, and conversely
  (`neg_mem_admissibleDirect`, `neg_mem_admissible_of_direct`);
* since the admissible rotations are symmetric, the two sets of rotations are equal
  (`admissibleDirectRotations_eq`).

"Not in the strong unstable manifold" is expressed as `SlowDeparture`: the orbit does not leave
the Euler collision point at the exponential rate `1`.
-/

namespace CollinearScattering.Reduced

noncomputable section

open Filter Topology Set

/-- The signs of the reversal of velocities on the six coordinates. -/
def revSign : Fin 6 → ℝ := ![1, 1, -1, -1, -1, -1]

lemma revSign_mul_self (i : Fin 6) : revSign i * revSign i = 1 := by
  fin_cases i <;> simp [revSign, vec6_five]

/-- The reversal of velocities as a linear map of `ℝ⁶`. -/
def revLin : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun w := fun i => revSign i * w i
  map_add' u w := by funext i; simp [mul_add]
  map_smul' c w := by funext i; simp; ring

lemma revLin_apply (w : Fin 6 → ℝ) (i : Fin 6) : revLin w i = revSign i * w i := rfl

lemma revLin_revLin (w : Fin 6 → ℝ) : revLin (revLin w) = w := by
  funext i
  rw [revLin_apply, revLin_apply, ← mul_assoc, revSign_mul_self, one_mul]

/-- The reversal of velocities as a continuous linear equivalence. -/
def revEquiv : (Fin 6 → ℝ) ≃L[ℝ] (Fin 6 → ℝ) :=
  (LinearEquiv.ofInvolutive revLin revLin_revLin).toContinuousLinearEquiv

lemma toVec_rev (s : State) : s.rev.toVec = revLin s.toVec := by
  funext i
  fin_cases i <;> simp [State.toVec, State.rev, revLin_apply, revSign, vec6_five]

lemma ofVec_revLin (w : Fin 6 → ℝ) : State.ofVec (revLin w) = (State.ofVec w).rev := by
  ext <;> simp [State.ofVec, State.rev, revLin_apply, revSign, vec6_five]

lemma State.rev_rev (s : State) : s.rev.rev = s := by
  ext <;> simp [State.rev]

/-- Under reversal of the velocities the field changes sign (vector form of `State.field_rev`). -/
lemma fieldVec_revLin (w : Fin 6 → ℝ) : fieldVec (revLin w) = -revLin (fieldVec w) := by
  unfold fieldVec
  rw [ofVec_revLin, State.field_rev]
  funext i
  fin_cases i <;> simp [State.toVec, revLin_apply, revSign, vec6_five]

/-- `x ↦ rev (-x)`. -/
def negRevEquiv : (Fin 6 → ℝ) ≃L[ℝ] (Fin 6 → ℝ) := (ContinuousLinearEquiv.neg ℝ).trans revEquiv

lemma negRevEquiv_apply (w : Fin 6 → ℝ) : negRevEquiv w = -revLin w := by
  show revLin (-w) = -revLin w
  rw [map_neg]

lemma fderiv_fieldVec_rev (p u : Fin 6 → ℝ) :
    fderiv ℝ fieldVec (revLin p) (revLin u) = -revLin (fderiv ℝ fieldVec p u) := by
  have h1 : (negRevEquiv ∘ (fieldVec ∘ revEquiv) : (Fin 6 → ℝ) → (Fin 6 → ℝ)) = fieldVec := by
    funext w
    show negRevEquiv (fieldVec (revLin w)) = fieldVec w
    rw [negRevEquiv_apply, fieldVec_revLin, map_neg, neg_neg, revLin_revLin]
  have key : fderiv ℝ fieldVec (revLin p)
      = (negRevEquiv : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)).comp
          ((fderiv ℝ fieldVec (revEquiv (revLin p))).comp
            (revEquiv : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ))) := by
    calc fderiv ℝ fieldVec (revLin p)
        = fderiv ℝ (negRevEquiv ∘ (fieldVec ∘ revEquiv)) (revLin p) := by rw [h1]
      _ = _ := by
        rw [ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv]
  rw [key]
  show negRevEquiv (fderiv ℝ fieldVec (revLin (revLin p)) (revLin (revLin u)))
    = -revLin (fderiv ℝ fieldVec p u)
  rw [revLin_revLin, revLin_revLin, negRevEquiv_apply]

/-- The time reversal of a variation is a variation along the reversed orbit. -/
lemma IsVariation.rev {q : ℝ → State} {w : ℝ → Fin 6 → ℝ} (h : IsVariation q w) :
    IsVariation (fun t => (q (-t)).rev) (fun t => revLin (w (-t))) := by
  intro t
  have h0 : HasDerivAt (fun t => w (-t)) (-(fderiv ℝ fieldVec (q (-t)).toVec (w (-t)))) t := by
    have := (h (-t)).scomp t (hasDerivAt_neg t)
    simpa [Function.comp_def] using this
  have h1 : HasDerivAt (fun t => revEquiv (w (-t)))
      (revEquiv (-(fderiv ℝ fieldVec (q (-t)).toVec (w (-t))))) t :=
    (revEquiv : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)).hasFDerivAt.comp_hasDerivAt t h0
  show HasDerivAt (fun t => revLin (w (-t)))
    (fderiv ℝ fieldVec (q (-t)).rev.toVec (revLin (w (-t)))) t
  rw [toVec_rev, fderiv_fieldVec_rev, ← map_neg]
  exact h1

lemma tendsto_revLin {w : ℝ → Fin 6 → ℝ} {l : Filter ℝ} (h : Tendsto w l (𝓝 0)) :
    Tendsto (fun t => revLin (w t)) l (𝓝 0) := by
  have h1 : Tendsto (fun t => revEquiv (w t)) l (𝓝 (revEquiv 0)) :=
    (revEquiv.continuous.tendsto 0).comp h
  rw [map_zero] at h1
  exact h1

lemma DecayingVariation.rev {q : ℝ → State} {w : ℝ → Fin 6 → ℝ} (h : DecayingVariation q w) :
    DecayingVariation (fun t => (q (-t)).rev) (fun t => revLin (w (-t))) :=
  ⟨h.1.rev, tendsto_revLin (h.2.2.comp tendsto_neg_atBot_atTop),
    tendsto_revLin (h.2.1.comp tendsto_neg_atTop_atBot)⟩

/-- Transversality is preserved by time reversal. -/
theorem Transversal.rev {q : ℝ → State} (h : Transversal q) :
    Transversal (fun t => (q (-t)).rev) := by
  obtain ⟨w₁, w₂, h1, h2, hspan⟩ := h
  refine ⟨fun t => revLin (w₁ (-t)), fun t => revLin (w₂ (-t)), h1.rev, h2.rev, ?_⟩
  intro w hw
  have hw' : DecayingVariation q (fun t => revLin (w (-t))) := by
    have h3 := hw.rev
    simp only [State.rev_rev, neg_neg] at h3
    exact h3
  obtain ⟨c₁, c₂, hc⟩ := hspan _ hw'
  refine ⟨c₁, c₂, fun t => ?_⟩
  have h4 := congrArg revLin (hc (-t))
  simp only [neg_neg] at h4
  rw [revLin_revLin] at h4
  rw [h4, map_add, map_smul, map_smul]

lemma norm_revLin (w : Fin 6 → ℝ) : ‖revLin w‖ = ‖w‖ := by
  have h : ∀ i, ‖revLin w i‖₊ = ‖w i‖₊ := by
    intro i
    rw [revLin_apply, nnnorm_mul]
    have h1 : ‖revSign i‖₊ = 1 := by fin_cases i <;> simp [revSign, vec6_five]
    rw [h1, one_mul]
  simp only [Pi.norm_def, h]

/-- The Euler collision point with body 2 in the middle: `ζ = 0`, `v = -√(5√2)`. -/
def Eminus : State := Eplus.rev

/-- The Lagrange ejection point with the shape `ζ = -i`: `v = √6`. -/
def Lplus : State := Lminus.rev

lemma TendstoState.rev {q : ℝ → State} {l : Filter ℝ} {s : State} (h : TendstoState q l s) :
    TendstoState (fun t => (q t).rev) l s.rev := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3.neg, h4.neg, h5.neg, h6.neg⟩

lemma TendstoState.comp {q : ℝ → State} {l l' : Filter ℝ} {s : State} {f : ℝ → ℝ}
    (h : TendstoState q l s) (hf : Tendsto f l' l) : TendstoState (fun t => q (f t)) l' s := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1.comp hf, h2.comp hf, h3.comp hf, h4.comp hf, h5.comp hf, h6.comp hf⟩

/-- A direct connection: an orbit from the Euler collision point to the Lagrange ejection point,
with the angle `ψ = arg Z1` along it and its total change `Δ`. -/
structure IsDirectConnection (q : ℝ → State) (ψ : ℝ → ℝ) (Δ : ℝ) : Prop where
  sol : IsSol q
  left : TendstoState q atBot Eminus
  right : TendstoState q atTop Lplus
  hψ : ∀ t, HasDerivAt ψ (q t).b t
  rot : ∃ ψm ψp : ℝ, Tendsto ψ atBot (𝓝 ψm) ∧ Tendsto ψ atTop (𝓝 ψp) ∧ Δ = ψp - ψm

/-- The orbit does not leave the Euler collision point at the exponential rate `1`: it is not in
the strong unstable manifold. -/
def SlowDeparture (q : ℝ → State) : Prop :=
  ¬ ∃ C : ℝ, ∀ t ≤ 0, ‖(q t).toVec - Eminus.toVec‖ ≤ C * Real.exp t

/-- The rotations of the admissible direct connections. -/
def AdmissibleDirectRotations : Set ℝ :=
  {Δ | ∃ q ψ, IsDirectConnection q ψ Δ ∧ Transversal q ∧ SlowDeparture q}

lemma hasDerivAt_comp_neg {ψ : ℝ → ℝ} {b : ℝ} {t : ℝ} (h : HasDerivAt ψ b (-t)) :
    HasDerivAt (fun t => ψ (-t)) (-b) t := by
  have := h.scomp t (hasDerivAt_neg t)
  simpa [Function.comp_def] using this

/-- The time reversal of a connecting orbit is a direct connection with the opposite rotation. -/
theorem IsConnecting.reverse {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (h : IsConnecting q ψ Δ) :
    IsDirectConnection (fun t => (q (-t)).rev) (fun t => ψ (-t)) (-Δ) := by
  obtain ⟨ψm, ψp, hm, hp, hΔ⟩ := h.rot
  refine ⟨h.sol.rev, (h.right.comp tendsto_neg_atBot_atTop).rev,
    (h.left.comp tendsto_neg_atTop_atBot).rev, fun t => hasDerivAt_comp_neg (h.hψ (-t)),
    ψp, ψm, hp.comp tendsto_neg_atBot_atTop, hm.comp tendsto_neg_atTop_atBot, by rw [hΔ]; ring⟩

/-- The time reversal of a direct connection is a connecting orbit with the opposite rotation. -/
theorem IsDirectConnection.reverse {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ}
    (h : IsDirectConnection q ψ Δ) :
    IsConnecting (fun t => (q (-t)).rev) (fun t => ψ (-t)) (-Δ) := by
  obtain ⟨ψm, ψp, hm, hp, hΔ⟩ := h.rot
  have hl : TendstoState (fun t => (q (-t)).rev) atBot Lminus := by
    have h1 := (h.right.comp tendsto_neg_atBot_atTop).rev
    rwa [Lplus, State.rev_rev] at h1
  have hr : TendstoState (fun t => (q (-t)).rev) atTop Eplus := by
    have h1 := (h.left.comp tendsto_neg_atTop_atBot).rev
    rwa [Eminus, State.rev_rev] at h1
  exact ⟨h.sol.rev, hl, hr, fun t => hasDerivAt_comp_neg (h.hψ (-t)),
    ψp, ψm, hp.comp tendsto_neg_atBot_atTop, hm.comp tendsto_neg_atTop_atBot, by rw [hΔ]; ring⟩

lemma rev_sub_eq (s e : State) : s.rev.toVec - e.rev.toVec = revLin (s.toVec - e.toVec) := by
  rw [map_sub, ← toVec_rev, ← toVec_rev]

theorem SlowApproach.reverse {q : ℝ → State} (h : SlowApproach q) :
    SlowDeparture (fun t => (q (-t)).rev) := by
  rintro ⟨C, hC⟩
  apply h
  refine ⟨C, fun t ht => ?_⟩
  have h1 : ‖(q (- -t)).rev.toVec - Eminus.toVec‖ ≤ C * Real.exp (-t) := hC (-t) (by linarith)
  rw [neg_neg, Eminus, rev_sub_eq, norm_revLin] at h1
  exact h1

theorem SlowDeparture.reverse {q : ℝ → State} (h : SlowDeparture q) :
    SlowApproach (fun t => (q (-t)).rev) := by
  rintro ⟨C, hC⟩
  apply h
  refine ⟨C, fun t ht => ?_⟩
  have h1 : ‖(q (- -t)).rev.toVec - Eplus.toVec‖ ≤ C * Real.exp (- -t) := hC (-t) (by linarith)
  have e : Eplus.toVec = Eminus.rev.toVec := by rw [Eminus, State.rev_rev]
  rw [neg_neg, e, rev_sub_eq, norm_revLin] at h1
  exact h1

/-- An admissible connecting orbit with rotation `Δ` gives an admissible direct connection with
rotation `-Δ`. -/
theorem neg_mem_admissibleDirect {Δ : ℝ} (h : Δ ∈ AdmissibleRotations) :
    -Δ ∈ AdmissibleDirectRotations := by
  obtain ⟨q, ψ, hq, ht, hs⟩ := h
  exact ⟨_, _, hq.reverse, ht.rev, hs.reverse⟩

/-- An admissible direct connection with rotation `Δ` gives an admissible connecting orbit with
rotation `-Δ`. -/
theorem neg_mem_admissible_of_direct {Δ : ℝ} (h : Δ ∈ AdmissibleDirectRotations) :
    -Δ ∈ AdmissibleRotations := by
  obtain ⟨q, ψ, hq, ht, hs⟩ := h
  exact ⟨_, _, hq.reverse, ht.rev, hs.reverse⟩

/-- **The two pictures carry the same rotations.** The rotations of the admissible direct
connections (from the Euler collision point to the Lagrange ejection point) are exactly the
rotations of the admissible connecting orbits (from the Lagrange collision point to the Euler
ejection point). -/
theorem admissibleDirectRotations_eq : AdmissibleDirectRotations = AdmissibleRotations := by
  ext Δ
  constructor
  · intro h
    have h1 := neg_mem_AdmissibleRotations (neg_mem_admissible_of_direct h)
    rwa [neg_neg] at h1
  · intro h
    have h1 := neg_mem_admissibleDirect (neg_mem_AdmissibleRotations h)
    rwa [neg_neg] at h1

end

end CollinearScattering.Reduced
