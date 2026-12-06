import CollinearScattering.DensityStatement

/-!
# The mirror half of the shadowing statement, and what a partial set of rotations gives

`DensityStatement.lean` states input III (`Shadowing`) for an admissible connecting orbit and for
its mirror image. This file proves that the mirror image of an admissible connecting orbit is
again admissible, with the opposite rotation (`Reduced.neg_mem_AdmissibleRotations`). The proof
transports the three conditions through the linear symmetry of the reduced equations:

* connecting orbits go to connecting orbits (`Reduced.IsConnecting.sym`);
* solutions of the variational equation go to solutions of the variational equation of the mirror
  orbit (`Reduced.IsVariation.sym`), so transversality is preserved (`Reduced.Transversal.sym`);
* the distance to the Euler ejection point is preserved, so the slow approach is preserved
  (`Reduced.SlowApproach.sym`).

Consequently input III is equivalent to its one-sided form `ShadowingOneSided`
(`shadowing_iff_oneSided`), and density follows from the one-sided form
(`density_of_three_inputs_oneSided`).

`rotated_leaf_of_rotations` records what the argument gives when the certified rotations do not
cover the circle: for every `Δ` in the closure of the admissible rotations, the ejection leaf
rotated by `θ₀ + Δ` and by `θ₀ - Δ` lies in the closure of the scattering image.
-/

namespace CollinearScattering

open Filter Topology Set

namespace Reduced

noncomputable section

/-- The signs of the mirror symmetry on the six coordinates `(x, y, a, b, c, d)`. -/
def symSign : Fin 6 → ℝ := ![-1, 1, 1, -1, -1, 1]

/-- The last entry of a vector of length six (the simp set stops at index four). -/
lemma vec6_five (a b c d e f : ℝ) : (![a, b, c, d, e, f] : Fin 6 → ℝ) 5 = f := rfl

lemma symSign_mul_self (i : Fin 6) : symSign i * symSign i = 1 := by
  fin_cases i <;> simp [symSign, vec6_five]

/-- The mirror symmetry as a linear map of `ℝ⁶`. -/
def symLin : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun w := fun i => symSign i * w i
  map_add' u w := by funext i; simp [mul_add]
  map_smul' c w := by funext i; simp; ring

lemma symLin_apply (w : Fin 6 → ℝ) (i : Fin 6) : symLin w i = symSign i * w i := rfl

lemma symLin_symLin (w : Fin 6 → ℝ) : symLin (symLin w) = w := by
  funext i
  rw [symLin_apply, symLin_apply, ← mul_assoc, symSign_mul_self, one_mul]

lemma symLin_involutive : Function.Involutive symLin := symLin_symLin

/-- The mirror symmetry as a continuous linear equivalence. -/
def symEquiv : (Fin 6 → ℝ) ≃L[ℝ] (Fin 6 → ℝ) :=
  (LinearEquiv.ofInvolutive symLin symLin_involutive).toContinuousLinearEquiv

lemma symEquiv_apply (w : Fin 6 → ℝ) : symEquiv w = symLin w := rfl

lemma toVec_sym (s : State) : s.sym.toVec = symLin s.toVec := by
  funext i
  fin_cases i <;> simp [State.toVec, State.sym, symLin_apply, symSign, vec6_five]

lemma ofVec_symLin (w : Fin 6 → ℝ) : State.ofVec (symLin w) = (State.ofVec w).sym := by
  ext <;> simp [State.ofVec, State.sym, symLin_apply, symSign, vec6_five]

lemma State.sym_sym (s : State) : s.sym.sym = s := by
  ext <;> simp [State.sym]

/-- The field commutes with the mirror symmetry (vector form of `State.field_sym`). -/
lemma fieldVec_symLin (w : Fin 6 → ℝ) : fieldVec (symLin w) = symLin (fieldVec w) := by
  unfold fieldVec
  rw [ofVec_symLin, State.field_sym, toVec_sym]

/-- The derivative of the field commutes with the mirror symmetry. No differentiability is
assumed: the symmetry is a linear equivalence. -/
lemma fderiv_fieldVec_sym (p u : Fin 6 → ℝ) :
    fderiv ℝ fieldVec (symLin p) (symLin u) = symLin (fderiv ℝ fieldVec p u) := by
  have h1 : (symEquiv ∘ (fieldVec ∘ symEquiv) : (Fin 6 → ℝ) → (Fin 6 → ℝ)) = fieldVec := by
    funext w
    show symLin (fieldVec (symLin w)) = fieldVec w
    rw [fieldVec_symLin, symLin_symLin]
  have key : fderiv ℝ fieldVec (symLin p)
      = (symEquiv : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)).comp
          ((fderiv ℝ fieldVec (symEquiv (symLin p))).comp
            (symEquiv : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ))) := by
    calc fderiv ℝ fieldVec (symLin p)
        = fderiv ℝ (symEquiv ∘ (fieldVec ∘ symEquiv)) (symLin p) := by rw [h1]
      _ = _ := by
        rw [ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv]
  rw [key]
  show symLin (fderiv ℝ fieldVec (symLin (symLin p)) (symLin (symLin u)))
    = symLin (fderiv ℝ fieldVec p u)
  rw [symLin_symLin, symLin_symLin]

/-- The mirror image of a variation is a variation along the mirror orbit. -/
lemma IsVariation.sym {q : ℝ → State} {w : ℝ → Fin 6 → ℝ} (h : IsVariation q w) :
    IsVariation (fun t => (q t).sym) (fun t => symLin (w t)) := by
  intro t
  have h1 : HasDerivAt (fun t => symEquiv (w t))
      (symEquiv (fderiv ℝ fieldVec (q t).toVec (w t))) t :=
    (symEquiv : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)).hasFDerivAt.comp_hasDerivAt t (h t)
  show HasDerivAt (fun t => symLin (w t))
    (fderiv ℝ fieldVec (q t).sym.toVec (symLin (w t))) t
  rw [toVec_sym, fderiv_fieldVec_sym]
  exact h1

lemma tendsto_symLin {w : ℝ → Fin 6 → ℝ} {l : Filter ℝ} (h : Tendsto w l (𝓝 0)) :
    Tendsto (fun t => symLin (w t)) l (𝓝 0) := by
  have h1 : Tendsto (fun t => symEquiv (w t)) l (𝓝 (symEquiv 0)) :=
    (symEquiv.continuous.tendsto 0).comp h
  rw [map_zero] at h1
  exact h1

lemma DecayingVariation.sym {q : ℝ → State} {w : ℝ → Fin 6 → ℝ} (h : DecayingVariation q w) :
    DecayingVariation (fun t => (q t).sym) (fun t => symLin (w t)) :=
  ⟨h.1.sym, tendsto_symLin h.2.1, tendsto_symLin h.2.2⟩

/-- Transversality is preserved by the mirror symmetry. -/
theorem Transversal.sym {q : ℝ → State} (h : Transversal q) :
    Transversal (fun t => (q t).sym) := by
  obtain ⟨w₁, w₂, h1, h2, hspan⟩ := h
  refine ⟨fun t => symLin (w₁ t), fun t => symLin (w₂ t), h1.sym, h2.sym, ?_⟩
  intro w hw
  have hw' : DecayingVariation q (fun t => symLin (w t)) := by
    have h3 := hw.sym
    simp only [State.sym_sym] at h3
    exact h3
  obtain ⟨c₁, c₂, hc⟩ := hspan _ hw'
  refine ⟨c₁, c₂, fun t => ?_⟩
  have h4 := congrArg symLin (hc t)
  rw [symLin_symLin] at h4
  rw [h4, map_add, map_smul, map_smul]

/-- The mirror symmetry preserves the norm of `ℝ⁶`. -/
lemma norm_symLin (w : Fin 6 → ℝ) : ‖symLin w‖ = ‖w‖ := by
  have h : ∀ i, ‖symLin w i‖₊ = ‖w i‖₊ := by
    intro i
    rw [symLin_apply, nnnorm_mul]
    have h1 : ‖symSign i‖₊ = 1 := by fin_cases i <;> simp [symSign, vec6_five]
    rw [h1, one_mul]
  simp only [Pi.norm_def, h]

/-- The slow approach to the Euler ejection point is preserved by the mirror symmetry. -/
theorem SlowApproach.sym {q : ℝ → State} (h : SlowApproach q) :
    SlowApproach (fun t => (q t).sym) := by
  rintro ⟨C, hC⟩
  apply h
  refine ⟨C, fun t ht => ?_⟩
  have h1 : ‖(q t).sym.toVec - Eplus.toVec‖ ≤ C * Real.exp (-t) := hC t ht
  have h2 : (q t).sym.toVec - Eplus.toVec = symLin ((q t).toVec - Eplus.toVec) := by
    rw [map_sub, ← toVec_sym, ← toVec_sym, Eplus_sym]
  rw [h2, norm_symLin] at h1
  exact h1

/-- The mirror image of a connecting orbit is a connecting orbit with the opposite rotation. -/
theorem IsConnecting.sym {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (hq : IsConnecting q ψ Δ) :
    IsConnecting (fun t => (q t).sym) (fun t => -ψ t) (-Δ) := by
  obtain ⟨ψm, ψp, hm, hp, hΔ⟩ := hq.rot
  refine ⟨hq.sol.sym, ?_, ?_, fun t => (hq.hψ t).neg, -ψm, -ψp, hm.neg, hp.neg, by rw [hΔ]; ring⟩
  · have := hq.left.sym; rwa [Lminus_sym] at this
  · have := hq.right.sym; rwa [Eplus_sym] at this

/-- **The admissible rotations are symmetric.** The mirror image of an admissible connecting
orbit is admissible, with the opposite rotation. -/
theorem neg_mem_AdmissibleRotations {Δ : ℝ} (h : Δ ∈ AdmissibleRotations) :
    -Δ ∈ AdmissibleRotations := by
  obtain ⟨q, ψ, hq, ht, hs⟩ := h
  exact ⟨fun t => (q t).sym, fun t => -ψ t, hq.sym, ht.sym, hs.sym⟩

end

end Reduced

/-- **Input III, one-sided form.** There is an angle `θ₀` such that for every admissible
connecting orbit with rotation `Δ` the ejection leaf rotated by `θ₀ + Δ` lies in the closure of
the scattering image of `a`. -/
def ShadowingOneSided (G : ℝ) (m : Fin 3 → ℝ) (a : Fin 3 → Pt) : Prop :=
  ∃ θ₀ : ℝ, ∀ Δ ∈ Reduced.AdmissibleRotations, ∀ c ∈ EjectionLeaf G m a,
    (fun i => rot (θ₀ + Δ) (c i)) ∈ closure {b | Scatters G m a b}

/-- The two-sided form of input III is equivalent to the one-sided form: the half about the
mirror image of the orbit is a consequence of the symmetry of the admissible rotations. -/
theorem shadowing_iff_oneSided {G : ℝ} {m : Fin 3 → ℝ} {a : Fin 3 → Pt} :
    Shadowing G m a ↔ ShadowingOneSided G m a := by
  constructor
  · rintro ⟨θ₀, hθ⟩
    exact ⟨θ₀, fun Δ hΔ c hc => (hθ Δ hΔ c hc).1⟩
  · rintro ⟨θ₀, hθ⟩
    refine ⟨θ₀, fun Δ hΔ c hc => ⟨hθ Δ hΔ c hc, ?_⟩⟩
    have h1 := hθ (-Δ) (Reduced.neg_mem_AdmissibleRotations hΔ) c hc
    rwa [← sub_eq_add_neg] at h1

/-- **Density from the three inputs, with input III in its one-sided form.** -/
theorem density_of_three_inputs_oneSided {G : ℝ} {m : Fin 3 → ℝ} {a : Fin 3 → Pt}
    (hm : ∀ l, 0 < m l) {e : Pt} {v : Fin 3 → ℝ} (ha : ∀ i, a i = v i • e)
    (hII : EjectionCoverage G m a e) (hIII : ShadowingOneSided G m a) (hIV : RotationCoverage) :
    EnergySphere m a ⊆ closure {b | Scatters G m a b} :=
  density_of_three_inputs hm ha hII (shadowing_iff_oneSided.mpr hIII) hIV

/-- **What a partial set of rotations gives.** Under input III (one-sided form), for every `Δ` in
the closure of the admissible rotations the ejection leaf rotated by `θ₀ + Δ` and by `θ₀ - Δ`
lies in the closure of the scattering image. No coverage of the circle is assumed. -/
theorem rotated_leaf_of_rotations {G : ℝ} {m : Fin 3 → ℝ} {a : Fin 3 → Pt}
    (hIII : ShadowingOneSided G m a) :
    ∃ θ₀ : ℝ, ∀ Δ ∈ closure Reduced.AdmissibleRotations, ∀ c ∈ EjectionLeaf G m a,
      (fun i => rot (θ₀ + Δ) (c i)) ∈ closure {b | Scatters G m a b} ∧
      (fun i => rot (θ₀ - Δ) (c i)) ∈ closure {b | Scatters G m a b} := by
  obtain ⟨θ₀, hθ⟩ := shadowing_iff_oneSided.mpr hIII
  refine ⟨θ₀, fun Δ hΔ c hc => ?_⟩
  -- the leaf rotated by θ₀, on which rotations by Δ and by -Δ act
  set leaf' : Set (Fin 3 → Pt) := {c' | ∃ c ∈ EjectionLeaf G m a, c' = fun i => rot θ₀ (c i)}
  have hplus : ∀ ψ ∈ Reduced.AdmissibleRotations, ∀ c' ∈ leaf',
      (fun i => rot ψ (c' i)) ∈ closure {b | Scatters G m a b} := by
    rintro ψ hψ c' ⟨c, hc, rfl⟩
    have h2 : (fun i => rot ψ (rot θ₀ (c i))) = fun i => rot (θ₀ + ψ) (c i) := by
      funext i; rw [rot_rot, add_comm]
    rw [h2]; exact (hθ ψ hψ c hc).1
  have hminus : ∀ ψ ∈ (fun t : ℝ => -t) '' Reduced.AdmissibleRotations, ∀ c' ∈ leaf',
      (fun i => rot ψ (c' i)) ∈ closure {b | Scatters G m a b} := by
    rintro _ ⟨ψ, hψ, rfl⟩ c' ⟨c, hc, rfl⟩
    have h2 : (fun i => rot (-ψ) (rot θ₀ (c i))) = fun i => rot (θ₀ - ψ) (c i) := by
      funext i; rw [rot_rot, add_comm, sub_eq_add_neg]
    rw [h2]; exact (hθ ψ hψ c hc).2
  have hneg : -Δ ∈ closure ((fun t : ℝ => -t) '' Reduced.AdmissibleRotations) :=
    image_closure_subset_closure_image (f := fun t : ℝ => -t) continuous_neg ⟨Δ, hΔ, rfl⟩
  have hc' : (fun i => rot θ₀ (c i)) ∈ leaf' := ⟨c, hc, rfl⟩
  have r1 := shadow_of_dense hplus Δ hΔ _ hc'
  have r2 := shadow_of_dense hminus (-Δ) hneg _ hc'
  have e1 : (fun i => rot Δ (rot θ₀ (c i))) = fun i => rot (θ₀ + Δ) (c i) := by
    funext i; rw [rot_rot, add_comm]
  have e2 : (fun i => rot (-Δ) (rot θ₀ (c i))) = fun i => rot (θ₀ - Δ) (c i) := by
    funext i; rw [rot_rot, add_comm, sub_eq_add_neg]
  rw [e1] at r1
  rw [e2] at r2
  exact ⟨r1, r2⟩

end CollinearScattering
