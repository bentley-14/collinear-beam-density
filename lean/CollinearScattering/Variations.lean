import CollinearScattering.DensityStatement

/-!
# The variational equation along a connecting orbit

The transversality condition of `DensityStatement.lean` is stated through the linearized
equation `w' = (fderiv fieldVec (q t)) w`. This file checks that the definition is not empty:

* the reduced field is differentiable at every state without collision of body 2 with body 1
  or 3 (`Reduced.differentiableAt_fieldVec`), so that `fderiv` is the true derivative there;
* along a solution, the velocity `t ↦ field (q t)` solves the linearized equation
  (`Reduced.IsSol.isVariation_field`);
* along a connecting orbit the velocity tends to zero at both ends, so it is one of the decaying
  variations counted by `Transversal` (`Reduced.IsConnecting.decayingVariation_field`).

Transversality therefore says: the decaying variations are the velocity and one more direction,
the direction of the one-parameter family of connecting orbits.
-/

namespace CollinearScattering.Reduced

noncomputable section

open Filter Topology Set

lemma State.ofVec_toVec (s : State) : State.ofVec s.toVec = s := rfl

lemma fieldVec_toVec (s : State) : fieldVec s.toVec = s.field.toVec := rfl

lemma Eplus_regular : Eplus.Regular := by
  refine ⟨?_, ?_⟩
  · rw [Eplus_P]; exact pow_pos b0_pos 2
  · rw [Eplus_M]; exact pow_pos b0_pos 2

/-- **The reduced field is differentiable away from collisions.** -/
theorem differentiableAt_fieldVec {w : Fin 6 → ℝ} (h : (State.ofVec w).Regular) :
    DifferentiableAt ℝ fieldVec w := by
  obtain ⟨hP, hM⟩ := h
  have hN0 : (State.ofVec w).N ≠ 0 := (State.N_pos _).ne'
  have dx : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).x) w :=
    differentiableAt_apply 0 w
  have dy : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).y) w :=
    differentiableAt_apply 1 w
  have da : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).a) w :=
    differentiableAt_apply 2 w
  have db : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).b) w :=
    differentiableAt_apply 3 w
  have dc : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).c) w :=
    differentiableAt_apply 4 w
  have dd : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).d) w :=
    differentiableAt_apply 5 w
  have dN : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).N) w :=
    ((differentiableAt_const (1 : ℝ)).add (dx.pow 2)).add (dy.pow 2)
  have dP : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).P) w :=
    (((dx.const_mul a0).add_const b0).pow 2).add ((dy.const_mul a0).pow 2)
  have dM : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).M) w :=
    (((dx.const_mul a0).sub_const b0).pow 2).add ((dy.const_mul a0).pow 2)
  have drN : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).rN) w := dN.sqrt hN0
  have diP : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).iP) w :=
    (dP.sqrt hP.ne').inv (Real.sqrt_pos.mpr hP).ne'
  have diM : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).iM) w :=
    (dM.sqrt hM.ne').inv (Real.sqrt_pos.mpr hM).ne'
  have dv : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).v) w := by
    have h1 := ((da.add (dx.mul dc)).add (dy.mul dd)).mul (dN.inv hN0)
    simp only [State.v, div_eq_mul_inv]
    exact h1
  have dF1r : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).F1r) w :=
    (differentiableAt_const (-b0)).sub
      (((((dx.const_mul a0).add_const b0).mul (diP.pow 3)).sub
        (((dx.const_mul a0).sub_const b0).mul (diM.pow 3))).const_mul b0)
  have dF1i : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).F1i) w :=
    ((((dy.const_mul a0).mul (diP.pow 3)).sub ((dy.const_mul a0).mul (diM.pow 3))).const_mul (-b0))
  have dF2r : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).F2r) w :=
    (((((dx.const_mul a0).add_const b0).mul (diP.pow 3)).add
      (((dx.const_mul a0).sub_const b0).mul (diM.pow 3))).const_mul (-a0))
  have dF2i : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).F2i) w :=
    ((((dy.const_mul a0).mul (diP.pow 3)).add ((dy.const_mul a0).mul (diM.pow 3))).const_mul (-a0))
  have dfx : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).field.x) w :=
    dc.sub ((dx.mul da).sub (dy.mul db))
  have dfy : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).field.y) w :=
    dd.sub ((dx.mul db).add (dy.mul da))
  have dfa : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).field.a) w :=
    ((((dN.mul drN).mul dF1r).add ((dv.const_mul (3 / 2)).mul da)).sub ((da.pow 2).sub (db.pow 2)))
  have dfb : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).field.b) w :=
    ((((dN.mul drN).mul dF1i).add ((dv.const_mul (3 / 2)).mul db)).sub ((da.const_mul 2).mul db))
  have dfc : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).field.c) w :=
    ((((dN.mul drN).mul dF2r).add ((dv.const_mul (3 / 2)).mul dc)).sub
      ((dc.mul da).sub (dd.mul db)))
  have dfd : DifferentiableAt ℝ (fun u : Fin 6 → ℝ => (State.ofVec u).field.d) w :=
    ((((dN.mul drN).mul dF2i).add ((dv.const_mul (3 / 2)).mul dd)).sub
      ((dc.mul db).add (dd.mul da)))
  rw [differentiableAt_pi]
  intro i
  fin_cases i
  · exact dfx
  · exact dfy
  · exact dfa
  · exact dfb
  · exact dfc
  · exact dfd

/-- The curve of a solution, as a curve in `ℝ⁶`, has the field as its derivative. -/
lemma IsSol.hasDerivAt_toVec {q : ℝ → State} (h : IsSol q) (t : ℝ) :
    HasDerivAt (fun t => (q t).toVec) (fieldVec (q t).toVec) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact h.hx t
  · exact h.hy t
  · exact h.ha t
  · exact h.hb t
  · exact h.hc t
  · exact h.hd t

/-- **The velocity solves the variational equation.** -/
theorem IsSol.isVariation_field {q : ℝ → State} (h : IsSol q) :
    IsVariation q (fun t => (q t).field.toVec) := by
  intro t
  have hd : HasFDerivAt fieldVec (fderiv ℝ fieldVec (q t).toVec) (q t).toVec :=
    (differentiableAt_fieldVec (w := (q t).toVec) (h.reg t)).hasFDerivAt
  exact hd.comp_hasDerivAt t (h.hasDerivAt_toVec t)

/-- Convergence of states, in vector form. -/
lemma TendstoState.tendsto_toVec {q : ℝ → State} {l : Filter ℝ} {s : State}
    (h : TendstoState q l s) : Tendsto (fun t => (q t).toVec) l (𝓝 s.toVec) := by
  rw [tendsto_pi_nhds]
  intro i
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  fin_cases i
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

/-- **The velocity of a connecting orbit is a decaying variation.** -/
theorem IsConnecting.decayingVariation_field {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ}
    (h : IsConnecting q ψ Δ) : DecayingVariation q (fun t => (q t).field.toVec) := by
  refine ⟨h.sol.isVariation_field, ?_, ?_⟩
  · have hc : ContinuousAt fieldVec Lminus.toVec :=
      (differentiableAt_fieldVec (w := Lminus.toVec) Lminus_regular).continuousAt
    have h1 : Tendsto (fun t => fieldVec (q t).toVec) atBot (𝓝 (fieldVec Lminus.toVec)) :=
      hc.tendsto.comp h.left.tendsto_toVec
    have h0 : fieldVec Lminus.toVec = 0 := by
      rw [fieldVec_toVec, field_Lminus]
      funext i
      fin_cases i <;> rfl
    rw [h0] at h1
    exact h1
  · have hc : ContinuousAt fieldVec Eplus.toVec :=
      (differentiableAt_fieldVec (w := Eplus.toVec) Eplus_regular).continuousAt
    have h1 : Tendsto (fun t => fieldVec (q t).toVec) atTop (𝓝 (fieldVec Eplus.toVec)) :=
      hc.tendsto.comp h.right.tendsto_toVec
    have h0 : fieldVec Eplus.toVec = 0 := by
      rw [fieldVec_toVec, field_Eplus]
      funext i
      fin_cases i <;> rfl
    rw [h0] at h1
    exact h1

end

end CollinearScattering.Reduced
