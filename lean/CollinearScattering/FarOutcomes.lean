/-
The results on far-away outcomes, stated with the definitions of `Statement.lean` (`Scatters`,
`Collinear`), the elementary map `pairTurn` of `TwoPassage.lean`, and Mathlib.

* `far_outcomes`: three bodies in the plane, positive masses, collinear pairwise distinct
  incoming velocities `a`. Turn the relative velocity of a pair `(i, j)` by any angle, then the
  relative velocity of the pair `(j, k)` by any angle, each time keeping the velocity of the
  centre of mass of the pair. The result is a limit of outcomes of real scattering solutions
  whose incoming velocities are exactly `a`.
* `triangle_equal_masses`: for equal masses and a centred beam, every centred triple of
  outgoing velocities with the kinetic energy of `a` is, after a rotation of the plane, such a
  limit.

Both conclusions are about the closure of the set of outcomes. Neither says that the outcome
itself is attained.
-/
import CollinearScattering.TwoPassageProof

open Filter Topology Set

namespace CollinearScattering

/-- Rotation of the plane by the angle `ψ`, as a linear isometry. -/
noncomputable def rotIso (ψ : ℝ) : Pt →ₗᵢ[ℝ] Pt :=
  { toLinearMap :=
      { toFun := rot ψ
        map_add' := rot_add ψ
        map_smul' := fun a z => by simpa using rot_smul ψ a z }
    norm_map' := norm_rot ψ }

theorem rotIso_apply (ψ : ℝ) (z : Pt) : rotIso ψ z = rot ψ z := rfl

/-- A collinear family is a beam along a unit vector. -/
theorem collinear_beam {a : Fin 3 → Pt} (h : Collinear a) :
    ∃ (e : Pt) (v : Fin 3 → ℝ), ‖e‖ = 1 ∧ Function.Injective v ∧ a = beam e v := by
  obtain ⟨e, v, he, hv, hav⟩ := h
  have hen : 0 < ‖e‖ := norm_pos_iff.mpr he
  refine ⟨‖e‖⁻¹ • e, fun i => ‖e‖ * v i, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hen.ne']
  · intro i j hij
    exact hv (mul_left_cancel₀ hen.ne' hij)
  · funext i
    show a i = (‖e‖ * v i) • ‖e‖⁻¹ • e
    rw [hav i, smul_smul, mul_assoc, mul_comm (v i), ← mul_assoc, mul_inv_cancel₀ hen.ne',
      one_mul]

/-- **Far-away outcomes.** -/
theorem far_outcomes {G : ℝ} {m : Fin 3 → ℝ} {a : Fin 3 → Pt} (hG : 0 < G)
    (hm : ∀ l, 0 < m l) (hcol : Collinear a) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (θ φ : ℝ) :
    pairTurn m j k φ (pairTurn m i j θ a) ∈ closure {b | Scatters G m a b} := by
  obtain ⟨e, v, he, hv, rfl⟩ := collinear_beam hcol
  exact twoPassageClosure hG hm he hv i j k hij hjk hik θ φ

/-- **Equal-mass triangle theorem.** -/
theorem triangle_equal_masses {G μ : ℝ} (hG : 0 < G) (hμ : 0 < μ) {a : Fin 3 → Pt}
    (hcen : ∑ l, a l = 0) (hcol : Collinear a) {c : Fin 3 → Pt} (hc0 : ∑ l, c l = 0)
    (hcE : ∑ l, ‖c l‖ ^ 2 = ∑ l, ‖a l‖ ^ 2) :
    ∃ R : Pt →ₗᵢ[ℝ] Pt, (fun l => R (c l)) ∈ closure {b | Scatters G (fun _ => μ) a b} := by
  obtain ⟨e, v, he, hv, rfl⟩ := collinear_beam hcol
  have he0 : e ≠ 0 := by
    intro h; rw [h, norm_zero] at he; exact zero_ne_one he
  have hv0 : ∑ l, v l = 0 := by
    have h1 : (∑ l, v l) • e = 0 := by
      rw [Finset.sum_smul]; exact hcen
    rcases smul_eq_zero.mp h1 with h | h
    · exact h
    · exact absurd h he0
  have hE : ∑ l, ‖c l‖ ^ 2 = ∑ l, v l ^ 2 := by
    rw [hcE]
    refine Finset.sum_congr rfl fun l _ => ?_
    show ‖v l • e‖ ^ 2 = v l ^ 2
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  obtain ⟨ψ, hψ⟩ := equal_mass_triangle hG hμ he hv0 hv hc0 hE
  exact ⟨rotIso ψ, hψ⟩

end CollinearScattering
