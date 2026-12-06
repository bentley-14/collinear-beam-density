/-
The space-time rescaling. A solution for coupling `lam * G` gives a solution
for coupling `G` with the same asymptotic velocities, via `Q(t) = lam⁻¹ q(lam t)`.
-/
import CollinearScattering.Statement

open Filter Topology

namespace CollinearScattering

variable {n : ℕ}

/-- Homogeneity of degree `-2` of the Newtonian acceleration. -/
theorem accel_smul (G : ℝ) (m : Fin n → ℝ) (q : Fin n → Pt) (i : Fin n) {c : ℝ} (hc : 0 < c) :
    accel G m (fun j => c • q j) i = (c ^ 2)⁻¹ • accel G m q i := by
  unfold accel
  beta_reduce
  rw [smul_comm ((c ^ 2)⁻¹) G]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with h
  · simp
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul, smul_smul]
    congr 1
    have hc' : c ≠ 0 := hc.ne'
    by_cases hz : ‖q j - q i‖ = 0
    · simp [hz]
    · field_simp

theorem IsSolution.rescale {G lam : ℝ} {m : Fin n → ℝ} {q p : ℝ → Fin n → Pt}
    (hl : 0 < lam) (h : IsSolution (lam * G) m q p) :
    IsSolution G m (fun t i => lam⁻¹ • q (lam * t) i) (fun t i => p (lam * t) i) := by
  have hl' : lam ≠ 0 := hl.ne'
  have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ => lam * s) lam t := by
    intro t
    simpa using (hasDerivAt_id t).const_mul lam
  refine ⟨?_, ?_, ?_⟩
  · intro t i j hij heq
    apply h.collisionFree (lam * t) i j hij
    have := congrArg (fun z => lam • z) heq
    simpa [smul_smul, hl'] using this
  · intro t i
    have h1 := (h.velocity (lam * t) i).scomp t (hlin t)
    have h2 := h1.const_smul lam⁻¹
    convert h2 using 1
    all_goals try rfl
    rw [smul_smul, inv_mul_cancel₀ hl', one_smul]
  · intro t i
    have h1 := (h.newton (lam * t) i).scomp t (hlin t)
    convert h1 using 1
    all_goals try rfl
    have hq : (fun j => lam⁻¹ • q (lam * t) j) = fun j => lam⁻¹ • (q (lam * t)) j := rfl
    rw [accel_smul G m (q (lam * t)) i (inv_pos.mpr hl)]
    unfold accel
    rw [smul_smul, smul_smul]
    congr 1
    field_simp

/-- Scattering at coupling `lam * G` implies scattering at coupling `G`, same endpoints. -/
theorem Scatters.rescale {G lam : ℝ} {m : Fin n → ℝ} {a b : Fin n → Pt}
    (hl : 0 < lam) (h : Scatters (lam * G) m a b) : Scatters G m a b := by
  obtain ⟨q, p, hsol, hpast, hfut⟩ := h
  refine ⟨_, _, hsol.rescale hl, ?_, ?_⟩
  · intro i
    exact (hpast i).comp (tendsto_id.const_mul_atBot hl)
  · intro i
    exact (hfut i).comp (tendsto_id.const_mul_atTop hl)

end CollinearScattering
