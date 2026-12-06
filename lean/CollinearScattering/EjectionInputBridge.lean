import CollinearScattering.InputReductions
import CollinearScattering.Rescale

/-! # Reduction of the ejection input to one coupling and one energy level

A positive dilation of space and time preserves the individual labelled limiting
shape of an ejection. For equal masses the physical parameters enter only as
the product of the gravitational constant and the common mass.
-/

namespace CollinearScattering

open Filter Topology Set

noncomputable section

theorem configSize_pos_smul (q : Fin 3 → Pt) {s : ℝ} (hs : 0 < s) :
    configSize (fun i => s • q i) = s * configSize q := by
  unfold configSize
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]

/-- Positive changes of length and time carry exact ejections to exact
ejections, including their limiting orientation at collision. -/
theorem IsEjection.similarity {G : ℝ} {m : Fin 3 → ℝ} {q p : ℝ → Fin 3 → Pt}
    {L b : Fin 3 → Pt} (h : IsEjection G m q p L b) {s u : ℝ}
    (hs : 0 < s) (hu : 0 < u) :
    IsEjection (s^3 * u^2 * G) m (fun t i => s • q (u*t) i)
      (fun t i => (s*u) • p (u*t) i) L (fun i => (s*u) • b i) := by
  have hlin (t : ℝ) : HasDerivAt (fun t : ℝ => u*t) u t := by
    simpa using (hasDerivAt_id t).const_mul u
  have hright : Tendsto (fun t : ℝ => u*t) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa using TendstoNhdsWithinIoi.const_mul hu (tendsto_id (x := 𝓝[>] (0:ℝ)))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht i j hij hEq
    apply h.collisionFree (u*t) (mul_pos hu ht) i j hij
    simpa [smul_smul, hs.ne'] using congrArg (fun x : Pt => s⁻¹ • x) hEq
  · intro t ht i
    have hh := ((h.velocity (u*t) (mul_pos hu ht) i).scomp t (hlin t)).const_smul s
    exact hh.congr_deriv (by simp [smul_smul])
  · intro t ht i
    have hh := ((h.newton (u*t) (mul_pos hu ht) i).scomp t (hlin t)).const_smul (s*u)
    have heq : accel (s^3*u^2*G) m (fun j => s • q (u*t) j) i =
        (s*u) • u • accel G m (q (u*t)) i := by
      rw [accel_smul _ _ _ _ hs]
      unfold accel
      rw [smul_smul, smul_smul, smul_smul]
      congr 1
      field_simp
    rw [heq]
    exact hh.congr_deriv rfl
  · intro i
    have hh := (h.collision i).comp hright
    simpa [Function.comp_def] using (tendsto_const_nhds (x := s)).smul hh
  · intro i
    refine Tendsto.congr (fun t => ?_) ((h.shape i).comp hright)
    change (configSize (q (u*t)))⁻¹ • q (u*t) i =
      (configSize (fun j => s • q (u*t) j))⁻¹ • s • q (u*t) i
    rw [configSize_pos_smul _ hs, mul_inv_rev, smul_smul, mul_assoc,
      inv_mul_cancel₀ hs.ne', mul_one]
  · intro i
    exact tendsto_const_nhds.smul ((h.outgoing i).comp (tendsto_id.const_mul_atTop hu))

private theorem accel_equal_mass (G μ : ℝ) (q : Fin 3 → Pt) (i : Fin 3) :
    accel G (fun _ => μ) q i = accel (G*μ) (fun _ => 1) q i := by
  unfold accel
  rw [mul_smul]
  apply congrArg (fun x : Pt => G • x)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : j = i
  · simp [hij]
  · simp [hij, smul_smul, div_eq_mul_inv]

/-- Give the bodies common mass μ and gravitational constant G. -/
theorem IsEjection.equalMassUnits {G μ : ℝ} {q p : ℝ → Fin 3 → Pt}
    {L b : Fin 3 → Pt} (h : IsEjection (G*μ) (fun _ => 1) q p L b) :
    IsEjection G (fun _ => μ) q p L b where
  collisionFree := h.collisionFree
  velocity := h.velocity
  collision := h.collision
  shape := h.shape
  outgoing := h.outgoing
  newton := fun t ht i => by rw [accel_equal_mass]; exact h.newton t ht i

/-- Restore an actual ejection from a solution with unit coupling and masses,
multiplying its outgoing velocities by a prescribed positive factor. -/
theorem ejectionLeaf_from_unit {G μ c : ℝ} (hG : 0 < G) (hμ : 0 < μ) (hc : 0 < c)
    {a a₀ b : Fin 3 → Pt} (hb : b ∈ EnergySphere (fun _ => μ) a)
    (h : (fun i => c⁻¹ • b i) ∈ EjectionLeaf 1 (fun _ => 1) a₀) :
    b ∈ EjectionLeaf G (fun _ => μ) a := by
  obtain ⟨_, q, p, hej⟩ := h
  let s := G*μ/c^2
  let u := c/s
  have hs : 0 < s := by dsimp [s]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  have hsu : s*u = c := by dsimp [u]; field_simp
  have hGμ : s^3*u^2*1 = G*μ := by dsimp [u, s]; field_simp
  have h' := hej.similarity hs hu
  rw [hGμ, hsu] at h'
  have he : (fun i => c • c⁻¹ • b i) = b := by
    funext i
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  rw [he] at h'
  exact ⟨hb, _, _, h'.equalMassUnits⟩

/-- For equal masses the input on ejections through the oriented Lagrange
shape at one reference energy, unit G, and unit masses supplies the input
at every positive incident kinetic energy, positive G, and common mass.
Only the incident reflection axis is kept the same. -/
theorem ejectionCoverage_from_one_energy {G μ : ℝ} (hG : 0 < G) (hμ : 0 < μ)
    {a₀ a : Fin 3 → Pt} {e : Pt} (h₀ : ∑ i, ‖a₀ i‖^2 = 1)
    (ha : 0 < ∑ i, ‖a i‖^2)
    (hunit : EjectionCoverage 1 (fun _ => 1) a₀ e) :
    EjectionCoverage G (fun _ => μ) a e := by
  let c := Real.sqrt (∑ i, ‖a i‖^2)
  have hc : 0 < c := Real.sqrt_pos.2 ha
  have hc2 : c^2 = ∑ i, ‖a i‖^2 := Real.sq_sqrt ha.le
  intro b hb hnc
  obtain ⟨hcenter, henergy, hsep⟩ := hb
  have hcen : ∑ i, b i = 0 := by
    rw [← Finset.smul_sum] at hcenter
    rcases smul_eq_zero.mp hcenter with he | he
    · exact (hμ.ne' he).elim
    · exact he
  have hnorm : ∑ i, ‖b i‖^2 = c^2 := by
    rw [← Finset.mul_sum, ← Finset.mul_sum] at henergy
    rw [hc2]
    exact mul_left_cancel₀ hμ.ne' henergy
  have hb' : (fun i => c⁻¹ • b i) ∈ EnergySphere (fun _ => 1) a₀ := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [one_smul, ← Finset.smul_sum, hcen, smul_zero]
    · simp only [one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc),
        mul_pow, ← Finset.mul_sum, hnorm, h₀]
      field_simp
    · intro i j hij he
      apply hsep i j hij
      simpa [smul_smul, hc.ne'] using congrArg (fun z : Pt => c • z) he
  have hnc' : NonCollinear (fun i => c⁻¹ • b i) := by
    unfold NonCollinear at *
    simpa only [← smul_sub, perp_smul, real_inner_smul_left, real_inner_smul_right,
      ne_eq, mul_eq_zero, inv_eq_zero, hc.ne', false_or] using hnc
  have hbmem : b ∈ EnergySphere (fun _ => μ) a := ⟨hcenter, henergy, hsep⟩
  rcases hunit _ hb' hnc' with ⟨θ,hθ⟩ | ⟨θ,hθ⟩
  · left
    refine ⟨θ, ejectionLeaf_from_unit (a₀ := a₀) hG hμ hc (energySphere_rot θ hbmem) ?_⟩
    simpa only [rot_smul] using hθ
  · right
    refine ⟨θ, ejectionLeaf_from_unit (a₀ := a₀) hG hμ hc
      (energySphere_rot θ (energySphere_map (Submodule.reflection (ℝ ∙ e)).toLinearIsometry hbmem)) ?_⟩
    simpa only [map_smul, rot_smul] using hθ

end

end CollinearScattering
