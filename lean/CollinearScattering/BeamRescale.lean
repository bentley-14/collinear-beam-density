import CollinearScattering.DensityFromAccumulation
import CollinearScattering.EjectionInputBridge

/-!
# Accumulation of the beam: reduction to unit masses, and the time-reversed form

`BeamAccumulation G m a` (in `ShadowingSplit.lean`) is the analytic input of the density
argument. This file proves two reductions of it. The input itself is proved in
`AccumulationFinal.lean` (`beamAccumulation_unit`).

* Rescaling. For three equal masses `μ` and gravitational constant `G`, the dilation of space
  by `l` with `l ^ 3 * (G * μ) = 1` (the time variable is not changed) carries solutions for
  `(G, μ)` to solutions with unit masses and unit constant. So accumulation for the beam `l • a`
  with unit masses and unit constant implies accumulation for the beam `a` with `(G, μ)`:
  `beamAccumulation_of_unit_of_scale`, and `beamAccumulation_of_unit` with the explicit value
  `l = (G * μ) ^ (-(1 / 3))`.
* `collinearDensityEqualMasses_of_unit_accumulation`: the density target with the accumulation
  hypothesis only for unit masses and unit constant.
* Time reversal. `BeamAccumulationRev` is the same statement for solutions whose velocities tend
  to `-a` in the future and whose state at one time is close to the ejection state with the
  velocity negated. It implies `BeamAccumulation`: `beamAccumulation_of_rev`.
-/

namespace CollinearScattering

open Filter Topology Set

noncomputable section

/-! ## Rescaling to unit masses and unit constant -/

/-- For equal masses the acceleration is `G * μ` times the acceleration with unit masses and
unit constant. -/
theorem accel_equalMass_eq_smul_unit {n : ℕ} (G μ : ℝ) (q : Fin n → Pt) (i : Fin n) :
    accel G (fun _ => μ) q i = (G * μ) • accel 1 (fun _ => 1) q i := by
  unfold accel
  rw [mul_smul, one_smul]
  apply congrArg (fun x : Pt => G • x)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : j = i
  · simp [hij]
  · simp [hij, smul_smul, div_eq_mul_inv]

/-- The unit acceleration of the configuration dilated by `l`, when `l ^ 3 * (G * μ) = 1`. -/
theorem accel_unit_smul {n : ℕ} {G μ l : ℝ} (hl : 0 < l) (hl3 : l ^ 3 * (G * μ) = 1)
    (q : Fin n → Pt) (i : Fin n) :
    accel 1 (fun _ => 1) (fun j => l • q j) i = l • accel G (fun _ => μ) q i := by
  have hl0 : l ≠ 0 := hl.ne'
  have h2 : (l ^ 2)⁻¹ = l * (G * μ) := by
    calc (l ^ 2)⁻¹ = (l ^ 2)⁻¹ * (l ^ 3 * (G * μ)) := by rw [hl3, mul_one]
      _ = l * (G * μ) := by field_simp
  rw [accel_smul _ _ _ _ hl, accel_equalMass_eq_smul_unit G μ, smul_smul, h2]

/-- A hyperbolic ejection for equal masses `μ` and constant `G`, dilated by `l` with
`l ^ 3 * (G * μ) = 1`, is a hyperbolic ejection for unit masses and unit constant. The time
variable and the limiting shape are the same; the outgoing velocities are multiplied by `l`. -/
theorem IsEjection.toUnit {G μ l : ℝ} (hl : 0 < l) (hl3 : l ^ 3 * (G * μ) = 1)
    {q p : ℝ → Fin 3 → Pt} {L b : Fin 3 → Pt} (h : IsEjection G (fun _ => μ) q p L b) :
    IsEjection 1 (fun _ => 1) (fun t i => l • q t i) (fun t i => l • p t i) L
      (fun i => l • b i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht i j hij hEq
    apply h.collisionFree t ht i j hij
    simpa [smul_smul, hl.ne'] using congrArg (fun x : Pt => l⁻¹ • x) hEq
  · intro t ht i
    exact (h.velocity t ht i).const_smul l
  · intro t ht i
    have hh := (h.newton t ht i).const_smul l
    show HasDerivAt (fun s => l • p s i) (accel 1 (fun _ => 1) (fun j => l • q t j) i) t
    rw [accel_unit_smul hl hl3 (q t) i]
    exact hh
  · intro i
    simpa using (tendsto_const_nhds (x := l)).smul (h.collision i)
  · intro i
    refine Tendsto.congr (fun t => ?_) (h.shape i)
    show (configSize (q t))⁻¹ • q t i = (configSize (fun j => l • q t j))⁻¹ • l • q t i
    rw [configSize_pos_smul _ hl, mul_inv_rev, smul_smul, mul_assoc,
      inv_mul_cancel₀ hl.ne', mul_one]
  · intro i
    exact tendsto_const_nhds.smul (h.outgoing i)

/-- A solution for unit masses and unit constant, dilated by `l⁻¹` with `l ^ 3 * (G * μ) = 1`,
is a solution for equal masses `μ` and constant `G`. The time variable is the same. -/
theorem IsSolution.ofUnit {G μ l : ℝ} (hl : 0 < l) (hl3 : l ^ 3 * (G * μ) = 1)
    {Q P : ℝ → Fin 3 → Pt} (h : IsSolution 1 (fun _ => 1) Q P) :
    IsSolution G (fun _ => μ) (fun t i => l⁻¹ • Q t i) (fun t i => l⁻¹ • P t i) := by
  refine ⟨fun t i j hij hEq => ?_, fun t i => ?_, fun t i => ?_⟩
  · apply h.collisionFree t i j hij
    simpa [smul_smul, hl.ne'] using congrArg (fun x : Pt => l • x) hEq
  · exact (h.velocity t i).const_smul l⁻¹
  · have hh := (h.newton t i).const_smul l⁻¹
    have h1 : accel 1 (fun _ => 1) (fun j => l • l⁻¹ • Q t j) i =
        l • accel G (fun _ => μ) (fun j => l⁻¹ • Q t j) i :=
      accel_unit_smul hl hl3 (fun j => l⁻¹ • Q t j) i
    have h2 : (fun j => l • l⁻¹ • Q t j) = Q t := by
      funext j
      rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
    rw [h2] at h1
    have heq : accel G (fun _ => μ) (fun j => l⁻¹ • Q t j) i =
        l⁻¹ • accel 1 (fun _ => 1) (Q t) i := by
      rw [h1, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
    show HasDerivAt (fun s => l⁻¹ • P s i) (accel G (fun _ => μ) (fun j => l⁻¹ • Q t j) i) t
    rw [heq]
    exact hh

/-- The dilation by `l > 0` carries the energy sphere of `a` for equal masses `μ` to the energy
sphere of `l • a` for unit masses. -/
theorem energySphere_toUnit {μ l : ℝ} (hμ : 0 < μ) (hl : 0 < l) {a b : Fin 3 → Pt}
    (hb : b ∈ EnergySphere (fun _ => μ) a) :
    (fun i => l • b i) ∈ EnergySphere (fun _ => (1 : ℝ)) (fun i => l • a i) := by
  obtain ⟨hcenter, henergy, hsep⟩ := hb
  have hcen : ∑ i, b i = 0 := by
    rw [← Finset.smul_sum] at hcenter
    rcases smul_eq_zero.mp hcenter with he | he
    · exact (hμ.ne' he).elim
    · exact he
  have hnorm : ∑ i, ‖b i‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
    rw [← Finset.mul_sum, ← Finset.mul_sum] at henergy
    exact mul_left_cancel₀ hμ.ne' henergy
  refine ⟨?_, ?_, ?_⟩
  · simp only [one_smul, ← Finset.smul_sum, hcen, smul_zero]
  · simp only [one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hl, mul_pow,
      ← Finset.mul_sum, hnorm]
  · intro i j hij he
    apply hsep i j hij
    simpa [smul_smul, hl.ne'] using congrArg (fun z : Pt => l⁻¹ • z) he

/-- **Accumulation for unit masses implies accumulation for equal masses, general scale.**
If `l > 0` and `l ^ 3 * (G * μ) = 1`, accumulation of the beam `l • a` for unit masses and unit
constant implies accumulation of the beam `a` for common mass `μ` and constant `G`, with the
same angle `θ₀`. -/
theorem beamAccumulation_of_unit_of_scale {G μ l : ℝ} (hμ : 0 < μ) (hl : 0 < l)
    (hl3 : l ^ 3 * (G * μ) = 1) {a : Fin 3 → Pt}
    (h : BeamAccumulation 1 (fun _ => 1) (fun i => l • a i)) :
    BeamAccumulation G (fun _ => μ) a := by
  obtain ⟨θ₀, hθ⟩ := h
  refine ⟨θ₀, fun Δ hΔ q p b hej hb t₀ ht₀ δ hδ => ?_⟩
  have hli : 0 < l⁻¹ := inv_pos.mpr hl
  obtain ⟨Q, P, s, hsol, hpast, hQ, hP⟩ :=
    hθ Δ hΔ (fun t i => l • q t i) (fun t i => l • p t i) (fun i => l • b i)
      (hej.toUnit hl hl3) (energySphere_toUnit hμ hl hb) t₀ ht₀ (l * δ) (mul_pos hl hδ)
  have hQ' : ‖Q s - fun i => l • q t₀ i‖ < l * δ := hQ
  have hP' : ‖P s - fun i => l • p t₀ i‖ < l * δ := hP
  refine ⟨fun t i => l⁻¹ • Q t i, fun t i => l⁻¹ • P t i, s, hsol.ofUnit hl hl3,
    fun i => ?_, ?_, ?_⟩
  · have h1 := (tendsto_const_nhds (x := l⁻¹)).smul (hpast i)
    have h2 : l⁻¹ • l • a i = a i := by
      rw [smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
    rw [h2] at h1
    exact h1
  · have he : (fun i => l⁻¹ • Q s i) - q t₀ = l⁻¹ • (Q s - fun i => l • q t₀ i) := by
      funext i
      show l⁻¹ • Q s i - q t₀ i = l⁻¹ • (Q s i - l • q t₀ i)
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
    show ‖(fun i => l⁻¹ • Q s i) - q t₀‖ < δ
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hli]
    calc l⁻¹ * ‖Q s - fun i => l • q t₀ i‖ < l⁻¹ * (l * δ) :=
          mul_lt_mul_of_pos_left hQ' hli
      _ = δ := by rw [← mul_assoc, inv_mul_cancel₀ hl.ne', one_mul]
  · have he : (fun i => l⁻¹ • P s i) - p t₀ = l⁻¹ • (P s - fun i => l • p t₀ i) := by
      funext i
      show l⁻¹ • P s i - p t₀ i = l⁻¹ • (P s i - l • p t₀ i)
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
    show ‖(fun i => l⁻¹ • P s i) - p t₀‖ < δ
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hli]
    calc l⁻¹ * ‖P s - fun i => l • p t₀ i‖ < l⁻¹ * (l * δ) :=
          mul_lt_mul_of_pos_left hP' hli
      _ = δ := by rw [← mul_assoc, inv_mul_cancel₀ hl.ne', one_mul]

/-- The scale `(G * μ) ^ (-(1 / 3))` is positive and its cube times `G * μ` is `1`. -/
theorem unitScale_spec {G μ : ℝ} (hG : 0 < G) (hμ : 0 < μ) :
    0 < (G * μ) ^ (-(1 / 3 : ℝ)) ∧ ((G * μ) ^ (-(1 / 3 : ℝ))) ^ 3 * (G * μ) = 1 := by
  have hGμ : 0 < G * μ := mul_pos hG hμ
  refine ⟨Real.rpow_pos_of_pos hGμ _, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hGμ.le]
  have h3 : (-(1 / 3 : ℝ)) * ((3 : ℕ) : ℝ) = -1 := by norm_num
  rw [h3, Real.rpow_neg_one, inv_mul_cancel₀ hGμ.ne']

/-- **Accumulation for unit masses implies accumulation for equal masses.** Accumulation of the
beam `(G * μ) ^ (-(1 / 3)) • a` for unit masses and unit constant implies accumulation of the
beam `a` for common mass `μ` and constant `G`. -/
theorem beamAccumulation_of_unit {G μ : ℝ} (hG : 0 < G) (hμ : 0 < μ) {a : Fin 3 → Pt}
    (h : BeamAccumulation 1 (fun _ => 1) (fun i => ((G * μ) ^ (-(1 / 3 : ℝ))) • a i)) :
    BeamAccumulation G (fun _ => μ) a :=
  beamAccumulation_of_unit_of_scale hμ (unitScale_spec hG hμ).1 (unitScale_spec hG hμ).2 h

/-! ## The density target from accumulation for unit masses -/

/-- Multiplying the velocities by a positive number keeps body 2 in the middle. -/
theorem MiddleIsSecond.pos_mul {v : Fin 3 → ℝ} (h : MiddleIsSecond v) {l : ℝ} (hl : 0 < l) :
    MiddleIsSecond (fun i => l * v i) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨mul_lt_mul_of_pos_left h1 hl, mul_lt_mul_of_pos_left h2 hl⟩
  · exact Or.inr ⟨mul_lt_mul_of_pos_left h1 hl, mul_lt_mul_of_pos_left h2 hl⟩

/-- The density target from ejection coverage, accumulation of the beam for unit masses and unit
constant only, and rotation coverage. The three are hypotheses of the theorem. -/
theorem collinearDensityEqualMasses_of_unit_accumulation
    (hII : ∀ (G μ : ℝ), 0 < G → 0 < μ → ∀ (e : Pt) (v : Fin 3 → ℝ), e ≠ 0 →
      Function.Injective v → ∑ i, v i = 0 → MiddleIsSecond v →
      EjectionCoverage G (fun _ => μ) (fun i => v i • e) e)
    (hacc : ∀ (e : Pt) (v : Fin 3 → ℝ), e ≠ 0 → Function.Injective v → ∑ i, v i = 0 →
      MiddleIsSecond v → BeamAccumulation 1 (fun _ => 1) (fun i => v i • e))
    (hIV : RotationCoverageMod) : CollinearDensityEqualMasses := by
  refine collinearDensityEqualMasses_of_accumulation hII
    (fun G μ hG hμ e v he hv hs hm => ?_) hIV
  have hl : 0 < (G * μ) ^ (-(1 / 3 : ℝ)) := (unitScale_spec hG hμ).1
  apply beamAccumulation_of_unit hG hμ
  have h := hacc e (fun i => (G * μ) ^ (-(1 / 3 : ℝ)) * v i) he
    (fun i j hij => hv (mul_left_cancel₀ hl.ne' hij))
    (by rw [← Finset.mul_sum, hs, mul_zero]) (hm.pos_mul hl)
  have he : (fun i => ((G * μ) ^ (-(1 / 3 : ℝ))) • v i • e) =
      fun i => ((G * μ) ^ (-(1 / 3 : ℝ)) * v i) • e := by
    funext i
    rw [smul_smul]
  rw [he]
  exact h

/-! ## Time reversal -/

/-- **Accumulation in phase space, reversed in time.** The statement of `BeamAccumulation` for
the time-reversed solutions: the velocities tend to `-a` in the future, and at some time the
positions are close to those of the ejection at time `t₀` and the velocities are close to the
negatives of its velocities. -/
def BeamAccumulationRev (G : ℝ) (m : Fin 3 → ℝ) (a : Fin 3 → Pt) : Prop :=
  ∃ θ₀ : ℝ, ∀ Δ ∈ Reduced.AdmissibleRotations, ∀ (q p : ℝ → Fin 3 → Pt) (b : Fin 3 → Pt),
    IsEjection G m q p (fun i => rot (θ₀ + Δ) (lagrange0 i)) b → b ∈ EnergySphere m a →
    ∀ t₀ > 0, ∀ δ > 0, ∃ (Q P : ℝ → Fin 3 → Pt) (s : ℝ), IsSolution G m Q P ∧
      (∀ i, Tendsto (fun t => P t i) atTop (𝓝 (-a i))) ∧
      ‖Q s - q t₀‖ < δ ∧ ‖P s + p t₀‖ < δ

/-- Reversal of time alone: `t ↦ (Q (-t), -P (-t))` is a solution when `(Q, P)` is. -/
theorem IsSolution.timeReverse {n : ℕ} {G : ℝ} {m : Fin n → ℝ} {Q P : ℝ → Fin n → Pt}
    (h : IsSolution G m Q P) :
    IsSolution G m (fun t i => Q (-t) i) (fun t i => -P (-t) i) := by
  simpa using h.reverse (ContinuousLinearMap.id ℝ Pt) (fun x => rfl)

/-- **The reversed accumulation statement implies the accumulation statement**, with the same
angle `θ₀`. -/
theorem beamAccumulation_of_rev {G : ℝ} {m : Fin 3 → ℝ} {a : Fin 3 → Pt}
    (h : BeamAccumulationRev G m a) : BeamAccumulation G m a := by
  obtain ⟨θ₀, hθ⟩ := h
  refine ⟨θ₀, fun Δ hΔ q p b hej hb t₀ ht₀ δ hδ => ?_⟩
  obtain ⟨Q, P, s, hsol, hfut, hQ, hP⟩ := hθ Δ hΔ q p b hej hb t₀ ht₀ δ hδ
  refine ⟨fun t i => Q (-t) i, fun t i => -P (-t) i, -s, hsol.timeReverse,
    fun i => ?_, ?_, ?_⟩
  · have h1 := ((hfut i).comp tendsto_neg_atBot_atTop).neg
    rw [neg_neg] at h1
    exact h1
  · show ‖(fun i => Q (- -s) i) - q t₀‖ < δ
    rw [neg_neg]
    exact hQ
  · have he : (fun i => -P (- -s) i) - p t₀ = -(P s + p t₀) := by
      funext i
      show -P (- -s) i - p t₀ i = -(P s i + p t₀ i)
      rw [neg_neg, neg_add, sub_eq_add_neg]
    show ‖(fun i => -P (- -s) i) - p t₀‖ < δ
    rw [he, norm_neg]
    exact hP

end

end CollinearScattering
