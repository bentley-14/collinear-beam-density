import CollinearScattering.AccumulationFinal
import CollinearScattering.ShapeLimit
import CollinearScattering.EjectionInputBridge

/-!
# The collinear density theorem from the two citations

`AccumulationFinal.collinearDensityEqualMasses_of_two_inputs` proves the density theorem from
ejection coverage (input II of `DensityStatement.lean`) and rotation coverage (input IV). Here
input II is derived from Theorem 1.1 of Maderna and Venturelli (`MVBridge.MVTheorem11`) and the
classical clustering of the shape at total collision (`ShapeLimit.ClassicalShapeClustering`).

* `reflection_rot_mirror`: the reflection in a line through `0` of a rotation of the mirror
  image of a point (in the first axis) is a rotation of the point, with an angle independent of
  the point.
* `ejectionCoverage_unit_of_citations`: ejection coverage for `G = 1`, unit masses and any
  reference velocities `a₀`.
* `ejectionCoverage_of_citations`: ejection coverage for every `G > 0`, mass `μ > 0` and
  collinear beam (by `ejectionCoverage_from_one_energy`).
* `collinearDensityEqualMasses_of_citations`: the main theorem.
-/

namespace CollinearScattering.DensityFromCitations

open CollinearScattering

noncomputable section

lemma norm_sq_pt (e : Pt) : ‖e‖ ^ 2 = e 0 ^ 2 + e 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

lemma reflection_apply_pt (e z : Pt) :
    Submodule.reflection (ℝ ∙ e) z = (2 * (e 0 * z 0 + e 1 * z 1) / (e 0 ^ 2 + e 1 ^ 2)) • e - z := by
  rw [Submodule.reflection_apply, Submodule.starProjection_singleton, two_smul, ← add_smul]
  congr 2
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    RCLike.ofReal_real_eq_id, id, norm_sq_pt]
  ring

/-- **The reflection in a line through `0` of a rotation of a mirrored point is a rotation.** -/
theorem reflection_rot_mirror (e : Pt) (he : e ≠ 0) :
    ∃ α : ℝ, ∀ (ψ : ℝ) (x : Pt),
      Submodule.reflection (ℝ ∙ e) (rot ψ (CentralConfigs.mirror x)) = rot (2 * α - ψ) x := by
  set w : ℂ := toC e with hw
  have hw0 : w ≠ 0 := by
    intro h0
    apply he
    have : ‖e‖ = 0 := by rw [← abs_toC, ← hw, h0, norm_zero]
    exact norm_eq_zero.mp this
  have hre : w.re = e 0 := rfl
  have him : w.im = e 1 := rfl
  set A : ℝ := ‖w‖ with hA
  have hApos : 0 < A := norm_pos_iff.mpr hw0
  set c := Real.cos (Complex.arg w) with hc
  set s := Real.sin (Complex.arg w) with hs
  have hcs : c ^ 2 + s ^ 2 = 1 := by rw [hc, hs]; exact Real.cos_sq_add_sin_sq _
  have he0 : e 0 = A * c := by
    rw [hc, Complex.cos_arg hw0, ← hA, hre]; field_simp
  have he1 : e 1 = A * s := by
    rw [hs, Complex.sin_arg, ← hA, him]; field_simp
  refine ⟨Complex.arg w, fun ψ x => ?_⟩
  rw [reflection_apply_pt]
  have hden : e 0 ^ 2 + e 1 ^ 2 = A ^ 2 := by
    rw [he0, he1]; linear_combination A ^ 2 * hcs
  rw [hden]
  have h2c : Real.cos (2 * Complex.arg w - ψ) =
      (c ^ 2 - s ^ 2) * Real.cos ψ + 2 * s * c * Real.sin ψ := by
    rw [Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul, ← hc, ← hs]
    linear_combination Real.cos ψ * hcs
  have h2s : Real.sin (2 * Complex.arg w - ψ) =
      2 * s * c * Real.cos ψ - (c ^ 2 - s ^ 2) * Real.sin ψ := by
    rw [Real.sin_sub, Real.cos_two_mul, Real.sin_two_mul, ← hc, ← hs]
    linear_combination -Real.sin ψ * hcs
  have hA2 : A ^ 2 ≠ 0 := by positivity
  ext j
  fin_cases j
  · simp only [rot, perp, CentralConfigs.mirror, h2c, h2s, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
    simp
    rw [he0, he1]
    field_simp
    linear_combination (Real.cos ψ * x 0 + Real.sin ψ * x 1) * hcs
  · simp only [rot, perp, CentralConfigs.mirror, h2c, h2s, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
    simp
    rw [he0, he1]
    field_simp
    linear_combination (Real.sin ψ * x 0 - Real.cos ψ * x 1) * hcs

/-- **Ejection coverage for `G = 1` and unit masses from the two citations**, for any reference
velocities `a₀` and any direction `e ≠ 0` of the reflection axis. -/
theorem ejectionCoverage_unit_of_citations (hMV : MVBridge.MVTheorem11)
    (hC : ShapeLimit.ClassicalShapeClustering) (a₀ : Fin 3 → Pt) {e : Pt} (he : e ≠ 0) :
    EjectionCoverage 1 (fun _ => 1) a₀ e := by
  obtain ⟨α, hα⟩ := reflection_rot_mirror e he
  apply ejectionCoverage_of_lagrange_ejections
  intro b hb hnc
  have hsum : ∑ i, b i = 0 := by simpa only [one_smul] using hb.1
  obtain ⟨q, p, L, ψ, hE, hL | hL⟩ := ShapeLimit.ejection_coverage_of_MV hMV hC b hsum hb.2.2 hnc
  · exact ⟨q, p, L, ψ, hE, Or.inl hL⟩
  · refine ⟨q, p, L, 2 * α - ψ, hE, Or.inr ?_⟩
    rw [hL]
    funext i
    exact hα ψ (lagrange0 i)

/-- **Input II from the two citations**: ejection coverage for every `G > 0`, every common mass
`μ > 0` and every collinear beam. -/
theorem ejectionCoverage_of_citations (hMV : MVBridge.MVTheorem11)
    (hC : ShapeLimit.ClassicalShapeClustering) :
    ∀ (G μ : ℝ), 0 < G → 0 < μ → ∀ (e : Pt) (v : Fin 3 → ℝ), e ≠ 0 →
      Function.Injective v → ∑ i, v i = 0 → MiddleIsSecond v →
      EjectionCoverage G (fun _ => μ) (fun i => v i • e) e := by
  intro G μ hG hμ e v he hv _ _
  set a₀ : Fin 3 → Pt := fun i => if i = 0 then EuclideanSpace.single 0 1 else 0 with ha₀
  have h₀ : ∑ i, ‖a₀ i‖ ^ 2 = 1 := by
    simp [ha₀, Fin.sum_univ_three, PiLp.norm_single]
  have ha : 0 < ∑ i, ‖(fun i => v i • e) i‖ ^ 2 := by
    by_contra hneg
    have hle : ∑ i, ‖(fun i => v i • e) i‖ ^ 2 ≤ 0 := not_lt.mp hneg
    have hz : ∀ i, ‖v i • e‖ ^ 2 = 0 := by
      intro i
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖v j • e‖)).mp
        (le_antisymm hle (Finset.sum_nonneg fun j _ => sq_nonneg _)) i (Finset.mem_univ i)
      exact h1
    have hv0 : ∀ i, v i = 0 := by
      intro i
      have h2 : v i • e = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (hz i))
      rcases smul_eq_zero.mp h2 with h3 | h3
      · exact h3
      · exact absurd h3 he
    have h01 : (0 : Fin 3) = 1 := hv (by rw [hv0 0, hv0 1])
    exact absurd h01 (by decide)
  exact ejectionCoverage_from_one_energy hG hμ h₀ ha
    (ejectionCoverage_unit_of_citations hMV hC a₀ he)

/-- **The collinear density theorem for equal masses from the two citations** (Theorem 1.1 of
Maderna and Venturelli and the classical clustering of the shape at total collision) and
rotation coverage modulo full turns. -/
theorem collinearDensityEqualMasses_of_citations (hMV : MVBridge.MVTheorem11)
    (hC : ShapeLimit.ClassicalShapeClustering) (hIV : RotationCoverageMod) :
    CollinearDensityEqualMasses :=
  AccumulationFinal.collinearDensityEqualMasses_of_two_inputs
    (ejectionCoverage_of_citations hMV hC) hIV

end

end CollinearScattering.DensityFromCitations
