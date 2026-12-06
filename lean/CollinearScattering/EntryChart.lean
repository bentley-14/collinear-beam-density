import CollinearScattering.JacobiForm
import CollinearScattering.CollinearLinearization

/-!
# The bending coordinates of the reduced state, and the beam

Entry of the beam: from the variables of Newton's equations to the
reduced variables `ζ = Z₂/Z₁`, `β_j = R Z_j'/Z₁`.

The three coordinates `y = Im ζ`, `b = Im β₁`, `d = Im β₂` of the reduced state vanish exactly
on the states that are rotations of rectilinear states. They are given by exact formulas:
`y = (Im Z₂ Re Z₁ - Re Z₂ Im Z₁) / |Z₁|²`, and the same for `b`, `d` with the velocities and the
factor `R` (`toState_y_eq`, `toState_b_eq`, `toState_d_eq`).

* `hasDerivAt_bending`: along a curve of physical states that is real (rectilinear on the real
  axis) at parameter `0`, the derivatives of `y, b, d` at `0` are these expressions with the
  imaginary parts replaced by the imaginary parts of the derivative of the curve.
* `cross_eq_zero_iff`: the three derivatives vanish exactly when the transverse part of the
  variation is a common multiple of the rectilinear state: an infinitesimal rotation.
* `jacobi_multiple_iff`, `sum_mul_eq_jacobi`: the same condition in the positions of three
  bodies with centre of mass at the origin; the Jacobi coordinates are orthonormal.
* `beam_bending_ne_zero`: **along a rectilinear motion of three bodies whose velocities tend to
  a nonzero limit in the past, a Jacobi field of the beam with a nonzero transverse part at
  time `0` has, at every time `t ≤ 0`, a nonzero derivative of `(y, b, d)`.**
* `bending_plane_ne_zero`: if moreover the first variation of the angular momentum vanishes,
  the derivative of `(y, d)` is nonzero.

Together with `exists_beam_derivative` this is the second nondegeneracy fact of the entry of
the beam, at every time at which the far-field estimates hold. `BendingDerivative.lean` gives
the same nondegeneracy at every time `t ≤ 0` for a field whose transverse part is not identically
zero.
-/

namespace CollinearScattering.Reduced

open Complex Filter Topology

/-! ## Exact formulas -/

theorem toState_y_eq (Z₁ Z₂ V₁ V₂ : ℂ) :
    (toState Z₁ Z₂ V₁ V₂).y = (normSq Z₁)⁻¹ * (Z₂.im * Z₁.re - Z₂.re * Z₁.im) := by
  show (Z₂ / Z₁).im = _
  rw [Complex.div_im]
  ring

theorem toState_b_eq (Z₁ Z₂ V₁ V₂ : ℂ) :
    (toState Z₁ Z₂ V₁ V₂).b
      = bigR Z₁ Z₂ * (normSq Z₁)⁻¹ * (V₁.im * Z₁.re - V₁.re * Z₁.im) := by
  show ((bigR Z₁ Z₂ : ℂ) * V₁ / Z₁).im = _
  rw [mul_div_assoc, Complex.im_ofReal_mul, Complex.div_im]
  ring

theorem toState_d_eq (Z₁ Z₂ V₁ V₂ : ℂ) :
    (toState Z₁ Z₂ V₁ V₂).d
      = bigR Z₁ Z₂ * (normSq Z₁)⁻¹ * (V₂.im * Z₁.re - V₂.re * Z₁.im) := by
  show ((bigR Z₁ Z₂ : ℂ) * V₂ / Z₁).im = _
  rw [mul_div_assoc, Complex.im_ofReal_mul, Complex.div_im]
  ring

/-! ## Derivatives along a curve through a rectilinear state -/

/-- If `N` vanishes at `0` and is differentiable there, and `g` is continuous at `0`, then
`g N` has derivative `g 0 * N'` at `0`. -/
lemma hasDerivAt_mul_of_zero {g N : ℝ → ℝ} {N' : ℝ} (hg : ContinuousAt g 0)
    (hN : HasDerivAt N N' 0) (h0 : N 0 = 0) :
    HasDerivAt (fun ε => g ε * N ε) (g 0 * N') 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 := hasDerivAt_iff_tendsto_slope.mp hN
  have h2 : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) := hg.tendsto.mono_left nhdsWithin_le_nhds
  refine (h2.mul h1).congr' (Eventually.of_forall fun ε => ?_)
  simp only [slope_def_field, h0, mul_zero, sub_zero]
  ring

lemma hasDerivAt_re {Z : ℝ → ℂ} {Z' : ℂ} {t : ℝ} (hZ : HasDerivAt Z Z' t) :
    HasDerivAt (fun ε => (Z ε).re) Z'.re t := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hZ
  simpa [Function.comp_def] using h

lemma hasDerivAt_im {Z : ℝ → ℂ} {Z' : ℂ} {t : ℝ} (hZ : HasDerivAt Z Z' t) :
    HasDerivAt (fun ε => (Z ε).im) Z'.im t := by
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hZ
  simpa [Function.comp_def] using h

lemma hasDerivAt_cross {Z V : ℝ → ℂ} {Z' V' : ℂ} (hZ : HasDerivAt Z Z' 0)
    (hV : HasDerivAt V V' 0) (hZ0 : (Z 0).im = 0) (hV0 : (V 0).im = 0) :
    HasDerivAt (fun ε => (V ε).im * (Z ε).re - (V ε).re * (Z ε).im)
      (V'.im * (Z 0).re - (V 0).re * Z'.im) 0 := by
  have h := ((hasDerivAt_im hV).mul (hasDerivAt_re hZ)).sub
    ((hasDerivAt_re hV).mul (hasDerivAt_im hZ))
  convert h using 1
  all_goals try rfl
  rw [hZ0, hV0]
  ring

lemma continuousAt_bigR {Z₁ Z₂ : ℝ → ℂ} {t : ℝ} (h1 : ContinuousAt Z₁ t)
    (h2 : ContinuousAt Z₂ t) : ContinuousAt (fun ε => bigR (Z₁ ε) (Z₂ ε)) t := by
  have hs : ContinuousAt (fun ε => size (Z₁ ε) (Z₂ ε)) t := by
    unfold size inertia
    exact Real.continuous_sqrt.continuousAt.comp
      ((Complex.continuous_normSq.continuousAt.comp h1).add
        (Complex.continuous_normSq.continuousAt.comp h2))
  unfold bigR
  exact hs.mul (Real.continuous_sqrt.continuousAt.comp hs)

/-- **The derivatives of the bending coordinates at a rectilinear state.** -/
theorem hasDerivAt_bending {Z₁ Z₂ V₁ V₂ : ℝ → ℂ} {Z₁' Z₂' V₁' V₂' : ℂ}
    (h1 : HasDerivAt Z₁ Z₁' 0) (h2 : HasDerivAt Z₂ Z₂' 0) (h3 : HasDerivAt V₁ V₁' 0)
    (h4 : HasDerivAt V₂ V₂' 0) (r1 : (Z₁ 0).im = 0) (r2 : (Z₂ 0).im = 0)
    (r3 : (V₁ 0).im = 0) (r4 : (V₂ 0).im = 0) (hne : Z₁ 0 ≠ 0) :
    HasDerivAt (fun ε => (toState (Z₁ ε) (Z₂ ε) (V₁ ε) (V₂ ε)).y)
      ((normSq (Z₁ 0))⁻¹ * (Z₂'.im * (Z₁ 0).re - (Z₂ 0).re * Z₁'.im)) 0 ∧
    HasDerivAt (fun ε => (toState (Z₁ ε) (Z₂ ε) (V₁ ε) (V₂ ε)).b)
      (bigR (Z₁ 0) (Z₂ 0) * (normSq (Z₁ 0))⁻¹
        * (V₁'.im * (Z₁ 0).re - (V₁ 0).re * Z₁'.im)) 0 ∧
    HasDerivAt (fun ε => (toState (Z₁ ε) (Z₂ ε) (V₁ ε) (V₂ ε)).d)
      (bigR (Z₁ 0) (Z₂ 0) * (normSq (Z₁ 0))⁻¹
        * (V₂'.im * (Z₁ 0).re - (V₂ 0).re * Z₁'.im)) 0 := by
  have hn : ContinuousAt (fun ε => (normSq (Z₁ ε))⁻¹) 0 :=
    (Complex.continuous_normSq.continuousAt.comp h1.continuousAt).inv₀
      (fun h => hne (Complex.normSq_eq_zero.mp h))
  have hR : ContinuousAt (fun ε => bigR (Z₁ ε) (Z₂ ε) * (normSq (Z₁ ε))⁻¹) 0 :=
    (continuousAt_bigR h1.continuousAt h2.continuousAt).mul hn
  refine ⟨?_, ?_, ?_⟩
  · simp only [toState_y_eq]
    exact hasDerivAt_mul_of_zero hn (hasDerivAt_cross h1 h2 r1 r2) (by simp [r1, r2])
  · simp only [toState_b_eq]
    exact hasDerivAt_mul_of_zero hR (hasDerivAt_cross h1 h3 r1 r3) (by simp [r1, r3])
  · simp only [toState_d_eq]
    exact hasDerivAt_mul_of_zero hR (hasDerivAt_cross h1 h4 r1 r4) (by simp [r1, r4])

/-! ## When the derivatives vanish -/

/-- The three numerators vanish exactly when the transverse data are a common multiple of the
data of the rectilinear state. -/
theorem cross_eq_zero_iff {X₁ X₂ U₁ U₂ Y₁ Y₂ W₁ W₂ : ℝ} (hX : X₁ ≠ 0) :
    (Y₂ * X₁ - X₂ * Y₁ = 0 ∧ W₁ * X₁ - U₁ * Y₁ = 0 ∧ W₂ * X₁ - U₂ * Y₁ = 0) ↔
      ∃ α : ℝ, Y₁ = α * X₁ ∧ Y₂ = α * X₂ ∧ W₁ = α * U₁ ∧ W₂ = α * U₂ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨Y₁ / X₁, ?_, ?_, ?_, ?_⟩
    · field_simp
    · field_simp
      linarith
    · field_simp
      linarith
    · field_simp
      linarith
  · rintro ⟨α, rfl, rfl, rfl, rfl⟩
    exact ⟨by ring, by ring, by ring⟩

/-- The Jacobi coordinates of a triple of real numbers. -/
noncomputable def J₁ (x : Fin 3 → ℝ) : ℝ := b0 * (x 2 - x 0)
noncomputable def J₂ (x : Fin 3 → ℝ) : ℝ := a0 * x 1

/-- For triples with sum zero, the Jacobi coordinates are orthonormal. -/
theorem sum_mul_eq_jacobi {u v : Fin 3 → ℝ} (hu : ∑ k, u k = 0) (hv : ∑ k, v k = 0) :
    ∑ k, u k * v k = J₁ u * J₁ v + J₂ u * J₂ v := by
  rw [Fin.sum_univ_three] at hu hv ⊢
  unfold J₁ J₂
  have ha := a0_sq
  have hb := b0_sq
  linear_combination (1 / 2 * (v 0 + v 2)) * hu - (1 / 2 * u 1) * hv
    - ((u 2 - u 0) * (v 2 - v 0)) * hb - (u 1 * v 1) * ha

/-- For triples with sum zero, proportionality of the Jacobi coordinates is proportionality. -/
theorem jacobi_multiple_iff {x y : Fin 3 → ℝ} (hx : ∑ k, x k = 0) (hy : ∑ k, y k = 0)
    (α : ℝ) : (J₁ y = α * J₁ x ∧ J₂ y = α * J₂ x) ↔ ∀ k, y k = α * x k := by
  rw [Fin.sum_univ_three] at hx hy
  unfold J₁ J₂
  have hαx : α * x 0 + α * x 1 + α * x 2 = 0 := by
    have h := congrArg (fun s => α * s) hx
    simpa [mul_add] using h
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : y 2 - y 0 = α * (x 2 - x 0) := by
      have h3 : b0 * (y 2 - y 0) = b0 * (α * (x 2 - x 0)) := by rw [h1]; ring
      exact mul_left_cancel₀ b0_pos.ne' h3
    have h2' : y 1 = α * x 1 := by
      have h3 : a0 * y 1 = a0 * (α * x 1) := by rw [h2]; ring
      exact mul_left_cancel₀ a0_pos.ne' h3
    intro k
    fin_cases k
    · show y 0 = α * x 0
      linarith
    · exact h2'
    · show y 2 = α * x 2
      linarith
  · intro h
    rw [h 0, h 1, h 2]
    exact ⟨by ring, by ring⟩

end CollinearScattering.Reduced

namespace CollinearScattering

open Reduced TransverseJacobi Filter Topology

/-- **A transverse variation of the beam bends the reduced state.** Three bodies on the line
spanned by the unit vector `e`, with scalar positions `x` and centre of mass at the origin,
without collisions for `t ≤ 0`, with velocities tending to a nonzero limit in the past. Let `Y`
be a Jacobi field of Newton's equations along the motion with velocity tending to zero in the
past, with centre of mass at rest in the direction `f` perpendicular to the line, and with a
nonzero component of `Y 0` in that direction. Then at every time `t ≤ 0` the numerators of the
derivatives of the three bending coordinates (`hasDerivAt_bending`) do not all vanish. -/
theorem beam_bending_ne_zero {G : ℝ} {m : Fin 3 → ℝ} {x x' : ℝ → Fin 3 → ℝ}
    {Y Y' : ℝ → Fin 3 → Pt} {e f : Pt} (he : ‖e‖ = 1) (hef : (inner ℝ e f : ℝ) = 0)
    (hx : ∀ t ≤ 0, HasDerivAt x (x' t) t)
    (hx' : ∀ t ≤ 0, HasDerivAt x' (fun i => -pairLap G m (x t) (x t) i) t)
    (hd : ∀ t ≤ 0, ∀ i j, i ≠ j → x t i ≠ x t j)
    {a : Fin 3 → ℝ} (ha : a ≠ 0) (hxa : Tendsto x' atBot (𝓝 a))
    (hY : ∀ t ≤ 0, HasDerivAt Y (Y' t) t)
    (hY' : ∀ t ≤ 0, HasDerivAt Y' (accelD G m (fun k => x t k • e) (Y t)) t)
    (hYl : Tendsto Y' atBot (𝓝 0)) (hne : ∃ k, (inner ℝ f (Y 0 k) : ℝ) ≠ 0)
    (hcx : ∀ t ≤ 0, ∑ k, x t k = 0) (hcx' : ∀ t ≤ 0, ∑ k, x' t k = 0)
    (hcy : ∀ t ≤ 0, ∑ k, (inner ℝ f (Y t k) : ℝ) = 0)
    (hcy' : ∀ t ≤ 0, ∑ k, (inner ℝ f (Y' t k) : ℝ) = 0) :
    ∀ t ≤ 0, ¬(J₂ (fun k => (inner ℝ f (Y t k) : ℝ)) * J₁ (x t)
          - J₂ (x t) * J₁ (fun k => (inner ℝ f (Y t k) : ℝ)) = 0 ∧
        J₁ (fun k => (inner ℝ f (Y' t k) : ℝ)) * J₁ (x t)
          - J₁ (x' t) * J₁ (fun k => (inner ℝ f (Y t k) : ℝ)) = 0 ∧
        J₂ (fun k => (inner ℝ f (Y' t k) : ℝ)) * J₁ (x t)
          - J₂ (x' t) * J₁ (fun k => (inner ℝ f (Y t k) : ℝ)) = 0) := by
  intro t ht hzero
  have hX : J₁ (x t) ≠ 0 := by
    unfold J₁
    exact mul_ne_zero b0_pos.ne' (sub_ne_zero.mpr (hd t ht 2 0 (by decide)))
  obtain ⟨α, h1, h2, h3, h4⟩ := (cross_eq_zero_iff hX).mp hzero
  have hy := (jacobi_multiple_iff (hcx t ht) (hcy t ht) α).mp ⟨h1, h2⟩
  have hy' := (jacobi_multiple_iff (hcx' t ht) (hcy' t ht) α).mp ⟨h3, h4⟩
  exact transverse_part_not_rotation he hef hx hx' hd ha hxa hY hY' hYl hne t ht α ⟨hy, hy'⟩

/-- **With zero first variation of the angular momentum, the bending plane sees the
variation.** In the situation of `beam_bending_ne_zero`, if the Wronskian
`∑ (x k y' k - x' k y k)` of the motion and the transverse part of the field vanishes at time
`t`, then the numerators of the derivatives of `y = Im ζ` and `d = Im β₂` do not both vanish. -/
theorem bending_plane_ne_zero {x x' y y' : Fin 3 → ℝ} (hcx : ∑ k, x k = 0)
    (hcx' : ∑ k, x' k = 0) (hcy : ∑ k, y k = 0) (hcy' : ∑ k, y' k = 0)
    (hW : ∑ k, (x k * y' k - x' k * y k) = 0) (hX : J₁ x ≠ 0)
    (hne : ¬(J₂ y * J₁ x - J₂ x * J₁ y = 0 ∧ J₁ y' * J₁ x - J₁ x' * J₁ y = 0 ∧
      J₂ y' * J₁ x - J₂ x' * J₁ y = 0)) :
    ¬(J₂ y * J₁ x - J₂ x * J₁ y = 0 ∧ J₂ y' * J₁ x - J₂ x' * J₁ y = 0) := by
  rintro ⟨h1, h3⟩
  apply hne
  refine ⟨h1, ?_, h3⟩
  have hsum : ∑ k, (x k * y' k - x' k * y k)
      = (J₁ x * J₁ y' + J₂ x * J₂ y') - (J₁ x' * J₁ y + J₂ x' * J₂ y) := by
    rw [Finset.sum_sub_distrib, sum_mul_eq_jacobi hcx hcy', sum_mul_eq_jacobi hcx' hcy]
  rw [hsum] at hW
  have key : J₁ x * (J₁ y' * J₁ x - J₁ x' * J₁ y) = 0 := by
    linear_combination J₁ x * hW - J₂ x * h3 + J₂ x' * h1
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h hX
  · exact h

end CollinearScattering
