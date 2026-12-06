import CollinearScattering.CollisionManifold
import CollinearScattering.IntervalNewton

/-!
# Two ingredients of the shadowing argument

1. **Spiralling at the Euler point** (for three
   equal masses). At the Euler ejection point the two bending coordinates `y = Im ζ`,
   `d = Im β₂` decouple, to first order, from the other four, and their linearized equations are

     `δy' = -v_E δy + δd`,   `δd' = -6√2 δy + (v_E / 2) δd`.

   The trace is `-v_E / 2 < 0` and the discriminant is negative, so the eigenvalues are
   `-v_E/4 ± i ω` with `ω ≠ 0`: orbits arrive spiralling. (After time reversal, at the Euler
   collision point of the beam they leave spiralling, with exponents `v_E/4 ± i ω`; this is what
   produces one family of near-collision orbits for each large number of turns.)

2. **Persistence of a nondegenerate solution** (the matching steps). If the limiting matching
   equations pass the interval Newton test and the true equations differ from them by a term with
   small values and small slopes, the true equations have exactly one solution in the same box.
   This is the version with Lipschitz-small perturbations, which needs no degree theory.
-/

namespace CollinearScattering.Reduced

noncomputable section

open Real

/-- `v_E = √(5√2)`, the radial velocity at the Euler ejection point. -/
def vE : ℝ := √(5 * √2)

lemma vE_sq : vE ^ 2 = 5 * √2 := Real.sq_sqrt (by positivity)
lemma vE_pos : 0 < vE := Real.sqrt_pos.mpr (by positivity)

/-- The Euler ejection point displaced in the two bending coordinates. -/
def bend (y d : ℝ) : State := ⟨0, y, vE, 0, 0, d⟩

lemma bend_zero : bend 0 0 = Eplus := rfl

/-- `∂y'/∂y = -v_E`. -/
theorem hasDerivAt_bend_yy : HasDerivAt (fun y => (bend y 0).field.y) (-vE) 0 := by
  have h : (fun y => (bend y 0).field.y) = fun y => -vE * y := by
    funext y; simp only [bend, State.field]; ring
  rw [h]
  simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-vE)

/-- `∂y'/∂d = 1`. -/
theorem hasDerivAt_bend_yd : HasDerivAt (fun d => (bend 0 d).field.y) 1 0 := by
  have h : (fun d => (bend 0 d).field.y) = fun d => d := by
    funext d; simp only [bend, State.field]; ring
  rw [h]
  exact hasDerivAt_id 0

/-- `∂d'/∂d = v_E / 2`. -/
theorem hasDerivAt_bend_dd : HasDerivAt (fun d => (bend 0 d).field.d) (vE / 2) 0 := by
  have h : (fun d => (bend 0 d).field.d) = fun d => vE / 2 * d := by
    funext d; simp only [bend, State.field, State.F2i, State.v, State.N]; ring
  rw [h]
  simpa using (hasDerivAt_id (0 : ℝ)).const_mul (vE / 2)

/-- `∂d'/∂y = -6√2`. -/
theorem hasDerivAt_bend_dy : HasDerivAt (fun y => (bend y 0).field.d) (-(6 * √2)) 0 := by
  -- the component is `y * g y` with `g` differentiable
  set g : ℝ → ℝ := fun y =>
    (-a0 ^ 2 * ((bend y 0).N * (bend y 0).rN)) * ((bend y 0).iP ^ 3 + (bend y 0).iM ^ 3) with hg
  have hform : (fun y => (bend y 0).field.d) = fun y => id y * g y := by
    funext y
    have h1 : (bend y 0).y = y := rfl
    have h2 : (bend y 0).d = 0 := rfl
    have h3 : (bend y 0).c = 0 := rfl
    have h4 : (bend y 0).b = 0 := rfl
    simp only [hg, State.field, State.F2i, h1, h2, h3, h4, id]
    ring
  have hN : DifferentiableAt ℝ (fun y => (bend y 0).N) 0 := by
    simp only [State.N, bend]; fun_prop
  have hrN : DifferentiableAt ℝ (fun y => (bend y 0).rN) 0 := by
    have := hN.sqrt (bend 0 0).N_pos.ne'
    simpa only [State.rN] using this
  have hP : DifferentiableAt ℝ (fun y => (bend y 0).P) 0 := by
    simp only [State.P, bend]; fun_prop
  have hM : DifferentiableAt ℝ (fun y => (bend y 0).M) 0 := by
    simp only [State.M, bend]; fun_prop
  have hP0 : (bend 0 0).P ≠ 0 := by
    rw [bend_zero, Eplus_P]; exact (pow_pos b0_pos 2).ne'
  have hM0 : (bend 0 0).M ≠ 0 := by
    rw [bend_zero, Eplus_M]; exact (pow_pos b0_pos 2).ne'
  have hiP : DifferentiableAt ℝ (fun y => (bend y 0).iP) 0 := by
    have := (hP.sqrt hP0).inv (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (by rw [bend_zero, Eplus_P]; positivity) (Ne.symm hP0)))
    simp only [State.iP]; exact this
  have hiM : DifferentiableAt ℝ (fun y => (bend y 0).iM) 0 := by
    have := (hM.sqrt hM0).inv (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (by rw [bend_zero, Eplus_M]; positivity) (Ne.symm hM0)))
    simp only [State.iM]; exact this
  have hgd : DifferentiableAt ℝ g 0 :=
    ((differentiableAt_const _).mul (hN.mul hrN)).mul ((hiP.pow 3).add (hiM.pow 3))
  have h := (hasDerivAt_id (0 : ℝ)).mul hgd.hasDerivAt
  rw [hform]
  convert h using 1
  all_goals try rfl
  simp only [id, zero_mul, add_zero, one_mul]
  show -(6 * √2) = (-a0 ^ 2 * (Eplus.N * Eplus.rN)) * (Eplus.iP ^ 3 + Eplus.iM ^ 3)
  rw [Eplus_N, Eplus_rN, Eplus_iP, Eplus_iM]
  linear_combination (2 * (√2) ^ 3) * a0_sq + (3 * √2) * sqrt_two_sq

/-- **Spiralling at the Euler ejection point.** For the bending block
`[[-v_E, 1], [-6√2, v_E / 2]]` the trace is negative and the discriminant `T² - 4 D` is negative:
a stable focus, with eigenvalues `-v_E/4 ± i ω`. -/
theorem spiral_at_Eplus :
    -vE + vE / 2 < 0 ∧ (-vE + vE / 2) ^ 2 < 4 * (-vE * (vE / 2) - 1 * (-(6 * √2))) := by
  have h1 := vE_sq
  have h2 := vE_pos
  have h3 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · linarith
  · nlinarith

end

end CollinearScattering.Reduced

namespace CollinearScattering

open Matrix Finset

variable {n : ℕ}

/-- **Persistence of a nondegenerate zero under a Lipschitz-small perturbation.** `F₀` has slopes
`A₀` with `|1 - C A₀| ≤ Z₀` on the box; the perturbation `E` has slopes `A_E` with
`|C A_E| ≤ S`; and `|(C F₀ c) i| + |(C E c) i| + Σ j, (Z₀ + S) i j * r j < r i`. Then `F₀ + E`
has exactly one zero in the box. -/
theorem exists_unique_zero_of_perturbation
    (F₀ E : (Fin n → ℝ) → (Fin n → ℝ)) (c r : Fin n → ℝ) (C Z₀ S : Matrix (Fin n) (Fin n) ℝ)
    (hr : ∀ i, 0 < r i)
    (hslope₀ : ∀ x ∈ Box c r, ∀ y ∈ Box c r, ∃ A : Matrix (Fin n) (Fin n) ℝ,
      F₀ x - F₀ y = A *ᵥ (x - y) ∧ ∀ i j, |(1 - C * A) i j| ≤ Z₀ i j)
    (hslopeE : ∀ x ∈ Box c r, ∀ y ∈ Box c r, ∃ A : Matrix (Fin n) (Fin n) ℝ,
      E x - E y = A *ᵥ (x - y) ∧ ∀ i j, |(C * A) i j| ≤ S i j)
    (htest : ∀ i, |(C *ᵥ F₀ c) i| + |(C *ᵥ E c) i| + ∑ j, (Z₀ + S) i j * r j < r i) :
    ∃! x, x ∈ Box c r ∧ (F₀ + E) x = 0 := by
  apply exists_unique_zero_of_krawczyk (F₀ + E) c r C (Z₀ + S) hr
  · intro x hx y hy
    obtain ⟨A₀, hA₀, hZ₀⟩ := hslope₀ x hx y hy
    obtain ⟨AE, hAE, hS⟩ := hslopeE x hx y hy
    refine ⟨A₀ + AE, ?_, ?_⟩
    · simp only [Pi.add_apply]
      rw [Matrix.add_mulVec, ← hA₀, ← hAE]; abel
    · intro i j
      have h1 : (1 - C * (A₀ + AE)) i j = (1 - C * A₀) i j - (C * AE) i j := by
        rw [Matrix.mul_add]; simp [Matrix.sub_apply, Matrix.add_apply]; ring
      rw [h1]
      calc |(1 - C * A₀) i j - (C * AE) i j| ≤ |(1 - C * A₀) i j| + |(C * AE) i j| := abs_sub _ _
        _ ≤ Z₀ i j + S i j := add_le_add (hZ₀ i j) (hS i j)
        _ = (Z₀ + S) i j := rfl
  · intro i
    have h1 : (C *ᵥ (F₀ + E) c) i = (C *ᵥ F₀ c) i + (C *ᵥ E c) i := by
      simp only [Pi.add_apply]; rw [Matrix.mulVec_add]; rfl
    rw [h1]
    calc |(C *ᵥ F₀ c) i + (C *ᵥ E c) i| + ∑ j, (Z₀ + S) i j * r j
        ≤ |(C *ᵥ F₀ c) i| + |(C *ᵥ E c) i| + ∑ j, (Z₀ + S) i j * r j := by
          gcongr; exact abs_add_le _ _
      _ < r i := htest i

end CollinearScattering
