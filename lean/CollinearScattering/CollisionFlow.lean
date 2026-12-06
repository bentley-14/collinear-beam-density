import CollinearScattering.CollisionManifold

/-!
# The dynamics near triple collision: angular momentum and the radial velocity

Two laws of the reduced equations of `CollisionManifold.lean` that the special-paths argument
uses throughout:

* the scaled angular momentum `ℓ = Im(β₁ + conj ζ β₂) / N` satisfies `ℓ' = -(v/2) ℓ`
  (`IsSol.hasDerivAt_ell`), so its vanishing is invariant along a solution
  (`IsSol.ell_eq_zero_iff`). At a rest point `ℓ` is one of the coordinates transverse to the
  shape, with exponent `-v/2`: unstable at the collision points (`v < 0`), stable at the
  ejection points (`v > 0`);
* the radial velocity satisfies `v' = G/N + ℓ²/2 + |ζ'|²/(2N²)` (`IsSol.hasDerivAt_v`), so on the
  collision manifold `G = 0` it never decreases (`IsSol.monotone_v`). This is McGehee's
  observation that the flow on the collision manifold is gradient-like. Along a connecting orbit
  `v` rises from `-√6` to `√(5√2)` (`IsConnecting.v_mem_Icc`).

The two algebraic facts behind them are the vanishing of the torque (`State.torque`) and Euler's
identity for the homogeneous potential (`State.euler_identity`).
-/

namespace CollinearScattering.Reduced

noncomputable section

open Real Filter Topology

namespace State

variable (s : State)

/-- The scaled angular momentum `ℓ = Im(β₁ + conj ζ β₂) / N`. -/
def ell : ℝ := (s.b + s.x * s.d - s.y * s.c) / s.N

/-- Along the field, `N' = 2 N (v - Re β₁)`. -/
lemma N_field : 2 * s.x * s.field.x + 2 * s.y * s.field.y = 2 * s.N * (s.v - s.a) := by
  have hN0 : s.N ≠ 0 := s.N_pos.ne'
  simp only [State.field, State.v]
  field_simp
  simp only [State.N]
  ring

/-- The forces exert no torque: `Im(F₁ + conj ζ F₂) = 0`. -/
lemma torque : s.F1i + s.x * s.F2i - s.y * s.F2r = 0 := by
  simp only [F1i, F2i, F2r]
  ring

/-- Euler's identity for the potential, homogeneous of degree `-1`:
`Re(F₁ + conj ζ F₂) = -(b0 + P^(-1/2) + M^(-1/2))`. -/
lemma euler_identity (hP : 0 < s.P) (hM : 0 < s.M) :
    s.F1r + s.x * s.F2r + s.y * s.F2i = -(b0 + s.iP + s.iM) := by
  have e4P := s.iP_eq hP
  have e4M := s.iM_eq hM
  simp only [State.P] at e4P
  simp only [State.M] at e4M
  simp only [F1r, F2r, F2i]
  linear_combination e4P + e4M

/-- The derivative of `ℓ` along a curve whose components have derivatives `dx, …`. -/
def elldot (dx dy db dc dd : ℝ) : ℝ :=
  (db + (dx * s.d + s.x * dd) - (dy * s.c + s.y * dc)) / s.N
    - (s.b + s.x * s.d - s.y * s.c) * (2 * s.x * dx + 2 * s.y * dy) / s.N ^ 2

/-- Along the field, `ℓ' = -(v/2) ℓ` (algebraic form). -/
theorem elldot_field :
    s.elldot s.field.x s.field.y s.field.b s.field.c s.field.d = -(s.v / 2) * s.ell := by
  have hN0 : s.N ≠ 0 := s.N_pos.ne'
  have e1 := s.N_field
  have tq := s.torque
  have key : s.field.b + (s.field.x * s.d + s.x * s.field.d) - (s.field.y * s.c + s.y * s.field.c)
      = (3 / 2 * s.v - 2 * s.a) * (s.b + s.x * s.d - s.y * s.c) := by
    simp only [State.field]
    linear_combination (s.N * s.rN) * tq
  simp only [elldot, ell]
  rw [key, e1]
  field_simp
  ring

/-- The derivative of `v` along a curve whose components have derivatives `dx, …`. -/
def vdot (dx dy da dc dd : ℝ) : ℝ :=
  (da + (dx * s.c + s.x * dc) + (dy * s.d + s.y * dd)) / s.N
    - (s.a + s.x * s.c + s.y * s.d) * (2 * s.x * dx + 2 * s.y * dy) / s.N ^ 2

/-- Along the field, `v' = G/N + ℓ²/2 + |ζ'|²/(2N²)` (algebraic form). The last two terms come
from Lagrange's identity `(|β₁|² + |β₂|²)(1 + |ζ|²) = |β₁ + conj ζ β₂|² + |β₂ - ζ β₁|²`. -/
theorem vdot_field (hP : 0 < s.P) (hM : 0 < s.M) :
    s.vdot s.field.x s.field.y s.field.a s.field.c s.field.d
      = s.G / s.N + s.ell ^ 2 / 2 + (s.field.x ^ 2 + s.field.y ^ 2) / (2 * s.N ^ 2) := by
  have hN0 : s.N ≠ 0 := s.N_pos.ne'
  have e1 := s.N_field
  have eu := s.euler_identity hP hM
  have key : s.field.a + (s.field.x * s.c + s.x * s.field.c) + (s.field.y * s.d + s.y * s.field.d)
      = s.G + (s.a ^ 2 + s.b ^ 2 + s.c ^ 2 + s.d ^ 2) / 2
        + (3 / 2 * s.v - 2 * s.a) * (s.a + s.x * s.c + s.y * s.d) := by
    simp only [State.field, State.G]
    linear_combination (s.N * s.rN) * eu
  simp only [vdot]
  rw [key, e1]
  simp only [ell, State.field, State.v]
  field_simp
  simp only [State.N]
  ring

end State

/-- Differentiation of `N` along a curve of states. -/
lemma hasDerivAt_N_of_components {q : ℝ → State} {t dx dy : ℝ}
    (hx : HasDerivAt (fun t => (q t).x) dx t) (hy : HasDerivAt (fun t => (q t).y) dy t) :
    HasDerivAt (fun t => (q t).N) (2 * (q t).x * dx + 2 * (q t).y * dy) t := by
  have h1 := ((hx.pow 2).const_add 1).add (hy.pow 2)
  simp only [State.N]
  convert h1 using 1
  all_goals try rfl
  norm_num

/-- Differentiation of `ℓ` along a curve of states. -/
theorem hasDerivAt_ell_of_components {q : ℝ → State} {t dx dy db dc dd : ℝ}
    (hx : HasDerivAt (fun t => (q t).x) dx t) (hy : HasDerivAt (fun t => (q t).y) dy t)
    (hb : HasDerivAt (fun t => (q t).b) db t) (hc : HasDerivAt (fun t => (q t).c) dc t)
    (hd : HasDerivAt (fun t => (q t).d) dd t) :
    HasDerivAt (fun t => (q t).ell) ((q t).elldot dx dy db dc dd) t := by
  have hN0 : (q t).N ≠ 0 := (q t).N_pos.ne'
  have hN := hasDerivAt_N_of_components hx hy
  have hL := (hb.add (hx.mul hd)).sub (hy.mul hc)
  have h1 := hL.div hN hN0
  show HasDerivAt (fun t => ((q t).b + (q t).x * (q t).d - (q t).y * (q t).c) / (q t).N) _ t
  convert h1 using 1
  all_goals try rfl
  simp only [State.elldot, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  field_simp

/-- Differentiation of `v` along a curve of states. -/
theorem hasDerivAt_v_of_components {q : ℝ → State} {t dx dy da dc dd : ℝ}
    (hx : HasDerivAt (fun t => (q t).x) dx t) (hy : HasDerivAt (fun t => (q t).y) dy t)
    (ha : HasDerivAt (fun t => (q t).a) da t) (hc : HasDerivAt (fun t => (q t).c) dc t)
    (hd : HasDerivAt (fun t => (q t).d) dd t) :
    HasDerivAt (fun t => (q t).v) ((q t).vdot dx dy da dc dd) t := by
  have hN0 : (q t).N ≠ 0 := (q t).N_pos.ne'
  have hN := hasDerivAt_N_of_components hx hy
  have hL := (ha.add (hx.mul hc)).add (hy.mul hd)
  have h1 := hL.div hN hN0
  show HasDerivAt (fun t => ((q t).a + (q t).x * (q t).c + (q t).y * (q t).d) / (q t).N) _ t
  convert h1 using 1
  all_goals try rfl
  simp only [State.vdot, Pi.add_apply, Pi.mul_apply]
  field_simp

/-- **The angular momentum law.** Along every solution, `ℓ' = -(v/2) ℓ`. -/
theorem IsSol.hasDerivAt_ell {q : ℝ → State} (h : IsSol q) (t : ℝ) :
    HasDerivAt (fun t => (q t).ell) (-((q t).v / 2) * (q t).ell) t := by
  have h1 := hasDerivAt_ell_of_components (h.hx t) (h.hy t) (h.hb t) (h.hc t) (h.hd t)
  rwa [State.elldot_field] at h1

/-- **The law of the radial velocity.** Along every solution,
`v' = G/N + ℓ²/2 + |ζ'|²/(2N²)`. -/
theorem IsSol.hasDerivAt_v {q : ℝ → State} (h : IsSol q) (t : ℝ) :
    HasDerivAt (fun t => (q t).v)
      ((q t).G / (q t).N + (q t).ell ^ 2 / 2
        + ((q t).field.x ^ 2 + (q t).field.y ^ 2) / (2 * (q t).N ^ 2)) t := by
  have h1 := hasDerivAt_v_of_components (h.hx t) (h.hy t) (h.ha t) (h.hc t) (h.hd t)
  rwa [State.vdot_field _ (h.reg t).1 (h.reg t).2] at h1

/-- The radial velocity is continuous along a solution. -/
lemma IsSol.continuous_v {q : ℝ → State} (h : IsSol q) : Continuous fun t => (q t).v :=
  continuous_iff_continuousAt.mpr fun t => (h.hasDerivAt_v t).continuousAt

/-- A scalar linear equation `f' = k f` with continuous coefficient: a solution that vanishes at
one time vanishes at all times. -/
theorem eq_zero_of_linear_ode {f k : ℝ → ℝ} (hk : Continuous k)
    (hf : ∀ u, HasDerivAt f (k u * f u) u) {t₀ : ℝ} (h0 : f t₀ = 0) (t : ℝ) : f t = 0 := by
  have hφd : ∀ u, HasDerivAt (fun u => f u ^ 2) (2 * k u * f u ^ 2) u := by
    intro u
    have h1 := (hf u).pow 2
    convert h1 using 1
    all_goals try rfl
    norm_num
    ring
  have hexp : ∀ c u : ℝ, HasDerivAt (fun u : ℝ => Real.exp (c * u)) (Real.exp (c * u) * c) u := by
    intro c u
    have h2 := ((hasDerivAt_id u).const_mul c).exp
    simpa using h2
  rcases le_total t₀ t with ht | ht
  · -- forward: exp(-2C u) f² does not increase on [t₀, t]
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (hk.continuousOn (s := Set.Icc t₀ t))
    have hχd : ∀ u, HasDerivAt (fun u => Real.exp (-(2 * C) * u) * f u ^ 2)
        (Real.exp (-(2 * C) * u) * ((2 * k u - 2 * C) * f u ^ 2)) u := by
      intro u
      have h3 := (hexp (-(2 * C)) u).mul (hφd u)
      convert h3 using 1
      all_goals try rfl
      ring
    have hanti : AntitoneOn (fun u => Real.exp (-(2 * C) * u) * f u ^ 2) (Set.Icc t₀ t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc t₀ t)
      · exact fun u _ => (hχd u).continuousAt.continuousWithinAt
      · exact fun u _ => (hχd u).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        rw [(hχd u).deriv]
        have h1 : k u ≤ C := hC ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩
        have h2 : 0 ≤ f u ^ 2 := sq_nonneg _
        have h3 : 0 < Real.exp (-(2 * C) * u) := Real.exp_pos _
        have h4 : (2 * k u - 2 * C) * f u ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) h2
        exact mul_nonpos_of_nonneg_of_nonpos h3.le h4
    have h5 := hanti (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    have hz : Real.exp (-(2 * C) * t₀) * f t₀ ^ 2 = 0 := by rw [h0]; ring
    have h5' : Real.exp (-(2 * C) * t) * f t ^ 2 ≤ 0 := le_trans h5 hz.le
    have h6 : f t ^ 2 ≤ 0 := by
      have h3 : 0 < Real.exp (-(2 * C) * t) := Real.exp_pos _
      by_contra hpos
      push_neg at hpos
      have := mul_pos h3 hpos
      linarith
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h6 (sq_nonneg _))
  · -- backward: exp(2C u) f² does not decrease on [t, t₀], where -k ≤ C
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (hk.neg.continuousOn (s := Set.Icc t t₀))
    have hχd : ∀ u, HasDerivAt (fun u => Real.exp (2 * C * u) * f u ^ 2)
        (Real.exp (2 * C * u) * ((2 * k u + 2 * C) * f u ^ 2)) u := by
      intro u
      have h3 := (hexp (2 * C) u).mul (hφd u)
      convert h3 using 1
      all_goals try rfl
      ring
    have hmono : MonotoneOn (fun u => Real.exp (2 * C * u) * f u ^ 2) (Set.Icc t t₀) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc t t₀)
      · exact fun u _ => (hχd u).continuousAt.continuousWithinAt
      · exact fun u _ => (hχd u).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        rw [(hχd u).deriv]
        have h1 : -k u ≤ C := hC ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩
        have h2 : 0 ≤ f u ^ 2 := sq_nonneg _
        have h3 : 0 < Real.exp (2 * C * u) := Real.exp_pos _
        exact mul_nonneg h3.le (mul_nonneg (by linarith) h2)
    have h5 := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    have hz : Real.exp (2 * C * t₀) * f t₀ ^ 2 = 0 := by rw [h0]; ring
    have h5' : Real.exp (2 * C * t) * f t ^ 2 ≤ 0 := le_trans h5 hz.le
    have h6 : f t ^ 2 ≤ 0 := by
      have h3 : 0 < Real.exp (2 * C * t) := Real.exp_pos _
      by_contra hpos
      push_neg at hpos
      have := mul_pos h3 hpos
      linarith
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h6 (sq_nonneg _))

/-- **Zero angular momentum is invariant.** Along a solution the scaled angular momentum vanishes
at one time if and only if it vanishes at every time. -/
theorem IsSol.ell_eq_zero_iff {q : ℝ → State} (h : IsSol q) (t₀ t : ℝ) :
    (q t).ell = 0 ↔ (q t₀).ell = 0 := by
  have hk : Continuous fun u => -((q u).v / 2) := (h.continuous_v.div_const 2).neg
  exact ⟨fun h0 => eq_zero_of_linear_ode hk h.hasDerivAt_ell h0 t₀,
    fun h0 => eq_zero_of_linear_ode hk h.hasDerivAt_ell h0 t⟩

/-- **The flow on the collision manifold is gradient-like.** Along a solution with `G = 0` the
radial velocity does not decrease. -/
theorem IsSol.monotone_v {q : ℝ → State} (h : IsSol q) (hG : ∀ t, (q t).G = 0) :
    Monotone fun t => (q t).v := by
  apply monotone_of_deriv_nonneg
  · exact fun t => (h.hasDerivAt_v t).differentiableAt
  · intro t
    rw [(h.hasDerivAt_v t).deriv, hG t, zero_div, zero_add]
    positivity

/-- Along a connecting orbit the radial velocity does not decrease. -/
theorem IsConnecting.monotone_v {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (h : IsConnecting q ψ Δ) :
    Monotone fun t => (q t).v :=
  h.sol.monotone_v h.G_eq_zero

/-- Along a connecting orbit the radial velocity stays between its values at the two rest
points, `-√6` at the Lagrange collision point and `√(5√2)` at the Euler ejection point. -/
theorem IsConnecting.v_mem_Icc {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (h : IsConnecting q ψ Δ)
    (t : ℝ) : -√6 ≤ (q t).v ∧ (q t).v ≤ √(5 * √2) := by
  have h1 := h.left.tendsto_v
  have h2 := h.right.tendsto_v
  rw [Lminus_v] at h1
  rw [Eplus_v] at h2
  exact ⟨h.monotone_v.le_of_tendsto h1 t, h.monotone_v.ge_of_tendsto h2 t⟩

end

end CollinearScattering.Reduced
