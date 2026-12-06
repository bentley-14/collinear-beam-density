import Mathlib

/-!
# The dynamics near triple collision: the reduced equations of three equal masses

The equations in which the computer-assisted part of the density argument works
(`numerics/validated/red.py`; section 4 of the paper).
Jacobi vectors `Z1 = (q3 - q1)/√2`, `Z2 = √(3/2) q2` as complex numbers, time `τ` with
`dτ = r^(-3/2) dt`, and the scale- and rotation-invariant variables

  `ζ = Z2 / Z1 = x + i y`,  `β₁ = Z1' / Z1 = a + i b`,  `β₂ = Z2' / Z1 = c + i d`,  `ψ = arg Z1`.

This file defines the vector field, the energy relation `G` (the collision manifold is `G = 0`),
the solutions, the two rest points used in the argument, and the connecting orbits with their
rotation. It proves:

* the mirror symmetry `(ζ, β₁, β₂) ↦ (-conj ζ, conj β₁, -conj β₂)` and the time reversal map the
  field to itself, and solutions to solutions;
* the Lagrange collision point and the Euler ejection point are rest points;
* the set of rotations of the connecting orbits is invariant under change of sign.
-/

namespace CollinearScattering.Reduced

noncomputable section

open Real Filter Topology

/-- `a0 = √(3/2)`. -/
def a0 : ℝ := √(3 / 2)
/-- `b0 = √(1/2)`. -/
def b0 : ℝ := √(1 / 2)

lemma a0_sq : a0 ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
lemma b0_sq : b0 ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
lemma a0_pos : 0 < a0 := Real.sqrt_pos.mpr (by norm_num)
lemma b0_pos : 0 < b0 := Real.sqrt_pos.mpr (by norm_num)

/-- A state: `ζ = x + i y`, `β₁ = a + i b`, `β₂ = c + i d`. -/
@[ext] structure State where
  x : ℝ
  y : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace State

variable (s : State)

/-- `N = 1 + |ζ|²` (the moment of inertia divided by `|Z1|²`). -/
def N : ℝ := 1 + s.x ^ 2 + s.y ^ 2
/-- `P = |a0 ζ + b0|²`: the squared distance of bodies 1 and 2, up to a positive factor. -/
def P : ℝ := (a0 * s.x + b0) ^ 2 + (a0 * s.y) ^ 2
/-- `M = |a0 ζ - b0|²`: the squared distance of bodies 2 and 3, up to a positive factor. -/
def M : ℝ := (a0 * s.x - b0) ^ 2 + (a0 * s.y) ^ 2
def iP : ℝ := (√s.P)⁻¹
def iM : ℝ := (√s.M)⁻¹
def rN : ℝ := √s.N
/-- the radial velocity `v = r'/r` -/
def v : ℝ := (s.a + s.x * s.c + s.y * s.d) / s.N
def F1r : ℝ := -b0 - b0 * ((a0 * s.x + b0) * s.iP ^ 3 - (a0 * s.x - b0) * s.iM ^ 3)
def F1i : ℝ := -b0 * (a0 * s.y * s.iP ^ 3 - a0 * s.y * s.iM ^ 3)
def F2r : ℝ := -a0 * ((a0 * s.x + b0) * s.iP ^ 3 + (a0 * s.x - b0) * s.iM ^ 3)
def F2i : ℝ := -a0 * (a0 * s.y * s.iP ^ 3 + a0 * s.y * s.iM ^ 3)

/-- The reduced vector field:
`ζ' = β₂ - ζ β₁`, `β_j' = N^(3/2) F_j + (3/2) v β_j - β_j β₁`. -/
def field : State where
  x := s.c - (s.x * s.a - s.y * s.b)
  y := s.d - (s.x * s.b + s.y * s.a)
  a := s.N * s.rN * s.F1r + 3 / 2 * s.v * s.a - (s.a ^ 2 - s.b ^ 2)
  b := s.N * s.rN * s.F1i + 3 / 2 * s.v * s.b - 2 * s.a * s.b
  c := s.N * s.rN * s.F2r + 3 / 2 * s.v * s.c - (s.c * s.a - s.d * s.b)
  d := s.N * s.rN * s.F2i + 3 / 2 * s.v * s.d - (s.c * s.b + s.d * s.a)

/-- The energy relation; the collision manifold is `G = 0`. -/
def G : ℝ := (s.a ^ 2 + s.b ^ 2 + s.c ^ 2 + s.d ^ 2) / 2 - s.N * s.rN * (b0 + s.iP + s.iM)

/-- Body 2 does not coincide with body 1 or body 3. -/
def Regular : Prop := 0 < s.P ∧ 0 < s.M

/-- The mirror symmetry `(ζ, β₁, β₂) ↦ (-conj ζ, conj β₁, -conj β₂)`: reflection in a line
composed with the exchange of bodies 1 and 3. -/
def sym : State := ⟨-s.x, s.y, s.a, -s.b, -s.c, s.d⟩

/-- Reversal of the velocities. -/
def rev : State := ⟨s.x, s.y, -s.a, -s.b, -s.c, -s.d⟩

@[simp] lemma sym_N : s.sym.N = s.N := by simp [N, sym]
@[simp] lemma sym_P : s.sym.P = s.M := by simp only [P, M, sym]; ring
@[simp] lemma sym_M : s.sym.M = s.P := by simp only [P, M, sym]; ring
@[simp] lemma sym_iP : s.sym.iP = s.iM := by simp [iP, iM]
@[simp] lemma sym_iM : s.sym.iM = s.iP := by simp [iP, iM]
@[simp] lemma sym_rN : s.sym.rN = s.rN := by simp [rN]
@[simp] lemma sym_v : s.sym.v = s.v := by simp only [v, sym_N]; simp only [sym]; ring_nf
@[simp] lemma rev_N : s.rev.N = s.N := by simp [N, rev]
@[simp] lemma rev_P : s.rev.P = s.P := by simp [P, rev]
@[simp] lemma rev_M : s.rev.M = s.M := by simp [M, rev]
@[simp] lemma rev_iP : s.rev.iP = s.iP := by simp [iP]
@[simp] lemma rev_iM : s.rev.iM = s.iM := by simp [iM]
@[simp] lemma rev_rN : s.rev.rN = s.rN := by simp [rN]
lemma rev_v : s.rev.v = -s.v := by simp only [v, rev_N]; simp only [rev]; ring

/-- The field commutes with the mirror symmetry. -/
theorem field_sym : s.sym.field = s.field.sym := by
  ext
  · simp only [field, sym]; ring
  · simp only [field, sym]; ring
  · simp only [field, sym_N, sym_rN, sym_v, F1r, sym_iP, sym_iM]; simp only [sym]; ring
  · simp only [field, sym_N, sym_rN, sym_v, F1i, sym_iP, sym_iM]; simp only [sym]; ring
  · simp only [field, sym_N, sym_rN, sym_v, F2r, sym_iP, sym_iM]; simp only [sym]; ring
  · simp only [field, sym_N, sym_rN, sym_v, F2i, sym_iP, sym_iM]; simp only [sym]; ring

/-- Under reversal of the velocities the field changes as the derivative of a reversed curve. -/
theorem field_rev : s.rev.field =
    ⟨-s.field.x, -s.field.y, s.field.a, s.field.b, s.field.c, s.field.d⟩ := by
  ext
  · simp only [field, rev]; ring
  · simp only [field, rev]; ring
  · simp only [field, rev_N, rev_rN, rev_v, F1r, rev_iP, rev_iM]; simp only [rev]; ring
  · simp only [field, rev_N, rev_rN, rev_v, F1i, rev_iP, rev_iM]; simp only [rev]; ring
  · simp only [field, rev_N, rev_rN, rev_v, F2r, rev_iP, rev_iM]; simp only [rev]; ring
  · simp only [field, rev_N, rev_rN, rev_v, F2i, rev_iP, rev_iM]; simp only [rev]; ring

lemma sym_regular (h : s.Regular) : s.sym.Regular := by
  simpa [Regular, and_comm] using h

lemma rev_regular (h : s.Regular) : s.rev.Regular := by
  simpa [Regular] using h

end State

/-- A solution of the reduced equations, defined for all time, without collision of body 2 with
body 1 or 3 (a collision of 1 and 3 would be `ζ = ∞`, which is not a state). -/
structure IsSol (q : ℝ → State) : Prop where
  reg : ∀ t, (q t).Regular
  hx : ∀ t, HasDerivAt (fun t => (q t).x) (q t).field.x t
  hy : ∀ t, HasDerivAt (fun t => (q t).y) (q t).field.y t
  ha : ∀ t, HasDerivAt (fun t => (q t).a) (q t).field.a t
  hb : ∀ t, HasDerivAt (fun t => (q t).b) (q t).field.b t
  hc : ∀ t, HasDerivAt (fun t => (q t).c) (q t).field.c t
  hd : ∀ t, HasDerivAt (fun t => (q t).d) (q t).field.d t

/-- The mirror image of a solution is a solution. -/
theorem IsSol.sym {q : ℝ → State} (h : IsSol q) : IsSol fun t => (q t).sym where
  reg t := (q t).sym_regular (h.reg t)
  hx t := by rw [State.field_sym]; exact (h.hx t).neg
  hy t := by rw [State.field_sym]; exact h.hy t
  ha t := by rw [State.field_sym]; exact h.ha t
  hb t := by rw [State.field_sym]; exact (h.hb t).neg
  hc t := by rw [State.field_sym]; exact (h.hc t).neg
  hd t := by rw [State.field_sym]; exact h.hd t

/-- The time reversal of a solution is a solution. -/
theorem IsSol.rev {q : ℝ → State} (h : IsSol q) : IsSol fun t => (q (-t)).rev where
  reg t := (q (-t)).rev_regular (h.reg (-t))
  hx t := by
    rw [State.field_rev]
    have := (h.hx (-t)).scomp t (hasDerivAt_neg t)
    convert this using 1 <;> first | rfl | simp [Function.comp_def]
  hy t := by
    rw [State.field_rev]
    have := (h.hy (-t)).scomp t (hasDerivAt_neg t)
    convert this using 1 <;> first | rfl | simp [Function.comp_def]
  ha t := by
    rw [State.field_rev]
    have := ((h.ha (-t)).scomp t (hasDerivAt_neg t)).neg
    convert this using 1 <;> first | rfl | simp [Function.comp_def]
  hb t := by
    rw [State.field_rev]
    have := ((h.hb (-t)).scomp t (hasDerivAt_neg t)).neg
    convert this using 1 <;> first | rfl | simp [Function.comp_def]
  hc t := by
    rw [State.field_rev]
    have := ((h.hc (-t)).scomp t (hasDerivAt_neg t)).neg
    convert this using 1 <;> first | rfl | simp [Function.comp_def]
  hd t := by
    rw [State.field_rev]
    have := ((h.hd (-t)).scomp t (hasDerivAt_neg t)).neg
    convert this using 1 <;> first | rfl | simp [Function.comp_def]

/-- The Lagrange collision point: equilateral shape `ζ = -i`, radial velocity `v = -√6`. -/
def Lminus : State := ⟨0, -1, -√6, 0, 0, √6⟩

/-- The Euler ejection point with body 2 in the middle: `ζ = 0`, `v = √(5√2)`. -/
def Eplus : State := ⟨0, 0, √(5 * √2), 0, 0, 0⟩

/-- Convergence of a curve of states, component by component. -/
def TendstoState (q : ℝ → State) (l : Filter ℝ) (s : State) : Prop :=
  Tendsto (fun t => (q t).x) l (𝓝 s.x) ∧ Tendsto (fun t => (q t).y) l (𝓝 s.y) ∧
  Tendsto (fun t => (q t).a) l (𝓝 s.a) ∧ Tendsto (fun t => (q t).b) l (𝓝 s.b) ∧
  Tendsto (fun t => (q t).c) l (𝓝 s.c) ∧ Tendsto (fun t => (q t).d) l (𝓝 s.d)

lemma Lminus_sym : Lminus.sym = Lminus := by simp [Lminus, State.sym]
lemma Eplus_sym : Eplus.sym = Eplus := by simp [Eplus, State.sym]

lemma TendstoState.sym {q : ℝ → State} {l : Filter ℝ} {s : State} (h : TendstoState q l s) :
    TendstoState (fun t => (q t).sym) l s.sym := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1.neg, h2, h3, h4.neg, h5.neg, h6⟩

/-- A connecting orbit from the Lagrange collision point to the Euler ejection point, with the
angle `ψ = arg Z1` along it (`ψ' = Im β₁`) and its total change `Δ`, the rotation. -/
structure IsConnecting (q : ℝ → State) (ψ : ℝ → ℝ) (Δ : ℝ) : Prop where
  sol : IsSol q
  left : TendstoState q atBot Lminus
  right : TendstoState q atTop Eplus
  hψ : ∀ t, HasDerivAt ψ (q t).b t
  rot : ∃ ψm ψp : ℝ, Tendsto ψ atBot (𝓝 ψm) ∧ Tendsto ψ atTop (𝓝 ψp) ∧ Δ = ψp - ψm

/-- The rotations of the connecting orbits. -/
def Rotations : Set ℝ := {Δ | ∃ q ψ, IsConnecting q ψ Δ}

/-- **The set of rotations is symmetric.** The mirror image of a connecting orbit is a
connecting orbit with the opposite rotation. -/
theorem neg_mem_Rotations {Δ : ℝ} (h : Δ ∈ Rotations) : -Δ ∈ Rotations := by
  obtain ⟨q, ψ, hq⟩ := h
  refine ⟨fun t => (q t).sym, fun t => -ψ t, ?_⟩
  obtain ⟨ψm, ψp, hm, hp, hΔ⟩ := hq.rot
  refine ⟨hq.sol.sym, ?_, ?_, fun t => (hq.hψ t).neg, -ψm, -ψp, hm.neg, hp.neg, by rw [hΔ]; ring⟩
  · have := hq.left.sym; rwa [Lminus_sym] at this
  · have := hq.right.sym; rwa [Eplus_sym] at this

/-! ## The two rest points -/

lemma sqrt_two_sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma inv_sqrt_two : (√2 : ℝ)⁻¹ = √2 / 2 := by
  have h : (√2 : ℝ) * (√2 / 2) = 1 := by nlinarith [sqrt_two_sq]
  exact inv_eq_of_mul_eq_one_right h

lemma b0_eq : b0 = √2 / 2 := by
  unfold b0
  rw [show (1 : ℝ) / 2 = (√2 / 2) ^ 2 by nlinarith [sqrt_two_sq]]
  exact Real.sqrt_sq (by positivity)

lemma Lminus_N : Lminus.N = 2 := by norm_num [State.N, Lminus]
lemma Lminus_P : Lminus.P = 2 := by
  simp only [State.P, Lminus]; linear_combination a0_sq + b0_sq
lemma Lminus_M : Lminus.M = 2 := by
  simp only [State.M, Lminus]; linear_combination a0_sq + b0_sq
lemma Lminus_rN : Lminus.rN = √2 := by simp only [State.rN, Lminus_N]
lemma Lminus_iP : Lminus.iP = √2 / 2 := by simp only [State.iP, Lminus_P, inv_sqrt_two]
lemma Lminus_iM : Lminus.iM = √2 / 2 := by simp only [State.iM, Lminus_M, inv_sqrt_two]
lemma Lminus_v : Lminus.v = -√6 := by
  simp only [State.v, Lminus_N]; simp only [Lminus]; ring
lemma Lminus_regular : Lminus.Regular := by
  simp only [State.Regular, Lminus_P, Lminus_M]; norm_num

/-- The Lagrange collision point is a rest point. -/
theorem field_Lminus : Lminus.field = ⟨0, 0, 0, 0, 0, 0⟩ := by
  have hr2 := sqrt_two_sq
  have hs6 : (√6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  ext
  · simp [State.field, Lminus]
  · simp [State.field, Lminus]
  · simp only [State.field, State.F1r, Lminus_N, Lminus_rN, Lminus_iP, Lminus_iM, Lminus_v, b0_eq]
    simp only [Lminus]
    linear_combination (-(1 / 8) * ((√2) ^ 4 + 2 * (√2) ^ 2 + 12)) * hr2 + (1 / 2) * hs6
  · simp only [State.field, State.F1i, Lminus_N, Lminus_rN, Lminus_iP, Lminus_iM, Lminus_v]
    simp only [Lminus]
    ring
  · simp only [State.field, State.F2r, Lminus_N, Lminus_rN, Lminus_iP, Lminus_iM, Lminus_v]
    simp only [Lminus]
    ring
  · simp only [State.field, State.F2i, Lminus_N, Lminus_rN, Lminus_iP, Lminus_iM, Lminus_v]
    simp only [Lminus]
    linear_combination ((√2) ^ 4 / 2) * a0_sq + (3 / 4) * ((√2) ^ 2 + 2) * hr2 - (1 / 2) * hs6

lemma Eplus_N : Eplus.N = 1 := by norm_num [State.N, Eplus]
lemma Eplus_P : Eplus.P = b0 ^ 2 := by simp only [State.P, Eplus]; ring
lemma Eplus_M : Eplus.M = b0 ^ 2 := by simp only [State.M, Eplus]; ring
lemma Eplus_rN : Eplus.rN = 1 := by simp [State.rN, Eplus_N]
lemma Eplus_iP : Eplus.iP = √2 := by
  simp only [State.iP, Eplus_P]
  rw [Real.sqrt_sq b0_pos.le, b0_eq]
  have h : (√2 / 2 : ℝ) * √2 = 1 := by nlinarith [sqrt_two_sq]
  exact inv_eq_of_mul_eq_one_right h
lemma Eplus_iM : Eplus.iM = √2 := by
  simp only [State.iM, Eplus_M]
  rw [Real.sqrt_sq b0_pos.le, b0_eq]
  have h : (√2 / 2 : ℝ) * √2 = 1 := by nlinarith [sqrt_two_sq]
  exact inv_eq_of_mul_eq_one_right h
lemma Eplus_v : Eplus.v = √(5 * √2) := by
  simp only [State.v, Eplus_N]; simp only [Eplus]; ring

/-- The Euler ejection point is a rest point. -/
theorem field_Eplus : Eplus.field = ⟨0, 0, 0, 0, 0, 0⟩ := by
  have hr2 := sqrt_two_sq
  have he : (√(5 * √2) : ℝ) ^ 2 = 5 * √2 := Real.sq_sqrt (by positivity)
  ext
  · simp [State.field, Eplus]
  · simp [State.field, Eplus]
  · simp only [State.field, State.F1r, Eplus_N, Eplus_rN, Eplus_iP, Eplus_iM, Eplus_v, b0_eq]
    simp only [Eplus]
    linear_combination (1 / 2) * he - (√2 / 2) * ((√2) ^ 2 + 2) * hr2
  · simp only [State.field, State.F1i, Eplus_N, Eplus_rN, Eplus_iP, Eplus_iM, Eplus_v]
    simp only [Eplus]
    ring
  · simp only [State.field, State.F2r, Eplus_N, Eplus_rN, Eplus_iP, Eplus_iM, Eplus_v]
    simp only [Eplus]
    ring
  · simp only [State.field, State.F2i, Eplus_N, Eplus_rN, Eplus_iP, Eplus_iM, Eplus_v]
    simp only [Eplus]
    ring

/-- The Lagrange collision point lies on the collision manifold. -/
theorem G_Lminus : Lminus.G = 0 := by
  have hr2 := sqrt_two_sq
  have hs6 : (√6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  simp only [State.G, Lminus_N, Lminus_rN, Lminus_iP, Lminus_iM, b0_eq]
  simp only [Lminus]
  linear_combination (-3 : ℝ) * hr2 + hs6

/-! ## The energy law -/

namespace State

variable (s : State)

lemma N_pos : 0 < s.N := by unfold N; positivity
lemma rN_pos : 0 < s.rN := Real.sqrt_pos.mpr s.N_pos
lemma rN_sq : s.rN ^ 2 = s.N := Real.sq_sqrt s.N_pos.le

/-- `P^(-1/2) = P · P^(-3/2)`. -/
lemma iP_eq (h : 0 < s.P) : s.iP = s.P * s.iP ^ 3 := by
  have h1 : √s.P ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have h2 : √s.P ^ 2 = s.P := Real.sq_sqrt h.le
  have hu : (√s.P)⁻¹ * √s.P = 1 := inv_mul_cancel₀ h1
  have h3 : s.P * (√s.P)⁻¹ ^ 3 = (√s.P)⁻¹ := by
    calc s.P * (√s.P)⁻¹ ^ 3 = √s.P ^ 2 * (√s.P)⁻¹ ^ 3 := by rw [h2]
      _ = ((√s.P)⁻¹ * √s.P) ^ 2 * (√s.P)⁻¹ := by ring
      _ = (√s.P)⁻¹ := by rw [hu]; ring
  exact h3.symm

lemma iM_eq (h : 0 < s.M) : s.iM = s.M * s.iM ^ 3 := by
  have h1 : √s.M ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have h2 : √s.M ^ 2 = s.M := Real.sq_sqrt h.le
  have hu : (√s.M)⁻¹ * √s.M = 1 := inv_mul_cancel₀ h1
  have h3 : s.M * (√s.M)⁻¹ ^ 3 = (√s.M)⁻¹ := by
    calc s.M * (√s.M)⁻¹ ^ 3 = √s.M ^ 2 * (√s.M)⁻¹ ^ 3 := by rw [h2]
      _ = ((√s.M)⁻¹ * √s.M) ^ 2 * (√s.M)⁻¹ := by ring
      _ = (√s.M)⁻¹ := by rw [hu]; ring
  exact h3.symm

/-- The derivative of `G` along a curve whose components have derivatives `dx, …, dd`. -/
def Gdot (dx dy da db dc dd : ℝ) : ℝ :=
  (s.a * da + s.b * db + s.c * dc + s.d * dd)
    - 3 / 2 * s.rN * (2 * s.x * dx + 2 * s.y * dy) * (b0 + s.iP + s.iM)
    - s.N * s.rN *
      (-(1 / 2) * (2 * (a0 * s.x + b0) * (a0 * dx) + 2 * (a0 * s.y) * (a0 * dy)) * s.iP ^ 3
        + -(1 / 2) * (2 * (a0 * s.x - b0) * (a0 * dx) + 2 * (a0 * s.y) * (a0 * dy)) * s.iM ^ 3)

end State

/-- The algebraic heart of the energy law (a polynomial identity; `hP`, `hM` stand for
`P^(-3/2)`, `M^(-3/2)`). -/
lemma core_identity (x y a b c d A B hP hM : ℝ) :
    a * (-B - B * ((A * x + B) * hP - (A * x - B) * hM)) + b * (-B * (A * y * hP - A * y * hM))
      + c * (-A * ((A * x + B) * hP + (A * x - B) * hM)) + d * (-A * (A * y * hP + A * y * hM))
      + a * (B + ((A * x + B) ^ 2 + (A * y) ^ 2) * hP + ((A * x - B) ^ 2 + (A * y) ^ 2) * hM)
      + 1 / 2 * (2 * (A * x + B) * (A * (c - (x * a - y * b)))
          + 2 * (A * y) * (A * (d - (x * b + y * a)))) * hP
      + 1 / 2 * (2 * (A * x - B) * (A * (c - (x * a - y * b)))
          + 2 * (A * y) * (A * (d - (x * b + y * a)))) * hM = 0 := by
  ring

/-- Along the field, `G' = (3 v - 2 Re β₁) G` (algebraic form). -/
theorem State.Gdot_field (s : State) (hP : 0 < s.P) (hM : 0 < s.M) :
    s.Gdot s.field.x s.field.y s.field.a s.field.b s.field.c s.field.d
      = (3 * s.v - 2 * s.a) * s.G := by
  have hN0 : s.N ≠ 0 := s.N_pos.ne'
  have e1 : 2 * s.x * s.field.x + 2 * s.y * s.field.y = 2 * s.N * (s.v - s.a) := by
    simp only [State.field, State.v]
    field_simp
    simp only [State.N]
    ring
  have e4P := s.iP_eq hP
  have e4M := s.iM_eq hM
  simp only [State.P] at e4P
  simp only [State.M] at e4M
  have core := core_identity s.x s.y s.a s.b s.c s.d a0 b0 (s.iP ^ 3) (s.iM ^ 3)
  simp only [State.Gdot, State.G]
  rw [e1]
  simp only [State.field, State.F1r, State.F1i, State.F2r, State.F2i]
  linear_combination (s.N * s.rN) * core + (s.N * s.rN * s.a) * e4P + (s.N * s.rN * s.a) * e4M

/-- Differentiation of `G` along a curve of states. -/
theorem hasDerivAt_G_of_components {q : ℝ → State} {t dx dy da db dc dd : ℝ}
    (hx : HasDerivAt (fun t => (q t).x) dx t) (hy : HasDerivAt (fun t => (q t).y) dy t)
    (ha : HasDerivAt (fun t => (q t).a) da t) (hb : HasDerivAt (fun t => (q t).b) db t)
    (hc : HasDerivAt (fun t => (q t).c) dc t) (hd : HasDerivAt (fun t => (q t).d) dd t)
    (hP : 0 < (q t).P) (hM : 0 < (q t).M) :
    HasDerivAt (fun t => (q t).G) ((q t).Gdot dx dy da db dc dd) t := by
  have hN : HasDerivAt (fun t => (q t).N) (2 * (q t).x * dx + 2 * (q t).y * dy) t := by
    have h1 := ((hx.pow 2).const_add 1).add (hy.pow 2)
    simp only [State.N]
    convert h1 using 1
    all_goals try rfl
    norm_num
  have hPd : HasDerivAt (fun t => (q t).P)
      (2 * (a0 * (q t).x + b0) * (a0 * dx) + 2 * (a0 * (q t).y) * (a0 * dy)) t := by
    have h1 := (((hx.const_mul a0).add_const b0).pow 2).add ((hy.const_mul a0).pow 2)
    simp only [State.P]
    convert h1 using 1
    all_goals try rfl
    norm_num
  have hMd : HasDerivAt (fun t => (q t).M)
      (2 * (a0 * (q t).x - b0) * (a0 * dx) + 2 * (a0 * (q t).y) * (a0 * dy)) t := by
    have h1 := (((hx.const_mul a0).sub_const b0).pow 2).add ((hy.const_mul a0).pow 2)
    simp only [State.M]
    convert h1 using 1
    all_goals try rfl
    norm_num
  have hrN : HasDerivAt (fun t => (q t).rN)
      ((2 * (q t).x * dx + 2 * (q t).y * dy) / (2 * (q t).rN)) t := by
    have h1 := hN.sqrt (q t).N_pos.ne'
    simpa only [State.rN] using h1
  have hiP : HasDerivAt (fun t => (q t).iP)
      (-(1 / 2) * (2 * (a0 * (q t).x + b0) * (a0 * dx) + 2 * (a0 * (q t).y) * (a0 * dy))
        * (q t).iP ^ 3) t := by
    have hw : √(q t).P ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
    have h1 := (hPd.sqrt hP.ne').inv hw
    have h2 : √(q t).P ^ 2 = (q t).P := Real.sq_sqrt hP.le
    simp only [State.iP]
    convert h1 using 1
    all_goals try rfl
    field_simp
  have hiM : HasDerivAt (fun t => (q t).iM)
      (-(1 / 2) * (2 * (a0 * (q t).x - b0) * (a0 * dx) + 2 * (a0 * (q t).y) * (a0 * dy))
        * (q t).iM ^ 3) t := by
    have hw : √(q t).M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
    have h1 := (hMd.sqrt hM.ne').inv hw
    have h2 : √(q t).M ^ 2 = (q t).M := Real.sq_sqrt hM.le
    simp only [State.iM]
    convert h1 using 1
    all_goals try rfl
    field_simp
  have hK : HasDerivAt (fun t => ((q t).a ^ 2 + (q t).b ^ 2 + (q t).c ^ 2 + (q t).d ^ 2) / 2)
      ((q t).a * da + (q t).b * db + (q t).c * dc + (q t).d * dd) t := by
    have h1 := ((((ha.pow 2).add (hb.pow 2)).add (hc.pow 2)).add (hd.pow 2)).div_const 2
    convert h1 using 1
    all_goals try rfl
    norm_num
    ring
  have hNr : HasDerivAt (fun t => (q t).N * (q t).rN)
      (3 / 2 * (q t).rN * (2 * (q t).x * dx + 2 * (q t).y * dy)) t := by
    have h1 := hN.mul hrN
    convert h1 using 1
    all_goals try rfl
    have hr0 : (q t).rN ≠ 0 := (q t).rN_pos.ne'
    rw [← (q t).rN_sq]
    field_simp
    ring
  have hU := (hiP.const_add b0).add hiM
  have hG := hK.sub (hNr.mul hU)
  show HasDerivAt (fun t => ((q t).a ^ 2 + (q t).b ^ 2 + (q t).c ^ 2 + (q t).d ^ 2) / 2
    - (q t).N * (q t).rN * (b0 + (q t).iP + (q t).iM)) _ t
  convert hG using 1
  all_goals try rfl
  simp only [State.Gdot, Pi.add_apply]
  ring

/-- **The energy law.** Along every solution, `G' = (3 v - 2 Re β₁) G`. In particular the
collision manifold `G = 0` is invariant. -/
theorem IsSol.hasDerivAt_G {q : ℝ → State} (h : IsSol q) (t : ℝ) :
    HasDerivAt (fun t => (q t).G) ((3 * (q t).v - 2 * (q t).a) * (q t).G) t := by
  have h1 := hasDerivAt_G_of_components (h.hx t) (h.hy t) (h.ha t) (h.hb t) (h.hc t) (h.hd t)
    (h.reg t).1 (h.reg t).2
  rwa [State.Gdot_field _ (h.reg t).1 (h.reg t).2] at h1

/-! ## Orbits that leave the Lagrange collision point lie on the collision manifold -/

section limits

variable {q : ℝ → State} {l : Filter ℝ} {s : State}

lemma TendstoState.tendsto_N (h : TendstoState q l s) :
    Tendsto (fun t => (q t).N) l (𝓝 s.N) :=
  (tendsto_const_nhds.add (h.1.pow 2)).add (h.2.1.pow 2)

lemma TendstoState.tendsto_P (h : TendstoState q l s) :
    Tendsto (fun t => (q t).P) l (𝓝 s.P) :=
  (((h.1.const_mul a0).add_const b0).pow 2).add ((h.2.1.const_mul a0).pow 2)

lemma TendstoState.tendsto_M (h : TendstoState q l s) :
    Tendsto (fun t => (q t).M) l (𝓝 s.M) :=
  (((h.1.const_mul a0).sub_const b0).pow 2).add ((h.2.1.const_mul a0).pow 2)

lemma TendstoState.tendsto_rN (h : TendstoState q l s) :
    Tendsto (fun t => (q t).rN) l (𝓝 s.rN) :=
  h.tendsto_N.sqrt

lemma TendstoState.tendsto_iP (h : TendstoState q l s) (hs : 0 < s.P) :
    Tendsto (fun t => (q t).iP) l (𝓝 s.iP) :=
  h.tendsto_P.sqrt.inv₀ (Real.sqrt_pos.mpr hs).ne'

lemma TendstoState.tendsto_iM (h : TendstoState q l s) (hs : 0 < s.M) :
    Tendsto (fun t => (q t).iM) l (𝓝 s.iM) :=
  h.tendsto_M.sqrt.inv₀ (Real.sqrt_pos.mpr hs).ne'

lemma TendstoState.tendsto_v (h : TendstoState q l s) :
    Tendsto (fun t => (q t).v) l (𝓝 s.v) :=
  ((h.2.2.1.add (h.1.mul h.2.2.2.2.1)).add (h.2.1.mul h.2.2.2.2.2)).div h.tendsto_N s.N_pos.ne'

lemma TendstoState.tendsto_G (h : TendstoState q l s) (hs : s.Regular) :
    Tendsto (fun t => (q t).G) l (𝓝 s.G) :=
  (((((h.2.2.1.pow 2).add (h.2.2.2.1.pow 2)).add (h.2.2.2.2.1.pow 2)).add
    (h.2.2.2.2.2.pow 2)).div_const 2).sub
    ((h.tendsto_N.mul h.tendsto_rN).mul (((h.tendsto_iP hs.1).const_add b0).add (h.tendsto_iM hs.2)))

end limits

/-- The factor of the energy law is continuous along a solution. -/
lemma IsSol.continuous_factor {q : ℝ → State} (h : IsSol q) :
    Continuous fun t => 3 * (q t).v - 2 * (q t).a := by
  rw [continuous_iff_continuousAt]
  intro u
  have cx := (h.hx u).continuousAt
  have cy := (h.hy u).continuousAt
  have ca := (h.ha u).continuousAt
  have cc := (h.hc u).continuousAt
  have cd := (h.hd u).continuousAt
  have cN : ContinuousAt (fun t => (q t).N) u := (continuousAt_const.add (cx.pow 2)).add (cy.pow 2)
  have cv : ContinuousAt (fun t => (q t).v) u :=
    ((ca.add (cx.mul cc)).add (cy.mul cd)).div cN (q u).N_pos.ne'
  exact (continuousAt_const.mul cv).sub (continuousAt_const.mul ca)

/-- **A solution that tends to the Lagrange collision point in the past lies on the collision
manifold.** (The factor of the energy law is `-√6` at that point, so a nonzero `G` would grow
without bound backward in time, while `G` tends to `0`.) -/
theorem IsSol.G_eq_zero_of_tendsto_Lminus {q : ℝ → State} (h : IsSol q)
    (hl : TendstoState q atBot Lminus) (t : ℝ) : (q t).G = 0 := by
  -- φ = G², with φ' = 2 c φ
  have hφd : ∀ u, HasDerivAt (fun u => (q u).G ^ 2)
      (2 * (3 * (q u).v - 2 * (q u).a) * (q u).G ^ 2) u := by
    intro u
    have h1 := (h.hasDerivAt_G u).pow 2
    convert h1 using 1
    all_goals try rfl
    norm_num
    ring
  have hφ0 : Tendsto (fun u => (q u).G ^ 2) atBot (𝓝 0) := by
    have h1 := (hl.tendsto_G Lminus_regular).pow 2
    rw [G_Lminus] at h1
    simpa using h1
  have hc_lim : Tendsto (fun u => 3 * (q u).v - 2 * (q u).a) atBot
      (𝓝 (3 * Lminus.v - 2 * Lminus.a)) :=
    (hl.tendsto_v.const_mul 3).sub (hl.2.2.1.const_mul 2)
  have hlim_neg : 3 * Lminus.v - 2 * Lminus.a < 0 := by
    rw [Lminus_v]
    simp only [Lminus]
    have : (0 : ℝ) < √6 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hc_neg : ∀ᶠ u in atBot, 3 * (q u).v - 2 * (q u).a < 0 :=
    hc_lim.eventually (eventually_lt_nhds hlim_neg)
  obtain ⟨T0, hT0⟩ := eventually_atBot.mp hc_neg
  -- φ is nonincreasing on (-∞, T0]
  have hanti : AntitoneOn (fun u => (q u).G ^ 2) (Set.Iic T0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic T0)
    · exact fun u _ => (hφd u).continuousAt.continuousWithinAt
    · exact fun u _ => (hφd u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Iic] at hu
      rw [(hφd u).deriv]
      have h1 := hT0 u (le_of_lt hu)
      have h2 : 0 ≤ (q u).G ^ 2 := sq_nonneg _
      nlinarith
  -- hence φ = 0 there
  have hzero : ∀ u ≤ T0, (q u).G ^ 2 = 0 := by
    intro u hu
    have h1 : ∀ᶠ w in atBot, (q u).G ^ 2 ≤ (q w).G ^ 2 := by
      filter_upwards [eventually_le_atBot u] with w hw
      exact hanti (Set.mem_Iic.mpr (le_trans hw hu)) (Set.mem_Iic.mpr hu) hw
    exact le_antisymm (ge_of_tendsto hφ0 h1) (sq_nonneg _)
  by_cases ht : t ≤ T0
  · exact pow_eq_zero_iff (two_ne_zero) |>.mp (hzero t ht)
  · push_neg at ht
    -- on [T0, t] the factor is bounded above; compare with an exponential
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (h.continuous_factor.continuousOn (s := Set.Icc T0 t))
    have hχd : ∀ u, HasDerivAt (fun u => Real.exp (-(2 * max C 0) * u) * (q u).G ^ 2)
        (Real.exp (-(2 * max C 0) * u) * ((2 * (3 * (q u).v - 2 * (q u).a) - 2 * max C 0)
          * (q u).G ^ 2)) u := by
      intro u
      have h1 : HasDerivAt (fun u : ℝ => Real.exp (-(2 * max C 0) * u))
          (Real.exp (-(2 * max C 0) * u) * (-(2 * max C 0))) u := by
        have h2 := ((hasDerivAt_id u).const_mul (-(2 * max C 0))).exp
        simpa using h2
      have h3 := h1.mul (hφd u)
      convert h3 using 1
      all_goals try rfl
      ring
    have hanti2 : AntitoneOn (fun u => Real.exp (-(2 * max C 0) * u) * (q u).G ^ 2)
        (Set.Icc T0 t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc T0 t)
      · exact fun u _ => (hχd u).continuousAt.continuousWithinAt
      · exact fun u _ => (hχd u).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        rw [(hχd u).deriv]
        have h1 : 3 * (q u).v - 2 * (q u).a ≤ max C 0 :=
          le_trans (hC ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩) (le_max_left _ _)
        have h2 : 0 ≤ (q u).G ^ 2 := sq_nonneg _
        have h3 : 0 < Real.exp (-(2 * max C 0) * u) := Real.exp_pos _
        have h4 : (2 * (3 * (q u).v - 2 * (q u).a) - 2 * max C 0) * (q u).G ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) h2
        exact mul_nonpos_of_nonneg_of_nonpos h3.le h4
    have h5 := hanti2 (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht.le
    simp only [hzero T0 le_rfl, mul_zero] at h5
    have h6 : (q t).G ^ 2 ≤ 0 := by
      have h3 : 0 < Real.exp (-(2 * max C 0) * t) := Real.exp_pos _
      by_contra hpos
      push_neg at hpos
      have := mul_pos h3 hpos
      linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h6 (sq_nonneg _))

/-- Connecting orbits lie on the collision manifold. -/
theorem IsConnecting.G_eq_zero {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (h : IsConnecting q ψ Δ)
    (t : ℝ) : (q t).G = 0 :=
  h.sol.G_eq_zero_of_tendsto_Lminus h.left t

end

end CollinearScattering.Reduced
