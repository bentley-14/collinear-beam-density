import CollinearScattering.DensityFromRotations
import CollinearScattering.CollisionManifold

/-!
# Density for three equal masses, reduced to three exactly stated inputs

This file states, as Lean propositions about the Newtonian three-body problem and its blown-up
equations, the three inputs of the density argument, and proves that
together they imply density of the scattering image of a collinear beam:

* `EjectionCoverage` (input II): every non-collinear outcome, or its mirror image in the line of
  the beam, is a rotation of an outcome of a hyperbolic ejection from total collision with
  Lagrange limiting configuration. Source: theorems of Maderna and Venturelli, Marchal, and
  Moeckel and Montgomery.
* `Shadowing` (input III, the "special paths" argument): the rotation `Δ` of an admissible
  connecting orbit of the collision manifold puts the ejection leaf, rotated by a fixed angle plus
  `Δ`, in the closure of the scattering image; the same for the mirror image of the orbit.
  Source: the accumulation argument (Theorem "Accumulation" of the paper).
* `RotationCoverage` (input IV): the rotations of the admissible connecting orbits are dense in an
  interval that contains a multiple of `2π` and an odd multiple of `π`. Source: a computer-assisted
  proof with interval arithmetic (numerics/validated).

`density_of_three_inputs` is the implication. The inputs themselves are treated in other files.

"Admissible" is defined precisely below: a solution of the reduced equations from the Lagrange
collision point to the Euler ejection point (no binary collision), transversal (the variations
that decay at both ends form a space of dimension at most two), and not approaching the Euler
point at the exponential rate of its strong stable directions.
-/

namespace CollinearScattering

open Filter Topology Set

namespace Reduced

noncomputable section

/-- The six coordinates of a state as a vector. -/
def State.toVec (s : State) : Fin 6 → ℝ := ![s.x, s.y, s.a, s.b, s.c, s.d]

/-- The state with given coordinates. -/
def State.ofVec (w : Fin 6 → ℝ) : State := ⟨w 0, w 1, w 2, w 3, w 4, w 5⟩

/-- The reduced field as a map of `ℝ⁶`. -/
def fieldVec (w : Fin 6 → ℝ) : Fin 6 → ℝ := (State.ofVec w).field.toVec

/-- A solution of the variational (linearized) equation along the curve `q`. -/
def IsVariation (q : ℝ → State) (w : ℝ → Fin 6 → ℝ) : Prop :=
  ∀ t, HasDerivAt w (fderiv ℝ fieldVec (q t).toVec (w t)) t

/-- A variation that tends to zero at both ends. -/
def DecayingVariation (q : ℝ → State) (w : ℝ → Fin 6 → ℝ) : Prop :=
  IsVariation q w ∧ Tendsto w atBot (𝓝 0) ∧ Tendsto w atTop (𝓝 0)

/-- Transversality of a connecting orbit: the unstable manifold of the first rest point (dimension
3) and the stable manifold of the second (dimension 4) lie in the collision manifold (dimension
5), so their tangent spaces along the orbit always share at least two dimensions. They are
transversal exactly when the decaying variations are spanned by two of them. -/
def Transversal (q : ℝ → State) : Prop :=
  ∃ w₁ w₂, DecayingVariation q w₁ ∧ DecayingVariation q w₂ ∧
    ∀ w, DecayingVariation q w → ∃ c₁ c₂ : ℝ, ∀ t, w t = c₁ • w₁ t + c₂ • w₂ t

/-- The orbit does not approach the Euler ejection point at the exponential rate `1`. The stable
exponents there have real parts `-0.66` (bending pair), `-1.33` and `-5.24`, so this says that the
slow bending coefficient is not zero: the orbit is not on the strong stable manifold. -/
def SlowApproach (q : ℝ → State) : Prop :=
  ¬ ∃ C : ℝ, ∀ t ≥ 0, ‖(q t).toVec - Eplus.toVec‖ ≤ C * Real.exp (-t)

/-- The rotations of the admissible connecting orbits. -/
def AdmissibleRotations : Set ℝ :=
  {Δ | ∃ q ψ, IsConnecting q ψ Δ ∧ Transversal q ∧ SlowApproach q}

end

end Reduced

noncomputable section

/-- The size of a configuration (square root of the moment of inertia for unit masses). -/
def configSize (q : Fin 3 → Pt) : ℝ := √(∑ i, ‖q i‖ ^ 2)

/-- The Lagrange configuration of unit size with the side from body 1 to body 3 along the first
axis and body 2 below it: `ζ = -i`, `ψ = 0` in the variables of `CollisionManifold.lean`. -/
def lagrange0 : Fin 3 → Pt :=
  ![!₂[-(1 / 2), 1 / (2 * √3)], !₂[0, -(1 / √3)], !₂[1 / 2, 1 / (2 * √3)]]

/-- A hyperbolic ejection: a collision-free solution for positive time that starts at total
collision at the origin with limiting normalized configuration `L` and has outgoing asymptotic
velocities `b`. -/
structure IsEjection (G : ℝ) (m : Fin 3 → ℝ) (q p : ℝ → Fin 3 → Pt) (L b : Fin 3 → Pt) : Prop where
  collisionFree : ∀ t > 0, ∀ i j, i ≠ j → q t i ≠ q t j
  velocity : ∀ t > 0, ∀ i, HasDerivAt (fun s => q s i) (p t i) t
  newton : ∀ t > 0, ∀ i, HasDerivAt (fun s => p s i) (accel G m (q t) i) t
  collision : ∀ i, Tendsto (fun t => q t i) (𝓝[>] 0) (𝓝 0)
  shape : ∀ i, Tendsto (fun t => (configSize (q t))⁻¹ • q t i) (𝓝[>] 0) (𝓝 (L i))
  outgoing : ∀ i, Tendsto (fun t => p t i) atTop (𝓝 (b i))

/-- The ejection leaf of the beam `a`: the outcomes, on the energy sphere of `a`, of the
hyperbolic ejections with limiting configuration `lagrange0`. -/
def EjectionLeaf (G : ℝ) (m : Fin 3 → ℝ) (a : Fin 3 → Pt) : Set (Fin 3 → Pt) :=
  {b | b ∈ EnergySphere m a ∧ ∃ q p, IsEjection G m q p lagrange0 b}

/-- **Input II.** Every non-collinear outcome, or its mirror image in the line of the beam, is a
rotation of a point of the ejection leaf. -/
def EjectionCoverage (G : ℝ) (m : Fin 3 → ℝ) (a : Fin 3 → Pt) (e : Pt) : Prop :=
  ∀ b ∈ EnergySphere m a, NonCollinear b →
    (∃ ψ, (fun i => rot ψ (b i)) ∈ EjectionLeaf G m a) ∨
    (∃ ψ, (fun i => rot ψ (Submodule.reflection (ℝ ∙ e) (b i))) ∈ EjectionLeaf G m a)

/-- **Input III (the special-paths argument).** There is an angle `θ₀`, fixed by the direction of
the beam and the conventions, such that for every admissible connecting orbit with rotation `Δ`
the ejection leaf rotated by `θ₀ + Δ` lies in the closure of the scattering image of `a`, and
likewise by `θ₀ - Δ` (the mirror image of the orbit). -/
def Shadowing (G : ℝ) (m : Fin 3 → ℝ) (a : Fin 3 → Pt) : Prop :=
  ∃ θ₀ : ℝ, ∀ Δ ∈ Reduced.AdmissibleRotations, ∀ c ∈ EjectionLeaf G m a,
    (fun i => rot (θ₀ + Δ) (c i)) ∈ closure {b | Scatters G m a b} ∧
    (fun i => rot (θ₀ - Δ) (c i)) ∈ closure {b | Scatters G m a b}

/-- **Input IV.** The rotations of the admissible connecting orbits are dense in an interval that
contains a multiple of `2π` and an odd multiple of `π`. -/
def RotationCoverage : Prop :=
  ∃ (A B : ℝ) (k j : ℤ), (k : ℝ) * (2 * Real.pi) ∈ Icc A B ∧
    (2 * (j : ℝ) + 1) * Real.pi ∈ Icc A B ∧ Icc A B ⊆ closure Reduced.AdmissibleRotations

/-- **Density from the three inputs.** For a collinear beam `a` of three bodies with positive
masses: ejection coverage, shadowing and rotation coverage together imply that the scattering
image of `a` is dense in its energy sphere. (The three inputs concern three equal masses;
the implication itself does not use that.) -/
theorem density_of_three_inputs {G : ℝ} {m : Fin 3 → ℝ} {a : Fin 3 → Pt}
    (hm : ∀ l, 0 < m l) {e : Pt} {v : Fin 3 → ℝ} (ha : ∀ i, a i = v i • e)
    (hII : EjectionCoverage G m a e) (hIII : Shadowing G m a) (hIV : RotationCoverage) :
    EnergySphere m a ⊆ closure {b | Scatters G m a b} := by
  obtain ⟨θ₀, hθ⟩ := hIII
  obtain ⟨A, B, k, j, hk, hj, hdense⟩ := hIV
  -- the leaf rotated by θ₀, and the symmetric set of rotations
  set leaf' : Set (Fin 3 → Pt) := {c' | ∃ c ∈ EjectionLeaf G m a, c' = fun i => rot θ₀ (c i)}
    with hleaf'
  set R : Set ℝ := Reduced.AdmissibleRotations ∪ {ψ | -ψ ∈ Reduced.AdmissibleRotations} with hR
  refine collinear_dense_of_rotation_interval (leaf := leaf') (R := R) hm ha hk hj ?_ ?_ ?_ ?_
  · exact fun x hx => closure_mono subset_union_left (hdense hx)
  · rintro ψ (hψ | hψ)
    · right; simpa using hψ
    · left; exact hψ
  · rintro ψ hψ c' ⟨c, hc, rfl⟩
    rcases hψ with hψ | hψ
    · have h1 := (hθ ψ hψ c hc).1
      have h2 : (fun i => rot ψ (rot θ₀ (c i))) = fun i => rot (θ₀ + ψ) (c i) := by
        funext i; rw [rot_rot, add_comm]
      rw [h2]; exact h1
    · have h1 := (hθ (-ψ) hψ c hc).2
      have h2 : (fun i => rot ψ (rot θ₀ (c i))) = fun i => rot (θ₀ - -ψ) (c i) := by
        funext i; rw [rot_rot, sub_neg_eq_add, add_comm]
      rw [h2]; exact h1
  · intro b hb hnc
    rcases hII b hb hnc with ⟨ψ, hψ⟩ | ⟨ψ, hψ⟩
    · left
      refine ⟨θ₀ + ψ, _, hψ, ?_⟩
      funext i; rw [rot_rot]
    · right
      refine ⟨θ₀ + ψ, _, hψ, ?_⟩
      funext i; rw [rot_rot]

end

end CollinearScattering
