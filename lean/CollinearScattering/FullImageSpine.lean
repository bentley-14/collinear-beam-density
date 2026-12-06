/-
The spine of the full image theorem for three equal masses.

This file contains definitions and statements only. Every statement is a `def ... : Prop`. The
statements are proved in `MatrixKernel.lean` (`matrixKernel`), `PhysicalKernel.lean`
(`physicalKernel`) and `GoodEjection.lean` (`goodEjection`), and the final assembly proves
`CollinearFullImageEqualMasses` from them and from the computed inputs.

The statements are written in the vocabulary of `Statement.lean` and `DensityStatement.lean`
(actual positions and velocities of three bodies in the plane), except for the matrix layer in
the first section, which is the form in which the Riccati identity is proved.

-/
import CollinearScattering.DensityStatement
import CollinearScattering.RiccatiIndex

open Filter Topology Set Matrix

namespace CollinearScattering.FullImage

open CollinearScattering.RiccatiIndex

/-! ## 0. The target -/

/-- **Target.** For three equal positive masses and a centred collinear beam `a` with pairwise
distinct velocities, every point of the energy sphere of `a` (collinear outcomes included) is the
outcome of a collision-free solution with incoming velocities `a`. -/
def CollinearFullImageEqualMasses : Prop :=
  ∀ (G μ : ℝ), 0 < G → 0 < μ → ∀ (a : Fin 3 → Pt),
    ∑ i, (fun _ : Fin 3 => μ) i • a i = 0 → Collinear a →
    EnergySphere (fun _ => μ) a ⊆ {b | Scatters G (fun _ => μ) a b}

/-! ## 1. Matrix layer: a Jacobi field that vanishes at both ends is zero

`X : ℝ → M2` is the configuration in mass orthonormal Jacobi columns, `c i` are the label
vectors with `X c i` the displacement of the pair `i`, and `k i` the products `G m m'`.
Collision is at `t = 1`. -/

section Matrix

variable {ι : Type*} [Fintype ι]

/-- The linearization at `X`, in the direction `J`, of the Newtonian acceleration `X ↦ X A(X)`:
`J A(X) + 3 Σ k ((X c)·(J c)) / |X c|^5 (X c) cᵀ`. -/
noncomputable def jacobiAcc (k : ι → ℝ) (c : ι → Fin 2 → ℝ) (X J : M2) : M2 :=
  J * accA k c X +
    ∑ i, (3 * k i * ((X *ᵥ c i) ⬝ᵥ (J *ᵥ c i)) / vnorm (X *ᵥ c i) ^ 5) •
      vecMulVec (X *ᵥ c i) (c i)

/-- **Statement M (matrix kernel).** Let `X` solve Newton's equation `X'' = X A(X)` on `(1, ∞)`
with zero angular momentum (`X' Xᵀ` symmetric), be invertible there, and have limiting velocity
`B ≠ 0`. Assume three of the label vectors are `u`, `v`, `v - u` with `u`, `v` independent and
positive weights. Let `J` solve the Jacobi equation along `X` with `|J|² ≤ C (t-1)^(4/3)` near
the collision, `|J|² ≤ C (1 + log t)²` near infinity, and `J' → 0`. Then `J = 0`. -/
def MatrixKernelStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] (k : ι → ℝ) (c : ι → Fin 2 → ℝ) (i₁ i₂ i₃ : ι)
    (X Xd J Jd : ℝ → M2) (B : M2),
    (∀ i, 0 ≤ k i) → 0 < k i₁ → 0 < k i₂ → 0 < k i₃ →
    c i₃ = c i₂ - c i₁ → c i₁ 0 * c i₂ 1 - c i₁ 1 * c i₂ 0 ≠ 0 →
    (∀ t, 1 < t → HasEntryDeriv X (Xd t) t) →
    (∀ t, 1 < t → HasEntryDeriv Xd (X t * accA k c (X t)) t) →
    (∀ t, 1 < t → (X t).det ≠ 0) →
    (∀ t, 1 < t → ∀ i, X t *ᵥ c i ≠ 0) →
    (∀ t, 1 < t → (Xd t * (X t)ᵀ)ᵀ = Xd t * (X t)ᵀ) →
    (∀ t, 1 < t → HasEntryDeriv J (Jd t) t) →
    (∀ t, 1 < t → HasEntryDeriv Jd (jacobiAcc k c (X t) (J t)) t) →
    (∃ C r : ℝ, 1 < r ∧ ∀ t ∈ Ioo 1 r, frobSq (J t) ≤ C * (t - 1) ^ ((4 : ℝ) / 3)) →
    (∃ C T : ℝ, ∀ t, T ≤ t → frobSq (J t) ≤ C * (1 + Real.log t) ^ 2) →
    (∀ i j, Tendsto (fun t => Jd t i j) atTop (𝓝 0)) →
    (∀ i j, Tendsto (fun t => Xd t i j) atTop (𝓝 (B i j))) → B ≠ 0 →
    ∀ t, 1 < t → J t = 0

end Matrix

/-! ## 2. Physical layer -/

/-- The planar cross product `u × v`. -/
noncomputable def cross (u v : Pt) : ℝ := inner ℝ (perp u) v

/-- Total angular momentum of positions `q` and velocities `p` with masses `m`. -/
noncomputable def angMom (m : Fin 3 → ℝ) (q p : Fin 3 → Pt) : ℝ := ∑ i, m i * cross (q i) (p i)

/-- The linearization at `q`, in the direction `J`, of the Newtonian acceleration of body `i`. -/
noncomputable def daccel (G : ℝ) (m : Fin 3 → ℝ) (q J : Fin 3 → Pt) (i : Fin 3) : Pt :=
  G • ∑ j, if j = i then 0 else
    (m j / ‖q j - q i‖ ^ 3) • (J j - J i) -
      (3 * m j * inner ℝ (q j - q i) (J j - J i) / ‖q j - q i‖ ^ 5) • (q j - q i)

/-- An ejection that is centred, has zero angular momentum, and whose triangle is not degenerate
at any positive time. Collision is at `t = 0`, as in `IsEjection`. -/
structure IsGoodEjection (G : ℝ) (m : Fin 3 → ℝ) (q p : ℝ → Fin 3 → Pt) (L b : Fin 3 → Pt) :
    Prop where
  ejection : IsEjection G m q p L b
  centred : ∀ t > 0, ∑ i, m i • q t i = 0
  angMom : ∀ t > 0, angMom m (q t) (p t) = 0
  triangle : ∀ t > 0, NonCollinear (q t)

/-- A Jacobi field along an ejection that is tangent to the family of ejections with collision at
time `0` (the bound near `0`) and does not change the outgoing velocities (the limit of `Jd`). -/
structure IsKernelField (G : ℝ) (m : Fin 3 → ℝ) (q : ℝ → Fin 3 → Pt) (J Jd : ℝ → Fin 3 → Pt) :
    Prop where
  deriv : ∀ t > 0, ∀ i, HasDerivAt (fun s => J s i) (Jd t i) t
  jacobi : ∀ t > 0, ∀ i, HasDerivAt (fun s => Jd s i) (daccel G m (q t) (J t) i) t
  centred : ∀ t > 0, ∑ i, m i • J t i = 0
  collision : ∃ C r : ℝ, 0 < r ∧ ∀ t ∈ Ioo 0 r, ∀ i, ‖J t i‖ ≤ C * t ^ ((2 : ℝ) / 3)
  outgoing : ∀ i, Tendsto (fun t => Jd t i) atTop (𝓝 0)

/-- **Statement K (physical kernel).** Along a good ejection with pairwise distinct outgoing
velocities, a kernel field is zero. -/
def PhysicalKernelStatement : Prop :=
  ∀ (G : ℝ) (m : Fin 3 → ℝ) (q p : ℝ → Fin 3 → Pt) (L b : Fin 3 → Pt) (J Jd : ℝ → Fin 3 → Pt),
    0 < G → (∀ i, 0 < m i) → IsGoodEjection G m q p L b → (∀ i j, i ≠ j → b i ≠ b j) →
    IsKernelField G m q J Jd → ∀ t > 0, ∀ i, J t i = 0

/-! ## 3. Every outcome has a good Lagrange ejection -/

/-- Reflection in the first axis. -/
noncomputable def conj (z : Pt) : Pt := !₂[z 0, -(z 1)]

/-- **Statement E (existence).** In the normalization `G = 1`, unit masses: every centred triple
of pairwise distinct velocities, parallel ones included, is the outcome of a good ejection whose
limiting configuration is a rotation of `lagrange0` or of its mirror image. -/
def GoodEjectionStatement : Prop :=
  ∀ b : Fin 3 → Pt, ∑ i, b i = 0 → (∀ i j, i ≠ j → b i ≠ b j) →
    ∃ (q p : ℝ → Fin 3 → Pt) (L : Fin 3 → Pt),
      IsGoodEjection 1 (fun _ => 1) q p L b ∧
      ∃ ψ : ℝ, (L = fun i => rot ψ (lagrange0 i)) ∨ (L = fun i => rot ψ (conj (lagrange0 i)))

end CollinearScattering.FullImage
