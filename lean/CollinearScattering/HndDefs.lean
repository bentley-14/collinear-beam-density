import CollinearScattering.HndCore
import CollinearScattering.HndSolOp
import CollinearScattering.HndShooting

/-!
# The finite shooting system of one certified interval

Definitions for the proof of the transversality field `hnd` from the nonsingularity of the
verifier's shooting matrix. For the data `C : FinalCore I`
of one interval and a parameter `σ`:

* `redA`, `lcA`: the coefficients of the variational equations along a segment of red.py and
  along a regularized (Levi-Civita) segment;
* `trans i`: the transition of segment `i` between the charts of the nodes `i` and `i + 1` (the
  solution operator of the variational equation, composed with the derivative of the chart map
  `fromLC pair23` or its inverse where the chart changes);
* `dG j`: the derivative of the energy of the chart of node `j`;
* `phase`, `family`: the derivatives of the phase and family conditions at the middle node;
* `lcStep i`: the derivative of the physical duration `∫ θ` of a regularized segment in its
  initial point; `pull j`: the inverse derivative of the chart at a regularized node;
* `X w j`: the nodal vector of a variation `w` (`HndShooting.nodalMap`), and `Lam1`, `Lam2`;
* `ShootHyp C drop`: the computed claim, the homogeneous shooting system has only the zero
  solution for every admissible pair of end rows (`HndShooting.Shoot`).
-/

namespace CollinearScattering.HndDefs

open Set
open CollinearScattering.Reduced CollinearScattering.CertificateChart
  CollinearScattering.EndToEnd CollinearScattering.EndToEndContinuity
  CollinearScattering.FinalCertificate

noncomputable section

local notation "V" => (Fin 6 → ℝ)

variable {I : Set ℝ} (C : FinalCore I) (σ : ℝ)

/-- The coefficient of the variational equation along the segment `i` of red.py. -/
def redA (i : ℕ) (t : ℝ) : V →L[ℝ] V := fderiv ℝ fieldVec (C.γR σ i t)

/-- The coefficient of the variational equation along the regularized segment `i`. -/
def lcA (i : ℕ) (s : ℝ) : V →L[ℝ] V := fderiv ℝ fieldLC (C.y σ i s)

/-- The derivative of the duration `∫_0^T θ(y(s)) ds` of the regularized segment `i` in the
direction `v` of its initial point. -/
def lcStepFun (i : ℕ) (v : V) : ℝ :=
  ∫ s in (0 : ℝ)..C.T i, fderiv ℝ thetaLC (C.y σ i s) (HndSolOp.sol (lcA C σ i) (C.T i) v s)

open Classical in
/-- `lcStepFun` as a linear map (it is linear, `HndLCSegment`). -/
def lcStep (i : ℕ) : V →ₗ[ℝ] ℝ :=
  if h : IsLinearMap ℝ (lcStepFun C σ i) then h.mk' _ else 0

/-- The clock step of segment `i`: zero on a segment of red.py. -/
def step (i : ℕ) : V →ₗ[ℝ] ℝ := if C.lc i = true then lcStep C σ i else 0

/-- The derivative of the chart map at the regularized node `j`. -/
def dChart (j : ℕ) : V →ₗ[ℝ] V := (fderiv ℝ (fromLC pair23) (C.ynode σ j)).toLinearMap

open Classical in
/-- From a reduced vector at node `j` to the chart of the node: the identity at a node of red.py,
the inverse of the derivative of the chart map at a regularized node. -/
def pull (j : ℕ) : V →ₗ[ℝ] V :=
  if C.lc j = true then
    (if h : Function.Injective (dChart C σ j) then
      ((LinearEquiv.ofInjectiveEndo (dChart C σ j) h).symm : V →ₗ[ℝ] V) else 0)
  else LinearMap.id

/-- The transition of segment `i` in the charts of the nodes `i` and `i + 1`. -/
def trans (i : ℕ) : V →ₗ[ℝ] V :=
  if C.lc i = true then
    (if C.lc (i + 1) = true then HndSolOp.solOp (lcA C σ i) (C.T i)
      else (fderiv ℝ (fromLC pair23) (C.y σ i (C.T i))).toLinearMap ∘ₗ
        HndSolOp.solOp (lcA C σ i) (C.T i))
  else pull C σ (i + 1) ∘ₗ HndSolOp.solOp (redA C σ i) (C.dR i)

/-- The derivative of the energy of the chart of node `j`. -/
def dG (j : ℕ) : V →L[ℝ] ℝ :=
  if C.lc j = true then fderiv ℝ GLC (C.ynode σ j) else fderiv ℝ Gvec (C.x σ j)

/-- The derivative of the phase condition at the middle node. -/
def phase : V →ₗ[ℝ] ℝ :=
  (fderiv ℝ phaseV (node C.lc C.x C.ynode σ (C.mid : ℕ))).toLinearMap

/-- The family row. -/
def family : V →ₗ[ℝ] ℝ := ∑ c : Fin 6, C.dvec c • (LinearMap.proj c : V →ₗ[ℝ] ℝ)

/-- The reduced field at node `j`. -/
def velocity (j : ℕ) : V := fieldVec (C.x σ j)

/-- The Lean time of node `j`. -/
def times (j : ℕ) : ℝ := ∑ k ∈ Finset.range j, segDur C.lc C.dR (C.y σ) C.T k

/-- The nodal vector of a variation `w`, as a linear map in `w`. -/
def nodal (j : ℕ) : (ℝ → V) →ₗ[ℝ] V :=
  HndShooting.nodalMap (pull C σ) (velocity C σ) (step C σ) (times C σ) j

/-- The two functionals of the transversality field. -/
def Lam1 : (ℝ → V) →ₗ[ℝ] ℝ := phase C σ ∘ₗ nodal C σ (C.mid : ℕ)
/-- The two functionals of the transversality field. -/
def Lam2 : (ℝ → V) →ₗ[ℝ] ℝ := family C ∘ₗ nodal C σ (C.mid : ℕ)

/-- **The computed claim** (the nonsingularity half of `family.krawczyk_fam`; rows of
`krawczyk.assemble`, `family.assemble_sig`): for every parameter of the interval and every pair of
end rows with entries bounded by the slopes `L₁`, `L₂`, the homogeneous shooting system in the
nodal variations has only the zero solution. `drop` is the run's array of dropped coordinates.
The correspondence with the verifier: its interval enclosure of the Jacobian contains these rows.
For that, the fields of `C` are the run's (`lc` from `kind`, `dR i = T i = dts[i]`, `mid`, `dvec`),
and the slopes `C.L₁`, `C.L₂` are the slopes `LL`, `LE` that the verifier uses to widen its end rows
(`krawczyk.end_row_radius`; they satisfy `hL₁lo hL₁hi hL₂lo hL₂hi` by `lean_radii.rational_ends`): a
larger slope would ask for end rows outside the enclosure. -/
def ShootHyp (drop : Fin (C.N + 1) → Fin 6) : Prop :=
  ∀ σ ∈ I, HndShooting.Shoot (fun i : Fin C.N => trans C σ (i : ℕ))
    (fun j : Fin (C.N + 1) => dG C σ (j : ℕ)) drop C.mid (phase C σ) (family C) C.L₁ C.L₂

/-- The duration step is linear (proved in `HndLCSegment`). -/
def LCStepLinear : Prop :=
  ∀ σ ∈ I, ∀ i < C.N, C.lc i = true → IsLinearMap ℝ (lcStepFun C σ i)

/-- **Transport across a regularized segment with the clock correction** (proved in
`HndLCSegment`): a variation `wi` of the reduced field along the chart image of the segment, and
a vector `v` in the regularized chart with `D fromLC (y 0) v = wi 0 + c0 f(x_i)`, tangent to the
energy level, are related at the end of the segment by the solution operator of the regularized
variational equation, with the constant `c0` increased by the derivative of the duration. -/
def LCTransport : Prop :=
  ∀ σ ∈ I, ∀ i < C.N, C.lc i = true → ∀ (wi : ℝ → V) (c0 : ℝ) (v : V),
    (∀ t ∈ Icc 0 (segDur C.lc C.dR (C.y σ) C.T i),
      HasDerivAt wi (fderiv ℝ fieldVec (lcPiece (C.y σ i) (C.T i) t) (wi t)) t) →
    fderiv ℝ (fromLC pair23) (C.y σ i 0) v = wi 0 + c0 • fieldVec (C.x σ i) →
    fderiv ℝ Gvec (C.x σ i) (wi 0) = 0 →
    fderiv ℝ (fromLC pair23) (C.y σ i (C.T i)) (HndSolOp.solOp (lcA C σ i) (C.T i) v)
      = wi (segDur C.lc C.dR (C.y σ) C.T i)
        + (c0 + lcStepFun C σ i v) • fieldVec (C.x σ (i + 1))

end

end CollinearScattering.HndDefs
