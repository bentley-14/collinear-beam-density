import CollinearScattering.ClusteringAnalysis
import CollinearScattering.ClusteringAlgebra
import CollinearScattering.ShapeLimit

/-!
# Shape clustering: front end for `G ≥ 0`

The reduced theorem (`reduced_clustering`, file `ClusteringReduced.lean`) is taken here as an
explicit hypothesis `hred : ReducedClusteringStatement`, whose body is its statement. `hred` is
discharged by `fun {_ _ _ _ _ _ _} => reduced_clustering` (or simply by
`reduced_clustering`, which elaborates against this type).

Budget: `B = v`, `B' = rate`, `m = 0`, `V = v(τ₁)`, `g = (G/N)(τ₁)`. Since `G ≥ 0`,
`rate = G/N + Tperp ≥ Tperp ≥ 0`, so `v` is nondecreasing, and `(G/N)' = v (G/N) ≥ 0`, so `G/N`
is nondecreasing too.
-/

namespace CollinearScattering.Clustering

open Set Filter Topology
open CollinearScattering.Reduced

noncomputable section

/-- The statement of the reduced clustering theorem (`reduced_clustering`). -/
def ReducedClusteringStatement : Prop :=
  ∀ {y : ℝ → Fin 6 → ℝ} {B B' : ℝ → ℝ} {τ₁ V g m : ℝ},
    (∀ τ ≤ τ₁, (State.ofVec (y τ)).Regular) →
    (∀ τ ≤ τ₁, HasDerivAt y (fieldVec (y τ)) τ) →
    (∀ τ ≤ τ₁, HasDerivAt B (B' τ) τ) →
    (∀ τ ≤ τ₁, Tperp (State.ofVec (y τ)) ≤ B' τ) →
    (∀ τ ≤ τ₁, m ≤ B τ) →
    (∀ τ ≤ τ₁, |(State.ofVec (y τ)).v| ≤ V) →
    (∀ τ ≤ τ₁, |(State.ofVec (y τ)).G / (State.ofVec (y τ)).N| ≤ g) →
    Tendsto (fun τ => Metric.infDist (State.ofVec (y τ)).ζ ShapeLimit.CCζ) atBot (𝓝 0)

/-- **Front end.** A regular solution of the reduced field on `(-∞, τ₁]` with `G ≥ 0` and
`v ≥ 0` there has its shape cluster at `CCζ` as `τ → -∞` (given the reduced theorem). -/
theorem reduced_clustering_of_G_nonneg (hred : ReducedClusteringStatement)
    {y : ℝ → Fin 6 → ℝ} {τ₁ : ℝ}
    (hreg : ∀ τ ≤ τ₁, (State.ofVec (y τ)).Regular)
    (hy : ∀ τ ≤ τ₁, HasDerivAt y (fieldVec (y τ)) τ)
    (hG : ∀ τ ≤ τ₁, 0 ≤ (State.ofVec (y τ)).G)
    (hv : ∀ τ ≤ τ₁, 0 ≤ (State.ofVec (y τ)).v) :
    Tendsto (fun τ => Metric.infDist (State.ofVec (y τ)).ζ ShapeLimit.CCζ) atBot (𝓝 0) := by
  have hGN0 : ∀ τ ≤ τ₁, 0 ≤ (State.ofVec (y τ)).G / (State.ofVec (y τ)).N := fun τ hτ =>
    div_nonneg (hG τ hτ) (State.N_pos _).le
  have hBd : ∀ τ ≤ τ₁, HasDerivAt (fun u => (State.ofVec (y u)).v)
      (LagrangeEjection.rate (State.ofVec (y τ))) τ := fun τ hτ =>
    hasDerivAt_v_vec (hy τ hτ) (hreg τ hτ)
  have hTB : ∀ τ ≤ τ₁, Tperp (State.ofVec (y τ)) ≤ LagrangeEjection.rate (State.ofVec (y τ)) :=
    fun τ hτ => by
      rw [rate_eq_Tperp]
      linarith [hGN0 τ hτ]
  have hvmono : MonotoneOn (fun u => (State.ofVec (y u)).v) (Iic τ₁) :=
    ClusteringAnalysis.monotoneOn_of_hasDerivAt hBd
      (fun τ hτ => (Tperp_nonneg _).trans (hTB τ hτ))
  have hgmono : MonotoneOn (fun u => (State.ofVec (y u)).G / (State.ofVec (y u)).N) (Iic τ₁) :=
    ClusteringAnalysis.monotoneOn_of_hasDerivAt
      (fun τ hτ => hasDerivAt_GN_vec (hy τ hτ) (hreg τ hτ))
      (fun τ hτ => mul_nonneg (hv τ hτ) (hGN0 τ hτ))
  refine hred (B := fun u => (State.ofVec (y u)).v)
    (B' := fun u => LagrangeEjection.rate (State.ofVec (y u)))
    (V := (State.ofVec (y τ₁)).v)
    (g := (State.ofVec (y τ₁)).G / (State.ofVec (y τ₁)).N) (m := 0)
    hreg hy hBd hTB hv ?_ ?_
  · intro τ hτ
    rw [abs_of_nonneg (hv τ hτ)]
    exact hvmono (mem_Iic.mpr hτ) (Set.mem_Iic.2 le_rfl) hτ
  · intro τ hτ
    rw [abs_of_nonneg (hGN0 τ hτ)]
    exact hgmono (mem_Iic.mpr hτ) (Set.mem_Iic.2 le_rfl) hτ

end

end CollinearScattering.Clustering
