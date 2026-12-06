import CollinearScattering.EndToEndContinuity
import CollinearScattering.EndNodes

/-!
# The code's end rows put the end nodes on the Lean local manifolds

The interval verifier does not impose "the first node lies on the local unstable manifold of
`L⁻`" literally. In the frozen rational frame `W' = RadiusLminus.frame` (rows: three unstable
coordinates `z₀ z₁ z₂ = (W' (x₀ - L⁻)).1`, three stable coordinates
`z₃ z₄ z₅ = (W' (x₀ - L⁻)).2`, the last one the energy direction) it imposes the two stable rows
`z₃ = Φ(z₀, z₁, z₂)₀`, `z₄ = Φ(z₀, z₁, z₂)₁` and, in place of the third row `z₅`, the energy
equation `G(x₀) = 0` (`krawczyk.py`, `assemble`, rows `r, r + 1, r + 2`). At `E⁺`, in the frame
`W' = RadiusEplus.frame` (unstable `z₀ z₁ = (W' (x_N - E⁺)).1`, stable `z₂ .. z₅`), it imposes the
unstable row `z₀ = Ψ(z₂, .., z₅)₀` and `G(x_N) = 0` in place of `z₁` (row `r + 5` and the energy
row of the last node). Here `Φ`, `Ψ` are the graphs of the Lean local manifolds
(`Perron.exists_unstable_manifold_of_fderiv`, `Perron.exists_stable_manifold_of_fderiv`), which
the code encloses through `Φ 0 = 0`, `Ψ 0 = 0` and their Lipschitz constants.

This file proves that these imposed rows, with the energy equation, the ball and base conditions
and one computed inequality, put the end node on the Lean local manifold:

* `GraphL ρ Φ`, `GraphE ρ Ψ`: `Φ` (resp. `Ψ`) parametrizes the Lean local manifold in the ball of
  radius `ρ` (every admissible base point is the time-`0` value of an orbit of the manifold whose
  other block is `Φ`, resp. `Ψ`, of it). `graphL_exists`, `graphE_exists`: such a function exists
  (the Perron construction); `graphL_unique`, `graphE_unique`: any two agree on the admissible
  base points, so the rows "`zᵢ = Φ(...)ᵢ`" have one meaning.
* `DGcubeL`, `DGcubeE`: the computed inequality of `ends_wprime.py`. The derivative of `G` in the
  dropped (energy) direction `W'^{-1} e₅` (resp. `W'^{-1} e₁`) is positive on the cube
  `|zᵢ| ≤ 10⁻⁶` of the frame (`at rho = R` line of `runs/ends_wprime.out`:
  `dG/de ∈ [6.928194, 6.928212]` at `L⁻`, `[2.659147, 2.659149]` at `E⁺`). The cube contains
  the Lean ball of every radius `ρ ≤ 10⁻⁶`.
* `onManifold_of_rows_L`, `onManifold_of_rows_E`: the end node is the time-`0` value of an orbit
  of the manifold, with coordinates exactly `W' (x - p)`; `endL_of_rows`, `endE_of_rows`: the
  conclusion in the form `EndToEndContinuity.EndL` / `EndE` of the shooting system `Sys`;
  `data_of_rows_L`, `data_of_rows_E`: the conclusion in the form of the fields
  `o₁ hbase₁ hx₀` / `o₂ hbase₂ hxN` of `ComputedCertificate.ComputedInterval`.

The argument: the manifold point `m` with the same unstable part (resp. stable part) lies in
`G = 0` (`Reduced.Gvec_eq_zero_of_backwardOrbit` / `Gvec_eq_zero_of_forwardOrbit`: the energy law
`G' = c G` with `c` of the right sign at the rest point, `c(L⁻) = -√6`, `c(E⁺) = √(5√2)`, proved
in `EndNodes.lean`). The node `x` and `m` differ only in the dropped coordinate, both lie in the
ball, and `G` is strictly monotone along that coordinate on the ball (`DGcubeL`), so
`G(x) = G(m) = 0` forces equality (`Reduced.eq_of_Gvec_zero_on_line`, Rolle).

The sign of `c` on the ball, which `ends_wprime.py` also certifies, is not used: only the sign at
the rest point enters, and it is proved.
-/

namespace CollinearScattering.EndRowsManifold

open Set
open CollinearScattering.Reduced CollinearScattering.EndToEndContinuity

noncomputable section

/-- A coordinate of a Euclidean vector is bounded by its norm. -/
lemma abs_apply_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : |x i| ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have h := Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)
  simpa [Real.norm_eq_abs, sq_abs] using h

/-! ## The end at `L⁻` -/

/-- The dropped (energy) direction at `L⁻`: column `5` of `W'^{-1}`. -/
def eL : Fin 6 → ℝ :=
  RadiusLminus.frame.symm ((0 : RadiusLminus.E3), EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

/-- `Φ` parametrizes the Lean local unstable manifold of `L⁻` in the ball of radius `ρ`. -/
def GraphL (ρ : ℝ) (Φ : RadiusLminus.E3 → RadiusLminus.E3) : Prop :=
  ∀ u₀ : RadiusLminus.E3, ‖u₀‖ + CertificateExplicit.ellL ρ * ρ / RadiusLminus.aL ≤ ρ →
    ∃ (u s : ℝ → RadiusLminus.E3),
      Cone.BackwardOrbit (adaptedU fieldVec Lminus.toVec RadiusLminus.frame)
        (adaptedS fieldVec Lminus.toVec RadiusLminus.frame)
        (Metric.closedBall (0 : RadiusLminus.E3 × RadiusLminus.E3) ρ) u s 0 ∧
      u 0 = u₀ ∧ s 0 = Φ u₀

/-- **The computed inequality at `L⁻`** (`ends_wprime.py`, `conditions("L", R)`): on the cube
`|zᵢ| ≤ 10⁻⁶` of the frozen frame, the derivative of `G` in the energy direction is positive. -/
def DGcubeL : Prop :=
  ∀ z : RadiusLminus.E3 × RadiusLminus.E3, (∀ i, |z.1 i| ≤ 1 / 1000000) →
    (∀ i, |z.2 i| ≤ 1 / 1000000) →
    0 < fderiv ℝ Gvec (Lminus.toVec + RadiusLminus.frame.symm z) eL

lemma slopeL {ρ : ℝ} (hρ : 0 ≤ ρ) (hR : ρ ≤ 1 / 1000000) :
    0 < (1 : ℝ) ∧ CertificateExplicit.ellL ρ < (RadiusLminus.bL - CertificateExplicit.ellL ρ) * 1 ∧
      CertificateExplicit.ellL ρ * 1 < RadiusLminus.aL - CertificateExplicit.ellL ρ :=
  CertificateExplicit.slope_Lminus (CertificateExplicit.ellL_pos hρ)
    (CertificateExplicit.ellL_le hR)
    (by have := CertificateExplicit.ellL_le hR; linarith) le_rfl

/-- A parametrization of the local unstable manifold exists (the Perron construction). -/
theorem graphL_exists {ρ : ℝ} (hρ : 0 ≤ ρ) (hR : ρ ≤ 1 / 1000000) : ∃ Φ, GraphL ρ Φ := by
  obtain ⟨hL, hL1, hL2⟩ := slopeL hρ hR
  obtain ⟨Φ, hex, -, -, -⟩ := Perron.exists_unstable_manifold_of_fderiv
    (RadiusLminus.restData_Lminus_explicit hρ hR).1.hyp hL hL1 hL2
  exact ⟨Φ, hex⟩

/-- Two parametrizations of the local unstable manifold agree on the admissible base points. -/
theorem graphL_unique {ρ : ℝ} (hρ : 0 ≤ ρ) (hR : ρ ≤ 1 / 1000000)
    {Φ₁ Φ₂ : RadiusLminus.E3 → RadiusLminus.E3} (h₁ : GraphL ρ Φ₁) (h₂ : GraphL ρ Φ₂)
    {u₀ : RadiusLminus.E3}
    (hb : ‖u₀‖ + CertificateExplicit.ellL ρ * ρ / RadiusLminus.aL ≤ ρ) : Φ₁ u₀ = Φ₂ u₀ := by
  obtain ⟨hL, hL1, hL2⟩ := slopeL hρ hR
  obtain ⟨Φ, -, hall, -, -⟩ := Perron.exists_unstable_manifold_of_fderiv
    (RadiusLminus.restData_Lminus_explicit hρ hR).1.hyp hL hL1 hL2
  obtain ⟨u, s, o, hu, hs⟩ := h₁ u₀ hb
  obtain ⟨u', s', o', hu', hs'⟩ := h₂ u₀ hb
  have e1 := (hall u s o (by rw [hu]; exact hb)).1
  have e2 := (hall u' s' o' (by rw [hu']; exact hb)).1
  rw [← hs, ← hs', e1, e2, hu, hu']

/-- **The code's end rows at `L⁻` give a point of the Lean local unstable manifold.**
`z = W' (x₀ - L⁻)` in the ball of radius `ρ`, with the base condition on its unstable part, the
two imposed stable rows `z₃ = Φ(z₀ z₁ z₂)₀`, `z₄ = Φ(z₀ z₁ z₂)₁` and the energy equation: then
`z` is the time-`0` value of a backward orbit of the manifold. -/
theorem onManifold_of_rows_L {ρ : ℝ} (hρ : 0 ≤ ρ) (hR : ρ ≤ 1 / 1000000)
    {Φ : RadiusLminus.E3 → RadiusLminus.E3} (hΦ : GraphL ρ Φ) (hdG : DGcubeL)
    {x₀ : Fin 6 → ℝ}
    (hball : RadiusLminus.frame (x₀ - Lminus.toVec)
      ∈ Metric.closedBall (0 : RadiusLminus.E3 × RadiusLminus.E3) ρ)
    (hbase : ‖(RadiusLminus.frame (x₀ - Lminus.toVec)).1‖
      + CertificateExplicit.ellL ρ * ρ / RadiusLminus.aL ≤ ρ)
    (hrow3 : (RadiusLminus.frame (x₀ - Lminus.toVec)).2 0
      = Φ (RadiusLminus.frame (x₀ - Lminus.toVec)).1 0)
    (hrow4 : (RadiusLminus.frame (x₀ - Lminus.toVec)).2 1
      = Φ (RadiusLminus.frame (x₀ - Lminus.toVec)).1 1)
    (hG : Gvec x₀ = 0) :
    ∃ (u s : ℝ → RadiusLminus.E3),
      Cone.BackwardOrbit (adaptedU fieldVec Lminus.toVec RadiusLminus.frame)
        (adaptedS fieldVec Lminus.toVec RadiusLminus.frame)
        (Metric.closedBall (0 : RadiusLminus.E3 × RadiusLminus.E3) ρ) u s 0 ∧
      u 0 = (RadiusLminus.frame (x₀ - Lminus.toVec)).1 ∧
      s 0 = (RadiusLminus.frame (x₀ - Lminus.toVec)).2 := by
  set z := RadiusLminus.frame (x₀ - Lminus.toVec) with hz
  obtain ⟨u, s, o, hu0, hs0⟩ := hΦ z.1 hbase
  refine ⟨u, s, o, hu0, ?_⟩
  obtain ⟨hRD, hreg⟩ := RadiusLminus.restData_Lminus_explicit hρ hR
  obtain ⟨hL, hL1, hL2⟩ := slopeL hρ hR
  set m : RadiusLminus.E3 × RadiusLminus.E3 := (u 0, s 0) with hm
  have hGm : Gvec (Lminus.toVec + RadiusLminus.frame.symm m) = 0 :=
    Gvec_eq_zero_of_backwardOrbit (conjugate_adapted fieldVec Lminus.toVec RadiusLminus.frame)
      hRD.hyp hL hL1 hL2 o (by rw [hu0]; exact hbase) hreg
  have hmb : m ∈ Metric.closedBall (0 : RadiusLminus.E3 × RadiusLminus.E3) ρ := o.mem 0 le_rfl
  set τ : ℝ := z.2 2 - s 0 2 with hτ
  have hzm : z - m = τ • ((0 : RadiusLminus.E3), EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp [hm, hu0]
    · ext i
      fin_cases i
      · simp [hm, hs0, hrow3, EuclideanSpace.single_apply]
      · simp [hm, hs0, hrow4, EuclideanSpace.single_apply]
      · simp [hm, hτ, EuclideanSpace.single_apply]
  have hx₀ : x₀ = Lminus.toVec + RadiusLminus.frame.symm z := by
    rw [hz, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]
  by_cases hτ0 : τ = 0
  · have h1 : z - m = 0 := by rw [hzm, hτ0, zero_smul]
    have h2 : z = m := sub_eq_zero.mp h1
    rw [h2]
  · exfalso
    set y := Lminus.toVec + RadiusLminus.frame.symm m with hy
    have hline : ∀ σ : ℝ, y + σ • (x₀ - y)
        = Lminus.toVec + RadiusLminus.frame.symm (m + σ • (z - m)) := by
      intro σ
      rw [hx₀, hy, map_add, map_smul, map_sub]
      abel_nf
    have hmem : ∀ σ ∈ Icc (min 0 (1 : ℝ)) (max 0 1),
        m + σ • (z - m) ∈ Metric.closedBall (0 : RadiusLminus.E3 × RadiusLminus.E3) ρ := by
      intro σ hσ
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hσ
      exact (convex_closedBall _ _).add_smul_sub_mem hmb hball hσ
    have h1 : (1 : ℝ) = 0 := by
      refine eq_of_Gvec_zero_on_line (y := y) (e := x₀ - y) hGm ?_ ?_ ?_
      · rw [one_smul, add_sub_cancel]; exact hG
      · intro σ hσ
        rw [hline σ]
        exact hreg _ (hmem σ hσ)
      · intro σ hσ
        rw [hline σ]
        have hw := hmem σ hσ
        rw [mem_closedBall_zero_iff] at hw
        have hpos := hdG (m + σ • (z - m))
          (fun i => (abs_apply_le_norm _ i).trans ((norm_fst_le _).trans (hw.trans hR)))
          (fun i => (abs_apply_le_norm _ i).trans ((norm_snd_le _).trans (hw.trans hR)))
        have he : x₀ - y = τ • eL := by
          rw [hx₀, hy, add_sub_add_left_eq_sub, ← map_sub, hzm, map_smul]
          rfl
        rw [he, map_smul, smul_eq_mul]
        exact mul_ne_zero hτ0 hpos.ne'
    exact one_ne_zero h1

/-- The code's end rows at `L⁻` give the end condition `EndL` of the shooting system. -/
theorem endL_of_rows {ρ : ℝ} (hρ : 0 ≤ ρ) (hR : ρ ≤ 1 / 1000000)
    {Φ : RadiusLminus.E3 → RadiusLminus.E3} (hΦ : GraphL ρ Φ) (hdG : DGcubeL)
    {x₀ : Fin 6 → ℝ}
    (hball : RadiusLminus.frame (x₀ - Lminus.toVec)
      ∈ Metric.closedBall (0 : RadiusLminus.E3 × RadiusLminus.E3) ρ)
    (hbase : ‖(RadiusLminus.frame (x₀ - Lminus.toVec)).1‖
      + CertificateExplicit.ellL ρ * ρ / RadiusLminus.aL ≤ ρ)
    (hrow3 : (RadiusLminus.frame (x₀ - Lminus.toVec)).2 0
      = Φ (RadiusLminus.frame (x₀ - Lminus.toVec)).1 0)
    (hrow4 : (RadiusLminus.frame (x₀ - Lminus.toVec)).2 1
      = Φ (RadiusLminus.frame (x₀ - Lminus.toVec)).1 1)
    (hG : Gvec x₀ = 0) : EndL ρ x₀ := by
  obtain ⟨u, s, o, hu, hs⟩ := onManifold_of_rows_L hρ hR hΦ hdG hball hbase hrow3 hrow4 hG
  refine ⟨u, s, o, by rw [hu]; exact hbase, ?_⟩
  rw [hu, hs, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]

/-- **The fields `u₁ s₁ o₁ hbase₁ hx₀` of `ComputedInterval` from the code's end rows**, for the
first nodes `x σ 0`, `σ ∈ I`. The chosen `u₁ σ 0` is the unstable part of `W' (x σ 0 - L⁻)`. -/
theorem data_of_rows_L {I : Set ℝ} {ρ₁ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hR₁ : ρ₁ ≤ 1 / 1000000)
    {Φ : RadiusLminus.E3 → RadiusLminus.E3} (hΦ : GraphL ρ₁ Φ) (hdG : DGcubeL)
    {x : ℝ → ℕ → Fin 6 → ℝ}
    (hball : ∀ σ ∈ I, RadiusLminus.frame (x σ 0 - Lminus.toVec)
      ∈ Metric.closedBall (0 : RadiusLminus.E3 × RadiusLminus.E3) ρ₁)
    (hbase : ∀ σ ∈ I, ‖(RadiusLminus.frame (x σ 0 - Lminus.toVec)).1‖
      + CertificateExplicit.ellL ρ₁ * ρ₁ / RadiusLminus.aL ≤ ρ₁)
    (hrow3 : ∀ σ ∈ I, (RadiusLminus.frame (x σ 0 - Lminus.toVec)).2 0
      = Φ (RadiusLminus.frame (x σ 0 - Lminus.toVec)).1 0)
    (hrow4 : ∀ σ ∈ I, (RadiusLminus.frame (x σ 0 - Lminus.toVec)).2 1
      = Φ (RadiusLminus.frame (x σ 0 - Lminus.toVec)).1 1)
    (hG : ∀ σ ∈ I, Gvec (x σ 0) = 0) :
    ∃ (u₁ s₁ : ℝ → ℝ → RadiusLminus.E3),
      (∀ σ ∈ I, Cone.BackwardOrbit (adaptedU fieldVec Lminus.toVec RadiusLminus.frame)
        (adaptedS fieldVec Lminus.toVec RadiusLminus.frame)
        (Metric.closedBall (0 : RadiusLminus.E3 × RadiusLminus.E3) ρ₁) (u₁ σ) (s₁ σ) 0) ∧
      (∀ σ ∈ I, ‖u₁ σ 0‖ + CertificateExplicit.ellL ρ₁ * ρ₁ / RadiusLminus.aL ≤ ρ₁) ∧
      (∀ σ ∈ I, x σ 0 = Lminus.toVec + RadiusLminus.frame.symm (u₁ σ 0, s₁ σ 0)) ∧
      (∀ σ ∈ I, u₁ σ 0 = (RadiusLminus.frame (x σ 0 - Lminus.toVec)).1) := by
  classical
  have key : ∀ σ, ∃ (u s : ℝ → RadiusLminus.E3), σ ∈ I →
      Cone.BackwardOrbit (adaptedU fieldVec Lminus.toVec RadiusLminus.frame)
        (adaptedS fieldVec Lminus.toVec RadiusLminus.frame)
        (Metric.closedBall (0 : RadiusLminus.E3 × RadiusLminus.E3) ρ₁) u s 0 ∧
      u 0 = (RadiusLminus.frame (x σ 0 - Lminus.toVec)).1 ∧
      s 0 = (RadiusLminus.frame (x σ 0 - Lminus.toVec)).2 := by
    intro σ
    by_cases hσ : σ ∈ I
    · obtain ⟨u, s, h⟩ := onManifold_of_rows_L hρ₁ hR₁ hΦ hdG (hball σ hσ) (hbase σ hσ)
        (hrow3 σ hσ) (hrow4 σ hσ) (hG σ hσ)
      exact ⟨u, s, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hσ⟩
  choose u₁ s₁ h using key
  refine ⟨u₁, s₁, fun σ hσ => (h σ hσ).1, fun σ hσ => ?_, fun σ hσ => ?_,
    fun σ hσ => (h σ hσ).2.1⟩
  · rw [(h σ hσ).2.1]; exact hbase σ hσ
  · rw [(h σ hσ).2.1, (h σ hσ).2.2, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply,
      add_sub_cancel]

/-! ## The end at `E⁺` -/

/-- The dropped (energy) direction at `E⁺`: column `1` of `W'^{-1}`. -/
def eE : Fin 6 → ℝ :=
  RadiusEplus.frame.symm (EuclideanSpace.single (1 : Fin 2) (1 : ℝ), (0 : RadiusEplus.E4))

/-- `Ψ` parametrizes the Lean local stable manifold of `E⁺` in the ball of radius `ρ`. -/
def GraphE (ρ : ℝ) (Ψ : RadiusEplus.E4 → RadiusEplus.E2) : Prop :=
  ∀ s₀ : RadiusEplus.E4, ‖s₀‖ + CertificateExplicit.ellE ρ * ρ / RadiusEplus.bE ≤ ρ →
    ∃ (u : ℝ → RadiusEplus.E2) (s : ℝ → RadiusEplus.E4),
      Cone.ForwardOrbit (adaptedU fieldVec Eplus.toVec RadiusEplus.frame)
        (adaptedS fieldVec Eplus.toVec RadiusEplus.frame)
        (Metric.closedBall (0 : RadiusEplus.E2 × RadiusEplus.E4) ρ) u s 0 ∧
      s 0 = s₀ ∧ u 0 = Ψ s₀

/-- **The computed inequality at `E⁺`** (`ends_wprime.py`, `conditions("E", R)`). -/
def DGcubeE : Prop :=
  ∀ z : RadiusEplus.E2 × RadiusEplus.E4, (∀ i, |z.1 i| ≤ 1 / 1000000) →
    (∀ i, |z.2 i| ≤ 1 / 1000000) →
    0 < fderiv ℝ Gvec (Eplus.toVec + RadiusEplus.frame.symm z) eE

lemma slopeE {ρ : ℝ} (hρ : 0 ≤ ρ) (hR : ρ ≤ 1 / 1000000) :
    0 < (1 : ℝ) ∧ CertificateExplicit.ellE ρ < (RadiusEplus.aE - CertificateExplicit.ellE ρ) * 1 ∧
      CertificateExplicit.ellE ρ * 1 < RadiusEplus.bE - CertificateExplicit.ellE ρ :=
  CertificateExplicit.slope_Eplus (CertificateExplicit.ellE_pos hρ)
    (CertificateExplicit.ellE_le hR)
    (by have := CertificateExplicit.ellE_le hR; linarith) le_rfl

/-- A parametrization of the local stable manifold exists (the Perron construction). -/
theorem graphE_exists {ρ : ℝ} (hρ : 0 ≤ ρ) (hR : ρ ≤ 1 / 1000000) : ∃ Ψ, GraphE ρ Ψ := by
  obtain ⟨hL, hL1, hL2⟩ := slopeE hρ hR
  obtain ⟨Ψ, hex, -, -, -⟩ := Perron.exists_stable_manifold_of_fderiv
    (RadiusEplus.restData_Eplus_explicit hρ hR).1.hyp hL hL1 hL2
  exact ⟨Ψ, hex⟩

/-- Two parametrizations of the local stable manifold agree on the admissible base points. -/
theorem graphE_unique {ρ : ℝ} (hρ : 0 ≤ ρ) (hR : ρ ≤ 1 / 1000000)
    {Ψ₁ Ψ₂ : RadiusEplus.E4 → RadiusEplus.E2} (h₁ : GraphE ρ Ψ₁) (h₂ : GraphE ρ Ψ₂)
    {s₀ : RadiusEplus.E4}
    (hb : ‖s₀‖ + CertificateExplicit.ellE ρ * ρ / RadiusEplus.bE ≤ ρ) : Ψ₁ s₀ = Ψ₂ s₀ := by
  obtain ⟨hL, hL1, hL2⟩ := slopeE hρ hR
  obtain ⟨Ψ, -, hall, -, -⟩ := Perron.exists_stable_manifold_of_fderiv
    (RadiusEplus.restData_Eplus_explicit hρ hR).1.hyp hL hL1 hL2
  obtain ⟨u, s, o, hs, hu⟩ := h₁ s₀ hb
  obtain ⟨u', s', o', hs', hu'⟩ := h₂ s₀ hb
  have e1 := (hall u s o (by rw [hs]; exact hb)).1
  have e2 := (hall u' s' o' (by rw [hs']; exact hb)).1
  rw [← hu, ← hu', e1, e2, hs, hs']

/-- **The code's end rows at `E⁺` give a point of the Lean local stable manifold.**
`z = W' (x_N - E⁺)` in the ball of radius `ρ`, with the base condition on its stable part, the
imposed unstable row `z₀ = Ψ(z₂ .. z₅)₀` and the energy equation: then `z` is the time-`0` value
of a forward orbit of the manifold. -/
theorem onManifold_of_rows_E {ρ : ℝ} (hρ : 0 ≤ ρ) (hR : ρ ≤ 1 / 1000000)
    {Ψ : RadiusEplus.E4 → RadiusEplus.E2} (hΨ : GraphE ρ Ψ) (hdG : DGcubeE)
    {xN : Fin 6 → ℝ}
    (hball : RadiusEplus.frame (xN - Eplus.toVec)
      ∈ Metric.closedBall (0 : RadiusEplus.E2 × RadiusEplus.E4) ρ)
    (hbase : ‖(RadiusEplus.frame (xN - Eplus.toVec)).2‖
      + CertificateExplicit.ellE ρ * ρ / RadiusEplus.bE ≤ ρ)
    (hrow0 : (RadiusEplus.frame (xN - Eplus.toVec)).1 0
      = Ψ (RadiusEplus.frame (xN - Eplus.toVec)).2 0)
    (hG : Gvec xN = 0) :
    ∃ (u : ℝ → RadiusEplus.E2) (s : ℝ → RadiusEplus.E4),
      Cone.ForwardOrbit (adaptedU fieldVec Eplus.toVec RadiusEplus.frame)
        (adaptedS fieldVec Eplus.toVec RadiusEplus.frame)
        (Metric.closedBall (0 : RadiusEplus.E2 × RadiusEplus.E4) ρ) u s 0 ∧
      u 0 = (RadiusEplus.frame (xN - Eplus.toVec)).1 ∧
      s 0 = (RadiusEplus.frame (xN - Eplus.toVec)).2 := by
  set z := RadiusEplus.frame (xN - Eplus.toVec) with hz
  obtain ⟨u, s, o, hs0, hu0⟩ := hΨ z.2 hbase
  refine ⟨u, s, o, ?_, hs0⟩
  obtain ⟨hRD, hreg⟩ := RadiusEplus.restData_Eplus_explicit hρ hR
  obtain ⟨hL, hL1, hL2⟩ := slopeE hρ hR
  set m : RadiusEplus.E2 × RadiusEplus.E4 := (u 0, s 0) with hm
  have hGm : Gvec (Eplus.toVec + RadiusEplus.frame.symm m) = 0 :=
    Gvec_eq_zero_of_forwardOrbit (conjugate_adapted fieldVec Eplus.toVec RadiusEplus.frame)
      hRD.hyp hL hL1 hL2 o (by rw [hs0]; exact hbase) hreg
  have hmb : m ∈ Metric.closedBall (0 : RadiusEplus.E2 × RadiusEplus.E4) ρ := o.mem 0 le_rfl
  set τ : ℝ := z.1 1 - u 0 1 with hτ
  have hzm : z - m = τ • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ), (0 : RadiusEplus.E4)) := by
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i
      · simp [hm, hu0, hrow0, EuclideanSpace.single_apply]
      · simp [hm, hτ, EuclideanSpace.single_apply]
    · simp [hm, hs0]
  have hxN : xN = Eplus.toVec + RadiusEplus.frame.symm z := by
    rw [hz, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]
  by_cases hτ0 : τ = 0
  · have h1 : z - m = 0 := by rw [hzm, hτ0, zero_smul]
    have h2 : z = m := sub_eq_zero.mp h1
    rw [h2]
  · exfalso
    set y := Eplus.toVec + RadiusEplus.frame.symm m with hy
    have hline : ∀ σ : ℝ, y + σ • (xN - y)
        = Eplus.toVec + RadiusEplus.frame.symm (m + σ • (z - m)) := by
      intro σ
      rw [hxN, hy, map_add, map_smul, map_sub]
      abel_nf
    have hmem : ∀ σ ∈ Icc (min 0 (1 : ℝ)) (max 0 1),
        m + σ • (z - m) ∈ Metric.closedBall (0 : RadiusEplus.E2 × RadiusEplus.E4) ρ := by
      intro σ hσ
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hσ
      exact (convex_closedBall _ _).add_smul_sub_mem hmb hball hσ
    have h1 : (1 : ℝ) = 0 := by
      refine eq_of_Gvec_zero_on_line (y := y) (e := xN - y) hGm ?_ ?_ ?_
      · rw [one_smul, add_sub_cancel]; exact hG
      · intro σ hσ
        rw [hline σ]
        exact hreg _ (hmem σ hσ)
      · intro σ hσ
        rw [hline σ]
        have hw := hmem σ hσ
        rw [mem_closedBall_zero_iff] at hw
        have hpos := hdG (m + σ • (z - m))
          (fun i => (abs_apply_le_norm _ i).trans ((norm_fst_le _).trans (hw.trans hR)))
          (fun i => (abs_apply_le_norm _ i).trans ((norm_snd_le _).trans (hw.trans hR)))
        have he : xN - y = τ • eE := by
          rw [hxN, hy, add_sub_add_left_eq_sub, ← map_sub, hzm, map_smul]
          rfl
        rw [he, map_smul, smul_eq_mul]
        exact mul_ne_zero hτ0 hpos.ne'
    exact one_ne_zero h1

/-- The code's end rows at `E⁺` give the end condition `EndE` of the shooting system. -/
theorem endE_of_rows {ρ : ℝ} (hρ : 0 ≤ ρ) (hR : ρ ≤ 1 / 1000000)
    {Ψ : RadiusEplus.E4 → RadiusEplus.E2} (hΨ : GraphE ρ Ψ) (hdG : DGcubeE)
    {xN : Fin 6 → ℝ}
    (hball : RadiusEplus.frame (xN - Eplus.toVec)
      ∈ Metric.closedBall (0 : RadiusEplus.E2 × RadiusEplus.E4) ρ)
    (hbase : ‖(RadiusEplus.frame (xN - Eplus.toVec)).2‖
      + CertificateExplicit.ellE ρ * ρ / RadiusEplus.bE ≤ ρ)
    (hrow0 : (RadiusEplus.frame (xN - Eplus.toVec)).1 0
      = Ψ (RadiusEplus.frame (xN - Eplus.toVec)).2 0)
    (hG : Gvec xN = 0) : EndE ρ xN := by
  obtain ⟨u, s, o, hu, hs⟩ := onManifold_of_rows_E hρ hR hΨ hdG hball hbase hrow0 hG
  refine ⟨u, s, o, by rw [hs]; exact hbase, ?_⟩
  rw [hu, hs, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]

/-- **The fields `u₂ s₂ o₂ hbase₂ hxN` of `ComputedInterval` from the code's end rows**, for the
last nodes `x σ N`, `σ ∈ I`. The chosen `s₂ σ 0` is the stable part of `W' (x σ N - E⁺)`. -/
theorem data_of_rows_E {I : Set ℝ} {N : ℕ} {ρ₂ : ℝ} (hρ₂ : 0 ≤ ρ₂) (hR₂ : ρ₂ ≤ 1 / 1000000)
    {Ψ : RadiusEplus.E4 → RadiusEplus.E2} (hΨ : GraphE ρ₂ Ψ) (hdG : DGcubeE)
    {x : ℝ → ℕ → Fin 6 → ℝ}
    (hball : ∀ σ ∈ I, RadiusEplus.frame (x σ N - Eplus.toVec)
      ∈ Metric.closedBall (0 : RadiusEplus.E2 × RadiusEplus.E4) ρ₂)
    (hbase : ∀ σ ∈ I, ‖(RadiusEplus.frame (x σ N - Eplus.toVec)).2‖
      + CertificateExplicit.ellE ρ₂ * ρ₂ / RadiusEplus.bE ≤ ρ₂)
    (hrow0 : ∀ σ ∈ I, (RadiusEplus.frame (x σ N - Eplus.toVec)).1 0
      = Ψ (RadiusEplus.frame (x σ N - Eplus.toVec)).2 0)
    (hG : ∀ σ ∈ I, Gvec (x σ N) = 0) :
    ∃ (u₂ : ℝ → ℝ → RadiusEplus.E2) (s₂ : ℝ → ℝ → RadiusEplus.E4),
      (∀ σ ∈ I, Cone.ForwardOrbit (adaptedU fieldVec Eplus.toVec RadiusEplus.frame)
        (adaptedS fieldVec Eplus.toVec RadiusEplus.frame)
        (Metric.closedBall (0 : RadiusEplus.E2 × RadiusEplus.E4) ρ₂) (u₂ σ) (s₂ σ) 0) ∧
      (∀ σ ∈ I, ‖s₂ σ 0‖ + CertificateExplicit.ellE ρ₂ * ρ₂ / RadiusEplus.bE ≤ ρ₂) ∧
      (∀ σ ∈ I, x σ N = Eplus.toVec + RadiusEplus.frame.symm (u₂ σ 0, s₂ σ 0)) ∧
      (∀ σ ∈ I, s₂ σ 0 = (RadiusEplus.frame (x σ N - Eplus.toVec)).2) := by
  classical
  have key : ∀ σ, ∃ (u : ℝ → RadiusEplus.E2) (s : ℝ → RadiusEplus.E4), σ ∈ I →
      Cone.ForwardOrbit (adaptedU fieldVec Eplus.toVec RadiusEplus.frame)
        (adaptedS fieldVec Eplus.toVec RadiusEplus.frame)
        (Metric.closedBall (0 : RadiusEplus.E2 × RadiusEplus.E4) ρ₂) u s 0 ∧
      u 0 = (RadiusEplus.frame (x σ N - Eplus.toVec)).1 ∧
      s 0 = (RadiusEplus.frame (x σ N - Eplus.toVec)).2 := by
    intro σ
    by_cases hσ : σ ∈ I
    · obtain ⟨u, s, h⟩ := onManifold_of_rows_E hρ₂ hR₂ hΨ hdG (hball σ hσ) (hbase σ hσ)
        (hrow0 σ hσ) (hG σ hσ)
      exact ⟨u, s, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hσ⟩
  choose u₂ s₂ h using key
  refine ⟨u₂, s₂, fun σ hσ => (h σ hσ).1, fun σ hσ => ?_, fun σ hσ => ?_,
    fun σ hσ => (h σ hσ).2.2⟩
  · rw [(h σ hσ).2.2]; exact hbase σ hσ
  · rw [(h σ hσ).2.1, (h σ hσ).2.2, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply,
      add_sub_cancel]

end

end CollinearScattering.EndRowsManifold
