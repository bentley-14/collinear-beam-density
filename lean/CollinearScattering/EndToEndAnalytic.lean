import CollinearScattering.EndToEnd
import CollinearScattering.ClusteringAlgebra

/-!
# The non-computational fields of `ExplicitCertifiedInterval`, proved

`EndToEnd.ExplicitCertifiedInterval` asks for two kinds of fields that are not computed by the
interval verifier:

* the frame constants `K₁, K₂` with `|(frame.symm z) 3| ≤ K ‖z‖` at `L⁻` and `E⁺`;
* a set `S` on which `fieldVec` is Lipschitz and `|z 3|` is bounded.

Both are proved here.

* `frame_Lminus_row3`: `|(RadiusLminus.frame.symm z) 3| ≤ K₁ ‖z‖` with `K₁ = 11161/5000`
  (= 2.2322). The row of the inverse frame is `(a, b)` with `‖a‖ ≤ 1.968`, `‖b‖ ≤ 0.2642`, and the
  norm on `E3 × E3` is the max of the block norms, so `‖a‖ + ‖b‖` bounds the row (Cauchy-Schwarz on
  each block). This is smaller than the absolute row sum `brow ≈ 3.0468` of `lean_constants.py`.
* `frame_Eplus_row3`: `|(RadiusEplus.frame.symm z) 3| ≤ 1 * ‖z‖` (the row is `z.2 2`).
* `lipschitzOnWith_of_isCompact`: a map that is Lipschitz on a neighbourhood of every point of a
  compact set is Lipschitz on that set (Lebesgue number of a finite subcover).
* `lipschitz_Kset`: `fieldVec` is Lipschitz on `Clustering.Kset n δ B` for `δ > 0`
  (`contDiffAt_fieldVec` on the regular states).
* `abs3_le_of_mem_Kset`: `|z 3| ≤ B + 1` on `Kset n δ B`.
* `ExplicitCertifiedInterval.ofKset`: the constructor that takes every other field and, in place of
  `S K hF M hM hS`, explicit `n δ B` with `0 < δ` and the membership claim that every piece lies in
  `Kset n δ B`.
-/

namespace CollinearScattering.EndToEndAnalytic

open Set Filter Topology
open scoped NNReal
open CollinearScattering.Reduced CollinearScattering.CertificateChart
  CollinearScattering.BranchInteger CollinearScattering.EndToEnd

noncomputable section

/-! ## Frame bounds -/

/-- Cauchy-Schwarz for three terms with a bound on the coefficient norm. -/
lemma abs_dot3_le {a0 a1 a2 x0 x1 x2 A : ℝ} (hA0 : 0 ≤ A) (hA : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 ≤ A ^ 2) :
    |a0 * x0 + a1 * x1 + a2 * x2| ≤ A * √(x0 ^ 2 + x1 ^ 2 + x2 ^ 2) := by
  have hs : 0 ≤ x0 ^ 2 + x1 ^ 2 + x2 ^ 2 := by positivity
  have hcs : (a0 * x0 + a1 * x1 + a2 * x2) ^ 2 ≤ A ^ 2 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) := by
    have h1 : (a0 * x0 + a1 * x1 + a2 * x2) ^ 2
        ≤ (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) := by
      nlinarith [sq_nonneg (a0 * x1 - a1 * x0), sq_nonneg (a0 * x2 - a2 * x0),
        sq_nonneg (a1 * x2 - a2 * x1)]
    exact h1.trans (mul_le_mul_of_nonneg_right hA hs)
  calc |a0 * x0 + a1 * x1 + a2 * x2| ≤ √(A ^ 2 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2)) :=
        Real.abs_le_sqrt hcs
    _ = A * √(x0 ^ 2 + x1 ^ 2 + x2 ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA0]

lemma norm_E3 (x : RadiusLminus.E3) : ‖x‖ = √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

/-- The row bound in `E3 × E3`. -/
lemma row_bound_E3 {a0 a1 a2 b0 b1 A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 ≤ A ^ 2) (hB : b0 ^ 2 + b1 ^ 2 ≤ B ^ 2)
    (z : RadiusLminus.E3 × RadiusLminus.E3) :
    |a0 * z.1 0 + a1 * z.1 1 + a2 * z.1 2 + b0 * z.2 0 + b1 * z.2 1| ≤ (A + B) * ‖z‖ := by
  have h1 := abs_dot3_le (x0 := z.1 0) (x1 := z.1 1) (x2 := z.1 2) hA0 hA
  have h2 := abs_dot3_le (a2 := 0) (x0 := z.2 0) (x1 := z.2 1) (x2 := z.2 2) hB0
    (by simpa using hB)
  rw [← norm_E3] at h1 h2
  have e : a0 * z.1 0 + a1 * z.1 1 + a2 * z.1 2 + b0 * z.2 0 + b1 * z.2 1
      = (a0 * z.1 0 + a1 * z.1 1 + a2 * z.1 2) + (b0 * z.2 0 + b1 * z.2 1 + 0 * z.2 2) := by ring
  rw [e]
  calc _ ≤ |a0 * z.1 0 + a1 * z.1 1 + a2 * z.1 2| + |b0 * z.2 0 + b1 * z.2 1 + 0 * z.2 2| :=
        abs_add_le _ _
    _ ≤ A * ‖z.1‖ + B * ‖z.2‖ := add_le_add h1 h2
    _ ≤ A * ‖z‖ + B * ‖z‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le z) hA0)
          (mul_le_mul_of_nonneg_left (norm_snd_le z) hB0)
    _ = (A + B) * ‖z‖ := by ring

/-- The constant `K₁` at `L⁻`. -/
def K₁ : ℝ := 11161 / 5000

/-- The constant `K₂` at `E⁺`. -/
def K₂ : ℝ := 1

lemma K₁_nonneg : 0 ≤ K₁ := by norm_num [K₁]

lemma K₂_nonneg : 0 ≤ K₂ := by norm_num [K₂]

/-- **Coordinate 3 in the frame at `L⁻`.** -/
theorem frame_Lminus_row3 (z : RadiusLminus.E3 × RadiusLminus.E3) :
    |(RadiusLminus.frame.symm z) 3| ≤ K₁ * ‖z‖ := by
  rw [RadiusLminus.frame_symm_apply, RadiusLminus.v6_3]
  refine (row_bound_E3 (A := 1968 / 1000) (B := 2642 / 10000) ?_ ?_ ?_ ?_ z).trans_eq ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num [K₁]

/-- **Coordinate 3 in the frame at `E⁺`.** -/
theorem frame_Eplus_row3 (z : RadiusEplus.E2 × RadiusEplus.E4) :
    |(RadiusEplus.frame.symm z) 3| ≤ K₂ * ‖z‖ := by
  rw [RadiusEplus.frame_symm_apply, RadiusEplus.v6_3, one_mul, K₂, one_mul]
  have h : |z.2 2| ≤ ‖z.2‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
    refine Real.abs_le_sqrt ?_
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z.2 0), sq_nonneg (z.2 1), sq_nonneg (z.2 3)]
  exact h.trans (norm_snd_le z)

/-! ## Lipschitz on a compact set from local Lipschitz -/

/-- **A map that is Lipschitz on a neighbourhood of every point of a compact set is Lipschitz on
the set.** -/
theorem lipschitzOnWith_of_isCompact {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {s : Set X} (hs : IsCompact s)
    (hloc : ∀ x ∈ s, ∃ K : ℝ≥0, ∃ t ∈ 𝓝 x, LipschitzOnWith K f t) :
    ∃ K : ℝ≥0, LipschitzOnWith K f s := by
  classical
  -- continuity and the bound on the image
  have hf : ContinuousOn f s := fun x hx => by
    obtain ⟨K, t, ht, hL⟩ := hloc x hx
    exact (hL.continuousOn.continuousAt ht).continuousWithinAt
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (hs.image_of_continuousOn hf).isBounded
  -- a ball for each point
  have hball : ∀ x : s, ∃ K : ℝ≥0, ∃ ε > 0, LipschitzOnWith K f (Metric.ball (x : X) ε) := by
    intro x
    obtain ⟨K, t, ht, hL⟩ := hloc x x.2
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.mp ht
    exact ⟨K, ε, hε, hL.mono hεt⟩
  choose Kf ε hε hL using hball
  obtain ⟨u, hu⟩ := hs.elim_finite_subcover (fun x : s => Metric.ball (x : X) (ε x))
    (fun _ => Metric.isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hε _)⟩)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (c := fun i : u => Metric.ball
      ((i : s) : X) (ε i)) hs (fun _ => Metric.isOpen_ball) (by
    intro x hx
    obtain ⟨i, hi, hx'⟩ := mem_iUnion₂.mp (hu hx)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hx'⟩)
  set Kmax : ℝ≥0 := u.sup Kf
  set C' : ℝ := max C 0
  refine ⟨Real.toNNReal ((Kmax : ℝ) + C' / δ), LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  have hC' : 0 ≤ C' := le_max_right _ _
  have hK0 : 0 ≤ (Kmax : ℝ) + C' / δ := by positivity
  rw [Real.coe_toNNReal _ hK0]
  have hd := dist_nonneg (x := x) (y := y)
  rcases lt_or_ge (dist x y) δ with h | h
  · obtain ⟨i, hi⟩ := hleb x hx
    have hxb : x ∈ Metric.ball ((i : s) : X) (ε i) := hi (Metric.mem_ball_self hδ)
    have hyb : y ∈ Metric.ball ((i : s) : X) (ε i) := hi (by rw [Metric.mem_ball, dist_comm]; exact h)
    have h1 := (hL i).dist_le_mul x hxb y hyb
    have h2 : (Kf i : ℝ) ≤ Kmax := by
      exact_mod_cast Finset.le_sup (f := Kf) i.2
    have h3 : 0 ≤ C' / δ * dist x y := by positivity
    nlinarith
  · have h1 : dist (f x) (f y) ≤ C' :=
      (hC (mem_image_of_mem f hx) (mem_image_of_mem f hy)).trans (le_max_left _ _)
    have h2 : C' ≤ C' / δ * dist x y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      exact mul_le_mul_of_nonneg_left h hC'
    have h3 : 0 ≤ (Kmax : ℝ) * dist x y := by positivity
    nlinarith

/-! ## The field on the compact sets `Kset` -/

/-- **`fieldVec` is Lipschitz on `Kset n δ B` for `δ > 0`.** -/
theorem lipschitz_Kset {n δ B : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ≥0, LipschitzOnWith K fieldVec (Clustering.Kset n δ B) :=
  lipschitzOnWith_of_isCompact (Clustering.isCompact_Kset n δ B) fun _ hx =>
    (contDiffAt_fieldVec (Clustering.regular_of_mem_Kset hδ hx)).exists_lipschitzOnWith

/-- The Lipschitz constant of `fieldVec` on `Kset n δ B` (a chosen one). -/
def lipK (n δ B : ℝ) : ℝ≥0 :=
  if hδ : 0 < δ then Classical.choose (lipschitz_Kset (n := n) (B := B) hδ) else 0

lemma lipK_spec {n δ B : ℝ} (hδ : 0 < δ) :
    LipschitzOnWith (lipK n δ B) fieldVec (Clustering.Kset n δ B) := by
  rw [lipK, dif_pos hδ]
  exact Classical.choose_spec (lipschitz_Kset (n := n) (B := B) hδ)

/-- **`|z 3| ≤ B + 1` on `Kset n δ B`.** -/
theorem abs3_le_of_mem_Kset {n δ B : ℝ} {z : Fin 6 → ℝ} (hz : z ∈ Clustering.Kset n δ B) :
    |z 3| ≤ B + 1 := by
  obtain ⟨-, -, -, hβ⟩ := hz
  have := Clustering.abs_le_sq_add_one (z 3)
  nlinarith [sq_nonneg (z 2), sq_nonneg (z 4), sq_nonneg (z 5)]

/-! ## The constructor -/

/-- **An explicit certified interval from the computed fields.** The frame constants are
`K₁ = 11161/5000`, `K₂ = 1` (`frame_Lminus_row3`, `frame_Eplus_row3`); the set of the pieces is
`Kset n δ B` with the Lipschitz constant `lipK n δ B` and the bound `M = B + 1`. The only claim about
the set left to the verifier is `hS`: every piece lies in `Kset n δ B`, for explicit `n`, `δ > 0`,
`B`. -/
def ofKset {I : Set ℝ}
    (ρ₁ ρ₂ L₁ L₂ : ℝ) (hρ₁ : 0 ≤ ρ₁) (hR₁ : ρ₁ ≤ 1 / 1000000) (hρ₂ : 0 ≤ ρ₂)
    (hR₂ : ρ₂ ≤ 1 / 1000000)
    (hL₁lo : (63 / 100) * CertificateExplicit.ellL ρ₁ ≤ L₁) (hL₁hi : L₁ ≤ 1)
    (hL₂lo : (377 / 1000) * CertificateExplicit.ellE ρ₂ ≤ L₂) (hL₂hi : L₂ ≤ 1)
    (N : ℕ) (lc : ℕ → Bool) (h0 : lc 0 = false) (hN : lc N = false) (T : ℕ → ℝ) (g : ℕ → ℂ)
    (kb : ℕ → ℤ) (x : ℝ → ℕ → Fin 6 → ℝ) (ynode : ℝ → ℕ → Fin 6 → ℝ) (dR : ℕ → ℝ)
    (γR : ℝ → ℕ → ℝ → Fin 6 → ℝ)
    (hsegR : ∀ σ ∈ I, ∀ i < N, lc i = false →
      0 ≤ dR i ∧ Glue.SolOn fieldVec (γR σ i) (Icc 0 (dR i)) ∧ γR σ i 0 = x σ i ∧
        γR σ i (dR i) = x σ (i + 1))
    (hregR : ∀ σ ∈ I, ∀ i < N, lc i = false → ∀ t ∈ Icc 0 (dR i),
      (State.ofVec (γR σ i t)).Regular)
    (y : ℝ → ℕ → ℝ → Fin 6 → ℝ) (J : ℝ → ℕ → Set ℝ)
    (hLC : ∀ σ ∈ I, ∀ i < N, lc i = true →
      LCFlow pair23 (y σ i) (J σ i) (T i) ∧ y σ i 0 = ynode σ i)
    (hG0 : ∀ σ ∈ I, ∀ i < N, lc i = true → GLC (y σ i 0) = 0)
    (hLp : ∀ σ ∈ I, ∀ i < N, lc i = true → ∀ s ∈ J σ i, Lp (y σ i s) ≠ 0)
    (hxLC : ∀ σ ∈ I, ∀ i < N, lc i = true →
      x σ i = fromLC pair23 (y σ i 0) ∧ x σ (i + 1) = fromLC pair23 (y σ i (T i)))
    (u₁ : ℝ → ℝ → RadiusLminus.E3) (s₁ : ℝ → ℝ → RadiusLminus.E3)
    (o₁ : ∀ σ ∈ I, Cone.BackwardOrbit (adaptedU fieldVec Lminus.toVec RadiusLminus.frame)
      (adaptedS fieldVec Lminus.toVec RadiusLminus.frame)
      (Metric.closedBall (0 : RadiusLminus.E3 × RadiusLminus.E3) ρ₁) (u₁ σ) (s₁ σ) 0)
    (hbase₁ : ∀ σ ∈ I, ‖u₁ σ 0‖ + CertificateExplicit.ellL ρ₁ * ρ₁ / RadiusLminus.aL ≤ ρ₁)
    (hx₀ : ∀ σ ∈ I, x σ 0 = Lminus.toVec + RadiusLminus.frame.symm (u₁ σ 0, s₁ σ 0))
    (u₂ : ℝ → ℝ → RadiusEplus.E2) (s₂ : ℝ → ℝ → RadiusEplus.E4)
    (o₂ : ∀ σ ∈ I, Cone.ForwardOrbit (adaptedU fieldVec Eplus.toVec RadiusEplus.frame)
      (adaptedS fieldVec Eplus.toVec RadiusEplus.frame)
      (Metric.closedBall (0 : RadiusEplus.E2 × RadiusEplus.E4) ρ₂) (u₂ σ) (s₂ σ) 0)
    (hbase₂ : ∀ σ ∈ I, ‖s₂ σ 0‖ + CertificateExplicit.ellE ρ₂ * ρ₂ / RadiusEplus.bE ≤ ρ₂)
    (hxN : ∀ σ ∈ I, x σ N = Eplus.toVec + RadiusEplus.frame.symm (u₂ σ 0, s₂ σ 0))
    (hslow : ∀ σ ∈ I, ‖CertificateExplicit.πr (s₂ σ 0)‖ ≤ ‖CertificateExplicit.πp (s₂ σ 0)‖)
    (hp0 : ∀ σ ∈ I, CertificateExplicit.πp (s₂ σ 0) ≠ 0)
    (Λ₁ : ℝ → (ℝ → Fin 6 → ℝ) →ₗ[ℝ] ℝ) (Λ₂ : ℝ → (ℝ → Fin 6 → ℝ) →ₗ[ℝ] ℝ)
    (hnd : ∀ σ ∈ I, ∀ Q w : ℝ → Fin 6 → ℝ,
      (∀ i < N, ∀ t ∈ Icc 0 (segDur lc dR (y σ) T i),
        Q (∑ j ∈ Finset.range i, segDur lc dR (y σ) T j + t) = segPiece lc (γR σ) (y σ) T i t) →
      (∀ t ∈ Icc 0 (∑ j ∈ Finset.range N, segDur lc dR (y σ) T j),
        HasDerivAt w (fderiv ℝ fieldVec (Q t) (w t)) t) →
      (∀ t ∈ Icc 0 (∑ j ∈ Finset.range N, segDur lc dR (y σ) T j),
        fderiv ℝ Gvec (Q t) (w t) = 0) →
      ‖(RadiusLminus.frame (w 0)).2‖ ≤ L₁ * ‖(RadiusLminus.frame (w 0)).1‖ →
      (∀ c : ℝ,
        ‖(RadiusEplus.frame (w (∑ j ∈ Finset.range N, segDur lc dR (y σ) T j)
            + c • fieldVec (x σ N))).1‖
          ≤ L₂ * ‖(RadiusEplus.frame (w (∑ j ∈ Finset.range N, segDur lc dR (y σ) T j)
            + c • fieldVec (x σ N))).2‖) →
      Λ₁ σ w = 0 → Λ₂ σ w = 0 →
      ∀ t ∈ Icc 0 (∑ j ∈ Finset.range N, segDur lc dR (y σ) T j), w t = 0)
    -- the compact set of the pieces
    (n δ B : ℝ) (hδ : 0 < δ)
    (hS : ∀ σ ∈ I, ∀ i < N, ∀ t ∈ Icc 0 (segDur lc dR (y σ) T i),
      segPiece lc (γR σ) (y σ) T i t ∈ Clustering.Kset n δ B)
    -- the code's angle
    (code : ℝ → ℕ → ℝ)
    (hRR : ∀ σ ∈ I, ∀ i < N, lc i = false → lc (i + 1) = false →
      code σ i = ∫ t in (0 : ℝ)..dR i, γR σ i t 3)
    (hRL : ∀ σ ∈ I, ∀ i < N, lc i = false → lc (i + 1) = true →
      0 < (D2 pair23 (x σ (i + 1)) * (starRingEnd ℂ) (g i)).re ∧
      code σ i = (∫ t in (0 : ℝ)..dR i, γR σ i t 3)
        + codeArg (g i) (kb i) (D2 pair23 (x σ (i + 1))))
    (hLL : ∀ σ ∈ I, ∀ i < N, lc i = true → lc (i + 1) = true →
      y σ i (T i) = ynode σ (i + 1) ∧ code σ i = ∫ s in (0 : ℝ)..T i, codeIntegrand (y σ i s))
    (hLR : ∀ σ ∈ I, ∀ i < N, lc i = true → lc (i + 1) = false →
      0 < (E1 pair23 (y σ i (T i)) * (starRingEnd ℂ) (g i)).re ∧
      code σ i = (∫ s in (0 : ℝ)..T i, codeIntegrand (y σ i s))
        + codeArg (g i) (kb i) (E1 pair23 (y σ i (T i))))
    (hxc : ∀ i ≤ N, ContinuousOn (fun σ => x σ i) I)
    (hentry : ∀ i < N, lc i = true → (∀ j, i = j + 1 → lc j = false) →
      ContinuousOn (fun σ => ynode σ i) I) :
    ExplicitCertifiedInterval I where
  ρ₁ := ρ₁
  ρ₂ := ρ₂
  L₁ := L₁
  L₂ := L₂
  hρ₁ := hρ₁
  hR₁ := hR₁
  hρ₂ := hρ₂
  hR₂ := hR₂
  hL₁lo := hL₁lo
  hL₁hi := hL₁hi
  hL₂lo := hL₂lo
  hL₂hi := hL₂hi
  K₁ := K₁
  K₂ := K₂
  hK₁0 := K₁_nonneg
  hK₂0 := K₂_nonneg
  hK₁ := frame_Lminus_row3
  hK₂ := frame_Eplus_row3
  N := N
  lc := lc
  h0 := h0
  hN := hN
  T := T
  g := g
  kb := kb
  x := x
  ynode := ynode
  dR := dR
  γR := γR
  hsegR := hsegR
  hregR := hregR
  y := y
  J := J
  hLC := hLC
  hG0 := hG0
  hLp := hLp
  hxLC := hxLC
  u₁ := u₁
  s₁ := s₁
  o₁ := o₁
  hbase₁ := hbase₁
  hx₀ := hx₀
  u₂ := u₂
  s₂ := s₂
  o₂ := o₂
  hbase₂ := hbase₂
  hxN := hxN
  hslow := hslow
  hp0 := hp0
  Λ₁ := Λ₁
  Λ₂ := Λ₂
  hnd := hnd
  S := Clustering.Kset n δ B
  K := lipK n δ B
  hF := lipK_spec hδ
  M := B + 1
  hM := fun _ hz => abs3_le_of_mem_Kset hz
  hS := hS
  code := code
  hRR := hRR
  hRL := hRL
  hLL := hLL
  hLR := hLR
  hxc := hxc
  hentry := hentry

end

end CollinearScattering.EndToEndAnalytic
