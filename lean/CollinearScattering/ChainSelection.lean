import CollinearScattering.ConnectingData
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# Continuous choices along a window: the transversal pair and the phase

Two of the per-orbit choices of `ReducedShadow.connection_setup`, made along a parameter window
`[θ₀, θ₁]` (fields `e`, `φ`, `rank_lower`, `ph`, `phase` of `ChainFamily.WindowFamily`).

* `continuousOn_clm_apply`, `continuousOn_Λ`: `θ ↦ Λ θ κ` is continuous, from the formula
  `hΛ` of `WindowFamily`, the continuity of the variations `Wv_cont` and the pointwise
  continuity `B₀_cont` (finite dimension turns pointwise into joint continuity).
* `selection_of_ne_zero`: a nonzero `Λ θ` has a unit `e` and a functional `φ`, `‖φ‖ ≤ 1`, with
  `φ (Λ θ e) ≠ 0`.
* `exists_subwindow_selection`: there is `δ > 0` such that on every subwindow of length `< δ`
  one constant pair `(e, φ)` works with a uniform lower bound `c ≤ |φ (Λ θ e)|`. The selection
  is constant, hence continuous, on each such subwindow; the window is covered by finitely many
  of them (`WindowFamily.restrict`).
* `exists_phase_lift`: a continuous nonvanishing `z` on `[θ₀, θ₁]` has a continuous phase `ph`
  with `z θ = ‖z θ‖ exp (i ph θ)` on the whole window (path lifting for the covering
  `exp : ℂ → ℂ \ {0}`, `isCoveringMap_exp`).
-/

open Set Filter Topology Metric

namespace CollinearScattering.ChainSelection

open CollinearScattering CollinearScattering.Reduced

noncomputable section

/-- Pointwise continuity of a family of linear maps on a Euclidean space, applied to a
continuous vector, is continuous. -/
lemma continuousOn_clm_apply {ι : Type*} [Fintype ι] {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] {s : Set ℝ} {B : ℝ → EuclideanSpace ℝ ι →L[ℝ] U}
    (hB : ∀ κ, ContinuousOn (fun θ => B θ κ) s) {v : ℝ → EuclideanSpace ℝ ι}
    (hv : ContinuousOn v s) : ContinuousOn (fun θ => B θ (v θ)) s := by
  classical
  have h : ∀ θ, B θ (v θ) = ∑ i, v θ i • B θ (EuclideanSpace.single i 1) := by
    intro θ
    conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr (v θ)]
    simp only [map_sum, map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  have h' : (fun θ => B θ (v θ)) = fun θ => ∑ i, v θ i • B θ (EuclideanSpace.single i 1) :=
    funext h
  rw [h']
  refine continuousOn_finsetSum _ fun i _ => ?_
  have hi : ContinuousOn (fun θ => v θ i) s :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hv
  exact hi.smul (hB _)

/-- **`Λ θ κ` is continuous in `θ`**, from the formula of `RankStatement` / `WindowFamily.hΛ`. -/
theorem continuousOn_Λ {θ₀ θ₁ τE : ℝ}
    {Wv : ℝ → LagrangeFrame.E3 →ₗ[ℝ] (ℝ → Fin 6 → ℝ)}
    {B₀ : ℝ → EulerFrame.E4 →L[ℝ] EulerFrame.E2} {Λ : ℝ → LagrangeFrame.E3 →ₗ[ℝ] EulerFrame.E2}
    (hΛ : ∀ θ ∈ Icc θ₀ θ₁, ∀ κ,
      Λ θ κ = (EulerFrame.frame (Wv θ κ τE)).1 - B₀ θ (EulerFrame.frame (Wv θ κ τE)).2)
    (hW : ∀ κ t, ContinuousOn (fun θ => Wv θ κ t) (Icc θ₀ θ₁))
    (hB : ∀ κ, ContinuousOn (fun θ => B₀ θ κ) (Icc θ₀ θ₁)) :
    ∀ κ, ContinuousOn (fun θ => Λ θ κ) (Icc θ₀ θ₁) := by
  intro κ
  have h1 : ContinuousOn (fun θ => (EulerFrame.frame (Wv θ κ τE)).1) (Icc θ₀ θ₁) :=
    (continuous_fst.comp EulerFrame.frame.continuous).comp_continuousOn (hW κ τE)
  have h2 : ContinuousOn (fun θ => (EulerFrame.frame (Wv θ κ τE)).2) (Icc θ₀ θ₁) :=
    (continuous_snd.comp EulerFrame.frame.continuous).comp_continuousOn (hW κ τE)
  exact (h1.sub (continuousOn_clm_apply hB h2)).congr fun θ hθ => hΛ θ hθ κ

/-- A nonzero linear map has a unit vector and a functional of norm `≤ 1` with
`φ (M e) ≠ 0`. -/
theorem selection_of_ne_zero {V U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {M : V →ₗ[ℝ] U} {κ : V} (hκ : M κ ≠ 0) :
    ∃ (e : V) (φ : U →L[ℝ] ℝ), ‖e‖ = 1 ∧ ‖φ‖ ≤ 1 ∧ φ (M e) ≠ 0 := by
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    exact hκ (map_zero M)
  have hn : 0 < ‖κ‖ := norm_pos_iff.mpr hκ0
  have hMe : M (‖κ‖⁻¹ • κ) ≠ 0 := by
    rw [map_smul]
    exact smul_ne_zero (inv_ne_zero hn.ne') hκ
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector ℝ (M (‖κ‖⁻¹ • κ)) (norm_ne_zero_iff.mpr hMe)
  refine ⟨‖κ‖⁻¹ • κ, g, ?_, hg.le, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · rw [hgx]
    exact_mod_cast (norm_pos_iff.mpr hMe).ne'

/-- **A constant transversal pair on every short subwindow.** If `Λ θ κ` is continuous in `θ`
and every `Λ θ` has a transversal pair, there is `δ > 0` such that every subwindow `[a, b]` of
length `< δ` has one pair `(e, φ)`, `‖e‖ = 1`, `‖φ‖ ≤ 1`, and `c > 0` with `c ≤ |φ (Λ θ e)|`
for all `θ ∈ [a, b]`. -/
theorem exists_subwindow_selection {V U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {θ₀ θ₁ : ℝ} {Λ : ℝ → V →ₗ[ℝ] U}
    (hc : ∀ κ, ContinuousOn (fun θ => Λ θ κ) (Icc θ₀ θ₁))
    (hsel : ∀ θ ∈ Icc θ₀ θ₁, ∃ (e : V) (φ : U →L[ℝ] ℝ), ‖e‖ = 1 ∧ ‖φ‖ ≤ 1 ∧ φ (Λ θ e) ≠ 0) :
    ∃ δ > 0, ∀ a b : ℝ, θ₀ ≤ a → a ≤ b → b ≤ θ₁ → b - a < δ →
      ∃ (e : V) (φ : U →L[ℝ] ℝ) (c : ℝ), ‖e‖ = 1 ∧ ‖φ‖ ≤ 1 ∧ 0 < c ∧
        ∀ θ ∈ Icc a b, c ≤ |φ (Λ θ e)| := by
  choose! e φ he hφ hne using hsel
  -- the radius of each local bound
  have hloc : ∀ i ∈ Icc θ₀ θ₁, ∃ r > 0, ∀ θ ∈ Icc θ₀ θ₁, dist θ i < r →
      |φ i (Λ θ (e i)) - φ i (Λ i (e i))| < |φ i (Λ i (e i))| / 2 := by
    intro i hi
    have hf : ContinuousOn (fun θ => φ i (Λ θ (e i))) (Icc θ₀ θ₁) :=
      (φ i).continuous.comp_continuousOn (hc (e i))
    have hpos : 0 < |φ i (Λ i (e i))| / 2 := by
      have := abs_pos.mpr (hne i hi)
      linarith
    obtain ⟨r, hr, H⟩ := Metric.continuousWithinAt_iff.mp (hf i hi) _ hpos
    exact ⟨r, hr, fun θ hθ hd => by
      have := H hθ hd
      rwa [Real.dist_eq] at this⟩
  choose! r hr H using hloc
  obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric (s := Icc θ₀ θ₁)
    (c := fun i : Icc θ₀ θ₁ => ball (i : ℝ) (r i)) isCompact_Icc (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr x hx)⟩)
  refine ⟨δ, hδ, fun a b ha hab hb hlen => ?_⟩
  have haI : a ∈ Icc θ₀ θ₁ := ⟨ha, hab.trans hb⟩
  obtain ⟨⟨i, hi⟩, hball⟩ := hL a haI
  refine ⟨e i, φ i, |φ i (Λ i (e i))| / 2, he i hi, hφ i hi, ?_, fun θ hθ => ?_⟩
  · have := abs_pos.mpr (hne i hi)
    linarith
  · have hθI : θ ∈ Icc θ₀ θ₁ := ⟨ha.trans hθ.1, hθ.2.trans hb⟩
    have hθb : θ ∈ ball a δ := by
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hθ.1])]
      linarith [hθ.2]
    have hd : dist θ i < r i := mem_ball.mp (hball hθb)
    have h1 := H i hi θ hθI hd
    have h2 : |φ i (Λ i (e i))| ≤ |φ i (Λ θ (e i))| + |φ i (Λ θ (e i)) - φ i (Λ i (e i))| := by
      have := abs_sub_abs_le_abs_sub (φ i (Λ i (e i))) (φ i (Λ θ (e i)))
      rw [abs_sub_comm (φ i (Λ i (e i)))] at this
      linarith
    linarith

/-- **A continuous phase along the whole window.** A continuous nonvanishing `z` on `[θ₀, θ₁]`
has a continuous `ph` with `z θ = ‖z θ‖ exp (i ph θ)` for all `θ ∈ [θ₀, θ₁]`. -/
theorem exists_phase_lift {θ₀ θ₁ : ℝ} (hθ : θ₀ ≤ θ₁) {z : ℝ → ℂ}
    (hz : ContinuousOn z (Icc θ₀ θ₁)) (h0 : ∀ θ ∈ Icc θ₀ θ₁, z θ ≠ 0) :
    ∃ ph : ℝ → ℝ, ContinuousOn ph (Icc θ₀ θ₁) ∧
      ∀ θ ∈ Icc θ₀ θ₁, z θ = (‖z θ‖ : ℂ) * Complex.exp (ph θ * Complex.I) := by
  set g : unitInterval → ℝ := fun s => θ₀ + (s : ℝ) * (θ₁ - θ₀) with hgdef
  have hg : ∀ s, g s ∈ Icc θ₀ θ₁ := by
    intro s
    have h1 := s.2.1
    have h2 := s.2.2
    refine ⟨?_, ?_⟩
    · show θ₀ ≤ θ₀ + (s : ℝ) * (θ₁ - θ₀)
      nlinarith
    · show θ₀ + (s : ℝ) * (θ₁ - θ₀) ≤ θ₁
      nlinarith
  have hgc : Continuous g := continuous_const.add (continuous_subtype_val.mul continuous_const)
  let γ : C(unitInterval, {w : ℂ // w ≠ 0}) :=
    ⟨fun s => ⟨z (g s), h0 _ (hg s)⟩, (hz.comp_continuous hgc hg).subtype_mk _⟩
  have hγ0 : γ 0 = (fun w : ℂ => (⟨Complex.exp w, Complex.exp_ne_zero w⟩ : {w : ℂ // w ≠ 0}))
      (Complex.log (z θ₀)) := by
    apply Subtype.ext
    have e1 : g 0 = θ₀ := by simp [hgdef]
    show z (g 0) = Complex.exp (Complex.log (z θ₀))
    rw [e1, Complex.exp_log (h0 θ₀ ⟨le_rfl, hθ⟩)]
  obtain ⟨Γ, hΓ, -⟩ := Complex.isCoveringMap_exp.exists_path_lifts γ _ hγ0
  have hΓs : ∀ s, Complex.exp (Γ s) = z (g s) := fun s => by
    have := congrArg Subtype.val (congrFun hΓ s)
    exact this
  set P : ℝ → unitInterval := fun θ => projIcc 0 1 zero_le_one ((θ - θ₀) / (θ₁ - θ₀)) with hP
  have hPc : Continuous P := continuous_projIcc.comp (by fun_prop)
  refine ⟨fun θ => (Γ (P θ)).im,
    (Complex.continuous_im.comp (Γ.continuous.comp hPc)).continuousOn, fun θ hθI => ?_⟩
  have hgP : g (P θ) = θ := by
    rcases eq_or_lt_of_le hθ with h | h
    · subst h
      have : θ = θ₀ := le_antisymm hθI.2 hθI.1
      subst this
      simp [hgdef]
    · have hpos : 0 < θ₁ - θ₀ := by linarith
      have hmem : (θ - θ₀) / (θ₁ - θ₀) ∈ Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (by linarith [hθI.1]) hpos.le, ?_⟩
        rw [div_le_one hpos]
        linarith [hθI.2]
      show θ₀ + ((P θ : unitInterval) : ℝ) * (θ₁ - θ₀) = θ
      rw [hP]
      simp only
      rw [projIcc_of_mem _ hmem]
      field_simp
      ring
  have hzθ : z θ = Complex.exp (Γ (P θ)) := by rw [hΓs, hgP]
  rw [hzθ, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

end

end CollinearScattering.ChainSelection
