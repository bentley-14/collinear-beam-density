import CollinearScattering.BeamChart
import CollinearScattering.EjectionOrbitReduced
import CollinearScattering.ReducedShadow
import CollinearScattering.GlobalGluing
import CollinearScattering.FlowTaylor
import CollinearScattering.PassageRotation
import CollinearScattering.Conservation

/-!
# The beam side of the shadowing argument

(S1) `exists_base_family`: for collinear incoming velocities `a i = α i • e` with
`α 0 > α 1 > α 2`, `∑ α = 0`, a collinear beam member running into triple collision, its family
of nearby members (`BeamChart.FamData`) on a slightly longer time interval, with the chart point
of the base member as close to `E⁺` as wanted and on a backward orbit there.

(S2) `exists_chartData`: a `ReducedShadow.ChartData` built from `BeamChart.adapted_chart`.

(S3) the physical forward solution of each chart point.
-/

open Filter Topology Set Metric
open scoped RealInnerProductSpace

namespace CollinearScattering.BeamSide

open CollinearScattering CollinearScattering.Reduced CollinearScattering.Reduced.EulerFrame
open CollinearScattering.LongitudinalSign CollinearScattering.BeamChart
open CollinearScattering.EjectionOrbitReduced CollinearScattering.CollisionOrbitBodies

noncomputable section

/-! ## Elementary helpers -/

lemma sep_of_increasing {c : Fin 3 → ℝ} {D : ℝ} (hD : 0 ≤ D) (h1 : D ≤ c 1 - c 0)
    (h2 : D ≤ c 2 - c 1) : ∀ i j : Fin 3, i ≠ j → D ≤ |c j - c i| := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij <;> simp only [Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;>
    first
    | (rw [abs_of_nonneg (by linarith)]; linarith)
    | (rw [abs_of_nonpos (by linarith)]; linarith)

lemma norm_line_sub {e : Pt} (he : ‖e‖ = 1) (c : Fin 3 → ℝ) (i j : Fin 3) :
    ‖(fun k => c k • e : Fin 3 → Pt) j - (fun k => c k • e : Fin 3 → Pt) i‖ = |c j - c i| := by
  show ‖c j • e - c i • e‖ = _
  rw [← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]

lemma pos_m1 (a b : ℝ) : pos m1 a b = fun i => ![(-2 * a - b) / 3, (a - b) / 3, (a + 2 * b) / 3] i := by
  obtain ⟨h0, h1, h2⟩ := pos_unit a b
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ## (S1) The base member -/

/-- Newton's equations of the reversed ejection. -/
lemma newton_rev {X V : ℝ → Fin 3 → Pt} {s₀ t : ℝ} (h : NewtonAt X V (s₀ - t)) :
    HasDerivAt (fun u => X (s₀ - u)) (fun i => -V (s₀ - t) i) t ∧
    HasDerivAt (fun u i => -V (s₀ - u) i) (accel 1 (fun _ => 1) (X (s₀ - t))) t := by
  have hd : HasDerivAt (fun u : ℝ => s₀ - u) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub s₀
  constructor
  · refine hasDerivAt_pi.2 fun i => ?_
    have := (h.vel i).scomp t hd
    simpa [Function.comp_def] using this
  · refine hasDerivAt_pi.2 fun i => ?_
    have := ((h.newton i).scomp t hd).neg
    exact this.congr_deriv (by simp)

lemma gap_eq {e : Pt} (he : ‖e‖ = 1) (f₀ f₁ : ℝ → ℝ) (s : ℝ) :
    ⟪e, lineConf e f₀ f₁ s 1 - lineConf e f₀ f₁ s 0⟫ = f₀ s ∧
    ⟪e, lineConf e f₀ f₁ s 2 - lineConf e f₀ f₁ s 1⟫ = f₁ s := by
  obtain ⟨d0, d1⟩ := pos_diff (m := m1) hM1 (f₀ s) (f₁ s)
  unfold lineConf
  rw [← sub_smul, ← sub_smul, d0, d1, inner_smul_unit he, inner_smul_unit he]
  exact ⟨rfl, rfl⟩

lemma lower_of_deriv {f f' : ℝ → ℝ} {S c : ℝ} (hS : 0 < S)
    (hd : ∀ s, 0 < s → HasDerivAt f (f' s) s) (hc : ∀ s, S ≤ s → c ≤ f' s) :
    ∀ s, S ≤ s → f S + c * (s - S) ≤ f s := by
  intro s hs
  have hcont : ContinuousOn f (Ici S) := fun x hx =>
    (hd x (lt_of_lt_of_le hS hx)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Ici S)) := by
    rw [interior_Ici]
    exact fun x hx => (hd x (lt_trans hS hx)).differentiableAt.differentiableWithinAt
  have h := (convex_Ici S).mul_sub_le_image_sub_of_le_deriv hcont hdiff (C := c)
    (fun x hx => by
      rw [interior_Ici] at hx
      rw [(hd x (lt_trans hS hx)).deriv]
      exact hc x (le_of_lt hx)) S (Set.self_mem_Ici) s hs hs
  linarith

/-- **Linear growth of the gaps of the ejection.** -/
lemma gap_growth {e : Pt} (he : ‖e‖ = 1) {g₀ g₁ v₀ v₁ : ℝ → ℝ} {w₀ w₁ : ℝ} (hw₀ : 0 < w₀)
    (hw₁ : 0 < w₁) (hN : ∀ s, 0 < s → NewtonAt (lineConf e g₀ g₁) (lineConf e v₀ v₁) s)
    (hv₀ : Tendsto v₀ atTop (𝓝 w₀)) (hv₁ : Tendsto v₁ atTop (𝓝 w₁)) :
    ∃ S > 0, ∀ s, S ≤ s → w₀ / 2 * (s - S) ≤ g₀ s ∧ w₁ / 2 * (s - S) ≤ g₁ s := by
  have hder : ∀ s, 0 < s → HasDerivAt g₀ (v₀ s) s ∧ HasDerivAt g₁ (v₁ s) s := by
    intro s hs
    have h := hN s hs
    have k0 := hasDerivAt_inner_left e ((h.vel 1).sub (h.vel 0))
    have k1 := hasDerivAt_inner_left e ((h.vel 2).sub (h.vel 1))
    rw [(gap_eq he v₀ v₁ s).1] at k0
    rw [(gap_eq he v₀ v₁ s).2] at k1
    refine ⟨k0.congr_of_eventuallyEq (Eventually.of_forall fun u => (gap_eq he g₀ g₁ u).1.symm),
      k1.congr_of_eventuallyEq (Eventually.of_forall fun u => (gap_eq he g₀ g₁ u).2.symm)⟩
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp
    ((hv₀.eventually_const_lt (half_lt_self hw₀)).and (hv₁.eventually_const_lt (half_lt_self hw₁)))
  obtain ⟨S₂, hS₂d⟩ : ∃ S₂, S₂ = max S₀ 1 := ⟨_, rfl⟩
  have hS₂ : 0 < S₂ := by rw [hS₂d]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  have hS₂0 : S₀ ≤ S₂ := by rw [hS₂d]; exact le_max_left _ _
  have L0 := lower_of_deriv hS₂ (fun s hs => (hder s hs).1)
    (fun s hs => (hS₀ s (hS₂0.trans hs)).1.le)
  have L1 := lower_of_deriv hS₂ (fun s hs => (hder s hs).2)
    (fun s hs => (hS₀ s (hS₂0.trans hs)).2.le)
  refine ⟨S₂ + 2 * |g₀ S₂| / w₀ + 2 * |g₁ S₂| / w₁, by positivity, fun s hs => ?_⟩
  have h0 : 0 ≤ 2 * |g₀ S₂| / w₀ := by positivity
  have h1 : 0 ≤ 2 * |g₁ S₂| / w₁ := by positivity
  have k0 := L0 s (by linarith)
  have k1 := L1 s (by linarith)
  have a0 := neg_abs_le (g₀ S₂)
  have a1 := neg_abs_le (g₁ S₂)
  have e0 : w₀ / 2 * (2 * |g₀ S₂| / w₀) = |g₀ S₂| := by field_simp; try ring
  have e1 : w₁ / 2 * (2 * |g₁ S₂| / w₁) = |g₁ S₂| := by field_simp; try ring
  constructor
  · have : w₀ / 2 * (s - (S₂ + 2 * |g₀ S₂| / w₀ + 2 * |g₁ S₂| / w₁))
        ≤ w₀ / 2 * (s - S₂) - w₀ / 2 * (2 * |g₀ S₂| / w₀) := by
      have := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ w₀ / 2)
      nlinarith
    linarith
  · have : w₁ / 2 * (s - (S₂ + 2 * |g₀ S₂| / w₀ + 2 * |g₁ S₂| / w₁))
        ≤ w₁ / 2 * (s - S₂) - w₁ / 2 * (2 * |g₁ S₂| / w₁) := by
      have := mul_le_mul_of_nonneg_left h0 (by linarith : (0:ℝ) ≤ w₁ / 2)
      nlinarith
    linarith

/-- The gaps are positive wherever they are eventually positive: they never vanish. -/
lemma gaps_pos {e : Pt} (he : ‖e‖ = 1) {g₀ g₁ v₀ v₁ : ℝ → ℝ}
    (hN : ∀ s, 0 < s → NewtonAt (lineConf e g₀ g₁) (lineConf e v₀ v₁) s) {s s' : ℝ}
    (hs : 0 < s) (hss : s ≤ s') (h0 : 0 < g₀ s') (h1 : 0 < g₁ s') : 0 < g₀ s ∧ 0 < g₁ s := by
  have hder : ∀ u, 0 < u → HasDerivAt g₀ (v₀ u) u ∧ HasDerivAt g₁ (v₁ u) u := by
    intro u hu
    have h := hN u hu
    have k0 := hasDerivAt_inner_left e ((h.vel 1).sub (h.vel 0))
    have k1 := hasDerivAt_inner_left e ((h.vel 2).sub (h.vel 1))
    rw [(gap_eq he v₀ v₁ u).1] at k0
    rw [(gap_eq he v₀ v₁ u).2] at k1
    refine ⟨k0.congr_of_eventuallyEq (Eventually.of_forall fun u => (gap_eq he g₀ g₁ u).1.symm),
      k1.congr_of_eventuallyEq (Eventually.of_forall fun u => (gap_eq he g₀ g₁ u).2.symm)⟩
  have hne : ∀ u, 0 < u → g₀ u ≠ 0 ∧ g₁ u ≠ 0 := by
    intro u hu
    have hf := (hN u hu).free
    obtain ⟨k0, k1⟩ := gap_eq he g₀ g₁ u
    constructor
    · intro hz
      have := hf 0 1 (by decide)
      apply this
      have h2 : lineConf e g₀ g₁ u 1 - lineConf e g₀ g₁ u 0 = 0 := by
        unfold lineConf
        rw [← sub_smul, (pos_diff (m := m1) hM1 (g₀ u) (g₁ u)).1, hz, zero_smul]
      exact (sub_eq_zero.mp h2).symm
    · intro hz
      have := hf 1 2 (by decide)
      apply this
      have h2 : lineConf e g₀ g₁ u 2 - lineConf e g₀ g₁ u 1 = 0 := by
        unfold lineConf
        rw [← sub_smul, (pos_diff (m := m1) hM1 (g₀ u) (g₁ u)).2, hz, zero_smul]
      exact (sub_eq_zero.mp h2).symm
  have hc0 : ContinuousOn g₀ (Icc s s') := fun u hu =>
    (hder u (lt_of_lt_of_le hs hu.1)).1.continuousAt.continuousWithinAt
  have hc1 : ContinuousOn g₁ (Icc s s') := fun u hu =>
    (hder u (lt_of_lt_of_le hs hu.1)).2.continuousAt.continuousWithinAt
  constructor
  · by_contra hc
    push_neg at hc
    obtain ⟨c, hc', hcz⟩ := intermediate_value_Icc hss hc0 ⟨hc, h0.le⟩
    exact (hne c (lt_of_lt_of_le hs hc'.1)).1 hcz
  · by_contra hc
    push_neg at hc
    obtain ⟨c, hc', hcz⟩ := intermediate_value_Icc hss hc1 ⟨hc, h1.le⟩
    exact (hne c (lt_of_lt_of_le hs hc'.1)).2 hcz

/-- A uniform separation on a compact time interval. -/
lemma exists_sep_compact {q : ℝ → Fin 3 → Pt} {a b : ℝ} (hc : ContinuousOn q (Icc a b))
    (hne : ∀ t ∈ Icc a b, ∀ i j, i ≠ j → q t i ≠ q t j) :
    ∃ r > 0, ∀ t ∈ Icc a b, ∀ i j, i ≠ j → 2 * r ≤ ‖q t j - q t i‖ := by
  let φ : ℝ → ℝ := fun t => min (min ‖q t 1 - q t 0‖ ‖q t 2 - q t 0‖) ‖q t 2 - q t 1‖
  have hφc : ContinuousOn φ (Icc a b) := by
    have hi : ∀ i, ContinuousOn (fun t => q t i) (Icc a b) := fun i =>
      (continuous_apply i).comp_continuousOn hc
    have m1' := continuous_min.comp_continuousOn
      (((hi 1).sub (hi 0)).norm.prodMk ((hi 2).sub (hi 0)).norm)
    exact continuous_min.comp_continuousOn (m1'.prodMk ((hi 2).sub (hi 1)).norm)
  have hφp : ∀ t ∈ Icc a b, 0 < φ t := by
    intro t ht
    have h10 := norm_pos_iff.mpr (sub_ne_zero.mpr (hne t ht 1 0 (by decide)))
    have h20 := norm_pos_iff.mpr (sub_ne_zero.mpr (hne t ht 2 0 (by decide)))
    have h21 := norm_pos_iff.mpr (sub_ne_zero.mpr (hne t ht 2 1 (by decide)))
    exact lt_min (lt_min h10 h20) h21
  have hle : ∀ t ∈ Icc a b, ∀ i j, i ≠ j → φ t ≤ ‖q t j - q t i‖ := by
    intro t ht i j hij
    have k1 : φ t ≤ ‖q t 1 - q t 0‖ := (min_le_left _ _).trans (min_le_left _ _)
    have k2 : φ t ≤ ‖q t 2 - q t 0‖ := (min_le_left _ _).trans (min_le_right _ _)
    have k3 : φ t ≤ ‖q t 2 - q t 1‖ := min_le_right _ _
    have k1' : φ t ≤ ‖q t 0 - q t 1‖ := by rw [norm_sub_rev]; exact k1
    have k2' : φ t ≤ ‖q t 0 - q t 2‖ := by rw [norm_sub_rev]; exact k2
    have k3' : φ t ≤ ‖q t 1 - q t 2‖ := by rw [norm_sub_rev]; exact k3
    fin_cases i <;> fin_cases j <;> simp at hij <;> assumption
  rcases (Icc a b).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun t ht => by rw [h] at ht; exact ht.elim⟩
  · obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn h hφc
    refine ⟨φ t₀ / 2, half_pos (hφp t₀ ht₀), fun t ht i j hij => ?_⟩
    have k1 : φ t₀ ≤ φ t := hmin ht
    have k2 := hle t ht i j hij
    linarith

/-- The radius `R` used for the half-line problem. -/
def radR (κ : ℝ) : ℝ := 1 + 2 / κ + 1000 / κ ^ 3

lemma radR_props {κ : ℝ} (hκ : 0 < κ) :
    1 ≤ radR κ ∧ 2 ≤ κ * radR κ ∧ 8 * forceConst 1 (κ / 2) m1 ≤ κ * radR κ ∧
      4 * lipConst 1 κ m1 ≤ radR κ ∧ 4 * lipK 1 (κ / 2) m1 ≤ radR κ ∧
      2 * lipK 1 (κ / 2) m1 / radR κ < 3 / 2 := by
  have hf : forceConst 1 (κ / 2) m1 = 12 / κ ^ 2 := by
    unfold forceConst; simp [Fin.sum_univ_three]; field_simp; try ring
  have hl : lipConst 1 κ m1 = 192 / κ ^ 3 := by
    unfold lipConst; simp [Fin.sum_univ_three]; field_simp; try ring
  have hk : lipK 1 (κ / 2) m1 = 192 / κ ^ 3 := by
    unfold lipK; simp [Fin.sum_univ_three]; field_simp; try ring
  have h1 : 0 < 2 / κ := by positivity
  have h2 : 0 < 1000 / κ ^ 3 := by positivity
  have hR1 : 1 ≤ radR κ := by unfold radR; linarith
  have hκR : κ * radR κ = κ + 2 + 1000 / κ ^ 2 := by unfold radR; field_simp; try ring
  have h3 : 0 < 1000 / κ ^ 2 := by positivity
  have h4 : 4 * (192 / κ ^ 3) ≤ radR κ := by
    unfold radR
    have : 4 * (192 / κ ^ 3) ≤ 1000 / κ ^ 3 := by
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  refine ⟨hR1, by rw [hκR]; linarith, ?_, by rw [hl]; exact h4, by rw [hk]; exact h4, ?_⟩
  · rw [hf, hκR]
    have : 8 * (12 / κ ^ 2) ≤ 1000 / κ ^ 2 := by
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  · rw [hk]
    have hR0 : 0 < radR κ := by linarith
    rw [div_lt_iff₀ hR0]
    linarith

/-- The collinear incoming velocities `a i = α i • e`. -/
def lineVel (α : Fin 3 → ℝ) (e : Pt) : Fin 3 → Pt := fun i => α i • e

lemma alpha_eq_pos {α : Fin 3 → ℝ} (hα : α 0 + α 1 + α 2 = 0) (i : Fin 3) :
    α i = -pos m1 (α 0 - α 1) (α 1 - α 2) i := by
  obtain ⟨h0, h1, h2⟩ := pos_unit (α 0 - α 1) (α 1 - α 2)
  fin_cases i
  · show α 0 = -pos m1 (α 0 - α 1) (α 1 - α 2) 0
    rw [h0]; linarith
  · show α 1 = -pos m1 (α 0 - α 1) (α 1 - α 2) 1
    rw [h1]; linarith
  · show α 2 = -pos m1 (α 0 - α 1) (α 1 - α 2) 2
    rw [h2]; linarith

/-- **(S1) The base member and its family.** For collinear incoming velocities `a i = α i • e`
(`‖e‖ = 1`, `∑ α = 0`, `α 0 > α 1 > α 2`; the bodies sit at `β 0 < β 1 < β 2` along `e`, so they
approach each other) and every `ρ₀ > 0`: a collinear solution `(q, p)` of Newton's equations
running into triple collision, a family `(Qf, Pf)` with `FamData` at the matching time `Θ`, whose
members solve Newton's equations without collision for all `t ≤ Θ'` with `Θ' > Θ`, the first
Jacobi vector of the base member at time `Θ` a positive multiple of `e`, and the reduced state of
the reversed base member at time `Θ` the value at time `0` of a backward orbit in the ball of
radius `ρ₀` of the adapted coordinates at `E⁺`. -/
theorem exists_base_family {α : Fin 3 → ℝ} (hα : α 0 + α 1 + α 2 = 0) (h01 : α 1 < α 0)
    (h12 : α 2 < α 1) {e : Pt} (he : ‖e‖ = 1) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ (q p : ℝ → Fin 3 → Pt) (β : Fin 3 → ℝ) (Θ Θ' r κ' R Vb δ C C₂ : ℝ)
      (Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt),
      0 ≤ Θ ∧ Θ < Θ' ∧ 0 < r ∧ 0 < κ' ∧ 1 ≤ R ∧ 4 * lipK 1 κ' m1 ≤ R ∧
      2 * lipK 1 κ' m1 / R < 3 / 2 ∧ β 0 + β 1 + β 2 = 0 ∧ β 0 < β 1 ∧ β 1 < β 2 ∧
      0 < δ ∧ 0 ≤ C ∧ 0 ≤ C₂ ∧
      FamData Qf Pf q p (lineVel α e) (fun i => β i • e) Θ r κ' R Vb δ C C₂ ∧
      (∀ b, ‖b - (fun i => β i • e)‖ ≤ δ → ∀ t, t ≤ Θ' →
        HasDerivAt (Qf b) (Pf b t) t ∧ HasDerivAt (Pf b) (accel 1 (fun _ => 1) (Qf b t)) t ∧
        ∀ i j, i ≠ j → Qf b t i ≠ Qf b t j) ∧
      (∃ c : ℝ, 0 < c ∧ jacobiZ₁ q Θ = (c : ℂ) * toC e) ∧
      ∃ (u : ℝ → E2) (s : ℝ → E4), Cone.BackwardOrbit (adaptedU fieldVec Eplus.toVec frame)
        (adaptedS fieldVec Eplus.toVec frame) (closedBall (0 : E2 × E4) ρ₀) u s 0 ∧
        u 0 = (frame (chart Qf Pf Θ (fun i => β i • e) - Eplus.toVec)).1 ∧
        s 0 = (frame (chart Qf Pf Θ (fun i => β i • e) - Eplus.toVec)).2 := by
  classical
  obtain ⟨w₀, hw₀d⟩ : ∃ w, w = α 0 - α 1 := ⟨_, rfl⟩
  obtain ⟨w₁, hw₁d⟩ : ∃ w, w = α 1 - α 2 := ⟨_, rfl⟩
  have hw₀ : 0 < w₀ := by rw [hw₀d]; linarith
  have hw₁ : 0 < w₁ := by rw [hw₁d]; linarith
  obtain ⟨g₀, g₁, v₀, v₁, θ, y, rr, hN, ⟨hv₀, hv₁⟩, -, hθd, hy, -, hyd, -, hbot, hlimE⟩ :=
    exists_ejection_reduced hw₀.le hw₁.le he
  obtain ⟨S, hS, hgrow⟩ := gap_growth he hw₀ hw₁ hN hv₀ hv₁
  have hθc : ContinuousOn θ (Ioi 0) := fun s hs => (hθd s hs).continuousAt.continuousWithinAt
  obtain ⟨s₁, hs₁, hbo⟩ := ejection_backwardOrbit hθc hbot hyd hlimE hρ₀
  obtain ⟨wm, hwmd⟩ : ∃ w, w = min w₀ w₁ := ⟨_, rfl⟩
  have hwm : 0 < wm := by rw [hwmd]; exact lt_min hw₀ hw₁
  have hwm0 : wm ≤ w₀ := by rw [hwmd]; exact min_le_left _ _
  have hwm1 : wm ≤ w₁ := by rw [hwmd]; exact min_le_right _ _
  obtain ⟨κ, hκd⟩ : ∃ κ, κ = wm / 4 := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκd]; positivity
  obtain ⟨hR1, hκR2, hRf, hRl, hRk, hRθ⟩ := radR_props hκ
  generalize hRd : radR κ = R at hR1 hκR2 hRf hRl hRk hRθ
  obtain ⟨s₀, hs₀d⟩ : ∃ s, s = S + R + s₁ := ⟨_, rfl⟩
  obtain ⟨Θ, hΘd⟩ : ∃ Θ, Θ = S + R := ⟨_, rfl⟩
  obtain ⟨Θ', hΘ'd⟩ : ∃ Θ', Θ' = Θ + s₁ / 2 := ⟨_, rfl⟩
  have hΘ : 0 ≤ Θ := by rw [hΘd]; linarith
  have hΘΘ' : Θ < Θ' := by rw [hΘ'd]; linarith
  have hΘ'0 : 0 ≤ Θ' := by linarith
  have hs₀Θ : s₀ - Θ = s₁ := by rw [hs₀d, hΘd]; ring
  -- the base orbit
  obtain ⟨q, hqd⟩ : ∃ q : ℝ → Fin 3 → Pt, q = fun t => lineConf e g₀ g₁ (s₀ - t) := ⟨_, rfl⟩
  obtain ⟨p, hpd⟩ : ∃ p : ℝ → Fin 3 → Pt, p = fun t i => -lineConf e v₀ v₁ (s₀ - t) i :=
    ⟨_, rfl⟩
  have hpos' : ∀ t, t ≤ Θ' → 0 < s₀ - t := fun t ht => by
    rw [hs₀d]; rw [hΘ'd, hΘd] at ht; linarith
  have hNq : ∀ t, t ≤ Θ' → HasDerivAt q (p t) t ∧
      HasDerivAt p (accel 1 (fun _ => 1) (q t)) t := fun t ht => by
    rw [hqd, hpd]; exact newton_rev (hN (s₀ - t) (hpos' t ht))
  -- the gaps in the past
  have hgap : ∀ t, t ≤ 0 → wm / 2 * (R + |t|) ≤ g₀ (s₀ - t) ∧
      wm / 2 * (R + |t|) ≤ g₁ (s₀ - t) := by
    intro t ht
    have hs : S ≤ s₀ - t := by rw [hs₀d]; linarith
    obtain ⟨k0, k1⟩ := hgrow (s₀ - t) hs
    have habs : |t| = -t := abs_of_nonpos ht
    have e1 : s₀ - t - S = R + s₁ + |t| := by rw [habs, hs₀d]; ring
    rw [e1] at k0 k1
    have hR0 : 0 ≤ R + |t| := by positivity
    have a1 : wm / 2 * (R + |t|) ≤ w₀ / 2 * (R + |t|) := mul_le_mul_of_nonneg_right (by linarith) hR0
    have a2 : w₀ / 2 * (R + |t|) ≤ w₀ / 2 * (R + s₁ + |t|) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have a3 : wm / 2 * (R + |t|) ≤ w₁ / 2 * (R + |t|) := mul_le_mul_of_nonneg_right (by linarith) hR0
    have a4 : w₁ / 2 * (R + |t|) ≤ w₁ / 2 * (R + s₁ + |t|) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hg0, hg1⟩ := hgap 0 le_rfl
  rw [abs_zero, add_zero, sub_zero] at hg0 hg1
  have hg0p : 0 < g₀ s₀ := lt_of_lt_of_le (by positivity) hg0
  have hg1p : 0 < g₁ s₀ := lt_of_lt_of_le (by positivity) hg1
  -- the base configuration
  obtain ⟨β, hβd⟩ : ∃ β : Fin 3 → ℝ, β = pos m1 (g₀ s₀) (g₁ s₀) := ⟨_, rfl⟩
  have hβs : β 0 + β 1 + β 2 = 0 := by
    obtain ⟨h0, h1, h2⟩ := pos_unit (g₀ s₀) (g₁ s₀)
    rw [hβd, h0, h1, h2]; ring
  obtain ⟨hβ01', hβ12'⟩ := pos_diff (m := m1) hM1 (g₀ s₀) (g₁ s₀)
  rw [← hβd] at hβ01' hβ12'
  have hβ01 : β 0 < β 1 := by linarith
  have hβ12 : β 1 < β 2 := by linarith
  have hq0 : q 0 = fun i => β i • e := by
    rw [hqd, hβd]; show lineConf e g₀ g₁ (s₀ - 0) = _; rw [sub_zero]; rfl
  -- the incoming velocities
  have hα' : ∀ i, α i = -pos m1 w₀ w₁ i := by rw [hw₀d, hw₁d]; exact alpha_eq_pos hα
  have hlim : Tendsto p atBot (𝓝 (lineVel α e)) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    have hs : Tendsto (fun t : ℝ => s₀ - t) atBot atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_left atBot s₀ tendsto_neg_atBot_atTop
    have h1 := ((tendsto_pos (m := m1) hv₀ hv₁ i).comp hs).smul_const e
    have h2 := h1.neg
    have e1 : lineVel α e i = -(pos m1 w₀ w₁ i • e) := by
      show α i • e = _; rw [hα' i, neg_smul]
    rw [e1, hpd]
    exact h2
  -- separations in the past
  have hκwm : κ / 2 ≤ wm / 2 := by rw [hκd]; linarith
  have hsep0 : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ / 2 * (R + |t|) ≤ ‖q t j - q t i‖ := by
    intro t ht i j hij
    obtain ⟨k0, k1⟩ := hgap t ht
    obtain ⟨d0, d1⟩ := pos_diff (m := m1) hM1 (g₀ (s₀ - t)) (g₁ (s₀ - t))
    have hR0 : 0 ≤ R + |t| := by positivity
    have hk : κ / 2 * (R + |t|) ≤ wm / 2 * (R + |t|) := mul_le_mul_of_nonneg_right hκwm hR0
    have hsep := sep_of_increasing (c := pos m1 (g₀ (s₀ - t)) (g₁ (s₀ - t)))
      (D := κ / 2 * (R + |t|)) (by positivity) (by linarith) (by linarith) i j hij
    have e1 : q t = fun k => pos m1 (g₀ (s₀ - t)) (g₁ (s₀ - t)) k • e := by rw [hqd]; rfl
    rw [e1, norm_line_sub he]
    exact hsep
  -- separations on the compact interval
  have hqc : ContinuousOn q (Icc 0 Θ') := fun t ht =>
    (hNq t ht.2).1.continuousAt.continuousWithinAt
  obtain ⟨r₀, hr₀, hfree⟩ := exists_sep_compact hqc (fun t ht i j hij => by
    rw [hqd]; exact (hN (s₀ - t) (hpos' t ht.2)).free i j hij)
  -- the hypotheses of the half-line problem
  have hS' : ∀ b, ‖b - (fun i => β i • e)‖ ≤ 1 → SetupH 1 κ R m1 b (lineVel α e) := by
    intro b hb
    refine ⟨zero_le_one, fun _ => zero_le_one, hκ, hR1, fun t ht i j hij => ?_, hRf, hRl⟩
    have habs : |t| = -t := abs_of_nonpos ht
    have hD : wm / 2 * R + wm * |t| ≤ |(β j + t * α j) - (β i + t * α i)| := by
      refine sep_of_increasing (c := fun k => β k + t * α k) (by positivity) ?_ ?_ i j hij
      · show _ ≤ (β 1 + t * α 1) - (β 0 + t * α 0)
        have : wm * |t| ≤ w₀ * |t| := mul_le_mul_of_nonneg_right hwm0 (abs_nonneg t)
        have e1 : (β 1 + t * α 1) - (β 0 + t * α 0) = g₀ s₀ + w₀ * |t| := by
          rw [habs, hw₀d]; linear_combination hβ01'
        rw [e1]; linarith
      · show _ ≤ (β 2 + t * α 2) - (β 1 + t * α 1)
        have : wm * |t| ≤ w₁ * |t| := mul_le_mul_of_nonneg_right hwm1 (abs_nonneg t)
        have e1 : (β 2 + t * α 2) - (β 1 + t * α 1) = g₁ s₀ + w₁ * |t| := by
          rw [habs, hw₁d]; linear_combination hβ12'
        rw [e1]; linarith
    have eX : (fun k => β k • e) j - (fun k => β k • e) i + t • (lineVel α e j - lineVel α e i)
        = (fun k => (β k + t * α k) • e : Fin 3 → Pt) j - (fun k => (β k + t * α k) • e) i := by
      show β j • e - β i • e + t • (α j • e - α i • e) = (β j + t * α j) • e - (β i + t * α i) • e
      simp only [add_smul, mul_smul, smul_sub]; abel
    have hX := norm_line_sub he (fun k => β k + t * α k) i j
    rw [← eX] at hX
    have hY := norm_coord_sub_le (b - fun k => β k • e) i j
    have esum : b j - b i + t • (lineVel α e j - lineVel α e i)
        = ((fun k => β k • e) j - (fun k => β k • e) i + t • (lineVel α e j - lineVel α e i))
          + ((b - fun k => β k • e) j - (b - fun k => β k • e) i) := by
      simp only [Pi.sub_apply]; abel
    have htri := norm_sub_le (b j - b i + t • (lineVel α e j - lineVel α e i))
      ((b - fun k => β k • e) j - (b - fun k => β k • e) i)
    have e2 : b j - b i + t • (lineVel α e j - lineVel α e i)
        - ((b - fun k => β k • e) j - (b - fun k => β k • e) i)
        = (fun k => β k • e) j - (fun k => β k • e) i + t • (lineVel α e j - lineVel α e i) := by
      rw [esum]; abel
    rw [e2, hX] at htri
    have hκe : κ * (R + |t|) = wm / 4 * R + wm / 4 * |t| := by rw [hκd]; ring
    have hκR : 2 ≤ wm / 4 * R := by rw [← hκd]; exact hκR2
    have : 0 ≤ wm * |t| := by positivity
    rw [hκe]
    linarith
  -- the family on `t ≤ Θ'`
  obtain ⟨δ, C, C₂, hδ, -, hC, hC₂, Qf, Pf, F1, F2, F3, F4, -, F6, -⟩ :=
    exists_beam_family (G := 1) (κ := κ) (R := R) (m := m1) (b₀ := fun i => β i • e)
      (a := lineVel α e) (q := q) (p := p) (δ₀ := 1) (r := r₀) (Θ := Θ') one_pos hr₀ hΘ'0 hS'
      hq0 (fun t ht => (hNq t ht).1) (fun t ht => (hNq t ht).2) hlim hsep0 hfree
  have hle : ∀ t, t ≤ Θ → t ≤ Θ' := fun t ht => ht.trans hΘΘ'.le
  have hIcc : ∀ t ∈ Icc 0 Θ, t ∈ Icc 0 Θ' := fun t ht => ⟨ht.1, hle t ht.2⟩
  refine ⟨q, p, β, Θ, Θ', r₀, κ / 2, R, 2 * forceConst 1 (κ / 2) m1 / R, δ, C, C₂, Qf, Pf, hΘ,
    hΘΘ', hr₀, half_pos hκ, hR1, hRk, hRθ, hβs, hβ01, hβ12, hδ, hC, hC₂,
    ⟨fun t ht => F1 t (hle t ht), fun b hb => ?_, fun b b' hb hb' t ht => F3 b b' hb hb' t (hIcc t ht),
      fun b hb h => ?_, fun b hb => ?_⟩, fun b hb t ht => ?_, ?_, ?_⟩
  · obtain ⟨M0, M1, M2, M3, M4, M5, M6⟩ := F2 b hb
    exact ⟨M0, fun t ht => M1 t (hle t ht), M2, M3, M4, fun t ht => M5 t (hIcc t ht),
      fun t ht => M6 t (hIcc t ht)⟩
  · obtain ⟨Y, Y', hY, hY0, hYl⟩ := F6 b hb h
    exact ⟨Y, Y', fun t ht => hY t (hle t ht), hY0, hYl⟩
  · obtain ⟨M0, M1, M2, M3, M4, M5, M6⟩ := F2 b hb
    have hqcb : ContinuousOn (Qf b) (Iic Θ) := fun t ht =>
      (M1 t (hle t ht)).1.continuousAt.continuousWithinAt
    obtain ⟨D, hD⟩ := exists_jacobi_map (G := 1) (m := m1) (κ := κ / 2) (R := R) (q := Qf b)
      (Θ := Θ) (r := r₀) zero_le_one (fun _ => zero_le_one) (half_pos hκ) hR1 hr₀ hΘ hqcb M3
      (fun t ht => M5 t (hIcc t ht)) hRk
    refine ⟨D, hD, fun b' hb' => ?_⟩
    obtain ⟨Y, Y', hY, hY0, hYl⟩ := F6 b hb (b' - b)
    have h4 := F4 b b' hb hb' Y Y' hY hYl hY0 Θ ⟨hΘ, hΘΘ'.le⟩
    have h5 := hD Y Y' (fun t ht => hY t (hle t ht)) hYl
    rw [hY0] at h5
    rw [← h5]
    exact h4
  · obtain ⟨M0, M1, M2, M3, M4, M5, M6⟩ := F2 b hb
    refine ⟨(M1 t ht).1, (M1 t ht).2, fun i j hij heq => ?_⟩
    rcases le_total t 0 with h0 | h0
    · have := M3 t h0 i j hij
      rw [heq, sub_self, norm_zero] at this
      have : 0 < κ / 2 * (R + |t|) := by positivity
      linarith
    · have := M5 t ⟨h0, ht⟩ i j hij
      rw [heq, sub_self, norm_zero] at this
      linarith
  · have hs1 : 0 < g₀ s₁ ∧ 0 < g₁ s₁ :=
      gaps_pos he hN hs₁ (by rw [hs₀d]; linarith) hg0p hg1p
    refine ⟨b0 * (g₀ s₁ + g₁ s₁), mul_pos b0_pos (add_pos hs1.1 hs1.2), ?_⟩
    have e1 : jacobiZ₁ q Θ = jacobiZ₁ (lineConf e g₀ g₁) s₁ := by
      rw [← hs₀Θ, hqd]; rfl
    rw [e1, (jacobi_lineConf g₀ g₁ s₁).1]
  · obtain ⟨hQ, hP⟩ := F1 Θ hΘΘ'.le
    have hchart : chart Qf Pf Θ (fun i => β i • e) = y (θ s₁) := by
      rw [hy s₁ hs₁]
      unfold chart revState
      unfold jacobiZ₁ jacobiZ₂
      simp only [hQ, hP, hqd, hpd, neg_neg, hs₀Θ]
    refine ⟨_, _, hbo, ?_, ?_⟩
    · simp only [zero_add]; rw [hchart]
    · simp only [zero_add]; rw [hchart]

/-! ## Energy of the members -/

/-- The derivative of twice the energy vanishes at a time where Newton's equations hold. -/
lemma hasDerivAt_energy2_at {n : ℕ} {G : ℝ} {m : Fin n → ℝ} {q p : ℝ → Fin n → Pt} {t : ℝ}
    (hv : ∀ i, HasDerivAt (fun s => q s i) (p t i) t)
    (hn : ∀ i, HasDerivAt (fun s => p s i) (accel G m (q t) i) t)
    (hf : ∀ i j, i ≠ j → q t i ≠ q t j) :
    HasDerivAt (fun s => energy2 G m (q s) (p s)) 0 t := by
  have hK : HasDerivAt (fun s => ∑ i, m i * ‖p s i‖ ^ 2)
      (∑ i, m i * (2 * (inner ℝ (p t i) (accel G m (q t) i) : ℝ))) t :=
    HasDerivAt.fun_sum fun i _ => ((hn i).norm_sq).const_mul (m i)
  have hU : HasDerivAt (fun s => pot2 m (q s))
      (∑ i, ∑ j, (if j = i then 0 else m i * m j *
        (-(inner ℝ (pairKernel (q t j - q t i)) (p t j - p t i) : ℝ)))) t := by
    unfold pot2
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    by_cases h : j = i
    · simp only [if_pos h]; exact hasDerivAt_const t 0
    · simp only [if_neg h]
      have hr : HasDerivAt (fun s => q s j - q s i) (p t j - p t i) t := (hv j).sub (hv i)
      exact (hasDerivAt_inv_norm hr (sub_ne_zero.mpr (hf j i h))).const_mul (m i * m j)
  have hE := hK.sub (hU.const_mul G)
  have hzero : ∑ i, m i * (2 * (inner ℝ (p t i) (accel G m (q t) i) : ℝ))
      - G * ∑ i, ∑ j, (if j = i then 0 else m i * m j *
        (-(inner ℝ (pairKernel (q t j - q t i)) (p t j - p t i) : ℝ))) = 0 := by
    have h1 : ∑ i, m i * (2 * (inner ℝ (p t i) (accel G m (q t) i) : ℝ))
        - G * ∑ i, ∑ j, (if j = i then 0 else m i * m j *
          (-(inner ℝ (pairKernel (q t j - q t i)) (p t j - p t i) : ℝ)))
        = G * ∑ i, ∑ j, (if j = i then 0 else m i * m j *
          ((inner ℝ (p t i) (pairKernel (q t j - q t i)) : ℝ)
            + (inner ℝ (p t j) (pairKernel (q t j - q t i)) : ℝ))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_accel, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · ring
      · rw [inner_sub_right, real_inner_comm (p t j), real_inner_comm (p t i)]
        ring
    rw [h1, sum_sum_antisymm, mul_zero]
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij, if_neg (Ne.symm hij), ← neg_sub (q t j) (q t i), pairKernel_neg,
        inner_neg_right, inner_neg_right]
      ring
  rw [hzero] at hE
  exact hE

/-- **The energy of a member is the kinetic energy at `-∞`.** -/
lemma energy2_eq_of_past {Q P : ℝ → Fin 3 → Pt} {a : Fin 3 → Pt} {Θ κ' R : ℝ} (hκ : 0 < κ')
    (hR : 0 < R)
    (hN : ∀ t, t ≤ Θ → HasDerivAt Q (P t) t ∧ HasDerivAt P (accel 1 (fun _ => 1) (Q t)) t)
    (hfree : ∀ t, t ≤ Θ → ∀ i j, i ≠ j → Q t i ≠ Q t j)
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ' * (R + |t|) ≤ ‖Q t j - Q t i‖)
    (hlim : Tendsto P atBot (𝓝 a)) :
    ∀ t, t ≤ Θ → energy2 1 (fun _ => 1) (Q t) (P t) = ∑ i, ‖a i‖ ^ 2 := by
  have hd : ∀ t, t ≤ Θ → HasDerivAt (fun s => energy2 1 (fun _ : Fin 3 => (1 : ℝ)) (Q s) (P s)) 0 t :=
    fun t ht => hasDerivAt_energy2_at (fun i => hasDerivAt_pi.1 (hN t ht).1 i)
      (fun i => hasDerivAt_pi.1 (hN t ht).2 i) (hfree t ht)
  have hc := const_on_Iic hd
  have hpot : Tendsto (fun t => pot2 (fun _ : Fin 3 => (1 : ℝ)) (Q t)) atBot (𝓝 0) := by
    have h := tendsto_pot2_zero (m := fun _ : Fin 3 => (1 : ℝ)) (q := fun t => Q (-|t|))
      tendsto_abs_atBot_atTop hκ hR (fun t i j hij => by
        have := hsep (-|t|) (by linarith [abs_nonneg t]) i j hij
        rwa [abs_neg, abs_abs] at this)
    refine h.congr' ?_
    filter_upwards [eventually_le_atBot 0] with t ht
    rw [abs_of_nonpos ht, neg_neg]
  have hlimE : Tendsto (fun t => energy2 1 (fun _ : Fin 3 => (1 : ℝ)) (Q t) (P t)) atBot
      (𝓝 (∑ i, (1 : ℝ) * ‖a i‖ ^ 2 - 1 * 0)) :=
    (tendsto_finsetSum _ fun i _ =>
      (((tendsto_pi_nhds.1 hlim i).norm).pow 2).const_mul 1).sub (hpot.const_mul 1)
  intro t ht
  have hconst : Tendsto (fun t => energy2 1 (fun _ : Fin 3 => (1 : ℝ)) (Q t) (P t)) atBot
      (𝓝 (energy2 1 (fun _ : Fin 3 => (1 : ℝ)) (Q t) (P t))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot Θ] with s hs
    exact hc s t hs ht
  have := tendsto_nhds_unique hconst hlimE
  rw [this]
  simp

/-- `Reduced.energy` of the Jacobi vectors (positions, negated velocities) is half of
`energy2`, for centre of mass and total momentum zero. -/
lemma energy_jacobi_eq {Q P : ℝ → Fin 3 → Pt} {t : ℝ} (hQ : Q t 0 + Q t 1 + Q t 2 = 0)
    (hP : P t 0 + P t 1 + P t 2 = 0) (hfree : ∀ i j, i ≠ j → Q t i ≠ Q t j) :
    energy (jacobiZ₁ Q t) (jacobiZ₂ Q t) (jacobiZ₁ (fun u i => -P u i) t)
      (jacobiZ₂ (fun u i => -P u i) t) = energy2 1 (fun _ => 1) (Q t) (P t) / 2 := by
  have hkin := PassageRotation.kinetic_jacobi (fun i => -P t i)
    (by rw [← neg_add, ← neg_add, hP, neg_zero])
  simp only [norm_neg] at hkin
  have hsC : toC (Q t 0) + toC (Q t 1) + toC (Q t 2) = 0 := by
    rw [← map_add, ← map_add, hQ, map_zero]
  have ha2 : (a0 : ℂ) * a0 = 3 / 2 := by
    rw [← Complex.ofReal_mul, ← sq, a0_sq]; norm_num
  have hb2 : (b0 : ℂ) * b0 = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← sq, b0_sq]; norm_num
  have eA : (a0 : ℂ) * jacobiZ₂ Q t + b0 * jacobiZ₁ Q t = toC (Q t 1) - toC (Q t 0) := by
    unfold jacobiZ₁ jacobiZ₂
    linear_combination (toC (Q t 1)) * ha2 + (toC (Q t 2) - toC (Q t 0)) * hb2
      + (1 / 2 : ℂ) * hsC
  have eB : (a0 : ℂ) * jacobiZ₂ Q t - b0 * jacobiZ₁ Q t = toC (Q t 1) - toC (Q t 2) := by
    unfold jacobiZ₁ jacobiZ₂
    linear_combination (toC (Q t 1)) * ha2 - (toC (Q t 2) - toC (Q t 0)) * hb2
      + (1 / 2 : ℂ) * hsC
  have eZ : ‖jacobiZ₁ Q t‖ = b0 * ‖Q t 2 - Q t 0‖ := by
    unfold jacobiZ₁
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos b0_pos, ← map_sub, abs_toC]
  have n10 : 0 < ‖Q t 1 - Q t 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hfree 1 0 (by decide)))
  have n20 : 0 < ‖Q t 2 - Q t 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hfree 2 0 (by decide)))
  have n21 : 0 < ‖Q t 2 - Q t 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hfree 2 1 (by decide)))
  unfold energy
  rw [eA, eB, eZ, ← map_sub, ← map_sub, abs_toC, abs_toC]
  have hV : Complex.normSq (jacobiZ₁ (fun u i => -P u i) t)
      + Complex.normSq (jacobiZ₂ (fun u i => -P u i) t)
      = ‖P t 0‖ ^ 2 + ‖P t 1‖ ^ 2 + ‖P t 2‖ ^ 2 := hkin
  rw [hV]
  unfold energy2 pot2
  simp only [Fin.sum_univ_three, Fin.isValue, if_pos, one_mul, mul_one]
  simp only [show (1 : Fin 3) = 0 ↔ False by decide, show (2 : Fin 3) = 0 ↔ False by decide,
    show (0 : Fin 3) = 1 ↔ False by decide, show (2 : Fin 3) = 1 ↔ False by decide,
    show (0 : Fin 3) = 2 ↔ False by decide, show (1 : Fin 3) = 2 ↔ False by decide,
    if_false, if_true]
  rw [norm_sub_rev (Q t 0) (Q t 1), norm_sub_rev (Q t 0) (Q t 2), norm_sub_rev (Q t 1) (Q t 2)]
  have hb := b0_pos
  field_simp
  try ring

/-! ## Facts about the members of a family -/

/-- `FamData` for a smaller radius. -/
lemma famData_mono {Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt} {q p : ℝ → Fin 3 → Pt}
    {a b₀ : Fin 3 → Pt} {Θ r κ' R Vb δ δ' C C₂ : ℝ}
    (hF : FamData Qf Pf q p a b₀ Θ r κ' R Vb δ C C₂) (h : δ' ≤ δ) :
    FamData Qf Pf q p a b₀ Θ r κ' R Vb δ' C C₂ := by
  obtain ⟨F1, F2, F3, F6, F7⟩ := hF
  refine ⟨F1, fun b hb => F2 b (hb.trans h), fun b b' hb hb' => F3 b b' (hb.trans h) (hb'.trans h),
    fun b hb => F6 b (hb.trans h), fun b hb => ?_⟩
  obtain ⟨D, hD1, hD2⟩ := F7 b (hb.trans h)
  exact ⟨D, hD1, fun b' hb' => hD2 b' (hb'.trans h)⟩

/-- Centre of mass and total momentum of a member with configuration of sum zero vanish. -/
lemma member_sums {Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt} {q p : ℝ → Fin 3 → Pt}
    {b₀ : Fin 3 → Pt} {α : Fin 3 → ℝ} {e : Pt} {Θ r κ' R Vb δ C C₂ : ℝ} (hΘ : 0 ≤ Θ)
    (hα : α 0 + α 1 + α 2 = 0)
    (hF : FamData Qf Pf q p (lineVel α e) b₀ Θ r κ' R Vb δ C C₂) {b : Fin 3 → Pt}
    (hb : ‖b - b₀‖ ≤ δ) (hb0 : b 0 + b 1 + b 2 = 0) :
    ∀ t, t ≤ Θ → Qf b t 0 + Qf b t 1 + Qf b t 2 = 0 ∧ Pf b t 0 + Pf b t 1 + Pf b t 2 = 0 := by
  obtain ⟨M0, M1, M2, -, -, -, -⟩ := hF.2.1 b hb
  have key : ∀ c : Pt, ∀ t, t ≤ Θ → ∑ i, (fun _ : Fin 3 => (1 : ℝ)) i * ⟪c, Pf b t i⟫ = 0 ∧
      ∑ i, (fun _ : Fin 3 => (1 : ℝ)) i * ⟪c, Qf b t i⟫ = 0 := by
    intro c
    have hA : ∑ i, (fun _ : Fin 3 => (1 : ℝ)) i * ⟪c, lineVel α e i⟫ = 0 := by
      simp only [Fin.sum_univ_three, lineVel, inner_smul_right, one_mul]
      have : α 0 * ⟪c, e⟫ + α 1 * ⟪c, e⟫ + α 2 * ⟪c, e⟫ = (α 0 + α 1 + α 2) * ⟪c, e⟫ := by ring
      rw [this, hα, zero_mul]
    have h0 : ∑ i, (fun _ : Fin 3 => (1 : ℝ)) i * ⟪c, Qf b 0 i⟫ = 0 := by
      simp only [Fin.sum_univ_three, M0, one_mul]
      rw [← inner_add_right, ← inner_add_right, hb0, inner_zero_right]
    exact momentum_half_line (G := 1) (m := fun _ : Fin 3 => (1 : ℝ)) hΘ
      (fun t ht => (M1 t ht).1) (fun t ht => (M1 t ht).2) M2 c hA h0
  intro t ht
  constructor
  · have h := (key (Qf b t 0 + Qf b t 1 + Qf b t 2) t ht).2
    simp only [Fin.sum_univ_three, one_mul] at h
    rw [← inner_add_right, ← inner_add_right] at h
    exact inner_self_eq_zero.mp h
  · have h := (key (Pf b t 0 + Pf b t 1 + Pf b t 2) t ht).1
    simp only [Fin.sum_univ_three, one_mul] at h
    rw [← inner_add_right, ← inner_add_right] at h
    exact inner_self_eq_zero.mp h

/-- Members are collision free up to time `Θ`. -/
lemma member_free {Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt} {q p : ℝ → Fin 3 → Pt}
    {a b₀ : Fin 3 → Pt} {Θ r κ' R Vb δ C C₂ : ℝ} (hr : 0 < r) (hκ : 0 < κ') (hR : 0 < R)
    (hF : FamData Qf Pf q p a b₀ Θ r κ' R Vb δ C C₂) {b : Fin 3 → Pt} (hb : ‖b - b₀‖ ≤ δ) :
    ∀ t, t ≤ Θ → ∀ i j, i ≠ j → Qf b t i ≠ Qf b t j := by
  obtain ⟨-, -, -, M3, -, M5, -⟩ := hF.2.1 b hb
  intro t ht i j hij heq
  rcases le_total t 0 with h0 | h0
  · have := M3 t h0 i j hij
    rw [heq, sub_self, norm_zero] at this
    have : 0 < κ' * (R + |t|) := by positivity
    linarith
  · have := M5 t ⟨h0, ht⟩ i j hij
    rw [heq, sub_self, norm_zero] at this
    linarith

/-- **The energy of every member is the kinetic energy `∑ α i ^ 2 / 2` of the beam.** -/
lemma member_energy {Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt} {q p : ℝ → Fin 3 → Pt}
    {b₀ : Fin 3 → Pt} {α : Fin 3 → ℝ} {e : Pt} {Θ r κ' R Vb δ C C₂ : ℝ} (he : ‖e‖ = 1)
    (hΘ : 0 ≤ Θ) (hr : 0 < r) (hκ : 0 < κ') (hR : 0 < R) (hα : α 0 + α 1 + α 2 = 0)
    (hF : FamData Qf Pf q p (lineVel α e) b₀ Θ r κ' R Vb δ C C₂) {b : Fin 3 → Pt}
    (hb : ‖b - b₀‖ ≤ δ) (hb0 : b 0 + b 1 + b 2 = 0) :
    energy (jacobiZ₁ (Qf b) Θ) (jacobiZ₂ (Qf b) Θ) (jacobiZ₁ (fun u i => -Pf b u i) Θ)
      (jacobiZ₂ (fun u i => -Pf b u i) Θ) = (∑ i, α i ^ 2) / 2 := by
  obtain ⟨-, M1, M2, M3, -, -, -⟩ := hF.2.1 b hb
  have hfree := member_free hr hκ hR hF hb
  obtain ⟨hs1, hs2⟩ := member_sums hΘ hα hF hb hb0 Θ le_rfl
  rw [energy_jacobi_eq hs1 hs2 (hfree Θ le_rfl),
    energy2_eq_of_past hκ hR M1 hfree M3 M2 Θ le_rfl]
  simp only [Fin.sum_univ_three, lineVel, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]

/-- The reversed member solves Newton's equations where the member does. -/
lemma newtonOn_rev {Q P : ℝ → Fin 3 → Pt} {Θ Θ' : ℝ}
    (hN : ∀ t, t ≤ Θ' → HasDerivAt Q (P t) t ∧ HasDerivAt P (accel 1 (fun _ => 1) (Q t)) t ∧
      ∀ i j, i ≠ j → Q t i ≠ Q t j) :
    GlobalGluing.NewtonOn 1 (fun _ => 1) (fun t => Q (Θ - t)) (fun t i => -P (Θ - t) i)
      (Ioi (-(Θ' - Θ))) := by
  intro t ht
  have ht' : Θ - t ≤ Θ' := by rw [mem_Ioi] at ht; linarith
  obtain ⟨h1, h2, h3⟩ := hN (Θ - t) ht'
  have hd : HasDerivAt (fun u : ℝ => Θ - u) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub Θ
  refine ⟨fun i j hij => h3 i j hij, fun i => ?_, fun i => ?_⟩
  · have := ((hasDerivAt_pi.1 h1 i).scomp t hd)
    simpa [Function.comp_def] using this
  · have := ((hasDerivAt_pi.1 h2 i).scomp t hd).neg
    exact this.congr_deriv (by simp)

/-! ## (S2), (S3) The chart and the physical solutions of its points -/

lemma adPoint_sum (Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt) (Θ : ℝ) (f e : Pt) {β : Fin 3 → ℝ}
    (hβ : β 0 + β 1 + β 2 = 0) {cx cy : Fin 3 → ℝ} (hcx : cx 0 + cx 1 + cx 2 = 0)
    (hcy : cy 0 + cy 1 + cy 2 = 0) (ξ x y : ℝ) :
    adPoint Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e) cx cy ξ x y 0
      + adPoint Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e) cx cy ξ x y 1
      + adPoint Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e) cx cy ξ x y 2 = 0 := by
  obtain ⟨ρv, hρv⟩ : ∃ ρv, ρv = rhoF Qf Pf Θ f (fun i => β i • e) (fun i => LongitudinalSign.cvec i • e) cx cy ξ :=
    ⟨_, rfl⟩
  unfold adPoint
  rw [← hρv]
  simp only [Pi.add_apply, Pi.smul_apply, smul_smul]
  have hc0 : LongitudinalSign.cvec 0 = -1 := LongitudinalSign.cvec_0
  have hc1 : LongitudinalSign.cvec 1 = 2 := LongitudinalSign.cvec_1
  have hc2 : LongitudinalSign.cvec 2 = -1 := LongitudinalSign.cvec_2
  have hβ2 : β 2 = -β 0 - β 1 := by linarith
  have hx2 : cx 2 = -cx 0 - cx 1 := by linarith
  have hy2 : cy 2 = -cy 0 - cy 1 := by linarith
  rw [hc0, hc1, hc2, hβ2, hx2, hy2]
  module

lemma adPoint_norm {Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt} {Θ : ℝ} {f e : Pt} (he : ‖e‖ = 1)
    (hf : ‖f‖ = 1) {b₀ : Fin 3 → Pt} {cx cy : Fin 3 → ℝ} {ξ x y : ℝ}
    (hρ : |rhoF Qf Pf Θ f b₀ (fun i => LongitudinalSign.cvec i • e) cx cy ξ| ≤ 1) :
    ‖adPoint Qf Pf Θ f b₀ (fun i => LongitudinalSign.cvec i • e) cx cy ξ x y - b₀‖
      ≤ 2 * |ξ| + (|x| + |y|) * (‖cx‖ + ‖cy‖) := by
  have e1 : adPoint Qf Pf Θ f b₀ (fun i => LongitudinalSign.cvec i • e) cx cy ξ x y - b₀
      = ξ • (fun i => LongitudinalSign.cvec i • e) + (adPoint Qf Pf Θ f b₀ (fun i => LongitudinalSign.cvec i • e) cx cy ξ x y
        - (b₀ + ξ • (fun i => LongitudinalSign.cvec i • e))) := by abel
  rw [e1, adPoint_sub]
  refine (norm_add_le _ _).trans (add_le_add (norm_offset_le he ξ) (norm_dir_le hf cx cy hρ x y))

set_option maxHeartbeats 2000000 in
/-- **(S2) + (S3) The chart of the beam at the exit of the box at `E⁺`, with the physical
solutions of its points.** Collinear incoming velocities `a i = α i • e` with `toC e = 1`,
`∑ α = 0`, `α 0 > α 1 > α 2`; boxes as in `ReducedShadow` with `2 LE (2 coneK) < 1`. There is a
`ChartData` `K` (its chart is the adapted chart of `BeamChart.adapted_chart'`, with `y` replaced
by `σ y`, `σ = ±1` the sign of the transverse coefficient, at the matching time `Θ`), a time
`η₁ > 0`, a positive number `cZ` and a constant `CZ` such that every chart point `K.chart ξ x y`
is the reduced vector at time `0` of a solution `(Qb, Pb)` of Newton's equations on
`(-η₁, ∞)` (the reversed member) with centre of mass and total momentum zero, velocities
tending to `-a` in the future, first Jacobi vector within `CZ (|ξ| + |x| + |y|)` of `cZ` (the
positive real first Jacobi vector of the base member, which lies along `e`), and energy
`∑ α i ^ 2 / 2`. -/
theorem exists_beam_chart {ℓL LL ρL ℓE LE ρE : ℝ}
    {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3} {ΦE : E2 → E4} {ΨE : E4 → E2}
    (hB : ReducedShadow.Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE)
    (hLK : 2 * LE * (2 * CollinearSign.coneK) < 1)
    {α : Fin 3 → ℝ} (hα : α 0 + α 1 + α 2 = 0) (h01 : α 1 < α 0) (h12 : α 2 < α 1)
    {e f : Pt} (he : toC e = 1) (hf : toC f = Complex.I) :
    ∃ K : ReducedShadow.ChartData ℓE ρE ΦE, ∃ η₁ > 0, ∃ cZ : ℝ, 0 < cZ ∧ ∃ CZ ≥ 0,
      ∀ ξ x y, |ξ| ≤ K.ξmax → |x| ≤ K.xmax → |y| ≤ K.ymax →
      ∃ Qb Pb : ℝ → Fin 3 → Pt,
        GlobalGluing.NewtonOn 1 (fun _ => 1) Qb Pb (Ioi (-η₁)) ∧
        Qb 0 0 + Qb 0 1 + Qb 0 2 = 0 ∧ Pb 0 0 + Pb 0 1 + Pb 0 2 = 0 ∧
        (∀ i, Tendsto (fun t => Pb t i) atTop (𝓝 (-(α i • e)))) ∧
        GlobalGluing.redVec Qb Pb 0 = K.chart ξ x y ∧
        ‖jacobiZ₁ Qb 0 - (cZ : ℂ)‖ ≤ CZ * (|ξ| + |x| + |y|) ∧
        energy (jacobiZ₁ Qb 0) (jacobiZ₂ Qb 0) (jacobiZ₁ Pb 0) (jacobiZ₂ Pb 0)
          = (∑ i, α i ^ 2) / 2 := by
  classical
  have he1 : ‖e‖ = 1 := norm_eq_one_of_toC he
  have hf1 : ‖f‖ = 1 := by rw [← abs_toC, hf, Complex.norm_I]
  have hBE := hB.hBE
  have hρE : 0 < ρE := hBE.hρ
  have hvE := vE_pos
  have hLE : 0 < LE := hBE.hL
  have hmarg : ℓE * ρE / vE < ρE / 2 := by
    rw [div_lt_iff₀ hvE]
    have := hBE.gapa
    nlinarith
  have hcR := CollinearSign.coneRadius_pos
  obtain ⟨Ms, hMsd⟩ : ∃ Ms, Ms = ‖(frame.symm : (E2 × E4) →L[ℝ] (Fin 6 → ℝ))‖ := ⟨_, rfl⟩
  have hMs : 0 ≤ Ms := by rw [hMsd]; exact norm_nonneg _
  obtain ⟨ρ₀, hρ₀d⟩ : ∃ ρ₀, ρ₀ = min (ρE / 4) (CollinearSign.coneRadius / (2 * (Ms + 1))) :=
    ⟨_, rfl⟩
  have hρ₀ : 0 < ρ₀ := by rw [hρ₀d]; exact lt_min (by positivity) (by positivity)
  have hρ₀E : ρ₀ ≤ ρE / 4 := by rw [hρ₀d]; exact min_le_left _ _
  have hρ₀c : Ms * ρ₀ ≤ CollinearSign.coneRadius / 2 := by
    have h := min_le_right (ρE / 4) (CollinearSign.coneRadius / (2 * (Ms + 1)))
    rw [← hρ₀d, le_div_iff₀ (by positivity)] at h
    nlinarith
  obtain ⟨q, p, β, Θ, Θ', r, κ', R, Vb, δ, C, C₂, Qf, Pf, hΘ, hΘΘ', hr, hκ, hR1, hLR, hθ, hβs,
    hβ01, hβ12, hδ, hC, hC₂, hF, hext, ⟨cZ, hcZ, hZq⟩, u₀, s₀, hbo, hu₀, hs₀⟩ :=
    exists_base_family hα h01 h12 he1 hρ₀
  have hR0 : 0 < R := by linarith
  obtain ⟨b₀, hb₀d⟩ : ∃ b₀ : Fin 3 → Pt, b₀ = fun i => β i • e := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d : Fin 3 → Pt, d = fun i => LongitudinalSign.cvec i • e := ⟨_, rfl⟩
  rw [← hb₀d] at hF hext hu₀ hs₀
  -- the base point in the adapted coordinates
  obtain ⟨z₀, hz₀d⟩ : ∃ z₀, z₀ = frame (chart Qf Pf Θ b₀ - Eplus.toVec) := ⟨_, rfl⟩
  rw [← hz₀d] at hu₀ hs₀
  have hz₀ : ‖z₀‖ ≤ ρ₀ := by
    have h := hbo.mem 0 le_rfl
    rw [mem_closedBall_zero_iff, hu₀, hs₀] at h
    exact h
  have hz₀1 : ‖z₀.1‖ ≤ ρE / 4 := (norm_fst_le z₀).trans (hz₀.trans hρ₀E)
  have hgraphE : z₀.2 = ΦE z₀.1 := by
    have hbo' : Cone.BackwardOrbit (adaptedU fieldVec Eplus.toVec frame)
        (adaptedS fieldVec Eplus.toVec frame) (closedBall (0 : E2 × E4) ρE) u₀ s₀ 0 :=
      ⟨hbo.du, hbo.ds, fun t ht => closedBall_subset_closedBall (by linarith) (hbo.mem t ht)⟩
    have h := (hBE.Φuniq u₀ s₀ hbo' (by rw [hu₀]; linarith)).1
    rw [hu₀, hs₀] at h
    exact h
  -- the globally Lipschitz modification of the graph
  obtain ⟨Φ', hΦ'd⟩ : ∃ Φ' : E2 → E4, Φ' = fun u => ΦE (FlowTaylor.retr (ρE / 2) u) := ⟨_, rfl⟩
  have hadm2 : ∀ u : E2, ‖u‖ ≤ ρE / 2 → ‖u‖ + ℓE * ρE / vE ≤ ρE := fun u hu => by linarith
  have hΦ'eq : ∀ u : E2, ‖u‖ ≤ ρE / 2 → Φ' u = ΦE u := fun u hu => by
    rw [hΦ'd]; simp only; rw [FlowTaylor.retr_of_le hu]
  have hΦ'lip : ∀ u v, ‖Φ' u - Φ' v‖ ≤ 2 * LE * ‖u - v‖ := by
    intro u v
    rw [hΦ'd]
    have h1 := hBE.Φlip _ _ (hadm2 _ (FlowTaylor.norm_retr_le (by linarith) u))
      (hadm2 _ (FlowTaylor.norm_retr_le (by linarith) v))
    have h2 := FlowTaylor.retr_lip (ρ := ρE / 2) (by linarith) u v
    calc _ ≤ LE * ‖FlowTaylor.retr (ρE / 2) u - FlowTaylor.retr (ρE / 2) v‖ := h1
      _ ≤ LE * (2 * ‖u - v‖) := mul_le_mul_of_nonneg_left h2 hLE.le
      _ = 2 * LE * ‖u - v‖ := by ring
  have hgraph' : (frame (chart Qf Pf Θ b₀ - Eplus.toVec)).2
      = Φ' (frame (chart Qf Pf Θ b₀ - Eplus.toVec)).1 := by
    rw [← hz₀d, hΦ'eq _ (by linarith), hgraphE]
  -- the cone condition on a smaller ball
  obtain ⟨δ', hδ', hδ'δ, Kc, hKc, -, -, hlipc, -⟩ := beam_chart_regular hΘ hr hδ hC hC₂ hF
  obtain ⟨δ'', hδ''d⟩ : ∃ δ'', δ'' = min δ' (CollinearSign.coneRadius / (2 * (Kc * C + 1))) :=
    ⟨_, rfl⟩
  have hδ'' : 0 < δ'' := by
    rw [hδ''d]; exact lt_min hδ' (div_pos hcR (by positivity))
  have hδ''δ' : δ'' ≤ δ' := by rw [hδ''d]; exact min_le_left _ _
  have hδ''δ : δ'' ≤ δ := hδ''δ'.trans hδ'δ
  have hδ''c : Kc * C * δ'' ≤ CollinearSign.coneRadius / 2 := by
    have h := min_le_right δ' (CollinearSign.coneRadius / (2 * (Kc * C + 1)))
    rw [← hδ''d, le_div_iff₀ (by positivity)] at h
    have : 0 ≤ Kc * C := mul_nonneg hKc hC
    nlinarith
  have hcone : ∀ b, ‖b - (fun i => β i • e)‖ ≤ δ'' →
      ‖chart Qf Pf Θ b - Eplus.toVec‖ ≤ CollinearSign.coneRadius := by
    intro b hb
    rw [← hb₀d] at hb
    have hb₀0 : ‖b₀ - b₀‖ ≤ δ' := by rw [sub_self, norm_zero]; exact hδ'.le
    have h1 := hlipc b₀ b hb₀0 (hb.trans hδ''δ')
    have h2 : ‖chart Qf Pf Θ b₀ - Eplus.toVec‖ ≤ Ms * ρ₀ := by
      have e1 : chart Qf Pf Θ b₀ - Eplus.toVec = frame.symm z₀ := by
        rw [hz₀d, ContinuousLinearEquiv.symm_apply_apply]
      rw [e1, hMsd]
      exact ((frame.symm : (E2 × E4) →L[ℝ] (Fin 6 → ℝ)).le_opNorm z₀).trans
        (mul_le_mul_of_nonneg_left hz₀ (norm_nonneg _))
    have h3 : Kc * C * ‖b - b₀‖ ≤ Kc * C * δ'' :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg hKc hC)
    have e2 : chart Qf Pf Θ b - Eplus.toVec
        = (chart Qf Pf Θ b - chart Qf Pf Θ b₀) + (chart Qf Pf Θ b₀ - Eplus.toVec) := by abel
    rw [e2]
    exact (norm_add_le _ _).trans (by linarith)
  have hF'' := famData_mono hF hδ''δ
  rw [hb₀d] at hF'' hgraph'
  have hα0 : α ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Pi.zero_apply] at h0 h1
    linarith
  obtain ⟨cx, cy, hcx, hcy, -, -, hwy0, η, hη, Z₀, hZ₀, Cρ, Cl, Cz, LΛ, hCρ, hCl, hCz, hLΛ, ξ₁,
    hξ₁, hξ₁η, ⟨-, -, hρb⟩, hA1, hA2, hgc, hgb, hell, hbend, hsign, hsl, -, hbase, hGpos⟩ :=
    adapted_chart' (Φ := Φ') (L := 2 * LE) (α := α) he hf hΘ hr hκ hR1 hLR hθ
      (fun i => rfl : ∀ i, lineVel α e i = α i • e) hα hα0 hβs hβ01 hβ12 hδ'' hC hC₂ hF''
      hcone (by positivity) hLK hΦ'lip hgraph'
  rw [← hb₀d, ← hdd] at hA1 hA2 hgc hgb hell hbend hsign hsl hbase hGpos hρb
  rw [← hb₀d] at hwy0 hF''
  -- the sign of the transverse coefficient
  obtain ⟨g0, hg0d⟩ : ∃ g0, g0 = wfun Qf Pf Θ f b₀ cy := ⟨_, rfl⟩
  rw [← hg0d] at hwy0 hgb
  obtain ⟨σ, hσd⟩ : ∃ σ : ℝ, σ = if 0 < g0 then 1 else -1 := ⟨_, rfl⟩
  have hσabs : |σ| = 1 := by rw [hσd]; split_ifs <;> simp
  have hσg : ∀ ξ, |ξ| ≤ η →
      σ * wfun Qf Pf Θ f (b₀ + ξ • d) cy = |wfun Qf Pf Θ f (b₀ + ξ • d) cy| := by
    intro ξ hξ
    have hp := (hgb ξ hξ).2
    rw [hσd]
    split_ifs with h
    · rcases mul_pos_iff.mp hp with ⟨-, hw⟩ | ⟨hg, -⟩
      · rw [one_mul, abs_of_pos hw]
      · exact (lt_irrefl 0 (lt_trans h hg)).elim
    · rcases mul_pos_iff.mp hp with ⟨hg, -⟩ | ⟨-, hw⟩
      · exact absurd hg h
      · rw [abs_of_neg hw]; ring
  have hσy : ∀ y : ℝ, |σ * y| = |y| := fun y => by rw [abs_mul, hσabs, one_mul]
  have hσy2 : ∀ y : ℝ, (σ * y) ^ 2 = y ^ 2 := fun y => by
    rw [← sq_abs (σ * y), hσy, sq_abs]
  -- the energy at the base point
  have hb₀s : b₀ 0 + b₀ 1 + b₀ 2 = 0 := by
    rw [hb₀d]; show β 0 • e + β 1 • e + β 2 • e = 0
    rw [← add_smul, ← add_smul, hβs, zero_smul]
  have hb₀0 : ‖b₀ - b₀‖ ≤ δ'' := by rw [sub_self, norm_zero]; exact hδ''.le
  have hαsq : 0 < (∑ i, α i ^ 2) / 2 := by
    have h1 : 0 < (α 0 - α 1) ^ 2 := by
      have : α 0 - α 1 ≠ 0 := by linarith only [h01]
      positivity
    simp only [Fin.sum_univ_three]
    have e : (α 0 - α 1) ^ 2 + (α 0 + α 1) ^ 2 = 2 * (α 0 ^ 2 + α 1 ^ 2) := by ring
    linarith only [h1, e, sq_nonneg (α 0 + α 1), sq_nonneg (α 2)]
  have hEb₀ := member_energy he1 hΘ hr hκ hR0 hα hF'' hb₀0 hb₀s
  have hGb : 0 < (State.ofVec (adChart Qf Pf Θ f b₀ d cx cy 0 0 0)).G := by
    refine hGpos 0 0 0 (by rw [abs_zero]; exact hη.le) (by rw [abs_zero]; exact hη.le)
      (by rw [abs_zero]; exact hη.le) ?_
    rw [adPoint_zero, zero_smul, add_zero, hEb₀]
    exact hαsq
  obtain ⟨Γ0, hΓ0d⟩ : ∃ Γ0, Γ0 = (State.ofVec (adChart Qf Pf Θ f b₀ d cx cy 0 0 0)).G := ⟨_, rfl⟩
  rw [← hΓ0d] at hGb
  -- continuity at the base point
  obtain ⟨Sη, hSηd⟩ : ∃ S : Set (ℝ × ℝ × ℝ), S = {w | |w.1| ≤ η ∧ |w.2.1| ≤ η ∧ |w.2.2| ≤ η} :=
    ⟨_, rfl⟩
  rw [← hSηd] at hA1 hA2
  have hS0 : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ Sη := by
    rw [hSηd]; simp only [mem_setOf_eq, abs_zero]; exact ⟨hη.le, hη.le, hη.le⟩
  have hUc : ContinuousWithinAt (fun w : ℝ × ℝ × ℝ =>
      (frame (adChart Qf Pf Θ f b₀ d cx cy w.1 w.2.1 w.2.2 - Eplus.toVec)).1) Sη (0, 0, 0) :=
    hA2 _ hS0
  have hU0 : (frame (adChart Qf Pf Θ f b₀ d cx cy 0 0 0 - Eplus.toVec)).1 = z₀.1 := by
    rw [hbase, ← hz₀d]
  have hΦ'c : Continuous Φ' := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (2 * LE)) fun u v => ?_).continuous
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
    exact hΦ'lip u v
  have hz₀mem : z₀ ∈ closedBall (0 : E2 × E4) ρE := by
    rw [mem_closedBall_zero_iff]; linarith only [hz₀, hρ₀E, hρE]
  have hpt : ((frame (adChart Qf Pf Θ f b₀ d cx cy 0 0 0 - Eplus.toVec)).1,
      Φ' (frame (adChart Qf Pf Θ f b₀ d cx cy 0 0 0 - Eplus.toVec)).1) = z₀ := by
    rw [hU0, hΦ'eq _ (by linarith only [hz₀1, hρE]), ← hgraphE]
  have hgamc : ContinuousAt EnergyCoordinate.gam
      ((frame (adChart Qf Pf Θ f b₀ d cx cy 0 0 0 - Eplus.toVec)).1,
        Φ' (frame (adChart Qf Pf Θ f b₀ d cx cy 0 0 0 - Eplus.toVec)).1) := by
    rw [hpt]
    exact (EnergyCoordinate.contDiffAt_gam (hB.regE z₀ hz₀mem)).continuousAt
  have hΓc : ContinuousWithinAt (fun w : ℝ × ℝ × ℝ => EnergyCoordinate.gam
      ((frame (adChart Qf Pf Θ f b₀ d cx cy w.1 w.2.1 w.2.2 - Eplus.toVec)).1,
        Φ' (frame (adChart Qf Pf Θ f b₀ d cx cy w.1 w.2.1 w.2.2 - Eplus.toVec)).1)) Sη (0, 0, 0) :=
    ContinuousAt.comp_continuousWithinAt (g := EnergyCoordinate.gam)
      (f := fun w : ℝ × ℝ × ℝ =>
        ((frame (adChart Qf Pf Θ f b₀ d cx cy w.1 w.2.1 w.2.2 - Eplus.toVec)).1,
          Φ' (frame (adChart Qf Pf Θ f b₀ d cx cy w.1 w.2.1 w.2.2 - Eplus.toVec)).1)) hgamc
      (hUc.prodMk (hΦ'c.continuousAt.comp_continuousWithinAt hUc))
  have hΓv : EnergyCoordinate.gam
      ((frame (adChart Qf Pf Θ f b₀ d cx cy 0 0 0 - Eplus.toVec)).1,
        Φ' (frame (adChart Qf Pf Θ f b₀ d cx cy 0 0 0 - Eplus.toVec)).1) = Γ0 := by
    rw [hpt, hΓ0d, hbase]
    show Gvec (Eplus.toVec + frame.symm z₀) = _
    rw [hz₀d, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]
    rfl
  obtain ⟨εa, hεa, hUa⟩ := Metric.continuousWithinAt_iff.mp hUc (ρE / 4) (by positivity)
  obtain ⟨εb, hεb, hΓb⟩ := Metric.continuousWithinAt_iff.mp hΓc (Γ0 / 2) (half_pos hGb)
  -- the size of the parameter box
  obtain ⟨N, hNd⟩ : ∃ N, N = ‖cx‖ + ‖cy‖ := ⟨_, rfl⟩
  have hN : 0 ≤ N := by rw [hNd]; positivity
  obtain ⟨ε, hεd⟩ : ∃ ε, ε = min (min ξ₁ (1 / (Cρ + 1))) (min (δ'' / (2 * N + 3))
      (min (εa / 2) (εb / 2))) := ⟨_, rfl⟩
  have hε : 0 < ε := by
    rw [hεd]
    exact lt_min (lt_min hξ₁ (by positivity)) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity)))
  have hεξ₁ : ε ≤ ξ₁ := by rw [hεd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hεη : ε ≤ η := hεξ₁.trans hξ₁η
  have hερ : Cρ * ε ≤ 1 := by
    have h : ε ≤ 1 / (Cρ + 1) := by
      rw [hεd]; exact (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith only [hCρ])] at h
    have e : ε * (Cρ + 1) = Cρ * ε + ε := by ring
    linarith only [h, e, hε]
  have hεδ : ε * (2 * N + 3) ≤ δ'' := by
    have h : ε ≤ δ'' / (2 * N + 3) := by
      rw [hεd]; exact (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h
    exact h
  have hεa2 : ε ≤ εa / 2 := by
    rw [hεd]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεb2 : ε ≤ εb / 2 := by
    rw [hεd]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the points of the box
  have hwpt : ∀ ξ x y : ℝ, |ξ| ≤ ε → |x| ≤ ε → |y| ≤ ε →
      (ξ, x, σ * y) ∈ Sη ∧ dist (ξ, x, σ * y) ((0 : ℝ), (0 : ℝ), (0 : ℝ)) < εa ∧
        dist (ξ, x, σ * y) ((0 : ℝ), (0 : ℝ), (0 : ℝ)) < εb := by
    intro ξ x y hξ hx hy
    have hd : dist (ξ, x, σ * y) ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ≤ ε := by
      rw [Prod.dist_eq, Prod.dist_eq]
      simp only [Real.dist_eq, sub_zero]
      rw [hσy]
      exact max_le hξ (max_le hx hy)
    refine ⟨?_, by linarith only [hd, hεa2, hεa], by linarith only [hd, hεb2, hεb]⟩
    rw [hSηd]
    exact ⟨hξ.trans hεη, hx.trans hεη, by rw [hσy]; exact hy.trans hεη⟩
  obtain ⟨chartK, hchartK⟩ : ∃ g : ℝ → ℝ → ℝ → (Fin 6 → ℝ),
      g = fun ξ x y => adChart Qf Pf Θ f b₀ d cx cy ξ x (σ * y) := ⟨_, rfl⟩
  have FU : ∀ ξ x y : ℝ, |ξ| ≤ ε → |x| ≤ ε → |y| ≤ ε →
      ‖(ReducedShadow.cE (chartK ξ x y)).1‖ ≤ ρE / 2 := by
    intro ξ x y hξ hx hy
    obtain ⟨h1, h2, -⟩ := hwpt ξ x y hξ hx hy
    have h := hUa h1 h2
    rw [dist_eq_norm] at h
    try simp only at h
    rw [hU0] at h
    rw [hchartK]
    show ‖(frame (adChart Qf Pf Θ f b₀ d cx cy ξ x (σ * y) - Eplus.toVec)).1‖ ≤ ρE / 2
    have := norm_le_norm_add_norm_sub' (frame (adChart Qf Pf Θ f b₀ d cx cy ξ x (σ * y)
      - Eplus.toVec)).1 z₀.1
    linarith only [h, hz₀1, this]
  have FΓ : ∀ ξ x y : ℝ, |ξ| ≤ ε → |x| ≤ ε → |y| ≤ ε →
      Γ0 / 2 ≤ EnergyCoordinate.gam ((ReducedShadow.cE (chartK ξ x y)).1,
        ΦE (ReducedShadow.cE (chartK ξ x y)).1) := by
    intro ξ x y hξ hx hy
    rw [← hΦ'eq _ (FU ξ x y hξ hx hy)]
    obtain ⟨h1, -, h2⟩ := hwpt ξ x y hξ hx hy
    have h := hΓb h1 h2
    try simp only at h
    rw [hΓv, Real.dist_eq] at h
    rw [hchartK]
    have := (abs_sub_lt_iff.mp h).2
    show Γ0 / 2 ≤ EnergyCoordinate.gam
      ((frame (adChart Qf Pf Θ f b₀ d cx cy ξ x (σ * y) - Eplus.toVec)).1,
        Φ' (frame (adChart Qf Pf Θ f b₀ d cx cy ξ x (σ * y) - Eplus.toVec)).1)
    linarith only [this]
  have hlam : ∀ w : Fin 6 → ℝ, ‖(ReducedShadow.cE w).1‖ ≤ ρE / 2 →
      ReducedShadow.lam3 ΦE w = sgn Φ' w := by
    intro w hw
    show ((frame (w - Eplus.toVec)).2 - ΦE (frame (w - Eplus.toVec)).1) 3
      = ((frame (w - Eplus.toVec)).2 - Φ' (frame (w - Eplus.toVec)).1) 3
    rw [hΦ'eq _ hw]
  have hε0 : |(0 : ℝ)| ≤ ε := by rw [abs_zero]; exact hε.le
  -- the fields of the chart
  have Kcont : ContinuousOn (fun p : ℝ × ℝ × ℝ => chartK p.1 p.2.1 p.2.2)
      (ReducedShadow.pbox ε ε ε) := by
    subst hchartK
    have hc : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, σ * p.2.2) := by fun_prop
    refine ContinuousOn.comp (g := fun w : ℝ × ℝ × ℝ => adChart Qf Pf Θ f b₀ d cx cy w.1 w.2.1 w.2.2)
      (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, σ * p.2.2)) hA1 hc.continuousOn ?_
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hp
    exact (hwpt p.1 p.2.1 p.2.2 h1 h2 h3).1
  have Kadm : ∀ ξ x y, |ξ| ≤ ε → |x| ≤ ε → |y| ≤ ε →
      ‖(ReducedShadow.cE (chartK ξ x y)).1‖ + ℓE * ρE / vE ≤ ρE := fun ξ x y hξ hx hy =>
    hadm2 _ (FU ξ x y hξ hx hy)
  have Kpos : ∀ ξ, 0 < ξ → ξ ≤ ε → 0 < ReducedShadow.lam3 ΦE (chartK ξ 0 0) := by
    intro ξ h0 hξ
    rw [hlam _ (FU ξ 0 0 (by rw [abs_of_pos h0]; exact hξ) hε0 hε0), hchartK]
    simp only [mul_zero]
    exact (hsign ξ h0 (hξ.trans hεξ₁)).1
  have Kneg : ∀ ξ, -ε ≤ ξ → ξ < 0 → ReducedShadow.lam3 ΦE (chartK ξ 0 0) < 0 := by
    intro ξ h1 h0
    rw [hlam _ (FU ξ 0 0 (by rw [abs_of_neg h0]; linarith only [h1]) hε0 hε0), hchartK]
    simp only [mul_zero]
    have := (hsign (-ξ) (by linarith only [h0]) (by linarith only [h1, hεξ₁])).2
    rwa [neg_neg] at this
  have Klip : ∀ ξ x y, |ξ| ≤ ε → |x| ≤ ε → |y| ≤ ε →
      |ReducedShadow.lam3 ΦE (chartK ξ x y) - ReducedShadow.lam3 ΦE (chartK ξ 0 0)|
        ≤ LΛ * (|x| + |y|) := by
    intro ξ x y hξ hx hy
    rw [hlam _ (FU ξ x y hξ hx hy), hlam _ (FU ξ 0 0 hξ hε0 hε0), hchartK]
    simp only [mul_zero]
    have := hsl ξ x (σ * y) (hξ.trans hεη) (hx.trans hεη) (by rw [hσy]; exact hy.trans hεη)
    rwa [hσy] at this
  have Kbend : ∀ ξ x y, |ξ| ≤ ε → |x| ≤ ε → |y| ≤ ε →
      ‖EulerBendingNative.bendP (State.ofVec (chartK ξ x y)) - (x : ℂ) * Z₀‖ ≤ Cz * (|ξ| * |x| + |y| + x ^ 2) := by
    intro ξ x y hξ hx hy
    rw [← bzL_apply, hchartK]
    have := hbend ξ x (σ * y) (hξ.trans hεη) (hx.trans hεη) (by rw [hσy]; exact hy.trans hεη)
    rwa [hσy] at this
  have KgB : ContinuousOn (fun p : ℝ × ℝ × ℝ => |wfun Qf Pf Θ f (b₀ + p.1 • d) cy|)
      (ReducedShadow.pbox ε ε ε) :=
    hgc.abs.comp continuous_fst.continuousOn fun p hp =>
      abs_le.mp ((hp.1 : |p.1| ≤ ε).trans hεη)
  have Kell : ∀ ξ x y, |ξ| ≤ ε → |x| ≤ ε → |y| ≤ ε →
      abs ((State.ofVec (chartK ξ x y)).ell - y * |wfun Qf Pf Θ f (b₀ + ξ • d) cy|)
        ≤ Cl * (x ^ 2 + y ^ 2) := by
    intro ξ x y hξ hx hy
    rw [← ellF_eq, ← hσg ξ (hξ.trans hεη), hchartK]
    have := hell ξ x (σ * y) (hξ.trans hεη) (hx.trans hεη) (by rw [hσy]; exact hy.trans hεη)
    rw [hσy2] at this
    have e1 : y * (σ * wfun Qf Pf Θ f (b₀ + ξ • d) cy)
        = σ * y * wfun Qf Pf Θ f (b₀ + ξ • d) cy := by ring
    rw [e1]
    exact this
  let K : ReducedShadow.ChartData ℓE ρE ΦE :=
    ⟨chartK, ε, ε, ε, hε, hε, hε, Kcont, Kadm, LΛ, hLΛ, Kpos, Kneg, Klip, Z₀, hZ₀, Cz, hCz,
      Kbend, fun ξ _ _ => |wfun Qf Pf Θ f (b₀ + ξ • d) cy|, |g0| / 2,
      half_pos (abs_pos.mpr hwy0), KgB,
      fun ξ x y hξ _ _ => (hgb ξ (hξ.trans hεη)).1, Cl, hCl, Kell, Γ0 / 2, half_pos hGb, FΓ⟩
  -- (S3) the physical solutions
  have hb01 : b0 ≤ 1 := by
    have h1 := b0_sq
    have h2 := b0_pos
    nlinarith only [h1, h2]
  refine ⟨K, Θ' - Θ, by linarith only [hΘΘ'], cZ, hcZ, 2 * C * (2 + N), by positivity,
    fun ξ x y hξ hx hy => ?_⟩
  have hξ' : |ξ| ≤ ε := hξ
  have hx' : |x| ≤ ε := hx
  have hy' : |y| ≤ ε := hy
  obtain ⟨b, hbd⟩ : ∃ b, b = adPoint Qf Pf Θ f b₀ d cx cy ξ x (σ * y) := ⟨_, rfl⟩
  have hρ1 : |rhoF Qf Pf Θ f b₀ d cx cy ξ| ≤ 1 := by
    have h1 := hρb ξ (hξ'.trans hεη)
    have h2 : Cρ * |ξ| ≤ Cρ * ε := mul_le_mul_of_nonneg_left hξ' hCρ
    linarith only [h1, h2, hερ]
  have hbn : ‖b - b₀‖ ≤ 2 * |ξ| + (|x| + |y|) * N := by
    have h := adPoint_norm (Qf := Qf) (Pf := Pf) (Θ := Θ) (b₀ := b₀) (cx := cx) (cy := cy)
      (ξ := ξ) (x := x) (y := σ * y) he1 hf1 (by rw [← hdd]; exact hρ1)
    rw [← hdd, ← hbd, hσy, ← hNd] at h
    exact h
  have hbδ : ‖b - b₀‖ ≤ δ'' := by
    have h1 : (|x| + |y|) * N ≤ (2 * ε) * N :=
      mul_le_mul_of_nonneg_right (by linarith only [hx', hy']) hN
    have h0 : 0 ≤ ε * N := mul_nonneg hε.le hN
    linarith only [hbn, h1, hεδ, hξ', hε, h0]
  have hb0 : b 0 + b 1 + b 2 = 0 := by
    rw [hbd, hb₀d, hdd]; exact adPoint_sum Qf Pf Θ f e hβs hcx hcy ξ x (σ * y)
  obtain ⟨-, -, M2, -, -, -, M6⟩ := hF''.2.1 b hbδ
  obtain ⟨hs1, hs2⟩ := member_sums hΘ hα hF'' hbδ hb0 Θ le_rfl
  have hJ : jacobiZ₁ (fun t => Qf b (Θ - t)) 0 = jacobiZ₁ (Qf b) Θ ∧
      jacobiZ₂ (fun t => Qf b (Θ - t)) 0 = jacobiZ₂ (Qf b) Θ ∧
      jacobiZ₁ (fun t i => -Pf b (Θ - t) i) 0 = jacobiZ₁ (fun u i => -Pf b u i) Θ ∧
      jacobiZ₂ (fun t i => -Pf b (Θ - t) i) 0 = jacobiZ₂ (fun u i => -Pf b u i) Θ := by
    unfold jacobiZ₁ jacobiZ₂
    simp only [sub_zero, and_self]
  have hΘt : Tendsto (fun t : ℝ => Θ - t) atTop atBot := by
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left atTop Θ tendsto_neg_atTop_atBot
  refine ⟨fun t => Qf b (Θ - t), fun t i => -Pf b (Θ - t) i,
    newtonOn_rev (hext b (hbδ.trans hδ''δ)), ?_, ?_, fun i => ?_, ?_, ?_, ?_⟩
  · simp only [sub_zero]; exact hs1
  · simp only [sub_zero]; rw [← neg_add, ← neg_add, hs2, neg_zero]
  · exact ((tendsto_pi_nhds.1 M2 i).comp hΘt).neg
  · show GlobalGluing.redVec _ _ 0 = chartK ξ x y
    rw [hchartK]
    show _ = chart Qf Pf Θ (adPoint Qf Pf Θ f b₀ d cx cy ξ x (σ * y))
    rw [← hbd]
    unfold GlobalGluing.redVec chart revState
    rw [hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2]
  · rw [hJ.1]
    have hq : (cZ : ℂ) = jacobiZ₁ q Θ := by rw [hZq, he, mul_one]
    rw [hq]
    unfold jacobiZ₁
    have e1 : (b0 : ℂ) * (toC (Qf b Θ 2) - toC (Qf b Θ 0)) - b0 * (toC (q Θ 2) - toC (q Θ 0))
        = b0 * (toC ((Qf b Θ - q Θ) 2 - (Qf b Θ - q Θ) 0)) := by
      simp only [Pi.sub_apply, map_sub]; ring
    rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos b0_pos, abs_toC]
    have h1 := norm_coord_sub_le (Qf b Θ - q Θ) 0 2
    have h2 := (M6 Θ ⟨hΘ, le_rfl⟩).1
    have h3 : C * ‖b - b₀‖ ≤ C * (2 * |ξ| + (|x| + |y|) * N) := mul_le_mul_of_nonneg_left hbn hC
    have h4 : b0 * ‖(Qf b Θ - q Θ) 2 - (Qf b Θ - q Θ) 0‖ ≤ ‖(Qf b Θ - q Θ) 2 - (Qf b Θ - q Θ) 0‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hb01
    have h5 : C * (2 * |ξ| + (|x| + |y|) * N) * 2 ≤ 2 * C * (2 + N) * (|ξ| + |x| + |y|) := by
      have := abs_nonneg ξ
      have := abs_nonneg x
      have := abs_nonneg y
      have h6 : 0 ≤ C * N * |ξ| := by positivity
      have h7 : 0 ≤ C * (|x| + |y|) := by positivity
      linarith only [h6, h7]
    linarith only [h1, h2, h3, h4, h5]
  · rw [hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2]
    exact member_energy he1 hΘ hr hκ hR0 hα hF'' hbδ hb0

/-- **Reduction of the coverage to the ordering of `exists_beam_chart`.** Every collinear
velocity vector `fun i => v i • e` with `e ≠ 0`, `∑ v = 0` and `MiddleIsSecond v` is
`fun i => α i • e'` with `‖e'‖ = 1`, `∑ α = 0` and `α 0 > α 1 > α 2`
(`e' = e / ‖e‖` if `v 2 < v 1 < v 0`, `e' = -e / ‖e‖` if `v 0 < v 1 < v 2`). The rotation taking
`e'` to the vector with `toC e' = 1` is in `AccumulationFinal.lean`
(`beamAccumulation_unit_of_decreasing`). -/
lemma exists_ordered_of_middle {e : Pt} (he : e ≠ 0) {v : Fin 3 → ℝ} (hs : ∑ i, v i = 0)
    (hm : MiddleIsSecond v) :
    ∃ (α : Fin 3 → ℝ) (e' : Pt), ‖e'‖ = 1 ∧ α 0 + α 1 + α 2 = 0 ∧ α 1 < α 0 ∧ α 2 < α 1 ∧
      ∀ i, v i • e = α i • e' := by
  have hn : 0 < ‖e‖ := norm_pos_iff.mpr he
  have hs' : v 0 + v 1 + v 2 = 0 := by simpa [Fin.sum_univ_three] using hs
  have hu : ‖‖e‖⁻¹ • e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨fun i => -(‖e‖ * v i), -(‖e‖⁻¹ • e), by rw [norm_neg]; exact hu, ?_, ?_, ?_,
      fun i => ?_⟩
    · linear_combination (-‖e‖) * hs'
    · simp only [neg_lt_neg_iff]; exact mul_lt_mul_of_pos_left h1 hn
    · simp only [neg_lt_neg_iff]; exact mul_lt_mul_of_pos_left h2 hn
    · rw [neg_smul, smul_neg, neg_neg, smul_smul]
      congr 1
      field_simp
  · refine ⟨fun i => ‖e‖ * v i, ‖e‖⁻¹ • e, hu, ?_, ?_, ?_, fun i => ?_⟩
    · linear_combination ‖e‖ * hs'
    · exact mul_lt_mul_of_pos_left h2 hn
    · exact mul_lt_mul_of_pos_left h1 hn
    · rw [smul_smul]
      congr 1
      field_simp

end

end CollinearScattering.BeamSide
