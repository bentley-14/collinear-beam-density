import Mathlib

/-!
# The cutoff argument for a Jacobi field, abstractly

Setting. `V` is a real inner product space (finite dimension is not needed). `J, J1 : ℝ → V`
satisfy `J' = J1` and `J1' = P t J` on `(1, ∞)`, where `P : ℝ → (V →L[ℝ] V)` is continuous on
`(1, ∞)`; that is, `J'' = P J` (the Jacobi equation of the action `∫ ½|x'|² + U` with `P = D²U`).
The index form on `[a, b]` of a curve `H` with derivative `H1` is
`indexForm P H H1 a b = ∫_a^b (|H1|² + ⟪P H, H⟫)`.
With this sign convention the cutoff identity below holds; symmetry of `P` is not used.

Cutoffs. `IsCutoff a b η η1` means: `1 < a ≤ b`, `η` continuous, `η` has derivative `η1 t` at
every `t` off a countable set, `η1` measurable and bounded, and `η = 0` outside `(a, b)`.
Piecewise linear cutoffs qualify (see `isCutoff_cut`). The curve `H = η J` is given the
derivative `η1 J + η J1`.

Main statements.
* `indexForm_cutoff`: `Q(ηJ) = ∫_a^b η1² |J|²` for every cutoff.
* `nonpos_of_riccatiBound`: under the interface `RiccatiBound` and the little-o conditions
  `|J|²/(t-1) → 0` as `t → 1+` and `|J|²/t → 0` as `t → ∞`, a continuous `q` satisfies `q ≤ 0`
  on `(1, ∞)`; `eq_zero_of_riccatiBound` adds `q ≥ 0` and concludes `q = 0`.
* `eq_zero_of_riccatiBound_of_bounds`: the same with the explicit bounds
  `|J| ≤ C (t-1)^(2/3)` near 1 and `|J| ≤ C (1 + log t)` for large `t`.

Interface with the integrated Riccati identity. The hypothesis consumed by the cutoff argument
is `RiccatiBound P J J1 q`: for every cutoff `(a, b, η, η1)` and every `[c, d] ⊆ [a, b]` on which
`η = 1`, `∫_c^d q ≤ Q(ηJ)`. This form is chosen because the integrated identity supplies it
directly for piecewise C¹ cutoffs: `riccatiBound_of_density` derives it from
`Q(ηJ) = ∫_a^b R η η1` with `R η η1 ≥ 0` on `[a, b]`, `R η η1` interval integrable, and
`q t ≤ R η η1 t` at every `t` where `η t = 1` and `η1 t = 0`. For the Riccati density
`R = |H1 - H S|² + 3 Σ ...` with `H = ηJ`, `H1 = η1 J + η J1`, at such `t` one has `H = J`,
`H1 = J1`, so `R = q` there. The derivative `η1` vanishes almost everywhere on `{η = 1}°`
(`IsCutoff.ae_deriv_eq_zero`), which is why only those points are needed.
-/

open MeasureTheory Set Filter Topology intervalIntegral
open scoped RealInnerProductSpace

namespace CollinearScattering
namespace CutoffKernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The index form `∫_a^b (|H1|² + ⟪P H, H⟫)` of a curve `H` with derivative `H1`. -/
noncomputable def indexForm (P : ℝ → V →L[ℝ] V) (H H1 : ℝ → V) (a b : ℝ) : ℝ :=
  ∫ t in a..b, (‖H1 t‖ ^ 2 + ⟪P t (H t), H t⟫)

/-- Admissible cutoffs: continuous, differentiable off a countable set with bounded measurable
derivative `η1`, and vanishing outside `(a, b)` with `1 < a`. -/
structure IsCutoff (a b : ℝ) (η η1 : ℝ → ℝ) : Prop where
  one_lt : 1 < a
  le : a ≤ b
  cont : Continuous η
  hasDeriv : ∃ s : Set ℝ, s.Countable ∧ ∀ t ∉ s, HasDerivAt η (η1 t) t
  meas : Measurable η1
  bdd : ∃ M, ∀ t, |η1 t| ≤ M
  zero_left : ∀ t, t ≤ a → η t = 0
  zero_right : ∀ t, b ≤ t → η t = 0

lemma intervalIntegrable_bdd_mul {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ t, |f t| ≤ M) (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable (fun t => f t * g t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact Integrable.bdd_mul hg.integrableOn_Icc hf.aestronglyMeasurable
    (Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using hM t)

lemma IsCutoff.intervalIntegrable_sq_mul {a b : ℝ} {η η1 : ℝ → ℝ} (hη : IsCutoff a b η η1)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable (fun t => η1 t ^ 2 * g t) volume a b := by
  obtain ⟨M, hM⟩ := hη.bdd
  refine intervalIntegrable_bdd_mul hη.le (hη.meas.pow_const 2) (M := M ^ 2) (fun t => ?_) hg
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hM t) 2

/-- **Part (1).** The cutoff identity `Q(ηJ) = ∫ η1² |J|²`. -/
theorem indexForm_cutoff {P : ℝ → V →L[ℝ] V} {J J1 : ℝ → V}
    (hJ : ∀ t, 1 < t → HasDerivAt J (J1 t) t)
    (hJ1 : ∀ t, 1 < t → HasDerivAt J1 (P t (J t)) t)
    (hP : ContinuousOn P (Ioi 1))
    {a b : ℝ} {η η1 : ℝ → ℝ} (hη : IsCutoff a b η η1) :
    indexForm P (fun t => η t • J t) (fun t => η1 t • J t + η t • J1 t) a b
      = ∫ t in a..b, η1 t ^ 2 * ‖J t‖ ^ 2 := by
  obtain ⟨s, hs, hd⟩ := hη.hasDeriv
  obtain ⟨M, hM⟩ := hη.bdd
  have hab := hη.le
  have hsub : Icc a b ⊆ Ioi 1 := fun t ht => lt_of_lt_of_le hη.one_lt ht.1
  have hJc : ContinuousOn J (Icc a b) := fun t ht =>
    (hJ t (hsub ht)).continuousAt.continuousWithinAt
  have hJ1c : ContinuousOn J1 (Icc a b) := fun t ht =>
    (hJ1 t (hsub ht)).continuousAt.continuousWithinAt
  have hPJc : ContinuousOn (fun t => P t (J t)) (Icc a b) := (hP.mono hsub).clm_apply hJc
  have hηc : ContinuousOn η (Icc a b) := hη.cont.continuousOn
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun t => η1 t * (2 * η t * ⟪J t, J1 t⟫)
      + η t ^ 2 * (‖J1 t‖ ^ 2 + ⟪P t (J t), J t⟫) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t => η t * η t * ⟪J t, J1 t⟫ := ⟨_, rfl⟩
  have hpt : ∀ t, ‖η1 t • J t + η t • J1 t‖ ^ 2 + ⟪P t (η t • J t), η t • J t⟫
      = η1 t ^ 2 * ‖J t‖ ^ 2 + G t := by
    intro t
    simp only [hG, norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right,
      map_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hFd : ∀ t ∈ Ioo a b \ s, HasDerivAt F (G t) t := by
    intro t ht
    have h1 : 1 < t := hsub (Ioo_subset_Icc_self ht.1)
    have hη2 := (hd t ht.2).mul (hd t ht.2)
    have hin := (hJ t h1).inner ℝ (hJ1 t h1)
    rw [hF, hG]
    refine (hη2.mul hin).congr_deriv ?_
    simp only [real_inner_self_eq_norm_sq, real_inner_comm (J t) (P t (J t)), Pi.mul_apply]
    ring
  have hFc : ContinuousOn F (Icc a b) := by
    rw [hF]; exact (hηc.mul hηc).mul (hJc.inner hJ1c)
  have hGi : IntervalIntegrable G volume a b := by
    rw [hG]
    refine IntervalIntegrable.add ?_ ?_
    · exact intervalIntegrable_bdd_mul hab hη.meas hM
        ((continuousOn_const.mul hηc).mul (hJc.inner hJ1c))
    · exact ((hηc.pow 2).mul ((hJ1c.norm.pow 2).add (hPJc.inner hJc))).intervalIntegrable_of_Icc
        hab
  have hAi : IntervalIntegrable (fun t => η1 t ^ 2 * ‖J t‖ ^ 2) volume a b :=
    hη.intervalIntegrable_sq_mul (hJc.norm.pow 2)
  have hFTC : ∫ t in a..b, G t = 0 := by
    rw [integral_eq_of_hasDerivAt_off_countable_of_le F G hab hs hFc hFd hGi, hF]
    simp [hη.zero_left a le_rfl, hη.zero_right b le_rfl]
  show ∫ t in a..b, (‖η1 t • J t + η t • J1 t‖ ^ 2 + ⟪P t (η t • J t), η t • J t⟫) = _
  rw [integral_congr (fun t _ => hpt t), integral_add hAi hGi, hFTC, add_zero]

/-! ### The explicit cutoffs -/

/-- The clamp `x ↦ max 0 (min 1 x)`. -/
noncomputable def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

/-- Its derivative off `{0, 1}`: the indicator of `(0, 1)`. -/
noncomputable def clampDeriv (x : ℝ) : ℝ := (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x

lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

lemma measurable_clampDeriv : Measurable clampDeriv :=
  measurable_const.indicator measurableSet_Ioo

lemma clamp01_of_nonpos {x : ℝ} (h : x ≤ 0) : clamp01 x = 0 := by
  unfold clamp01; rw [min_eq_right (by linarith), max_eq_left h]

lemma clamp01_of_one_le {x : ℝ} (h : 1 ≤ x) : clamp01 x = 1 := by
  unfold clamp01; rw [min_eq_left h, max_eq_right zero_le_one]

lemma clamp01_nonneg (x : ℝ) : 0 ≤ clamp01 x := le_max_left _ _

lemma clamp01_le_one (x : ℝ) : clamp01 x ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma clampDeriv_of_mem {x : ℝ} (h : x ∈ Ioo (0 : ℝ) 1) : clampDeriv x = 1 := by
  unfold clampDeriv; rw [Set.indicator_apply, if_pos h]

lemma clampDeriv_of_not_mem {x : ℝ} (h : x ∉ Ioo (0 : ℝ) 1) : clampDeriv x = 0 := by
  unfold clampDeriv; rw [Set.indicator_apply, if_neg h]

lemma clampDeriv_nonneg (x : ℝ) : 0 ≤ clampDeriv x := by
  by_cases h : x ∈ Ioo (0 : ℝ) 1
  · rw [clampDeriv_of_mem h]; exact zero_le_one
  · rw [clampDeriv_of_not_mem h]

lemma clampDeriv_le_one (x : ℝ) : clampDeriv x ≤ 1 := by
  by_cases h : x ∈ Ioo (0 : ℝ) 1
  · rw [clampDeriv_of_mem h]
  · rw [clampDeriv_of_not_mem h]; exact zero_le_one

lemma hasDerivAt_clamp01 {x : ℝ} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    HasDerivAt clamp01 (clampDeriv x) x := by
  rcases lt_or_gt_of_ne h0 with hx | hx
  · rw [clampDeriv_of_not_mem (fun h => absurd h.1 (not_lt.2 hx.le))]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact clamp01_of_nonpos (le_of_lt hy)
  · rcases lt_or_gt_of_ne h1 with hx1 | hx1
    · rw [clampDeriv_of_mem ⟨hx, hx1⟩]
      refine (hasDerivAt_id x).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx hx1] with y hy
      unfold clamp01; rw [min_eq_right hy.2.le, max_eq_right hy.1.le]; rfl
    · rw [clampDeriv_of_not_mem (fun h => absurd h.2 (not_lt.2 hx1.le))]
      refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx1] with y hy
      exact clamp01_of_one_le (le_of_lt hy)

lemma hasDerivAt_rise {p w t : ℝ} (hw : w ≠ 0) (h0 : t ≠ p) (h1 : t ≠ p + w) :
    HasDerivAt (fun s => clamp01 ((s - p) / w)) (clampDeriv ((t - p) / w) * (1 / w)) t := by
  have hin : HasDerivAt (fun s => (s - p) / w) (1 / w) t :=
    ((hasDerivAt_id' t).sub_const p).div_const w
  have a0 : (t - p) / w ≠ 0 := div_ne_zero (sub_ne_zero.2 h0) hw
  have a1 : (t - p) / w ≠ 1 := fun h => h1 (by rw [div_eq_one_iff_eq hw] at h; linarith)
  have h := (hasDerivAt_clamp01 a0 a1).comp t hin
  exact h

lemma hasDerivAt_fall {q w t : ℝ} (hw : w ≠ 0) (h0 : t ≠ q) (h1 : t ≠ q - w) :
    HasDerivAt (fun s => clamp01 ((q - s) / w)) (clampDeriv ((q - t) / w) * (-1 / w)) t := by
  have hin : HasDerivAt (fun s => (q - s) / w) (-1 / w) t :=
    ((hasDerivAt_id' t).const_sub q).div_const w
  have a0 : (q - t) / w ≠ 0 := div_ne_zero (sub_ne_zero.2 (Ne.symm h0)) hw
  have a1 : (q - t) / w ≠ 1 := fun h => h1 (by rw [div_eq_one_iff_eq hw] at h; linarith)
  have h := (hasDerivAt_clamp01 a0 a1).comp t hin
  exact h

/-- The piecewise linear cutoff: rising on `[1+ε, 1+2ε]`, equal to one on `[1+2ε, T]`,
falling on `[T, 2T]`. -/
noncomputable def cut (ε T t : ℝ) : ℝ := clamp01 ((t - (1 + ε)) / ε) * clamp01 ((2 * T - t) / T)

/-- Its derivative off the four breakpoints. -/
noncomputable def cutDeriv (ε T t : ℝ) : ℝ :=
  clampDeriv ((t - (1 + ε)) / ε) * (1 / ε) * clamp01 ((2 * T - t) / T)
    + clamp01 ((t - (1 + ε)) / ε) * (clampDeriv ((2 * T - t) / T) * (-1 / T))

lemma isCutoff_cut {ε T : ℝ} (hε : 0 < ε) (hT : 1 + 2 * ε ≤ T) :
    IsCutoff (1 + ε) (2 * T) (cut ε T) (cutDeriv ε T) := by
  have hTpos : 0 < T := by linarith
  refine
    { one_lt := by linarith
      le := by linarith
      cont := ?_
      hasDeriv := ?_
      meas := ?_
      bdd := ?_
      zero_left := ?_
      zero_right := ?_ }
  · unfold cut
    exact (continuous_clamp01.comp (by fun_prop)).mul (continuous_clamp01.comp (by fun_prop))
  · refine ⟨{1 + ε, 1 + ε + ε, 2 * T, 2 * T - T}, (Set.toFinite _).countable, fun t ht => ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht
    obtain ⟨h1, h2, h3, h4⟩ := ht
    exact (hasDerivAt_rise hε.ne' h1 h2).mul (hasDerivAt_fall hTpos.ne' h3 h4)
  · have m1 : Measurable fun t : ℝ => clampDeriv ((t - (1 + ε)) / ε) :=
      measurable_clampDeriv.comp (by fun_prop)
    have m2 : Measurable fun t : ℝ => clamp01 ((2 * T - t) / T) :=
      (continuous_clamp01.comp (by fun_prop)).measurable
    have m3 : Measurable fun t : ℝ => clamp01 ((t - (1 + ε)) / ε) :=
      (continuous_clamp01.comp (by fun_prop)).measurable
    have m4 : Measurable fun t : ℝ => clampDeriv ((2 * T - t) / T) :=
      measurable_clampDeriv.comp (by fun_prop)
    exact ((m1.mul_const _).mul m2).add (m3.mul (m4.mul_const _))
  · refine ⟨1 / ε + 1 / T, fun t => ?_⟩
    unfold cutDeriv
    have A0 := clampDeriv_nonneg ((t - (1 + ε)) / ε)
    have A1 := clampDeriv_le_one ((t - (1 + ε)) / ε)
    have B0 := clamp01_nonneg ((2 * T - t) / T)
    have B1 := clamp01_le_one ((2 * T - t) / T)
    have C0 := clamp01_nonneg ((t - (1 + ε)) / ε)
    have C1 := clamp01_le_one ((t - (1 + ε)) / ε)
    have D0 := clampDeriv_nonneg ((2 * T - t) / T)
    have D1 := clampDeriv_le_one ((2 * T - t) / T)
    have e0 : 0 < 1 / ε := by positivity
    have t0 : 0 < 1 / T := by positivity
    generalize clampDeriv ((t - (1 + ε)) / ε) = A at *
    generalize clamp01 ((2 * T - t) / T) = B at *
    generalize clamp01 ((t - (1 + ε)) / ε) = C at *
    generalize clampDeriv ((2 * T - t) / T) = D at *
    have hm : -1 / T = -(1 / T) := by ring
    rw [hm]
    generalize 1 / ε = u at *
    generalize 1 / T = v at *
    have hAB : A * B ≤ 1 := mul_le_one₀ A1 B0 B1
    have hCD : C * D ≤ 1 := mul_le_one₀ C1 D0 D1
    have p1 : 0 ≤ A * B * u := by positivity
    have p2 : A * B * u ≤ u := by nlinarith
    have q1 : 0 ≤ C * D * v := by positivity
    have q2 : C * D * v ≤ v := by nlinarith
    rw [abs_le]
    constructor <;> nlinarith
  · intro t ht
    unfold cut
    rw [clamp01_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le), zero_mul]
  · intro t ht
    unfold cut
    rw [clamp01_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hTpos.le), mul_zero]

lemma cut_eq_one {ε T t : ℝ} (hε : 0 < ε) (hT : 0 < T) (h1 : 1 + 2 * ε ≤ t) (h2 : t ≤ T) :
    cut ε T t = 1 := by
  unfold cut
  rw [clamp01_of_one_le ((one_le_div hε).2 (by linarith : ε ≤ t - (1 + ε))),
    clamp01_of_one_le ((one_le_div hT).2 (by linarith : T ≤ 2 * T - t)), one_mul]

lemma cutDeriv_rise {ε T t : ℝ} (hε : 0 < ε) (hT : 0 < T) (h1 : 1 + ε < t)
    (h2 : t < 1 + 2 * ε) (h3 : t ≤ T) : cutDeriv ε T t = 1 / ε := by
  have hB : 1 ≤ (2 * T - t) / T := (one_le_div hT).2 (by linarith)
  unfold cutDeriv
  rw [clampDeriv_of_mem (x := (t - (1 + ε)) / ε)
      ⟨div_pos (by linarith) hε, (div_lt_one hε).2 (by linarith)⟩,
    clamp01_of_one_le hB, clampDeriv_of_not_mem (fun h => absurd h.2 (not_lt.2 hB))]
  ring

lemma cutDeriv_mid {ε T t : ℝ} (hε : 0 < ε) (hT : 0 < T) (h1 : 1 + 2 * ε ≤ t)
    (h3 : t ≤ T) : cutDeriv ε T t = 0 := by
  have hA : 1 ≤ (t - (1 + ε)) / ε := (one_le_div hε).2 (by linarith)
  have hB : 1 ≤ (2 * T - t) / T := (one_le_div hT).2 (by linarith)
  unfold cutDeriv
  rw [clampDeriv_of_not_mem (fun h => absurd h.2 (not_lt.2 hA)),
    clampDeriv_of_not_mem (fun h => absurd h.2 (not_lt.2 hB))]
  ring

lemma cutDeriv_fall {ε T t : ℝ} (hε : 0 < ε) (hT : 0 < T) (h1 : 1 + 2 * ε ≤ t)
    (h2 : T < t) (h3 : t < 2 * T) : cutDeriv ε T t = -1 / T := by
  have hA : 1 ≤ (t - (1 + ε)) / ε := (one_le_div hε).2 (by linarith)
  unfold cutDeriv
  rw [clampDeriv_of_not_mem (fun h => absurd h.2 (not_lt.2 hA)), clamp01_of_one_le hA,
    clampDeriv_of_mem (x := (2 * T - t) / T)
      ⟨div_pos (by linarith) hT, (div_lt_one hT).2 (by linarith)⟩]
  ring

/-! ### Part (2): the cutoff argument -/

/-- The interface: for every cutoff and every `[c, d] ⊆ [a, b]` on which `η = 1`,
`∫_c^d q ≤ Q(ηJ)`. -/
def RiccatiBound (P : ℝ → V →L[ℝ] V) (J J1 : ℝ → V) (q : ℝ → ℝ) : Prop :=
  ∀ (a b : ℝ) (η η1 : ℝ → ℝ), IsCutoff a b η η1 → ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b →
    (∀ t ∈ Icc c d, η t = 1) →
    ∫ t in c..d, q t ≤ indexForm P (fun t => η t • J t) (fun t => η1 t • J t + η t • J1 t) a b

/-- **Part (2), little-o form.** -/
theorem nonpos_of_riccatiBound {P : ℝ → V →L[ℝ] V} {J J1 : ℝ → V}
    (hJ : ∀ t, 1 < t → HasDerivAt J (J1 t) t)
    (hJ1 : ∀ t, 1 < t → HasDerivAt J1 (P t (J t)) t)
    (hP : ContinuousOn P (Ioi 1))
    {q : ℝ → ℝ} (hq : ContinuousOn q (Ioi 1)) (hR : RiccatiBound P J J1 q)
    (h0 : Tendsto (fun t => ‖J t‖ ^ 2 / (t - 1)) (𝓝[>] 1) (𝓝 0))
    (hinf : Tendsto (fun t => ‖J t‖ ^ 2 / t) atTop (𝓝 0)) :
    ∀ t, 1 < t → q t ≤ 0 := by
  intro t0 ht0
  by_contra hpos'
  have hpos : 0 < q t0 := not_le.1 hpos'
  have hev : ∀ᶠ t in 𝓝 t0, 1 < t ∧ 0 < q t :=
    (eventually_gt_nhds ht0).and ((hq.continuousAt (Ioi_mem_nhds ht0)).eventually (lt_mem_nhds hpos))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨c, hc⟩ : ∃ c, c = t0 - r / 2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = t0 + r / 2 := ⟨_, rfl⟩
  have hcd : c < d := by rw [hc, hd]; linarith
  have hIcc : ∀ t ∈ Icc c d, 1 < t ∧ 0 < q t := fun t ht =>
    hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have hc1 : 1 < c := (hIcc c ⟨le_rfl, hcd.le⟩).1
  have hqi : IntervalIntegrable q volume c d :=
    (hq.mono (fun t ht => (hIcc t ht).1)).intervalIntegrable_of_Icc hcd.le
  have hm : 0 < ∫ t in c..d, q t :=
    intervalIntegral_pos_of_pos_on hqi (fun t ht => (hIcc t (Ioo_subset_Icc_self ht)).2) hcd
  set m := ∫ t in c..d, q t with hmdef
  have hκ : 0 < m / 8 := by positivity
  obtain ⟨u, hu, hsub0⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h0.eventually (gt_mem_nhds hκ))
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 (hinf.eventually (gt_mem_nhds hκ))
  have hu1 : 1 < u := hu
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = min ((u - 1) / 3) ((c - 1) / 3) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; exact lt_min (by linarith) (by linarith)
  have hεu : ε ≤ (u - 1) / 3 := hεdef ▸ min_le_left _ _
  have hεc : ε ≤ (c - 1) / 3 := hεdef ▸ min_le_right _ _
  obtain ⟨T, hTdef⟩ : ∃ T, T = max T0 d := ⟨_, rfl⟩
  have hTT0 : T0 ≤ T := hTdef ▸ le_max_left _ _
  have hTd : d ≤ T := hTdef ▸ le_max_right _ _
  have hTpos : 0 < T := by linarith
  have h2εT : 1 + 2 * ε ≤ T := by linarith
  have hcut := isCutoff_cut hε h2εT
  have hle := hR _ _ _ _ hcut c d (by linarith) hcd.le (by linarith)
    (fun t ht => cut_eq_one hε hTpos (by linarith [ht.1]) (by linarith [ht.2]))
  rw [indexForm_cutoff hJ hJ1 hP hcut] at hle
  -- bound the right side by `4 κ`
  have hJc : ContinuousOn (fun t => ‖J t‖ ^ 2) (Icc (1 + ε) (2 * T)) := fun t ht =>
    ((hJ t (by linarith [ht.1])).continuousAt.norm.pow 2).continuousWithinAt
  have hfi := hcut.intervalIntegrable_sq_mul hJc
  have sub : ∀ x y, 1 + ε ≤ x → x ≤ y → y ≤ 2 * T →
      IntervalIntegrable (fun t => cutDeriv ε T t ^ 2 * ‖J t‖ ^ 2) volume x y :=
    fun x y h1 h2 h3 => hfi.mono_set (uIcc_subset_uIcc (mem_uIcc.2 (Or.inl ⟨h1, by linarith⟩))
      (mem_uIcc.2 (Or.inl ⟨by linarith, h3⟩)))
  have P1 : ∫ t in (1 + ε)..(1 + 2 * ε), cutDeriv ε T t ^ 2 * ‖J t‖ ^ 2 ≤ 2 * (m / 8) := by
    calc ∫ t in (1 + ε)..(1 + 2 * ε), cutDeriv ε T t ^ 2 * ‖J t‖ ^ 2
        ≤ ∫ t in (1 + ε)..(1 + 2 * ε), 2 * (m / 8) / ε := by
          refine integral_mono_on_of_le_Ioo (by linarith) (sub _ _ le_rfl (by linarith)
            (by linarith)) intervalIntegrable_const (fun t ht => ?_)
          have ht1 : 1 < t := by linarith [ht.1]
          have hlt := hsub0 ⟨ht1, by linarith [ht.2]⟩
          have hJt : ‖J t‖ ^ 2 ≤ 2 * (m / 8) * ε := by
            have := (div_lt_iff₀ (by linarith : (0 : ℝ) < t - 1)).1 hlt
            nlinarith [ht.2]
          rw [cutDeriv_rise hε hTpos ht.1 ht.2 (by linarith [ht.2])]
          calc (1 / ε) ^ 2 * ‖J t‖ ^ 2 ≤ (1 / ε) ^ 2 * (2 * (m / 8) * ε) := by gcongr
            _ = 2 * (m / 8) / ε := by field_simp
      _ = 2 * (m / 8) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp; ring
  have P2 : ∫ t in (1 + 2 * ε)..T, cutDeriv ε T t ^ 2 * ‖J t‖ ^ 2 ≤ 0 := by
    calc ∫ t in (1 + 2 * ε)..T, cutDeriv ε T t ^ 2 * ‖J t‖ ^ 2
        ≤ ∫ t in (1 + 2 * ε)..T, (0 : ℝ) := by
          refine integral_mono_on_of_le_Ioo h2εT (sub _ _ (by linarith) h2εT (by linarith))
            intervalIntegrable_const (fun t ht => ?_)
          rw [cutDeriv_mid hε hTpos ht.1.le ht.2.le]; simp
      _ = 0 := integral_zero
  have P3 : ∫ t in T..(2 * T), cutDeriv ε T t ^ 2 * ‖J t‖ ^ 2 ≤ 2 * (m / 8) := by
    calc ∫ t in T..(2 * T), cutDeriv ε T t ^ 2 * ‖J t‖ ^ 2
        ≤ ∫ t in T..(2 * T), 2 * (m / 8) / T := by
          refine integral_mono_on_of_le_Ioo (by linarith) (sub _ _ (by linarith) (by linarith)
            le_rfl) intervalIntegrable_const (fun t ht => ?_)
          have htpos : 0 < t := by linarith [ht.1]
          have hlt := hT0 t (by linarith [ht.1])
          have hJt : ‖J t‖ ^ 2 ≤ 2 * (m / 8) * T := by
            have := (div_lt_iff₀ htpos).1 hlt
            nlinarith [ht.2]
          rw [cutDeriv_fall hε hTpos (by linarith [ht.1]) ht.1 ht.2]
          calc (-1 / T) ^ 2 * ‖J t‖ ^ 2 ≤ (-1 / T) ^ 2 * (2 * (m / 8) * T) := by gcongr
            _ = 2 * (m / 8) / T := by field_simp
      _ = 2 * (m / 8) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp; ring
  rw [← integral_add_adjacent_intervals (sub _ _ le_rfl (by linarith) (by linarith))
      (sub (1 + 2 * ε) _ (by linarith) (by linarith) le_rfl),
    ← integral_add_adjacent_intervals (sub _ _ (by linarith) h2εT (by linarith))
      (sub T _ (by linarith) (by linarith) le_rfl)] at hle
  linarith

/-- **Part (2).** With `q ≥ 0`, the conclusion is `q = 0` on `(1, ∞)`. -/
theorem eq_zero_of_riccatiBound {P : ℝ → V →L[ℝ] V} {J J1 : ℝ → V}
    (hJ : ∀ t, 1 < t → HasDerivAt J (J1 t) t)
    (hJ1 : ∀ t, 1 < t → HasDerivAt J1 (P t (J t)) t)
    (hP : ContinuousOn P (Ioi 1))
    {q : ℝ → ℝ} (hq : ContinuousOn q (Ioi 1)) (hq0 : ∀ t, 1 < t → 0 ≤ q t)
    (hR : RiccatiBound P J J1 q)
    (h0 : Tendsto (fun t => ‖J t‖ ^ 2 / (t - 1)) (𝓝[>] 1) (𝓝 0))
    (hinf : Tendsto (fun t => ‖J t‖ ^ 2 / t) atTop (𝓝 0)) :
    ∀ t, 1 < t → q t = 0 := fun t ht =>
  le_antisymm (nonpos_of_riccatiBound hJ hJ1 hP hq hR h0 hinf t ht) (hq0 t ht)

omit [InnerProductSpace ℝ V] in
/-- The bound `|J| ≤ C (t-1)^(2/3)` near `1` gives `|J|²/(t-1) → 0`. -/
theorem tendsto_sq_div_of_rpow_bound {J : ℝ → V} {C r : ℝ} (hr : 1 < r)
    (hb : ∀ t ∈ Ioo 1 r, ‖J t‖ ≤ C * (t - 1) ^ ((2 : ℝ) / 3)) :
    Tendsto (fun t => ‖J t‖ ^ 2 / (t - 1)) (𝓝[>] 1) (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ => C ^ 2 * (t - 1) ^ ((1 : ℝ) / 3)) (𝓝[>] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => C ^ 2 * (t - 1) ^ ((1 : ℝ) / 3)) 1 := by
      apply ContinuousAt.mul continuousAt_const
      exact (continuousAt_id.sub continuousAt_const).rpow_const (Or.inr (by norm_num))
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 1))
    simpa [Real.zero_rpow (by norm_num : (1 : ℝ) / 3 ≠ 0)] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have : (1 : ℝ) < t := ht
    exact div_nonneg (sq_nonneg _) (by linarith)
  · filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    have hu : 0 < t - 1 := by linarith [ht.1]
    have h1 : ‖J t‖ ^ 2 ≤ (C * (t - 1) ^ ((2 : ℝ) / 3)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hb t ht) 2
    have h2 : ((t - 1) ^ ((2 : ℝ) / 3)) ^ 2 = (t - 1) ^ ((1 : ℝ) / 3) * (t - 1) := by
      have e : (t - 1) ^ ((1 : ℝ) / 3) * (t - 1) = (t - 1) ^ ((1 : ℝ) / 3 + 1) := by
        rw [Real.rpow_add hu, Real.rpow_one]
      rw [e, ← Real.rpow_natCast, ← Real.rpow_mul hu.le]
      norm_num
    rw [div_le_iff₀ hu]
    calc ‖J t‖ ^ 2 ≤ (C * (t - 1) ^ ((2 : ℝ) / 3)) ^ 2 := h1
      _ = C ^ 2 * (t - 1) ^ ((1 : ℝ) / 3) * (t - 1) := by rw [mul_pow, h2]; ring

omit [InnerProductSpace ℝ V] in
/-- The bound `|J| ≤ C (1 + log t)` for large `t` gives `|J|²/t → 0`. -/
theorem tendsto_sq_div_of_log_bound {J : ℝ → V} {C T1 : ℝ}
    (hb : ∀ t, T1 ≤ t → ‖J t‖ ≤ C * (1 + Real.log t)) :
    Tendsto (fun t => ‖J t‖ ^ 2 / t) atTop (𝓝 0) := by
  have hL : Tendsto (fun t : ℝ => C ^ 2 * (1 + Real.log t) ^ 2 / t) atTop (𝓝 0) := by
    have h0 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have := ((h0.add (h1.const_mul 2)).add h2).const_mul (C ^ 2)
    rw [show C ^ 2 * (0 + 2 * 0 + 0 : ℝ) = 0 by ring] at this
    refine this.congr' (Eventually.of_forall fun t => ?_)
    simp only [one_mul, add_zero, pow_zero, pow_one]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact div_nonneg (sq_nonneg _) ht
  · filter_upwards [eventually_ge_atTop T1, eventually_ge_atTop 0] with t ht ht0
    apply div_le_div_of_nonneg_right _ ht0
    calc ‖J t‖ ^ 2 ≤ (C * (1 + Real.log t)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb t ht) 2
      _ = C ^ 2 * (1 + Real.log t) ^ 2 := by ring

/-- **Part (2) with the explicit bounds.** -/
theorem eq_zero_of_riccatiBound_of_bounds {P : ℝ → V →L[ℝ] V} {J J1 : ℝ → V}
    (hJ : ∀ t, 1 < t → HasDerivAt J (J1 t) t)
    (hJ1 : ∀ t, 1 < t → HasDerivAt J1 (P t (J t)) t)
    (hP : ContinuousOn P (Ioi 1))
    {q : ℝ → ℝ} (hq : ContinuousOn q (Ioi 1)) (hq0 : ∀ t, 1 < t → 0 ≤ q t)
    (hR : RiccatiBound P J J1 q) {C r T1 : ℝ} (hr : 1 < r)
    (hb0 : ∀ t ∈ Ioo 1 r, ‖J t‖ ≤ C * (t - 1) ^ ((2 : ℝ) / 3))
    (hbinf : ∀ t, T1 ≤ t → ‖J t‖ ≤ C * (1 + Real.log t)) :
    ∀ t, 1 < t → q t = 0 :=
  eq_zero_of_riccatiBound hJ hJ1 hP hq hq0 hR (tendsto_sq_div_of_rpow_bound hr hb0)
    (tendsto_sq_div_of_log_bound hbinf)

/-! ### How the integrated Riccati identity supplies `RiccatiBound` -/

/-- The derivative of a cutoff vanishes almost everywhere on an interval where `η = 1`. -/
theorem IsCutoff.ae_deriv_eq_zero {a b c d : ℝ} {η η1 : ℝ → ℝ} (hη : IsCutoff a b η η1)
    (h1 : ∀ t ∈ Icc c d, η t = 1) : ∀ᵐ t, t ∈ Ioo c d → η1 t = 0 := by
  obtain ⟨s, hs, hd⟩ := hη.hasDeriv
  filter_upwards [hs.ae_notMem volume] with t hts
  intro htcd
  have hloc : η =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhds htcd.1 htcd.2] with y hy
    exact h1 y (Ioo_subset_Icc_self hy)
  exact (hd t hts).unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hloc)

theorem integral_le_of_ae_le {q r : ℝ → ℝ} {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d)
    (hdb : d ≤ b) (hr0 : ∀ t ∈ Icc a b, 0 ≤ r t) (hqr : ∀ᵐ t, t ∈ Ioo c d → q t ≤ r t)
    (hqi : IntervalIntegrable q volume c d) (hri : IntervalIntegrable r volume a b) :
    ∫ t in c..d, q t ≤ ∫ t in a..b, r t := by
  have hri' : IntervalIntegrable r volume c d :=
    hri.mono_set (uIcc_subset_uIcc (mem_uIcc.2 (Or.inl ⟨hac, hcd.trans hdb⟩))
      (mem_uIcc.2 (Or.inl ⟨hac.trans hcd, hdb⟩)))
  have h' : ∀ᵐ t, t ∈ Icc c d → q t ≤ r t := by
    filter_upwards [hqr, (Set.countable_singleton c).ae_notMem volume,
      (Set.countable_singleton d).ae_notMem volume] with t h hc hd
    intro ht
    exact h ⟨lt_of_le_of_ne ht.1 (fun e => hc e.symm), lt_of_le_of_ne ht.2 (fun e => hd e)⟩
  calc ∫ t in c..d, q t ≤ ∫ t in c..d, r t :=
        integral_mono_ae_restrict hcd hqi hri' ((ae_restrict_iff' measurableSet_Icc).2 h')
    _ ≤ ∫ t in a..b, r t :=
        integral_mono_interval hac hcd hdb
          ((ae_restrict_iff' measurableSet_Ioc).2
            (Eventually.of_forall fun t ht => hr0 t (Ioc_subset_Icc_self ht))) hri

/-- **Interface.** An integrated identity `Q(ηJ) = ∫_a^b R η η1` with a nonnegative density
that dominates `q` wherever `η = 1` and `η1 = 0` yields `RiccatiBound`. -/
theorem riccatiBound_of_density {P : ℝ → V →L[ℝ] V} {J J1 : ℝ → V} {q : ℝ → ℝ}
    (hq : ContinuousOn q (Ioi 1)) (R : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ)
    (hQ : ∀ a b η η1, IsCutoff a b η η1 →
      indexForm P (fun t => η t • J t) (fun t => η1 t • J t + η t • J1 t) a b
        = ∫ t in a..b, R η η1 t)
    (hRi : ∀ a b η η1, IsCutoff a b η η1 → IntervalIntegrable (R η η1) volume a b)
    (hR0 : ∀ a b η η1, IsCutoff a b η η1 → ∀ t ∈ Icc a b, 0 ≤ R η η1 t)
    (hRq : ∀ a b η η1, IsCutoff a b η η1 → ∀ t, η t = 1 → η1 t = 0 → q t ≤ R η η1 t) :
    RiccatiBound P J J1 q := by
  intro a b η η1 hη c d hac hcd hdb h1
  rw [hQ a b η η1 hη]
  refine integral_le_of_ae_le hac hcd hdb (hR0 a b η η1 hη) ?_ ?_ (hRi a b η η1 hη)
  · filter_upwards [hη.ae_deriv_eq_zero h1] with t ht htcd
    exact hRq a b η η1 hη t (h1 t (Ioo_subset_Icc_self htcd)) (ht htcd)
  · exact (hq.mono (fun t ht => lt_of_lt_of_le hη.one_lt (hac.trans ht.1))).intervalIntegrable_of_Icc
      hcd

/-! ### Part (3): decay of `J'` and logarithmic growth of `J` -/

/-- Comparison: if `‖g'‖ ≤ B'` on `[a, b]` then `‖g b - g a‖ ≤ B b - B a`. -/
lemma norm_sub_le_of_deriv_bound {g g' : ℝ → V} {B B' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s) (hB : ∀ s ∈ Icc a b, HasDerivAt B (B' s) s)
    (hbd : ∀ s ∈ Icc a b, ‖g' s‖ ≤ B' s) : ‖g b - g a‖ ≤ B b - B a := by
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun s => g s - g a) (f' := g') (B := fun s => B s - B a) (B' := B')
    (fun s hs => (hg s hs).continuousAt.continuousWithinAt.sub continuousWithinAt_const)
    (fun s hs => ((hg s (Ico_subset_Icc_self hs)).sub_const (g a)).hasDerivWithinAt)
    (by simp)
    (fun s hs => (hB s hs).continuousAt.continuousWithinAt.sub continuousWithinAt_const)
    (fun s hs => ((hB s (Ico_subset_Icc_self hs)).sub_const (B a)).hasDerivWithinAt)
    (fun s hs => hbd s (Ico_subset_Icc_self hs))
  exact key ⟨hab, le_rfl⟩

/-- **Part (3a).** `J' → 0` and `J'' = o(t⁻²)` give `J' = o(1/t)`. Here `J1 = J'`, `A = J''`. -/
theorem littleO_deriv_of_secondDeriv {J1 A : ℝ → V} {t1 : ℝ}
    (hJ1 : ∀ t, t1 ≤ t → HasDerivAt J1 (A t) t)
    (hlim : Tendsto J1 atTop (𝓝 0))
    (hA : Tendsto (fun t => t ^ 2 * ‖A t‖) atTop (𝓝 0)) :
    Tendsto (fun t => t * ‖J1 t‖) atTop (𝓝 0) := by
  have key : ∀ δ > 0, ∃ T, 0 < T ∧ ∀ t, T ≤ t → t * ‖J1 t‖ ≤ δ := by
    intro δ hδ
    obtain ⟨T0, hT0⟩ := eventually_atTop.1 (hA.eventually (ge_mem_nhds hδ))
    obtain ⟨T, hTdef⟩ : ∃ T, T = max (max T0 t1) 1 := ⟨_, rfl⟩
    have hT1 : 1 ≤ T := hTdef ▸ le_max_right _ _
    have hTT0 : T0 ≤ T := hTdef ▸ (le_max_left _ _).trans' (le_max_left _ _)
    have hTt1 : t1 ≤ T := hTdef ▸ (le_max_left _ _).trans' (le_max_right _ _)
    refine ⟨T, by linarith, fun t ht => ?_⟩
    have htpos : 0 < t := by linarith
    have hS : ∀ S, t ≤ S → ‖J1 S - J1 t‖ ≤ δ * t⁻¹ := by
      intro S hS
      have hb := norm_sub_le_of_deriv_bound (g := J1) (g' := A) (B := fun s => -δ * s⁻¹)
        (B' := fun s => -δ * -(s ^ 2)⁻¹) hS
        (fun s hs => hJ1 s (by linarith [hs.1]))
        (fun s hs => (hasDerivAt_inv (by linarith [hs.1] : s ≠ 0)).const_mul (-δ))
        (fun s hs => by
          have hs0 : 0 < s := by linarith [hs.1]
          have h1 := hT0 s (by linarith [hs.1])
          rw [neg_mul_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          linarith)
      have hS0 : 0 ≤ δ * S⁻¹ := mul_nonneg hδ.le (inv_nonneg.2 (by linarith))
      linarith
    have hl : Tendsto (fun S => ‖J1 S - J1 t‖) atTop (𝓝 ‖0 - J1 t‖) :=
      (hlim.sub tendsto_const_nhds).norm
    have hle := le_of_tendsto hl (eventually_atTop.2 ⟨t, hS⟩)
    rw [zero_sub, norm_neg] at hle
    calc t * ‖J1 t‖ ≤ t * (δ * t⁻¹) := mul_le_mul_of_nonneg_left hle htpos.le
      _ = δ := by field_simp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT, hTb⟩ := key (ε / 2) (by positivity)
  refine ⟨T, fun t ht => ?_⟩
  have h0 : 0 ≤ t * ‖J1 t‖ := mul_nonneg (by linarith) (norm_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith [hTb t ht]

/-- **Part (3b).** `J' = o(1/t)` gives `J = O(1 + log t)`. -/
theorem log_bound_of_littleO_deriv {J J1 : ℝ → V} {t1 : ℝ}
    (hJ : ∀ t, t1 ≤ t → HasDerivAt J (J1 t) t)
    (h : Tendsto (fun t => t * ‖J1 t‖) atTop (𝓝 0)) :
    ∃ C T, ∀ t, T ≤ t → ‖J t‖ ≤ C * (1 + Real.log t) := by
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 (h.eventually (ge_mem_nhds one_pos))
  obtain ⟨T, hTdef⟩ : ∃ T, T = max (max T0 t1) 1 := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := hTdef ▸ le_max_right _ _
  have hTT0 : T0 ≤ T := hTdef ▸ (le_max_left _ _).trans' (le_max_left _ _)
  have hTt1 : t1 ≤ T := hTdef ▸ (le_max_left _ _).trans' (le_max_right _ _)
  refine ⟨max ‖J T‖ 1, T, fun t ht => ?_⟩
  have hbd := norm_sub_le_of_deriv_bound (g := J) (g' := J1) (B := Real.log)
    (B' := fun s => s⁻¹) ht
    (fun s hs => hJ s (by linarith [hs.1]))
    (fun s hs => Real.hasDerivAt_log (by linarith [hs.1]))
    (fun s hs => by
      have hs0 : 0 < s := by linarith [hs.1]
      have h1 := hT0 s (by linarith [hs.1])
      rw [← one_div, le_div_iff₀ hs0]
      linarith [mul_comm s ‖J1 s‖])
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hlogt : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have htri : ‖J t‖ - ‖J T‖ ≤ ‖J t - J T‖ := norm_sub_norm_le _ _
  have hC1 : 1 ≤ max ‖J T‖ 1 := le_max_right _ _
  have hC2 : ‖J T‖ ≤ max ‖J T‖ 1 := le_max_left _ _
  nlinarith [mul_nonneg (sub_nonneg.2 hC1) hlogt]

/-- **Part (3).** `J' → 0` and `J'' = o(t⁻²)` imply `J' = o(1/t)` and `J = O(1 + log t)`. -/
theorem littleO_deriv_and_log_bound {J J1 A : ℝ → V} {t1 : ℝ}
    (hJ : ∀ t, t1 ≤ t → HasDerivAt J (J1 t) t)
    (hJ1 : ∀ t, t1 ≤ t → HasDerivAt J1 (A t) t)
    (hlim : Tendsto J1 atTop (𝓝 0))
    (hA : Tendsto (fun t => t ^ 2 * ‖A t‖) atTop (𝓝 0)) :
    Tendsto (fun t => t * ‖J1 t‖) atTop (𝓝 0) ∧
      ∃ C T, ∀ t, T ≤ t → ‖J t‖ ≤ C * (1 + Real.log t) :=
  have h := littleO_deriv_of_secondDeriv hJ1 hlim hA
  ⟨h, log_bound_of_littleO_deriv hJ h⟩

end CutoffKernel
end CollinearScattering
