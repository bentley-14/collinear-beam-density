import CollinearScattering.ChainSelection

/-!
# A global continuous transversal pair for a rank one family

For a family `Λ θ : ℝ^ι → ℝ²` of rank one maps, continuous in `θ` on `[θ₀, θ₁]`, there are
continuous `e θ` (unit) and `φ θ` (norm `≤ 1`) with `|φ θ (Λ θ (e θ))| ≥ cφ > 0` on the whole
window (fields `e`, `φ`, `he`, `hφ`, `e_cont`, `φ_cont`, `cφ`, `rank_lower` of
`ChainFamily.WindowFamily`).

The construction is explicit instead of a gluing of local choices. With `p_j + i q_j` the
columns `Λ θ (single j 1)` as complex numbers, the sum of squares
`ζ θ = Σ_j (p_j + i q_j)²` is continuous and, for rank one, nonzero; it is the square of the
direction of the range times a positive number. A continuous phase `β` of `ζ`
(`ChainSelection.exists_phase_lift`) gives the direction `(cos (β/2), sin (β/2))`, continuous,
with no sign ambiguity. With `φ θ v = cos (β/2) v₀ + sin (β/2) v₁` and `a_j = φ θ (Λ θ (single j 1))`
the vector `ẽ = (a_j)_j` has `φ (Λ ẽ) = Σ a_j² = ‖ẽ‖²`, and `2 Σ a_j² ≥ ‖ζ‖`. Normalizing,
`φ (Λ e) = (Σ a_j²)^{1/2} ≥ (min ‖ζ‖ / 2)^{1/2}`.

* `rank_one_of_finrank_ker`: `finrank (ker Λ) = 2` on `ℝ³` gives the rank one form used here.
  This is the clause of `ConnectingData.RankStatement`
  `LinearIndependent ℝ ![w₁, w₂] → finrank ℝ (ker Λ) = 2` applied to the two decaying variations
  of `Transversal` (their linear independence is the extra input).
* `exists_continuous_selection`: the main statement.
-/

open Set Filter Topology Metric Module

namespace CollinearScattering.ChainSelection2

open CollinearScattering.ChainSelection

noncomputable section

local notation "R2" => EuclideanSpace ℝ (Fin 2)

lemma apply_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Type*} [AddCommGroup U]
    [Module ℝ U] (M : EuclideanSpace ℝ ι →ₗ[ℝ] U) (κ : EuclideanSpace ℝ ι) :
    M κ = ∑ j, κ j • M (EuclideanSpace.single j 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr κ]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

lemma norm_R2 (v : R2) : ‖v‖ = √(v 0 ^ 2 + v 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]

/-- The rotated coordinate functional `v ↦ c v₀ + s v₁`. -/
def rotFun (c s : ℝ) : R2 →L[ℝ] ℝ :=
  c • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + s • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)

lemma rotFun_apply (c s : ℝ) (v : R2) : rotFun c s v = c * v 0 + s * v 1 := rfl

lemma norm_rotFun_le {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : ‖rotFun c s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [rotFun_apply, one_mul, norm_R2, Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  have e : (c * v 0 + s * v 1) ^ 2 + (s * v 0 - c * v 1) ^ 2 =
      (c ^ 2 + s ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
  rw [h, one_mul] at e
  nlinarith [sq_nonneg (s * v 0 - c * v 1)]

/-- **Rank one from the kernel dimension.** A linear map `ℝ³ → ℝ²` with a kernel of dimension
`2` has a one dimensional range: all values are multiples of one `u`, and it is not zero. -/
theorem rank_one_of_finrank_ker {M : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] R2}
    (h : finrank ℝ (LinearMap.ker M) = 2) :
    ∃ u : R2, (∀ κ, ∃ r : ℝ, M κ = r • u) ∧ ∃ κ, M κ ≠ 0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker M
  rw [h, finrank_euclideanSpace_fin] at h1
  have h2 : finrank ℝ (LinearMap.range M) = 1 := by omega
  obtain ⟨v, hv, hall⟩ := finrank_eq_one_iff'.mp h2
  refine ⟨v, fun κ => ?_, ?_⟩
  · obtain ⟨r, hr⟩ := hall ⟨M κ, LinearMap.mem_range_self M κ⟩
    exact ⟨r, by
      have := congrArg Subtype.val hr
      simpa using this.symm⟩
  · obtain ⟨κ, hκ⟩ := LinearMap.mem_range.mp v.2
    refine ⟨κ, ?_⟩
    rw [hκ]
    exact fun h0 => hv (Subtype.ext h0)

/-- **A global continuous transversal pair.** For a rank one family `Λ θ`, continuous in `θ` on
`[θ₀, θ₁]`: continuous `e`, unit, and `φ`, of norm `≤ 1`, with a uniform lower bound
`cφ ≤ |φ θ (Λ θ (e θ))|` on the whole window. -/
theorem exists_continuous_selection {ι : Type*} [Fintype ι] [DecidableEq ι] {θ₀ θ₁ : ℝ}
    (hθ : θ₀ ≤ θ₁) {Λ : ℝ → EuclideanSpace ℝ ι →ₗ[ℝ] R2}
    (hc : ∀ κ, ContinuousOn (fun θ => Λ θ κ) (Icc θ₀ θ₁))
    (hrank : ∀ θ ∈ Icc θ₀ θ₁, ∃ u : R2, (∀ κ, ∃ r : ℝ, Λ θ κ = r • u) ∧ ∃ κ, Λ θ κ ≠ 0) :
    ∃ (e : ℝ → EuclideanSpace ℝ ι) (φ : ℝ → R2 →L[ℝ] ℝ) (cφ : ℝ),
      (∀ θ ∈ Icc θ₀ θ₁, ‖e θ‖ = 1) ∧ (∀ θ ∈ Icc θ₀ θ₁, ‖φ θ‖ ≤ 1) ∧
      ContinuousOn e (Icc θ₀ θ₁) ∧ (∀ w, ContinuousOn (fun θ => φ θ w) (Icc θ₀ θ₁)) ∧
      0 < cφ ∧ ∀ θ ∈ Icc θ₀ θ₁, cφ ≤ |φ θ (Λ θ (e θ))| := by
  -- the columns
  obtain ⟨P, hPd⟩ : ∃ P : ι → ℝ → ℝ, P = fun j θ => Λ θ (EuclideanSpace.single j 1) 0 :=
    ⟨_, rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q : ι → ℝ → ℝ, Q = fun j θ => Λ θ (EuclideanSpace.single j 1) 1 :=
    ⟨_, rfl⟩
  have hP : ∀ j, ContinuousOn (P j) (Icc θ₀ θ₁) := fun j => by
    rw [hPd]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn (hc _)
  have hQ : ∀ j, ContinuousOn (Q j) (Icc θ₀ θ₁) := fun j => by
    rw [hQd]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn (hc _)
  -- the sum of squares `ζ = X + i Y`
  obtain ⟨X, hXd⟩ : ∃ X : ℝ → ℝ, X = fun θ => ∑ j, (P j θ ^ 2 - Q j θ ^ 2) := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y : ℝ → ℝ, Y = fun θ => ∑ j, 2 * P j θ * Q j θ := ⟨_, rfl⟩
  have hX : ContinuousOn X (Icc θ₀ θ₁) := by
    rw [hXd]
    exact continuousOn_finsetSum _ fun j _ => ((hP j).pow 2).sub ((hQ j).pow 2)
  have hY : ContinuousOn Y (Icc θ₀ θ₁) := by
    rw [hYd]
    exact continuousOn_finsetSum _ fun j _ => (continuousOn_const.mul (hP j)).mul (hQ j)
  obtain ⟨z, hzd⟩ : ∃ z : ℝ → ℂ, z = fun θ => (X θ : ℂ) + (Y θ : ℂ) * Complex.I := ⟨_, rfl⟩
  have hz : ContinuousOn z (Icc θ₀ θ₁) := by
    rw [hzd]
    exact (Complex.continuous_ofReal.comp_continuousOn hX).add
      ((Complex.continuous_ofReal.comp_continuousOn hY).mul continuousOn_const)
  -- rank one: `ζ ≠ 0`
  have hz0 : ∀ θ ∈ Icc θ₀ θ₁, z θ ≠ 0 := by
    intro θ hθI hz0
    obtain ⟨u, hu, κ, hκ⟩ := hrank θ hθI
    choose r hr using fun j : ι => hu (EuclideanSpace.single j 1)
    have hPj : ∀ j, P j θ = r j * u 0 := fun j => by
      rw [hPd]; simp only; rw [hr j]; rfl
    have hQj : ∀ j, Q j θ = r j * u 1 := fun j => by
      rw [hQd]; simp only; rw [hr j]; rfl
    have hX0 : X θ = 0 := by
      have := congrArg Complex.re hz0
      simpa [hzd] using this
    have hY0 : Y θ = 0 := by
      have := congrArg Complex.im hz0
      simpa [hzd] using this
    obtain ⟨Rs, hRs⟩ : ∃ Rs, Rs = ∑ j, r j ^ 2 := ⟨_, rfl⟩
    have eX : X θ = Rs * (u 0 ^ 2 - u 1 ^ 2) := by
      rw [hXd, hRs, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hPj, hQj]; ring
    have eY : Y θ = Rs * (2 * u 0 * u 1) := by
      rw [hYd, hRs, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hPj, hQj]; ring
    have eT : ∑ j, (P j θ ^ 2 + Q j θ ^ 2) = Rs * (u 0 ^ 2 + u 1 ^ 2) := by
      rw [hRs, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hPj, hQj]; ring
    have hT2 : (∑ j, (P j θ ^ 2 + Q j θ ^ 2)) ^ 2 = 0 := by
      have : (Rs * (u 0 ^ 2 + u 1 ^ 2)) ^ 2 =
          (Rs * (u 0 ^ 2 - u 1 ^ 2)) ^ 2 + (Rs * (2 * u 0 * u 1)) ^ 2 := by ring
      rw [eT, this, ← eX, ← eY, hX0, hY0]; ring
    have hT0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hT2
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp hT0
    have hcol : ∀ j, Λ θ (EuclideanSpace.single j 1) = 0 := by
      intro j
      have h := hall j (Finset.mem_univ j)
      have hp : P j θ = 0 := by nlinarith [sq_nonneg (P j θ), sq_nonneg (Q j θ)]
      have hq : Q j θ = 0 := by nlinarith [sq_nonneg (P j θ), sq_nonneg (Q j θ)]
      ext i
      fin_cases i
      · rw [hPd] at hp; simpa using hp
      · rw [hQd] at hq; simpa using hq
    apply hκ
    rw [apply_eq_sum, Finset.sum_eq_zero]
    intro j _
    rw [hcol j, smul_zero]
  -- the phase
  obtain ⟨β, hβc, hβ⟩ := exists_phase_lift hθ hz hz0
  have hXY : ∀ θ ∈ Icc θ₀ θ₁, X θ = ‖z θ‖ * Real.cos (β θ) ∧ Y θ = ‖z θ‖ * Real.sin (β θ) := by
    intro θ hθI
    have h := hβ θ hθI
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h1
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h2
    rw [hzd] at h1 h2
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im] at h1 h2
    constructor
    · rw [hzd]; linarith
    · rw [hzd]; linarith
  -- the selection
  obtain ⟨c, hcd⟩ : ∃ c : ℝ → ℝ, c = fun θ => Real.cos (β θ / 2) := ⟨_, rfl⟩
  obtain ⟨s, hsd⟩ : ∃ s : ℝ → ℝ, s = fun θ => Real.sin (β θ / 2) := ⟨_, rfl⟩
  have hcs : ∀ θ, c θ ^ 2 + s θ ^ 2 = 1 := fun θ => by
    rw [hcd, hsd]; exact Real.cos_sq_add_sin_sq _
  have hcC : ContinuousOn c (Icc θ₀ θ₁) := by
    rw [hcd]; exact Real.continuous_cos.comp_continuousOn (hβc.div_const 2)
  have hsC : ContinuousOn s (Icc θ₀ θ₁) := by
    rw [hsd]; exact Real.continuous_sin.comp_continuousOn (hβc.div_const 2)
  obtain ⟨a, had⟩ : ∃ a : ι → ℝ → ℝ, a = fun j θ => c θ * P j θ + s θ * Q j θ := ⟨_, rfl⟩
  have ha : ∀ j, ContinuousOn (a j) (Icc θ₀ θ₁) := fun j => by
    rw [had]; exact (hcC.mul (hP j)).add (hsC.mul (hQ j))
  obtain ⟨S, hSd⟩ : ∃ S : ℝ → ℝ, S = fun θ => ∑ j, a j θ ^ 2 := ⟨_, rfl⟩
  have hSC : ContinuousOn S (Icc θ₀ θ₁) := by
    rw [hSd]; exact continuousOn_finsetSum _ fun j _ => (ha j).pow 2
  -- `‖ζ‖ ≤ 2 S`
  have hS2 : ∀ θ ∈ Icc θ₀ θ₁, ‖z θ‖ ≤ 2 * S θ := by
    intro θ hθI
    have e2 : 2 * (β θ / 2) = β θ := by ring
    have hC : Real.cos (β θ) = 2 * c θ ^ 2 - 1 := by
      rw [hcd]; simp only
      rw [← e2, Real.cos_two_mul, e2]
    have hSn : Real.sin (β θ) = 2 * s θ * c θ := by
      rw [hcd, hsd]; simp only
      rw [← e2, Real.sin_two_mul, e2]
    have key : 2 * S θ = ∑ j, (P j θ ^ 2 + Q j θ ^ 2) + Real.cos (β θ) * X θ +
        Real.sin (β θ) * Y θ := by
      rw [hSd, hXd, hYd, hC, hSn]
      simp only
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [had]
      simp only
      linear_combination (2 * Q j θ ^ 2) * hcs θ
    have hnorm : Real.cos (β θ) * X θ + Real.sin (β θ) * Y θ = ‖z θ‖ := by
      obtain ⟨h1, h2⟩ := hXY θ hθI
      rw [h1, h2]
      have := Real.cos_sq_add_sin_sq (β θ)
      linear_combination ‖z θ‖ * this
    have hnn : 0 ≤ ∑ j, (P j θ ^ 2 + Q j θ ^ 2) :=
      Finset.sum_nonneg fun j _ => by positivity
    linarith
  have hSpos : ∀ θ ∈ Icc θ₀ θ₁, 0 < S θ := fun θ hθI => by
    have := norm_pos_iff.mpr (hz0 θ hθI)
    linarith [hS2 θ hθI]
  -- the vectors
  obtain ⟨eT, heTd⟩ : ∃ eT : ℝ → EuclideanSpace ℝ ι,
      eT = fun θ => WithLp.toLp 2 (fun j => a j θ) := ⟨_, rfl⟩
  have heTc : ContinuousOn eT (Icc θ₀ θ₁) := by
    rw [heTd]
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun j => ha j)
  have hφΛ : ∀ θ, rotFun (c θ) (s θ) (Λ θ (eT θ)) = S θ := by
    intro θ
    rw [apply_eq_sum, map_sum, hSd]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, rotFun_apply, heTd, had]
    simp only
    rw [hPd, hQd]
    ring
  have hnormT : ∀ θ, ‖eT θ‖ = √(S θ) := by
    intro θ
    rw [EuclideanSpace.norm_eq, hSd, heTd]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Real.norm_eq_abs, sq_abs]
  -- the minimum of `‖ζ‖`
  obtain ⟨θm, hθm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hθ) hz.norm
  have hm : 0 < ‖z θm‖ := norm_pos_iff.mpr (hz0 θm hθm)
  refine ⟨fun θ => (√(S θ))⁻¹ • eT θ, fun θ => rotFun (c θ) (s θ), √(‖z θm‖ / 2),
    fun θ hθI => ?_, fun θ _ => norm_rotFun_le (hcs θ), ?_, fun w => ?_, by positivity,
    fun θ hθI => ?_⟩
  · have hq := Real.sqrt_pos.mpr (hSpos θ hθI)
    rw [norm_smul, norm_inv, hnormT, Real.norm_eq_abs, abs_of_pos hq, inv_mul_cancel₀ hq.ne']
  · exact ((Real.continuous_sqrt.comp_continuousOn hSC).inv₀ fun θ hθI =>
      (Real.sqrt_pos.mpr (hSpos θ hθI)).ne').smul heTc
  · have : (fun θ => rotFun (c θ) (s θ) w) = fun θ => c θ * w 0 + s θ * w 1 := rfl
    rw [this]
    exact (hcC.mul continuousOn_const).add (hsC.mul continuousOn_const)
  · have hq := Real.sqrt_pos.mpr (hSpos θ hθI)
    have hv : rotFun (c θ) (s θ) (Λ θ ((√(S θ))⁻¹ • eT θ)) = √(S θ) := by
      rw [map_smul, ContinuousLinearMap.map_smul, hφΛ, smul_eq_mul]
      have := Real.mul_self_sqrt (hSpos θ hθI).le
      field_simp
      linarith
    rw [hv, abs_of_pos hq]
    apply Real.sqrt_le_sqrt
    have h1 : ‖z θm‖ ≤ ‖z θ‖ := hmin hθI
    linarith [hS2 θ hθI]

end

end CollinearScattering.ChainSelection2
