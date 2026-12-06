import CollinearScattering.DensityStatement
import CollinearScattering.LagrangeEjection
import CollinearScattering.Force
import CollinearScattering.FarOffset

/-!
# Bridge from Theorem 1.1 of Maderna and Venturelli to hyperbolic ejections

(T1) `MVTheorem11` transcribes, into the Mathlib of this project, the statement
`theorem_1_1` of the AnnalsChallenge dataset (ImperialCollegeLondon/AnnalsChallenge, file
`AnnalsChallenge/AnnalsOfMathematics/2020-192-2-ViscositySolutions.lean`, v1.0.0, Apache 2.0,
author David Ledvinka), which formalizes Theorem 1.1 of Maderna and Venturelli, Annals of
Mathematics 192 (2020). It is a hypothesis in this file and is proved in `MVFromLeanEval.lean` as `MVBridge.mvTheorem11`.

Differences between the transcription and the original text, and why:

* `Eᴺ`: the original writes `EuclideanSpace E (Fin N)`, the `L²` product of `N` copies of `E`,
  which in the newer Mathlib is a structure with a field `ofLp`. Here `Eᴺ` is
  `PiLp 2 (fun _ : Fin N => E)`, the same `L²` product in our Mathlib, where `WithLp` is a type
  synonym, so coordinates are written `x i` directly (the original's coercion does the same).
* `weightedGrad`: the original defines it by `ofLp i := (m i)⁻¹ • (∇ f x) i`. Here it is
  `(WithLp.equiv 2 _).symm (fun i => (m i)⁻¹ • (gradient f x) i)`, the element of `PiLp` with
  those coordinates. `∇` is Mathlib's notation for `gradient`, written out by name.
* The notations `‖x‖_[m]` and `∇_[m]` are not declared; `weightedNorm m` and `weightedGrad m`
  are written instead (they are what the notations unfold to).
* `IsNBodySolution` is declared with `: Prop` explicitly (the original uses it as a conjunct,
  so it is a `Prop` there too).
* `theorem_1_1` becomes `def MVTheorem11 : Prop`, with every variable quantified inside the
  `Prop`, in the original order (`E` and its three instances, `N`, then `hE`, `m`, `hm`, `x₀`,
  `a`, `a_nc`, `a_norm`, `h`, `h_pos`), and with `E : Type` instead of `E : Type*`, so that it is
  a `Prop` of a fixed universe. This only weakens the hypothesis (it is the universe-0 instance).
* Everything else (`r`, `weightedNorm`, `U` with the binder `∑ i < j`, `WithoutCollisions`, the
  three fields of `IsNBodySolution`, `Real.sqrt`, `Module.finrank`, `iteratedDeriv`, `=o[atTop]`
  and the conclusion) is written as in the original.

The rest of the file reduces `MVTheorem11` to hyperbolic ejections in the form of `IsEjection`:

* (T2) `specialize`: three unit masses in the plane, `x₀ = 0`, `h = (Σ ‖b i‖²) / 2` and
  `a = b / √(Σ ‖b i‖²)`, so that `√(2h) • a = b`.
* (T3) `hasGradientAt_U`, `newton_of_isNBodySolution`: for unit masses `∇U` is the Newtonian
  acceleration `accel 1 1` (the signs agree: `U` is the positive force function, the force is
  `+∇U`, and `accel` is attractive), so the equation of `IsNBodySolution` is Newton's equation.
* (T4) `outgoing_of_linear_growth`: positions `t • b + o(t)` with `b` pairwise distinct give
  velocities converging to `b`.
* (T5) `collision_of_isNBodySolution`: `x 0 = 0` and continuity give total collision at `0⁺`.
* (T6) `ejection_of_MV`: every field of `IsEjection 1 1 q p L b` except `shape`, with zero total
  momentum and centre of mass at the origin for positive time.
-/

open Filter Topology Set Real Asymptotics

namespace CollinearScattering.MVBridge

/-! ## (T1) Transcription of the AnnalsChallenge statement -/

section Transcription

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {N : ℕ}

local notation "ℝᴺ" => Fin N → ℝ
local notation "Eᴺ" => PiLp 2 (fun _ : Fin N => E)

def r (x : Eᴺ) (i j : Fin N) : ℝ := dist (x i) (x j)

noncomputable def weightedNorm (m : ℝᴺ) (x : Eᴺ) : ℝ := sqrt (∑ i, m i * ‖x i‖ ^ 2)

noncomputable def weightedGrad (m : ℝᴺ) (f : Eᴺ → ℝ) (x : Eᴺ) : Eᴺ :=
  (WithLp.equiv 2 (∀ _ : Fin N, E)).symm (fun i => (m i)⁻¹ • (gradient f x) i)

noncomputable def U (m : ℝᴺ) (x : Eᴺ) : ℝ := ∑ j, ∑ i < j, m i * m j * (r x i j)⁻¹

def WithoutCollisions (x : Eᴺ) : Prop := ∀ i j, i ≠ j → r x i j ≠ 0

structure IsNBodySolution (m : ℝᴺ) (x : ℝ → Eᴺ) : Prop where
  contDiff : ContDiffOn ℝ 2 x (Ioi 0)
  continuousAt_zero : ContinuousAt x 0
  eq : ∀ t > 0, iteratedDeriv 2 x t = weightedGrad m (U m) (x t)

end Transcription

/-- Theorem 1.1 of Maderna and Venturelli, as transcribed. -/
def MVTheorem11 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (N : ℕ),
    2 ≤ Module.finrank ℝ E → ∀ (m : Fin N → ℝ), (∀ i, 0 < m i) →
    ∀ (x₀ a : PiLp 2 (fun _ : Fin N => E)), WithoutCollisions a → weightedNorm m a = 1 →
    ∀ (h : ℝ), h > 0 →
    ∃ x : ℝ → PiLp 2 (fun _ : Fin N => E), ∃ o : ℝ → PiLp 2 (fun _ : Fin N => E),
      (o =o[atTop] fun t ↦ t) ∧ x 0 = x₀ ∧
      IsNBodySolution m x ∧ (∀ t > 0, WithoutCollisions (x t)) ∧
        ∀ t ≥ 0, x t = (sqrt (2 * h) * t) • a + o t

/-! ## (T3) The gradient of `U` for unit masses is the Newtonian acceleration -/

section Gradient

local notation "F3" => PiLp 2 (fun _ : Fin 3 => Pt)

/-- Shortcut: instance search for this goes through a long path and times out. -/
local instance : ContinuousSMul ℝ F3 := IsBoundedSMul.continuousSMul

lemma pair_hasFDerivAt {N : ℕ} (x : PiLp 2 (fun _ : Fin N => Pt)) (i j : Fin N) (h : x i ≠ x j) :
    ∃ L : PiLp 2 (fun _ : Fin N => Pt) →L[ℝ] ℝ, HasFDerivAt (fun y => (r y i j)⁻¹) L x ∧
      ∀ v, L v = -((‖x i - x j‖ ^ 3)⁻¹ * (inner ℝ (x i - x j) (v i - v j) : ℝ)) := by
  have hℓ : HasFDerivAt (fun y : PiLp 2 (fun _ : Fin N => Pt) => y i - y j)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => Pt) i - PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => Pt) j)
      x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => Pt) i).hasFDerivAt.sub
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => Pt) j).hasFDerivAt
  have hd : x i - x j ≠ 0 := sub_ne_zero.2 h
  have hn : 0 < ‖x i - x j‖ := norm_pos_iff.2 hd
  have hne : ‖x i - x j‖ ^ 2 ≠ 0 := by positivity
  have hsqrt := hℓ.norm_sq.sqrt hne
  have hs : √(‖x i - x j‖ ^ 2) = ‖x i - x j‖ := Real.sqrt_sq hn.le
  have hinv := (hasDerivAt_inv (by rw [hs]; exact hn.ne')).comp_hasFDerivAt x hsqrt
  have e : (fun y : PiLp 2 (fun _ : Fin N => Pt) => (r y i j)⁻¹)
      = (fun y : ℝ => y⁻¹) ∘ (fun y : PiLp 2 (fun _ : Fin N => Pt) => √(‖y i - y j‖ ^ 2)) := by
    funext y
    simp only [Function.comp, r, dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨_, e ▸ hinv, fun v => ?_⟩
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.sub_apply, PiLp.proj_apply, smul_eq_mul, nsmul_eq_mul, hs]
  field_simp
  ring

lemma U_three (y : F3) : U (fun _ => (1:ℝ)) y = (r y 0 1)⁻¹ + (r y 0 2)⁻¹ + (r y 1 2)⁻¹ := by
  simp only [U, Fin.sum_univ_three, one_mul]
  have h0 : Finset.Iio (0 : Fin 3) = ∅ := by decide
  have h1 : Finset.Iio (1 : Fin 3) = {0} := by decide
  have h2 : Finset.Iio (2 : Fin 3) = {0, 1} := by decide
  rw [h0, h1, h2]
  simp [add_assoc]

/-- The Newtonian acceleration (unit masses, `G = 1`) as a vector of the `L²` product. -/
noncomputable def accelVec (y : F3) : F3 :=
  (WithLp.equiv 2 (∀ _ : Fin 3, Pt)).symm
    (fun k => accel 1 (fun _ => 1) (WithLp.equiv 2 (∀ _ : Fin 3, Pt) y) k)

theorem hasGradientAt_U (y : F3) (hy : ∀ i j, i ≠ j → y i ≠ y j) :
    HasGradientAt (U (fun _ => (1:ℝ))) (accelVec y) y := by
  obtain ⟨L01, h01, e01⟩ := pair_hasFDerivAt y 0 1 (hy 0 1 (by decide))
  obtain ⟨L02, h02, e02⟩ := pair_hasFDerivAt y 0 2 (hy 0 2 (by decide))
  obtain ⟨L12, h12, e12⟩ := pair_hasFDerivAt y 1 2 (hy 1 2 (by decide))
  have hU : U (fun _ => (1:ℝ)) = fun z : F3 => (r z 0 1)⁻¹ + (r z 0 2)⁻¹ + (r z 1 2)⁻¹ :=
    funext U_three
  rw [hasGradientAt_iff_hasFDerivAt, hU]
  refine ((h01.add h02).add h12).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  simp only [ContinuousLinearMap.add_apply, e01, e02, e12, Fin.sum_univ_three,
    accelVec, WithLp.equiv_symm_apply, PiLp.toLp_apply, WithLp.equiv_apply, accel, one_smul,
    Fin.isValue]
  simp only [Fin.sum_univ_three, Fin.isValue, if_true, if_false, one_div,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, zero_add, add_zero]
  rw [norm_sub_rev (y 1) (y 0), norm_sub_rev (y 2) (y 0), norm_sub_rev (y 2) (y 1)]
  simp only [inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left]
  ring

theorem weightedGrad_U (y : F3) (hy : ∀ i j, i ≠ j → y i ≠ y j) :
    weightedGrad (fun _ => (1:ℝ)) (U (fun _ => (1:ℝ))) y = accelVec y := by
  unfold weightedGrad
  rw [(hasGradientAt_U y hy).gradient]
  simp only [inv_one, one_smul]
  rfl

/-- **(T3)** The equation of `IsNBodySolution` for three unit masses in the plane, on
collision-free configurations, is Newton's equation in the form of `IsEjection`. -/
theorem newton_of_isNBodySolution {x : ℝ → F3} (hx : IsNBodySolution (fun _ => (1:ℝ)) x)
    (hnc : ∀ t > 0, WithoutCollisions (x t)) :
    (∀ t > 0, ∀ i, HasDerivAt (fun s => x s i) (deriv x t i) t) ∧
    (∀ t > 0, ∀ i, HasDerivAt (fun s => deriv x s i)
      (accel 1 (fun _ => 1) (WithLp.equiv 2 (∀ _ : Fin 3, Pt) (x t)) i) t) := by
  have hd1 : ∀ t > 0, HasDerivAt (𝕜 := ℝ) x (deriv x t) t := fun t ht =>
    ((hx.contDiff.differentiableOn two_ne_zero).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  have h2 : ContDiffOn ℝ (1 + 1) x (Ioi 0) := by
    rw [one_add_one_eq_two]; exact hx.contDiff
  have hdd : DifferentiableOn ℝ (deriv x) (Ioi 0) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).1 h2).2.2.differentiableOn one_ne_zero
  have hd2 : ∀ t > 0, HasDerivAt (𝕜 := ℝ) (deriv x) (deriv (deriv x) t) t := fun t ht =>
    (hdd.differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  have hit : iteratedDeriv 2 x = deriv (deriv x) := by
    rw [iteratedDeriv_eq_iterate]; rfl
  refine ⟨fun t ht i => ?_, fun t ht i => ?_⟩
  · exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => Pt) i).hasFDerivAt.comp_hasDerivAt t (hd1 t ht)
  · have hy : ∀ i j, i ≠ j → x t i ≠ x t j := fun i j hij he =>
      hnc t ht i j hij (by simp only [r]; rw [he, dist_self])
    have heq : deriv (deriv x) t = accelVec (x t) := by
      rw [← weightedGrad_U (x t) hy, ← hx.eq t ht, hit]
    have := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => Pt) i).hasFDerivAt.comp_hasDerivAt t (hd2 t ht)
    rw [heq] at this
    exact this

/-- **(T5)** A solution starting at the origin tends to total collision at `0⁺`. -/
theorem collision_of_isNBodySolution {x : ℝ → F3} (hx : IsNBodySolution (fun _ => (1:ℝ)) x)
    (h0 : x 0 = 0) (i : Fin 3) : Tendsto (fun t => x t i) (𝓝[>] 0) (𝓝 0) := by
  have h := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => Pt) i).continuous.tendsto (x 0)).comp
    hx.continuousAt_zero
  rw [h0, map_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

end Gradient

/-! ## (T2) Specialization to three unit masses in the plane -/

/-- **(T2)** From `MVTheorem11`: for pairwise distinct `b`, a solution of `IsNBodySolution` for
three unit masses in the plane, starting at the origin, collision-free for positive time, with
`x t i = t • b i + o(t)`. -/
theorem specialize (hMV : MVTheorem11) (b : Fin 3 → Pt) (hdist : ∀ i j, i ≠ j → b i ≠ b j) :
    ∃ x : ℝ → PiLp 2 (fun _ : Fin 3 => Pt), IsNBodySolution (fun _ => (1:ℝ)) x ∧ x 0 = 0 ∧
      (∀ t > 0, WithoutCollisions (x t)) ∧
      ∀ i, (fun t => x t i - t • b i) =o[atTop] (fun t => t) := by
  set S := ∑ i, ‖b i‖ ^ 2 with hSdef
  have hS : 0 < S := by
    have h01 : b 0 ≠ 0 ∨ b 1 ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hdist 0 1 (by decide) (hc.1.trans hc.2.symm)
    have q0 := sq_nonneg ‖b 0‖
    have q1 := sq_nonneg ‖b 1‖
    have q2 := sq_nonneg ‖b 2‖
    have hS3 : S = ‖b 0‖ ^ 2 + ‖b 1‖ ^ 2 + ‖b 2‖ ^ 2 := by rw [hSdef, Fin.sum_univ_three]
    rcases h01 with h | h
    · have := pow_pos (norm_pos_iff.2 h) 2
      linarith only [this, q1, q2, hS3]
    · have := pow_pos (norm_pos_iff.2 h) 2
      linarith only [this, q0, q2, hS3]
  set c := √S with hcdef
  have hc : 0 < c := Real.sqrt_pos.2 hS
  have hc2 : c ^ 2 = S := Real.sq_sqrt hS.le
  let a : PiLp 2 (fun _ : Fin 3 => Pt) := (WithLp.equiv 2 (∀ _ : Fin 3, Pt)).symm (fun i => c⁻¹ • b i)
  have ha_nc : WithoutCollisions a := by
    intro i j hij
    show dist (c⁻¹ • b i) (c⁻¹ • b j) ≠ 0
    rw [dist_ne_zero]
    exact (smul_right_injective Pt (inv_ne_zero hc.ne')).ne (hdist i j hij)
  have ha_norm : weightedNorm (fun _ => (1:ℝ)) a = 1 := by
    show √(∑ i, 1 * ‖c⁻¹ • b i‖ ^ 2) = 1
    simp_rw [one_mul, norm_smul, mul_pow]
    rw [← Finset.mul_sum, ← hSdef, norm_inv, Real.norm_of_nonneg hc.le, inv_pow, hc2,
      inv_mul_cancel₀ hS.ne', Real.sqrt_one]
  obtain ⟨x, o, ho, hx0, hsol, hnc, hxeq⟩ := hMV Pt 3 (by rw [finrank_euclideanSpace_fin])
    (fun _ => 1) (fun _ => one_pos) 0 a ha_nc ha_norm (S / 2) (by positivity)
  refine ⟨x, hsol, hx0, hnc, fun i => ?_⟩
  have hrw : ∀ t ≥ (0:ℝ), o t i = x t i - t • b i := by
    intro t ht
    rw [hxeq t ht, show 2 * (S / 2) = S by ring, ← hcdef]
    show o t i = (c * t) • (c⁻¹ • b i) + o t i - t • b i
    rw [smul_smul, show c * t * c⁻¹ = t by field_simp]
    abel
  refine (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => Pt) i).isBigO_comp o atTop).trans_isLittleO
    ho).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact hrw t ht

/-! ## (T4) Convergence of the velocities -/

section Outgoing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function whose derivative tends to `0` at `+∞` is `o(t)`. -/
lemma isLittleO_of_deriv_tendsto_zero {f f' : ℝ → E}
    (hf : ∀ t > 0, HasDerivAt f (f' t) t) (hf' : Tendsto f' atTop (𝓝 0)) :
    f =o[atTop] (fun t => t) := by
  rw [isLittleO_iff]
  intro ε hε
  have hev : ∀ᶠ s in atTop, ‖f' s‖ < ε / 2 := by
    have := hf'.norm.eventually (gt_mem_nhds (by rw [norm_zero]; positivity : ‖(0 : E)‖ < ε / 2))
    exact this
  obtain ⟨T1, hT1⟩ := eventually_atTop.1 hev
  set T := max T1 1 with hTdef
  have hT1T : T1 ≤ T := le_max_left _ _
  have hT0 : 1 ≤ T := le_max_right _ _
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (2 * ‖f T‖ / ε)] with t ht ht'
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := f') (C := ε / 2)
    (a := T) (b := t)
    (fun s hs => (hf s (by linarith [hs.1])).hasDerivWithinAt)
    (fun s hs => (hT1 s (le_trans hT1T hs.1)).le) t ⟨ht, le_rfl⟩
  have h3 : 2 * ‖f T‖ ≤ t * ε := (div_le_iff₀ hε).1 ht'
  have h4 : 0 ≤ ε * T := by positivity
  have h5 := norm_sub_norm_le (f t) (f T)
  rw [Real.norm_of_nonneg (by linarith)]
  linarith only [key, h3, h4, h5]

/-- If `t • c = o(t)` then `c = 0`. -/
lemma eq_zero_of_smul_isLittleO {c : E} (h : (fun t : ℝ => t • c) =o[atTop] (fun t => t)) :
    c = 0 := by
  by_contra hc
  have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
  obtain ⟨t, ht, ht1⟩ := ((isLittleO_iff.1 h (half_pos hpos)).and (eventually_gt_atTop 0)).exists
  rw [norm_smul, Real.norm_of_nonneg ht1.le] at ht
  have h5 : 0 < t * ‖c‖ := mul_pos ht1 hpos
  linarith only [ht, h5]

/-- A primitive of a function bounded by `C / t²` converges at `+∞` (time reversal of
`FarOffset.tendsto_of_pos_cauchy`). -/
lemma tendsto_of_deriv_le_inv_sq [CompleteSpace E] {P w : ℝ → E} {C T : ℝ} (hC : 0 ≤ C)
    (hT : 0 < T) (hP : ∀ t ≥ T, HasDerivAt P (w t) t) (hw : ∀ t ≥ T, ‖w t‖ ≤ C * (t ^ 2)⁻¹) :
    ∃ l, Tendsto P atTop (𝓝 l) := by
  set Z : ℝ → E := fun s => P (T - s) with hZ
  have hZd : ∀ s, s ≤ 0 → HasDerivAt Z ((-1 : ℝ) • w (T - s)) s := by
    intro s hs
    exact (hP (T - s) (by linarith)).scomp s ((hasDerivAt_id s).const_sub T)
  have hWb : ∀ s, s ≤ 0 → ‖(-1 : ℝ) • w (T - s)‖ ≤ C * ((T - s) ^ 2)⁻¹ := by
    intro s hs
    rw [norm_smul, norm_neg, norm_one, one_mul]
    exact hw (T - s) (by linarith)
  obtain ⟨l, hl, -⟩ := FarOffset.tendsto_of_pos_cauchy hC hT
    (fun s t hst ht => FarOffset.pos_cauchy hT hZd hWb hst ht)
  refine ⟨l, ?_⟩
  have hlin : Tendsto (fun t : ℝ => T - t) atTop atBot := by
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left atTop T tendsto_neg_atTop_atBot
  refine (hl.comp hlin).congr fun t => ?_
  simp only [Function.comp, hZ, sub_sub_cancel]

end Outgoing

/-- **(T4)** A solution for positive time whose positions are `t • b + o(t)`, with `b` pairwise
distinct, has velocities converging to `b`. -/
theorem outgoing_of_linear_growth {n : ℕ} {G : ℝ} {m : Fin n → ℝ} (hG : 0 ≤ G)
    (hm : ∀ j, 0 ≤ m j) {q p : ℝ → Fin n → Pt} {b : Fin n → Pt}
    (hv : ∀ t > 0, ∀ i, HasDerivAt (fun s => q s i) (p t i) t)
    (hn : ∀ t > 0, ∀ i, HasDerivAt (fun s => p s i) (accel G m (q t) i) t)
    (hasym : ∀ i, (fun t => q t i - t • b i) =o[atTop] (fun t => t))
    (hdist : ∀ i j, i ≠ j → b i ≠ b j) :
    ∀ i, Tendsto (fun t => p t i) atTop (𝓝 (b i)) := by
  obtain ⟨g, hg, hgb⟩ : ∃ g > 0, ∀ i j, i ≠ j → g ≤ ‖b j - b i‖ := by
    rcases isEmpty_or_nonempty (Fin n) with hE | hE
    · exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
    · obtain ⟨x0, hx0⟩ := Finite.exists_min
        (fun ij : Fin n × Fin n => if ij.1 = ij.2 then (1:ℝ) else ‖b ij.2 - b ij.1‖)
      refine ⟨if x0.1 = x0.2 then (1:ℝ) else ‖b x0.2 - b x0.1‖, ?_, fun i j hij => ?_⟩
      · split_ifs with h
        · exact one_pos
        · exact norm_pos_iff.2 (sub_ne_zero.2 (hdist _ _ (Ne.symm h)))
      · have := hx0 (i, j)
        simp only [if_neg hij] at this
        exact this
  have hsmall : ∀ᶠ t in atTop, ∀ i, ‖q t i - t • b i‖ ≤ g / 4 * ‖t‖ :=
    eventually_all.2 fun i => isLittleO_iff.1 (hasym i) (by positivity : (0:ℝ) < g / 4)
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 hsmall
  set T := max T0 1 with hTdef
  have hTT0 : T0 ≤ T := le_max_left _ _
  have hT1 : 1 ≤ T := le_max_right _ _
  have hTpos : 0 < T := by linarith
  have hsep : ∀ t ≥ T, ∀ i j, j ≠ i → g / 2 * t ≤ ‖q t j - q t i‖ := by
    intro t ht i j hji
    have ht0 : 0 < t := by linarith
    have hs := hT0 t (le_trans hTT0 ht)
    have hi := hs i
    have hj := hs j
    rw [Real.norm_of_nonneg ht0.le] at hi hj
    have e : t • (b j - b i) = (q t j - q t i) - ((q t j - t • b j) - (q t i - t • b i)) := by
      rw [smul_sub]; abel
    have h1 : ‖t • (b j - b i)‖ ≤ ‖q t j - q t i‖ + (‖q t j - t • b j‖ + ‖q t i - t • b i‖) := by
      rw [e]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    rw [norm_smul, Real.norm_of_nonneg ht0.le] at h1
    have h2 : t * g ≤ t * ‖b j - b i‖ := mul_le_mul_of_nonneg_left (hgb i j hji.symm) ht0.le
    linarith only [h1, h2, hi, hj]
  set C := G * (∑ j, m j) * 4 / g ^ 2 with hCdef
  have hC : 0 ≤ C :=
    div_nonneg (mul_nonneg (mul_nonneg hG (Finset.sum_nonneg fun j _ => hm j)) (by norm_num))
      (sq_nonneg g)
  have hacc : ∀ t ≥ T, ∀ i, ‖accel G m (q t) i‖ ≤ C * (t ^ 2)⁻¹ := by
    intro t ht i
    have ht0 : 0 < t := by linarith
    refine (norm_accel_le hG hm (by positivity : 0 < g / 2 * t)
      (fun j hj => hsep t ht i j hj)).trans (le_of_eq ?_)
    rw [hCdef]
    field_simp
    ring
  intro i
  obtain ⟨w, hw⟩ := tendsto_of_deriv_le_inv_sq hC hTpos
    (fun t ht => hn t (by linarith) i) (fun t ht => hacc t ht i)
  have hf : (fun t => q t i - t • w) =o[atTop] (fun t => t) := by
    refine isLittleO_of_deriv_tendsto_zero (f' := fun t => p t i - w) (fun t ht => ?_) ?_
    · refine ((hv t ht i).fun_sub ((hasDerivAt_id' t).smul_const w)).congr_deriv ?_
      simp
    · simpa using hw.sub_const w
  have hbw : b i - w = 0 := eq_zero_of_smul_isLittleO ((hf.sub (hasym i)).congr_left
    (fun t => by rw [smul_sub]; abel))
  rw [← sub_eq_zero.1 hbw] at hw
  exact hw

/-! ## (T6) Package -/

/-- All fields of `IsEjection` except `shape`. -/
structure IsEjectionNoShape (G : ℝ) (m : Fin 3 → ℝ) (q p : ℝ → Fin 3 → Pt) (b : Fin 3 → Pt) :
    Prop where
  collisionFree : ∀ t > 0, ∀ i j, i ≠ j → q t i ≠ q t j
  velocity : ∀ t > 0, ∀ i, HasDerivAt (fun s => q s i) (p t i) t
  newton : ∀ t > 0, ∀ i, HasDerivAt (fun s => p s i) (accel G m (q t) i) t
  collision : ∀ i, Tendsto (fun t => q t i) (𝓝[>] 0) (𝓝 0)
  outgoing : ∀ i, Tendsto (fun t => p t i) atTop (𝓝 (b i))

theorem IsEjectionNoShape.isEjection {G : ℝ} {m : Fin 3 → ℝ} {q p : ℝ → Fin 3 → Pt}
    {L b : Fin 3 → Pt} (h : IsEjectionNoShape G m q p b)
    (hshape : ∀ i, Tendsto (fun t => (configSize (q t))⁻¹ • q t i) (𝓝[>] 0) (𝓝 (L i))) :
    IsEjection G m q p L b :=
  ⟨h.collisionFree, h.velocity, h.newton, h.collision, hshape, h.outgoing⟩

/-- **(T6)** From `MVTheorem11`: for every `b` with `Σ b = 0` and pairwise distinct entries there
is a motion with all fields of `IsEjection 1 1 q p L b` except `shape`, with zero total momentum
and centre of mass at the origin for positive time. -/
theorem ejection_of_MV (hMV : MVTheorem11) (b : Fin 3 → Pt) (hb : ∑ i, b i = 0)
    (hdist : ∀ i j, i ≠ j → b i ≠ b j) :
    ∃ q p : ℝ → Fin 3 → Pt, IsEjectionNoShape 1 (fun _ => 1) q p b ∧
      (∀ t > 0, ∑ i, p t i = 0) ∧ (∀ t > 0, ∑ i, q t i = 0) := by
  obtain ⟨x, hsol, hx0, hnc, hasym⟩ := specialize hMV b hdist
  obtain ⟨hv, hn⟩ := newton_of_isNBodySolution hsol hnc
  set q : ℝ → Fin 3 → Pt := fun t => WithLp.equiv 2 (∀ _ : Fin 3, Pt) (x t) with hq
  set p : ℝ → Fin 3 → Pt := fun t => WithLp.equiv 2 (∀ _ : Fin 3, Pt) (deriv x t) with hp
  have hv' : ∀ t > 0, ∀ i, HasDerivAt (fun s => q s i) (p t i) t := hv
  have hn' : ∀ t > 0, ∀ i, HasDerivAt (fun s => p s i) (accel 1 (fun _ => 1) (q t) i) t := hn
  have hasym' : ∀ i, (fun t => q t i - t • b i) =o[atTop] (fun t => t) := hasym
  have hout := outgoing_of_linear_growth zero_le_one (fun _ => zero_le_one) hv' hn' hasym' hdist
  have hcoll : ∀ i, Tendsto (fun t => q t i) (𝓝[>] 0) (𝓝 0) :=
    collision_of_isNBodySolution hsol hx0
  have hcf : ∀ t > 0, ∀ i j, i ≠ j → q t i ≠ q t j := by
    intro t ht i j hij he
    exact hnc t ht i j hij (by show dist (x t i) (x t j) = 0; rw [show x t i = x t j from he,
      dist_self])
  have hmom : ∀ t > 0, ∑ i, p t i = 0 := by
    intro t ht
    have hPd : ∀ s, 0 < s → HasDerivAt (fun u => ∑ i, p u i) 0 s := by
      intro s hs
      have h1 := HasDerivAt.sum (u := Finset.univ) (A := fun i u => p u i)
        (A' := fun i => accel 1 (fun _ => 1) (q s) i) (fun i _ => hn' s hs i)
      rwa [LagrangeEjection.sum_accel_unit] at h1
    have h1 : Tendsto (fun u => ∑ i, p u i) atTop (𝓝 (∑ i, b i)) :=
      tendsto_finsetSum _ fun i _ => hout i
    have h2 : Tendsto (fun u => ∑ i, p u i) atTop (𝓝 (∑ i, p t i)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      exact LagrangeEjection.eq_of_hasDerivAt_zero_pos hPd ht hu
    rw [tendsto_nhds_unique h2 h1, hb]
  have hcm : ∀ t > 0, ∑ i, q t i = 0 := by
    intro t ht
    have hQd : ∀ s, 0 < s → HasDerivAt (fun u => ∑ i, q u i) 0 s := by
      intro s hs
      have h1 := HasDerivAt.sum (u := Finset.univ) (A := fun i u => q u i)
        (A' := fun i => p s i) (fun i _ => hv' s hs i)
      rwa [hmom s hs] at h1
    have h1 : Tendsto (fun u => ∑ i, q u i) (𝓝[>] 0) (𝓝 (∑ _i : Fin 3, (0 : Pt))) :=
      tendsto_finsetSum _ fun i _ => hcoll i
    rw [Finset.sum_const_zero] at h1
    have h2 : Tendsto (fun u => ∑ i, q u i) (𝓝[>] 0) (𝓝 (∑ i, q t i)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact LagrangeEjection.eq_of_hasDerivAt_zero_pos hQd ht hu
    exact tendsto_nhds_unique h2 h1
  exact ⟨q, p, ⟨hcf, hv', hn', hcoll, hout⟩, hmom, hcm⟩

end CollinearScattering.MVBridge
