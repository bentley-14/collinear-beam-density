import CollinearScattering.FlowTaylor
import CollinearScattering.BranchInteger

/-!
# Continuity of the regularized flow in the parameter (`hyc`, `hdc`)

`RotationContinuityChain.rotation_continuousOn_family` takes `hdc` (the durations of the pieces
are continuous in `σ`) and `BranchInteger.BranchFamily` has the field `hyc` (the regularized
solutions are jointly continuous in `(σ, s)`). Both express the continuous dependence of the
regularized flow on its initial value. This file proves them.

## Results

* `contDiffAt_fieldLC`, `contDiffOn_fieldLC`, `isOpen_ULC`: `fieldLC` is `C¹` on the open set
  `ULC = {L+ ≠ 0, L- ≠ 0}` (its only denominators are `|L±|³` and `|L±|`; it does not divide by
  `ξ` or `E1`).
* `continuousOn_solution_family`: for any `C¹` field on an open set `U` of a proper normed space,
  a family of solutions on `[0, T]` inside `U` with initial value continuous in `σ` is jointly
  continuous in `(σ, s)` (from `FlowTaylor.norm_sub_le_of_near`, Gronwall in a compact tube).
* `continuousOn_LCFlow`, `continuousOn_duration`: the same for `LCFlow` segments, and the
  physical duration `∫_0^T θ(y_σ s) ds` is continuous in `σ`.
* `hyc_of_flow`: the field `hyc` of `BranchFamily` in its exact form, from the fields `hLC`,
  `hLL` and two inputs `hL`, `hentry`; nodes inside a regular excursion are handled by induction
  (`ynode σ (i+1) = y σ i (T i)`).
* `piece_mod_of_flow`: `BranchFamily.piece_mod` with `hyc` proved.
* `hdc_of_flow`: `hdc` of `RotationContinuityChain` in its exact form.

## Hypotheses

* `hL`: along every regularized segment of every orbit of the interval, `L+ ≠ 0` and `L- ≠ 0`
  (the certificates' boxes avoid these zeros; for `pair23`, `L- = -2 b0 E1`
  (`CertificateChart.pair23_Lm`), so `L- ≠ 0` is the `E1 ≠ 0` of `LCFlow`). No compactness or
  uniform Lipschitz bound is needed: the tube around each base solution is built here.
* `hentry`: continuity in `σ` of the regular node at the first regular segment of each
  excursion (the Krawczyk solution map in the regular chart; same source as `hxc`).
* for `hdc_of_flow`: S-chart durations constant in `σ` (`hS`, the tick `0.25`), LC durations equal
  to `∫ thetaLC` (`hdLC`, the time change of `CertificateChart.lc_segment`), `0 ≤ T i`.
-/

open Set Filter Topology Metric Complex

namespace CollinearScattering.LCFlowContinuity

open CollinearScattering.CertificateChart

/-! ### Smoothness of the regularized field -/

lemma xi_eq (y : Fin 6 → ℝ) : xi y = (y 0 : ℂ) + (y 1 : ℂ) * I :=
  Complex.ext (by simp [xi]) (by simp [xi])

lemma om_eq (y : Fin 6 → ℝ) : om y = (y 2 : ℂ) + (y 3 : ℂ) * I :=
  Complex.ext (by simp [om]) (by simp [om])

lemma nu_eq (y : Fin 6 → ℝ) : nu y = (y 4 : ℂ) + (y 5 : ℂ) * I :=
  Complex.ext (by simp [nu]) (by simp [nu])

lemma contDiff_cplx (j k : Fin 6) :
    ContDiff ℝ 1 (fun y : Fin 6 → ℝ => (y j : ℂ) + (y k : ℂ) * I) :=
  (ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ j)).add
    ((ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ k)).mul contDiff_const)

lemma contDiff_xi : ContDiff ℝ 1 xi := by
  have : xi = fun y : Fin 6 → ℝ => (y 0 : ℂ) + (y 1 : ℂ) * I := funext xi_eq
  rw [this]; exact contDiff_cplx 0 1

lemma contDiff_om : ContDiff ℝ 1 om := by
  have : om = fun y : Fin 6 → ℝ => (y 2 : ℂ) + (y 3 : ℂ) * I := funext om_eq
  rw [this]; exact contDiff_cplx 2 3

lemma contDiff_nu : ContDiff ℝ 1 nu := by
  have : nu = fun y : Fin 6 → ℝ => (y 4 : ℂ) + (y 5 : ℂ) * I := funext nu_eq
  rw [this]; exact contDiff_cplx 4 5

lemma contDiff_re : ContDiff ℝ 1 (fun z : ℂ => z.re) := reCLM.contDiff
lemma contDiff_im : ContDiff ℝ 1 (fun z : ℂ => z.im) := imCLM.contDiff
lemma contDiff_conj : ContDiff ℝ 1 (fun z : ℂ => (starRingEnd ℂ) z) := conjCLE.contDiff
lemma contDiff_ofReal : ContDiff ℝ 1 (fun x : ℝ => (x : ℂ)) := ofRealCLM.contDiff

lemma contDiff_normSq : ContDiff ℝ 1 (fun z : ℂ => normSq z) := by
  have : (fun z : ℂ => normSq z) = fun z => z.re * z.re + z.im * z.im := funext normSq_apply
  rw [this]
  exact (contDiff_re.mul contDiff_re).add (contDiff_im.mul contDiff_im)

lemma contDiffAt_abs {f : (Fin 6 → ℝ) → ℂ} {y : Fin 6 → ℝ} (hf : ContDiffAt ℝ 1 f y)
    (h : f y ≠ 0) : ContDiffAt ℝ 1 (fun y => ‖f y‖) y := by
  have e : (fun y => ‖f y‖) = fun y => Real.sqrt (normSq (f y)) :=
    funext fun y => Complex.norm_def _
  rw [e]
  exact (contDiff_normSq.contDiffAt.comp y hf).sqrt (by simpa [normSq_eq_zero] using h)

lemma contDiffAt_vecC {u v w : (Fin 6 → ℝ) → ℂ} {y : Fin 6 → ℝ} (hu : ContDiffAt ℝ 1 u y)
    (hv : ContDiffAt ℝ 1 v y) (hw : ContDiffAt ℝ 1 w y) :
    ContDiffAt ℝ 1 (fun y => vecC (u y) (v y) (w y)) y := by
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · exact contDiff_re.contDiffAt.comp y hu
  · exact contDiff_im.contDiffAt.comp y hu
  · exact contDiff_re.contDiffAt.comp y hv
  · exact contDiff_im.contDiffAt.comp y hv
  · exact contDiff_re.contDiffAt.comp y hw
  · exact contDiff_im.contDiffAt.comp y hw

/-- **The regularized field is `C¹` wherever `L+ ≠ 0` and `L- ≠ 0`** (it has no other
denominators; `ξ = 0` and `E1 = 0` matter only for the chart map `fromLC` and the time change). -/
theorem contDiffAt_fieldLC {y : Fin 6 → ℝ} (hp : Lp y ≠ 0) (hm : Lm y ≠ 0) :
    ContDiffAt ℝ 1 fieldLC y := by
  have dxi : ContDiffAt ℝ 1 xi y := contDiff_xi.contDiffAt
  have dom : ContDiffAt ℝ 1 om y := contDiff_om.contDiffAt
  have dnu : ContDiffAt ℝ 1 nu y := contDiff_nu.contDiffAt
  have dLp : ContDiffAt ℝ 1 Lp y := contDiffAt_const.add (contDiffAt_const.mul (dxi.pow 2))
  have dLm : ContDiffAt ℝ 1 Lm y := contDiffAt_const.sub (contDiffAt_const.mul (dxi.pow 2))
  have dAp : ContDiffAt ℝ 1 (fun y => ‖Lp y‖) y := contDiffAt_abs dLp hp
  have dAm : ContDiffAt ℝ 1 (fun y => ‖Lm y‖) y := contDiffAt_abs dLm hm
  have hAp : ‖Lp y‖ ≠ 0 := by simpa using hp
  have hAm : ‖Lm y‖ ≠ 0 := by simpa using hm
  have dN : ContDiffAt ℝ 1 (fun y => ((normSq (xi y) : ℝ) : ℂ)) y :=
    contDiff_ofReal.contDiffAt.comp y (contDiff_normSq.contDiffAt.comp y dxi)
  have dnn : ContDiffAt ℝ 1 (fun y => normSq (nu y)) y := contDiff_normSq.contDiffAt.comp y dnu
  have dW : ContDiffAt ℝ 1 Wlc y :=
    (((contDiffAt_const.div dAp hAp).add (contDiffAt_const.div dAm hAm)).div_const 2).sub
      (dnn.div_const 4)
  have dWC : ContDiffAt ℝ 1 (fun y => ((Wlc y : ℝ) : ℂ)) y := contDiff_ofReal.contDiffAt.comp y dW
  have dwp : ContDiffAt ℝ 1 wp y := by
    have h3 : ((‖Lp y‖ ^ 3 : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]; exact pow_ne_zero 3 hAp
    have e : wp = fun y => Lp y * (((‖Lp y‖ ^ 3 : ℝ) : ℂ))⁻¹ :=
      funext fun y => div_eq_mul_inv _ _
    rw [e]
    exact dLp.mul ((contDiff_ofReal.contDiffAt.comp y (dAp.pow 3)).inv h3)
  have dwm : ContDiffAt ℝ 1 wm y := by
    have h3 : ((‖Lm y‖ ^ 3 : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]; exact pow_ne_zero 3 hAm
    have e : wm = fun y => Lm y * (((‖Lm y‖ ^ 3 : ℝ) : ℂ))⁻¹ :=
      funext fun y => div_eq_mul_inv _ _
    rw [e]
    exact dLm.mul ((contDiff_ofReal.contDiffAt.comp y (dAm.pow 3)).inv h3)
  have dnuim : ContDiffAt ℝ 1 (fun y => (((nu y).im : ℝ) : ℂ)) y :=
    contDiff_ofReal.contDiffAt.comp y (contDiff_im.contDiffAt.comp y dnu)
  have dnure : ContDiffAt ℝ 1 (fun y => (((nu y).re : ℝ) : ℂ)) y :=
    contDiff_ofReal.contDiffAt.comp y (contDiff_re.contDiffAt.comp y dnu)
  have dcxi : ContDiffAt ℝ 1 (fun y => (starRingEnd ℂ) (xi y)) y :=
    contDiff_conj.contDiffAt.comp y dxi
  unfold fieldLC
  apply contDiffAt_vecC
  · exact dom.sub (((contDiffAt_const.mul dN).mul dxi).mul dnu)
  · exact ((dxi.mul dWC).sub (((contDiffAt_const.mul dN).mul dnuim).mul dom)).sub
      (((contDiffAt_const.mul dN).mul dcxi).mul (dwp.sub dwm))
  · exact dN.mul ((((contDiffAt_const.mul dnu).mul dnure).sub (dnu.pow 2)).sub
      (contDiffAt_const.mul (dwp.add dwm)))

/-- The open set on which the regularized field is `C¹`. -/
def ULC : Set (Fin 6 → ℝ) := {y | Lp y ≠ 0 ∧ Lm y ≠ 0}

lemma isOpen_ULC : IsOpen ULC := by
  have hLp : Continuous Lp :=
    (contDiff_const.add (contDiff_const.mul (contDiff_xi.pow 2)) : ContDiff ℝ 1 Lp).continuous
  have hLm : Continuous Lm :=
    (contDiff_const.sub (contDiff_const.mul (contDiff_xi.pow 2)) : ContDiff ℝ 1 Lm).continuous
  exact (isOpen_ne_fun hLp continuous_const).inter (isOpen_ne_fun hLm continuous_const)

theorem contDiffOn_fieldLC : ContDiffOn ℝ 1 fieldLC ULC :=
  fun _ hy => (contDiffAt_fieldLC hy.1 hy.2).contDiffWithinAt

/-! ### Continuous dependence for a general `C¹` field -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- **Joint continuity of a family of solutions.** Let `F` be `C¹` on an open set `U` of a proper
normed space. Let `y σ` (`σ ∈ I`) solve `y' = F y` on `[0, T]` inside `U`, with initial value
`y σ 0` continuous in `σ`. Then `(σ, s) ↦ y σ s` is continuous on `I × [0, T]`.

Proof: around the base solution `y σ₀` the closed `ρ`-tube lies in `U` (compactness), `fderiv F`
is bounded there by `K`, and `FlowTaylor.norm_sub_le_of_near` keeps a solution starting within
`ρ e^{-KT}` in the tube with `‖y σ s - y σ₀ s‖ ≤ ‖y σ 0 - y σ₀ 0‖ e^{KT}`. No compactness or
Lipschitz hypothesis on the other solutions is needed. -/
theorem continuousOn_solution_family {F : E → E} {U : Set E} (hU : IsOpen U)
    (hFU : ContDiffOn ℝ 1 F U) {I : Set ℝ} {T : ℝ} {y : ℝ → ℝ → E}
    (hsol : ∀ σ ∈ I, ∀ s ∈ Icc 0 T, HasDerivAt (y σ) (F (y σ s)) s)
    (hin : ∀ σ ∈ I, ∀ s ∈ Icc 0 T, y σ s ∈ U)
    (h0 : ContinuousOn (fun σ => y σ 0) I) :
    ContinuousOn (fun p : ℝ × ℝ => y p.1 p.2) (I ×ˢ Icc 0 T) := by
  rintro ⟨σ₀, s₀⟩ ⟨hσ₀, hs₀⟩
  set y₀ := y σ₀ with hy₀
  have hKc : IsCompact (y₀ '' Icc 0 T) := isCompact_Icc.image_of_continuousOn
    fun s hs => (hsol σ₀ hσ₀ s hs).continuousAt.continuousWithinAt
  have hKU : y₀ '' Icc 0 T ⊆ U := by
    rintro _ ⟨s, hs, rfl⟩; exact hin σ₀ hσ₀ s hs
  obtain ⟨ρ, hρ, hρU⟩ := hKc.exists_cthickening_subset_open hU hKU
  have hCc : IsCompact (cthickening ρ (y₀ '' Icc 0 T)) := hKc.cthickening
  have hfd : ContinuousOn (fderiv ℝ F) U := hFU.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨C, hC⟩ := hCc.exists_bound_of_continuousOn (hfd.mono hρU)
  set K := max C 0 with hKdef
  have hK : 0 ≤ K := le_max_right _ _
  have hball : ∀ t ∈ Icc 0 T, closedBall (y₀ t) ρ ⊆ cthickening ρ (y₀ '' Icc 0 T) :=
    fun t ht => closedBall_subset_cthickening (mem_image_of_mem _ ht) ρ
  have hF : ∀ t ∈ Icc 0 T, ∀ ξ ∈ closedBall (y₀ t) ρ, DifferentiableAt ℝ F ξ :=
    fun t ht ξ hξ => (hFU.contDiffAt (hU.mem_nhds (hρU (hball t ht hξ)))).differentiableAt one_ne_zero
  have hFK : ∀ t ∈ Icc 0 T, ∀ ξ ∈ closedBall (y₀ t) ρ, ‖fderiv ℝ F ξ‖ ≤ K :=
    fun t ht ξ hξ => (hC _ (hball t ht hξ)).trans (le_max_left _ _)
  set A := Real.exp (K * T) with hA
  have hApos : 0 < A := Real.exp_pos _
  have hbd : ∀ σ ∈ I, ‖y σ 0 - y₀ 0‖ * A < ρ →
      ∀ t ∈ Icc 0 T, ‖y σ t - y₀ t‖ ≤ ‖y σ 0 - y₀ 0‖ * A := by
    intro σ hσ hn t ht
    have h := FlowTaylor.norm_sub_le_of_near hK hF hFK (hsol σ₀ hσ₀) (hsol σ hσ)
      (by rw [sub_zero]; exact hn) t ht
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left ht.2 hK
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hc0 : ContinuousAt y₀ s₀ := (hsol σ₀ hσ₀ s₀ hs₀).continuousAt
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp hc0 (ε / 2) (half_pos hε)
  have hη : 0 < min ρ (ε / 2) / A := div_pos (lt_min hρ (half_pos hε)) hApos
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousWithinAt_iff.mp (h0 σ₀ hσ₀) _ hη
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  rintro ⟨σ, s⟩ ⟨hσ, hs⟩ hd
  rw [Prod.dist_eq] at hd
  have hσd : dist σ σ₀ < δ₂ := (le_max_left _ _).trans_lt (hd.trans_le (min_le_right _ _))
  have hsd : dist s s₀ < δ₁ := (le_max_right _ _).trans_lt (hd.trans_le (min_le_left _ _))
  have hn := h2 hσ hσd
  rw [dist_eq_norm] at hn
  have hnA : ‖y σ 0 - y₀ 0‖ * A < min ρ (ε / 2) := (lt_div_iff₀ hApos).mp hn
  have hb := hbd σ hσ (hnA.trans_le (min_le_left _ _)) s hs
  show dist (y σ s) (y₀ s₀) < ε
  calc dist (y σ s) (y₀ s₀) ≤ dist (y σ s) (y₀ s) + dist (y₀ s) (y₀ s₀) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        refine add_lt_add_of_le_of_lt ?_ (h1 hsd)
        rw [dist_eq_norm]
        exact hb.trans (hnA.le.trans (min_le_right _ _))
    _ = ε := by ring

end General

/-! ### The regularized flow -/

open CollinearScattering.BranchInteger

/-- **One Levi-Civita segment, jointly continuous in `(σ, s)`.** A family of regularized flows
(`LCFlow`) on `[0, T]` whose values avoid `L± = 0` and whose initial value is continuous in `σ`. -/
theorem continuousOn_LCFlow {c : PairMatrix} {I : Set ℝ} {T : ℝ} {y : ℝ → ℝ → Fin 6 → ℝ}
    {J : ℝ → Set ℝ} (hfl : ∀ σ ∈ I, LCFlow c (y σ) (J σ) T)
    (hL : ∀ σ ∈ I, ∀ s ∈ Icc 0 T, Lp (y σ s) ≠ 0 ∧ Lm (y σ s) ≠ 0)
    (h0 : ContinuousOn (fun σ => y σ 0) I) :
    ContinuousOn (fun p : ℝ × ℝ => y p.1 p.2) (I ×ˢ Icc 0 T) :=
  continuousOn_solution_family isOpen_ULC contDiffOn_fieldLC
    (fun σ hσ s hs => (hfl σ hσ).sol s ((hfl σ hσ).sub hs)) hL h0

/-- **The duration of one Levi-Civita segment is continuous in `σ`**: the physical time
`∫_0^T θ(y_σ s) ds` of a family as in `continuousOn_LCFlow`. -/
theorem continuousOn_duration {c : PairMatrix} {I : Set ℝ} {T : ℝ} {y : ℝ → ℝ → Fin 6 → ℝ}
    {J : ℝ → Set ℝ} (hfl : ∀ σ ∈ I, LCFlow c (y σ) (J σ) T)
    (hL : ∀ σ ∈ I, ∀ s ∈ Icc 0 T, Lp (y σ s) ≠ 0 ∧ Lm (y σ s) ≠ 0)
    (h0 : ContinuousOn (fun σ => y σ 0) I) :
    ContinuousOn (fun σ => ∫ s in (0 : ℝ)..T, thetaLC (y σ s)) I := by
  rcases I.eq_empty_or_nonempty with hI | ⟨σ₀, hσ₀⟩
  · rw [hI]; exact continuousOn_empty _
  exact continuousOn_integral_param (hfl σ₀ hσ₀).nonneg
    (continuous_thetaLC.comp_continuousOn (continuousOn_LCFlow hfl hL h0))

/-- **`hyc` of `BranchInteger.BranchFamily`, in its exact form.** `hLC` and `hLL` are the fields
of `BranchFamily` of the same names (any `code`, `lean`). The other hypotheses:
* `hL`: the regularized solutions avoid `L+ = 0` and `L- = 0` (the only denominators of
  `fieldLC`; on `pair23`, `L- = -2 b0 E1`, so `E1 ≠ 0` already gives `L- ≠ 0`);
* `hentry`: at the first regular segment of each excursion (the previous segment is red, or
  `i = 0`), the regular node `ynode σ i` is continuous in `σ` (the Krawczyk solution map in the
  regular chart, the source of `hxc`). The nodes inside an excursion are continuous by induction:
  `ynode σ (i + 1) = y σ i (T i)` (`hLL`) is the end of the previous, jointly continuous, flow. -/
theorem hyc_of_flow {I : Set ℝ} {N : ℕ} {lc : ℕ → Bool} {pr : ℕ → PairMatrix} {T : ℕ → ℝ}
    {ynode : ℝ → ℕ → Fin 6 → ℝ} {y : ℝ → ℕ → ℝ → Fin 6 → ℝ} {J : ℝ → ℕ → Set ℝ}
    {code lean : ℝ → ℕ → ℝ}
    (hLC : ∀ σ ∈ I, ∀ i < N, lc i = true → LCFlow (pr i) (y σ i) (J σ i) (T i) ∧
      y σ i 0 = ynode σ i ∧ lean σ i = ∫ s in (0 : ℝ)..T i, leanIntegrand (pr i) (y σ i s))
    (hLL : ∀ σ ∈ I, ∀ i < N, lc i = true → lc (i + 1) = true →
      y σ i (T i) = ynode σ (i + 1) ∧ pr (i + 1) = pr i ∧
      code σ i = ∫ s in (0 : ℝ)..T i, codeIntegrand (y σ i s))
    (hL : ∀ σ ∈ I, ∀ i < N, lc i = true → ∀ s ∈ Icc 0 (T i),
      Lp (y σ i s) ≠ 0 ∧ Lm (y σ i s) ≠ 0)
    (hentry : ∀ i < N, lc i = true → (∀ j, i = j + 1 → lc j = false) →
      ContinuousOn (fun σ => ynode σ i) I) :
    ∀ i < N, lc i = true → ContinuousOn (fun p : ℝ × ℝ => y p.1 i p.2) (I ×ˢ Icc 0 (T i)) := by
  intro i
  induction i with
  | zero =>
    intro hi h1
    refine continuousOn_LCFlow (fun σ hσ => (hLC σ hσ 0 hi h1).1) (fun σ hσ => hL σ hσ 0 hi h1)
      ((hentry 0 hi h1 fun j hj => absurd hj (Nat.succ_ne_zero j).symm).congr
        fun σ hσ => (hLC σ hσ 0 hi h1).2.1)
  | succ j ih =>
    intro hi h1
    have hnode : ContinuousOn (fun σ => ynode σ (j + 1)) I := by
      cases hj : lc j
      · exact hentry (j + 1) hi h1 fun k hk => by
          obtain rfl : j = k := Nat.succ.inj hk
          exact hj
      · have hprev := ih (by omega) hj
        have hend : ContinuousOn (fun σ => y σ j (T j)) I :=
          hprev.comp (continuousOn_id.prodMk continuousOn_const)
            fun σ hσ => ⟨hσ, right_mem_Icc.mpr (hLC σ hσ j (by omega) hj).1.nonneg⟩
        exact hend.congr fun σ hσ => (hLL σ hσ j (by omega) hj h1).1.symm
    exact continuousOn_LCFlow (fun σ hσ => (hLC σ hσ (j + 1) hi h1).1)
      (fun σ hσ => hL σ hσ (j + 1) hi h1)
      (hnode.congr fun σ hσ => (hLC σ hσ (j + 1) hi h1).2.1)

/-- **`hdc` of `RotationContinuityChain`, in its exact form.** On S-chart pieces the duration is
constant in `σ` (`hS`, `d σ i = 0.25`); on Levi-Civita pieces it is the physical time
`∫_0^{T i} θ(y σ i s) ds` of the regularized segment (`hdLC`, `CertificateChart.lc_segment`), and
the segments are jointly continuous (`hyc`, supplied by `hyc_of_flow`). -/
theorem hdc_of_flow {I : Set ℝ} {N : ℕ} {lc : ℕ → Bool} {T : ℕ → ℝ} {d : ℝ → ℕ → ℝ}
    {y : ℝ → ℕ → ℝ → Fin 6 → ℝ}
    (hS : ∀ i < N, lc i = false → ∃ c : ℝ, ∀ σ ∈ I, d σ i = c)
    (hT : ∀ i < N, lc i = true → 0 ≤ T i)
    (hdLC : ∀ i < N, lc i = true → ∀ σ ∈ I, d σ i = ∫ s in (0 : ℝ)..T i, thetaLC (y σ i s))
    (hyc : ∀ i < N, lc i = true →
      ContinuousOn (fun p : ℝ × ℝ => y p.1 i p.2) (I ×ˢ Icc 0 (T i))) :
    ∀ i < N, ContinuousOn (fun σ => d σ i) I := by
  intro i hi
  cases h1 : lc i
  · obtain ⟨c, hc⟩ := hS i hi h1
    exact continuousOn_const.congr fun σ hσ => hc σ hσ
  · exact (continuousOn_integral_param (hT i hi h1)
      (continuous_thetaLC.comp_continuousOn (hyc i hi h1))).congr fun σ hσ => hdLC i hi h1 σ hσ

/-- **`BranchFamily.piece_mod` with `hyc` proved**: all fields of `BranchFamily` except `hyc`,
plus `hL` and `hentry` of `hyc_of_flow`, give one integer for the piece. -/
theorem piece_mod_of_flow (I : Set ℝ) (hI : IsPreconnected I) (hIne : I.Nonempty) (N : ℕ)
    (lc : ℕ → Bool) (h0 : lc 0 = false) (hN : lc N = false) (pr : ℕ → PairMatrix)
    (hpr : ∀ j, PairInvolution (pr j)) (g : ℕ → ℂ) (kb : ℕ → ℤ) (T : ℕ → ℝ)
    (x : ℝ → ℕ → Fin 6 → ℝ) (ynode : ℝ → ℕ → Fin 6 → ℝ) (y : ℝ → ℕ → ℝ → Fin 6 → ℝ)
    (J : ℝ → ℕ → Set ℝ) (code lean : ℝ → ℕ → ℝ)
    (hRR : ∀ σ ∈ I, ∀ i < N, lc i = false → lc (i + 1) = false → code σ i = lean σ i)
    (hRL : ∀ σ ∈ I, ∀ i < N, lc i = false → lc (i + 1) = true →
      x σ (i + 1) = fromLC (pr (i + 1)) (ynode σ (i + 1)) ∧
      E1 (pr (i + 1)) (ynode σ (i + 1)) ≠ 0 ∧
      0 < (D2 (pr (i + 1)) (x σ (i + 1)) * (starRingEnd ℂ) (g i)).re ∧
      code σ i = lean σ i + codeArg (g i) (kb i) (D2 (pr (i + 1)) (x σ (i + 1))))
    (hLC : ∀ σ ∈ I, ∀ i < N, lc i = true → LCFlow (pr i) (y σ i) (J σ i) (T i) ∧
      y σ i 0 = ynode σ i ∧ lean σ i = ∫ s in (0 : ℝ)..T i, leanIntegrand (pr i) (y σ i s))
    (hLL : ∀ σ ∈ I, ∀ i < N, lc i = true → lc (i + 1) = true →
      y σ i (T i) = ynode σ (i + 1) ∧ pr (i + 1) = pr i ∧
      code σ i = ∫ s in (0 : ℝ)..T i, codeIntegrand (y σ i s))
    (hLR : ∀ σ ∈ I, ∀ i < N, lc i = true → lc (i + 1) = false →
      0 < (E1 (pr i) (y σ i (T i)) * (starRingEnd ℂ) (g i)).re ∧
      code σ i = (∫ s in (0 : ℝ)..T i, codeIntegrand (y σ i s))
        + codeArg (g i) (kb i) (E1 (pr i) (y σ i (T i))))
    (hxc : ∀ i < N, lc i = false → lc (i + 1) = true → ContinuousOn (fun σ => x σ (i + 1)) I)
    (hL : ∀ σ ∈ I, ∀ i < N, lc i = true → ∀ s ∈ Icc 0 (T i),
      Lp (y σ i s) ≠ 0 ∧ Lm (y σ i s) ≠ 0)
    (hentry : ∀ i < N, lc i = true → (∀ j, i = j + 1 → lc j = false) →
      ContinuousOn (fun σ => ynode σ i) I) :
    ∃ n : ℤ, ∀ σ ∈ I, ∑ i ∈ Finset.range N, code σ i
      = ∑ i ∈ Finset.range N, lean σ i + n * (2 * Real.pi) :=
  BranchFamily.piece_mod
    { I := I, hI := hI, hIne := hIne, N := N, lc := lc, h0 := h0, hN := hN, pr := pr,
      hpr := hpr, g := g, kb := kb, T := T, x := x, ynode := ynode, y := y, J := J,
      code := code, lean := lean, hRR := hRR, hRL := hRL, hLC := hLC, hLL := hLL, hLR := hLR,
      hxc := hxc, hyc := hyc_of_flow hLC hLL hL hentry }

end CollinearScattering.LCFlowContinuity
