import CollinearScattering.FlowTaylor

/-!
# The flow is `C¹` in the initial condition

For a field `F` that is `C²` on an open set `U` of a finite-dimensional space, the time-`r`
flow map, defined on the open set of initial values (at time `l`) whose solution stays in `U`
on `[l, r]`, is strictly differentiable at every such point, its derivative is the transit
map of the variational equation along the solution, and the derivative is continuous: the
flow map is `C¹` there. No general ODE differentiability theorem is used; everything comes from
the two-point Taylor bound `FlowTaylor.flow_taylor`, which is uniform in the pair of initial
values near the base point.

* `IsSolIn`, `Good`, `fsol`, `flow`, `dflow`: solutions in `U`, good initial values, the chosen
  solution, the flow map and its derivative (the transit map of the variational equation).
* `fsol_eqOn`: the chosen solution is any solution in `U` with the same initial value.
* `isOpen_good`, `hasStrictFDerivAt_flow`, `norm_dflow_sub_le`, `continuousOn_dflow`,
  `contDiffOn_flow`.
* `exists_variation_dflow`, `dflow_eq_of_variation`: the derivative solves the variational
  equation, and is determined by it.
* `norm_sub_le_of_approx`: an approximation by `B` with error `(c + κ ‖y - x‖) ‖y - x‖` near
  `x` gives `‖f' x - B‖ ≤ c`.

The reduced system (`Reduced.fieldVec` on the regular states):
`reduced_good`, `reduced_flow_eq`, `reduced_dflow_eq` (the derivative at a solution is
`FlowTaylor.transit`), `reduced_hasStrictFDerivAt`, `reduced_contDiffOn`.
-/

open Set Filter Topology Metric Asymptotics

namespace CollinearScattering.FlowDeriv

open FlowTaylor

section Approx

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- If `f` has derivative `A` at `x` and `B` approximates the increments of `f` near `x` with
error at most `(c + κ ‖y - x‖) ‖y - x‖`, then `‖A - B‖ ≤ c`. -/
theorem norm_sub_le_of_approx {f : E → E'} {A B : E →L[ℝ] E'} {x : E} {c κ η : ℝ}
    (hc : 0 ≤ c) (hη : 0 < η) (hf : HasFDerivAt f A x)
    (hB : ∀ y ∈ ball x η, ‖f y - f x - B (y - x)‖ ≤ (c + κ * ‖y - x‖) * ‖y - x‖) :
    ‖A - B‖ ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf).def (half_pos hε)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp h1
  have hr0 : 0 < min δ (min η (ε / 2 / (|κ| + 1))) := lt_min hδ (lt_min hη (by positivity))
  refine ContinuousLinearMap.opNorm_le_of_ball hr0 (by positivity) fun h hh => ?_
  rw [mem_ball_zero_iff] at hh
  have hA : ‖f (x + h) - f x - A h‖ ≤ ε / 2 * ‖h‖ :=
    @hδ' h (by rw [dist_zero_right]; exact hh.trans_le (min_le_left _ _))
  have hy : x + h ∈ ball x η := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hh.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hB' := hB _ hy
  rw [add_sub_cancel_left] at hB'
  have h3 : ‖h‖ ≤ ε / 2 / (|κ| + 1) := hh.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h4 : |κ| * ‖h‖ ≤ ε / 2 := by
    calc |κ| * ‖h‖ ≤ (|κ| + 1) * ‖h‖ := by nlinarith [norm_nonneg h]
      _ ≤ (|κ| + 1) * (ε / 2 / (|κ| + 1)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ε / 2 := by field_simp
  have hκ : κ * ‖h‖ ≤ ε / 2 := by nlinarith [le_abs_self κ, norm_nonneg h]
  calc ‖(A - B) h‖ = ‖(f (x + h) - f x - B h) - (f (x + h) - f x - A h)‖ := by
        rw [ContinuousLinearMap.sub_apply]; congr 1; abel
    _ ≤ ‖f (x + h) - f x - B h‖ + ‖f (x + h) - f x - A h‖ := norm_sub_le _ _
    _ ≤ (c + κ * ‖h‖) * ‖h‖ + ε / 2 * ‖h‖ := add_le_add hB' hA
    _ ≤ (c + ε) * ‖h‖ := by nlinarith [norm_nonneg h]

end Approx

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A solution of `y' = F y` on `[l, r]` that stays in `U`. -/
def IsSolIn (F : E → E) (U : Set E) (l r : ℝ) (y : ℝ → E) : Prop :=
  (∀ t ∈ Icc l r, HasDerivAt y (F (y t)) t) ∧ ∀ t ∈ Icc l r, y t ∈ U

/-- The initial values at time `l` that start a solution on `[l, r]` staying in `U`. -/
def Good (F : E → E) (U : Set E) (l r : ℝ) : Set E :=
  {x | ∃ y, y l = x ∧ IsSolIn F U l r y}

open Classical in
/-- The chosen solution through a good initial value (a constant curve otherwise). -/
noncomputable def fsol (F : E → E) (U : Set E) (l r : ℝ) (x : E) : ℝ → E :=
  if h : x ∈ Good F U l r then Classical.choose h else fun _ => x

lemma fsol_spec {F : E → E} {U : Set E} {l r : ℝ} {x : E} (h : x ∈ Good F U l r) :
    fsol F U l r x l = x ∧ IsSolIn F U l r (fsol F U l r x) := by
  unfold fsol
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- **The time-`r` flow map** from time `l`. -/
noncomputable def flow (F : E → E) (U : Set E) (l r : ℝ) (x : E) : E := fsol F U l r x r

/-- The coefficient of the variational equation along `y`, frozen outside `[l, r]`. -/
noncomputable def coef (F : E → E) (l r : ℝ) (y : ℝ → E) : ℝ → E →L[ℝ] E :=
  fun s => fderiv ℝ F (y (max l (min s r)))

lemma clamp_eq {l r t : ℝ} (ht : t ∈ Icc l r) : max l (min t r) = t := by
  rw [min_eq_left ht.2, max_eq_right ht.1]

open Classical in
/-- The solution of the (frozen) variational equation along `y` with value `v` at `l`. -/
noncomputable def linSol (F : E → E) (l r : ℝ) (y : ℝ → E) (v : E) : ℝ → E :=
  if h : Continuous (coef F l r y) then Classical.choose (exists_linear_solution h l v)
  else fun _ => v

lemma linSol_spec {F : E → E} {l r : ℝ} {y : ℝ → E} (h : Continuous (coef F l r y)) (v : E) :
    linSol F l r y v l = v ∧ ∀ t, HasDerivAt (linSol F l r y v) (coef F l r y t (linSol F l r y v t)) t := by
  unfold linSol
  rw [dif_pos h]
  exact Classical.choose_spec (exists_linear_solution h l v)

lemma linSol_hasDerivAt {F : E → E} {l r : ℝ} {y : ℝ → E} (h : Continuous (coef F l r y))
    (v : E) {t : ℝ} (ht : t ∈ Icc l r) :
    HasDerivAt (linSol F l r y v) (fderiv ℝ F (y t) (linSol F l r y v t)) t := by
  have := (linSol_spec h v).2 t
  simp only [coef, clamp_eq ht] at this
  exact this

/-- The transit map of the variational equation along `y`, as a linear map. -/
noncomputable def linMap (F : E → E) (l r : ℝ) (y : ℝ → E) : E →ₗ[ℝ] E where
  toFun v := linSol F l r y v r
  map_add' v₁ v₂ := by
    by_cases h : Continuous (coef F l r y)
    · have hs1 := linSol_spec h v₁
      have hs2 := linSol_spec h v₂
      have hsum := linSol_spec h (v₁ + v₂)
      have hu := linear_solution_unique h hsum.2
        (y := fun t => linSol F l r y v₁ t + linSol F l r y v₂ t)
        (fun t => by
          have := (hs1.2 t).add (hs2.2 t)
          rw [← map_add] at this
          exact this) (s := l)
        (by rw [hsum.1]; show v₁ + v₂ = linSol F l r y v₁ l + linSol F l r y v₂ l
            rw [hs1.1, hs2.1])
      exact congrFun hu r
    · simp [linSol, h]
  map_smul' c v := by
    by_cases h : Continuous (coef F l r y)
    · have hs := linSol_spec h v
      have hsc := linSol_spec h (c • v)
      have hu := linear_solution_unique h hsc.2 (y := fun t => c • linSol F l r y v t)
        (fun t => by
          have := (hs.2 t).const_smul c
          rw [← map_smul] at this
          exact this) (s := l)
        (by rw [hsc.1]; show c • v = c • linSol F l r y v l; rw [hs.1])
      exact congrFun hu r
    · simp [linSol, h]

/-- **The derivative of the flow**: the transit map of the variational equation along the
chosen solution. -/
noncomputable def dflow (F : E → E) (U : Set E) (l r : ℝ) (x : E) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap (linMap F l r (fsol F U l r x))

lemma dflow_apply (F : E → E) (U : Set E) (l r : ℝ) (x v : E) :
    dflow F U l r x v = linSol F l r (fsol F U l r x) v r := rfl

variable {F : E → E} {U : Set E} {l r : ℝ}

/-- **Uniform bounds on a tube** around a solution in `U`, with the derivative of the field
Lipschitz on each ball. -/
theorem exists_tube (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {y : ℝ → E}
    (hy : IsSolIn F U l r y) :
    ∃ ρ > 0, ∃ K > 0, ∃ K₂ ≥ 0, ∀ t ∈ Icc l r, ∀ ξ ∈ closedBall (y t) ρ,
      ξ ∈ U ∧ DifferentiableAt ℝ F ξ ∧ ‖fderiv ℝ F ξ‖ ≤ K ∧
      ∀ ζ ∈ closedBall (y t) ρ, ‖fderiv ℝ F ξ - fderiv ℝ F ζ‖ ≤ K₂ * ‖ξ - ζ‖ := by
  have hyc : ContinuousOn y (Icc l r) := fun t ht =>
    (hy.1 t ht).continuousAt.continuousWithinAt
  have hK0 : IsCompact (y '' Icc l r) := isCompact_Icc.image_of_continuousOn hyc
  have hK0U : y '' Icc l r ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact hy.2 t ht
  obtain ⟨ρ, hρ, hsub⟩ := hK0.exists_cthickening_subset_open hU hK0U
  have hS : IsCompact (cthickening ρ (y '' Icc l r)) := hK0.cthickening
  have hD : ContinuousOn (fderiv ℝ F) U := hF.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hcd1 : ContDiffOn ℝ 1 (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by norm_num)
  have hD2 : ContinuousOn (fderiv ℝ (fderiv ℝ F)) U :=
    hcd1.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨K1, hK1⟩ := hS.exists_bound_of_continuousOn (hD.mono hsub)
  have hD2n : ContinuousOn (fun x => ‖fderiv ℝ (fderiv ℝ F) x‖) (cthickening ρ (y '' Icc l r)) :=
    ContinuousOn.norm (f := fderiv ℝ (fderiv ℝ F)) (hD2.mono hsub)
  obtain ⟨K2, hK2'⟩ := hS.exists_bound_of_continuousOn hD2n
  have hK2 : ∀ x ∈ cthickening ρ (y '' Icc l r), ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K2 := fun x hx => by
    have := hK2' x hx
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  refine ⟨ρ, hρ, max K1 1, by positivity, max K2 0, le_max_right _ _, fun t ht ξ hξ => ?_⟩
  have hball : closedBall (y t) ρ ⊆ cthickening ρ (y '' Icc l r) :=
    closedBall_subset_cthickening (mem_image_of_mem y ht) ρ
  have hξU : ξ ∈ U := hsub (hball hξ)
  refine ⟨hξU, (hF.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hξU),
    (hK1 ξ (hball hξ)).trans (le_max_left _ _), fun ζ hζ => ?_⟩
  exact (convex_closedBall (y t) ρ).norm_image_sub_le_of_norm_fderiv_le
    (f := fderiv ℝ F)
    (fun x hx => (hcd1.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hsub (hball hx))))
    (fun x hx => (hK2 x (hball hx)).trans (le_max_left _ _)) hζ hξ

/-- **The chosen solution is any solution in `U` with the same initial value.** -/
theorem fsol_eqOn (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {x : E} {y : ℝ → E}
    (hy : IsSolIn F U l r y) (hyl : y l = x) : ∀ t ∈ Icc l r, fsol F U l r x t = y t := by
  have hx : x ∈ Good F U l r := ⟨y, hyl, hy⟩
  obtain ⟨hsl, hs⟩ := fsol_spec hx
  obtain ⟨ρ, hρ, K, hK, K₂, hK₂, hb⟩ := exists_tube hU hF hy
  intro t ht
  exact (eq_of_near hK.le (fun t ht ξ hξ => (hb t ht ξ hξ).2.1)
    (fun t ht ξ hξ => (hb t ht ξ hξ).2.2.1) hy.1 hy.1 hs.1 (by simp [hρ])
    (by rw [hsl, hyl]) t ht).symm

/-- The frozen coefficient along a solution in `U` is continuous. -/
theorem continuous_coef (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) (hlr : l ≤ r) {y : ℝ → E}
    (hy : IsSolIn F U l r y) : Continuous (coef F l r y) := by
  have hc : Continuous fun s : ℝ => max l (min s r) :=
    continuous_const.max (continuous_id.min continuous_const)
  have hcI : ∀ s : ℝ, max l (min s r) ∈ Icc l r := fun s =>
    ⟨le_max_left _ _, max_le hlr (min_le_right _ _)⟩
  have hyc : ContinuousOn y (Icc l r) := fun t ht =>
    (hy.1 t ht).continuousAt.continuousWithinAt
  have h1 : Continuous fun s => y (max l (min s r)) := hyc.comp_continuous hc hcI
  exact (hF.continuousOn_fderiv_of_isOpen hU (by norm_num)).comp_continuous h1
    (fun s => hy.2 _ (hcI s))

/-- **The local two-point Taylor bound around a good initial value.** -/
theorem local_taylor (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) (hlr : l ≤ r) {x₀ : E}
    (h0 : x₀ ∈ Good F U l r) :
    ∃ δ > 0, ∃ C ≥ 0, ∃ K ≥ 0, (∀ t ∈ Icc l r, ‖fderiv ℝ F (fsol F U l r x₀ t)‖ ≤ K) ∧
      (∀ x ∈ closedBall x₀ δ, x ∈ Good F U l r) ∧
      ∀ x₁ ∈ closedBall x₀ δ, ∀ x₂ ∈ closedBall x₀ δ, ∀ w : ℝ → E,
        (∀ t ∈ Icc l r, HasDerivAt w (fderiv ℝ F (fsol F U l r x₀ t) (w t)) t) →
        w l = x₂ - x₁ →
        ‖flow F U l r x₂ - flow F U l r x₁ - w r‖ ≤
          C * (‖x₁ - x₀‖ + ‖x₂ - x₀‖) * ‖x₂ - x₁‖ := by
  obtain ⟨hy0l, hy0⟩ := fsol_spec h0
  obtain ⟨ρ, hρ, K, hK, K₂, hK₂, hb⟩ := exists_tube hU hF hy0
  have hd : ∀ t ∈ Icc l r, ∀ ξ ∈ closedBall (fsol F U l r x₀ t) ρ, DifferentiableAt ℝ F ξ :=
    fun t ht ξ hξ => (hb t ht ξ hξ).2.1
  have hk : ∀ t ∈ Icc l r, ∀ ξ ∈ closedBall (fsol F U l r x₀ t) ρ, ‖fderiv ℝ F ξ‖ ≤ K :=
    fun t ht ξ hξ => (hb t ht ξ hξ).2.2.1
  have hk2 : ∀ t ∈ Icc l r, ∀ ξ ∈ closedBall (fsol F U l r x₀ t) ρ,
      ‖fderiv ℝ F ξ - fderiv ℝ F (fsol F U l r x₀ t)‖ ≤ K₂ * ‖ξ - fsol F U l r x₀ t‖ :=
    fun t ht ξ hξ => (hb t ht ξ hξ).2.2.2 _ (mem_closedBall_self hρ.le)
  obtain ⟨δ₁, hδ₁, C, hC, hT⟩ := flow_taylor hρ hK.le hK₂ hd hk hk2 hy0.1
  obtain ⟨E2, hE2⟩ : ∃ E2, E2 = Real.exp ((2 * K + 1) * (r - l)) := ⟨_, rfl⟩
  have hE2p : 0 < E2 := hE2 ▸ Real.exp_pos _
  have hEK : Real.exp (K * (r - l)) ≤ E2 := by
    rw [hE2]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hlr))
  have hsmall : ∀ x ∈ closedBall x₀ (min δ₁ (ρ / (2 * E2))), ‖x - x₀‖ * E2 < ρ := fun x hx => by
    have h' : ‖x - x₀‖ ≤ ρ / (2 * E2) :=
      (mem_closedBall_iff_norm.mp hx).trans (min_le_right _ _)
    calc ‖x - x₀‖ * E2 ≤ ρ / (2 * E2) * E2 := mul_le_mul_of_nonneg_right h' hE2p.le
      _ = ρ / 2 := by field_simp
      _ < ρ := by linarith
  have hgood : ∀ x ∈ closedBall x₀ (min δ₁ (ρ / (2 * E2))), x ∈ Good F U l r := fun x hx => by
    obtain ⟨y, hyl, hy⟩ := exists_solution_near hlr hρ hK.le hd hk hy0.1 x
      (by rw [hy0l, ← hE2]; exact hsmall x hx)
    refine ⟨y, hyl, hy, fun t ht => ?_⟩
    have hn : ‖y l - fsol F U l r x₀ l‖ * Real.exp (K * (r - l)) < ρ := by
      rw [hyl, hy0l]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hEK (norm_nonneg _)) (hsmall x hx)
    have h1 := norm_sub_le_of_near hK.le hd hk hy0.1 hy hn t ht
    have h2 : ‖y t - fsol F U l r x₀ t‖ ≤ ρ :=
      h1.trans (le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK.le)) (norm_nonneg _)) hn.le)
    exact (hb t ht (y t) (by rw [mem_closedBall, dist_eq_norm]; exact h2)).1
  refine ⟨min δ₁ (ρ / (2 * E2)), lt_min hδ₁ (by positivity), C, hC, K, hK.le,
    fun t ht => hk t ht _ (mem_closedBall_self hρ.le), hgood,
    fun x₁ hx₁ x₂ hx₂ w hw hw0 => ?_⟩
  obtain ⟨h1l, h1⟩ := fsol_spec (hgood x₁ hx₁)
  obtain ⟨h2l, h2⟩ := fsol_spec (hgood x₂ hx₂)
  have hδ : ∀ x ∈ closedBall x₀ (min δ₁ (ρ / (2 * E2))), ‖x - x₀‖ ≤ δ₁ := fun x hx =>
    (mem_closedBall_iff_norm.mp hx).trans (min_le_left _ _)
  have key := (hT (fsol F U l r x₁) (fsol F U l r x₂) h1.1 h2.1
    (by rw [h1l, hy0l]; exact hδ x₁ hx₁) (by rw [h2l, hy0l]; exact hδ x₂ hx₂)).2 w hw
    (by rw [hw0, h1l, h2l]) r ⟨hlr, le_rfl⟩
  rw [h1l, h2l, hy0l] at key
  exact key

/-- **The good initial values form an open set.** -/
theorem isOpen_good (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) (hlr : l ≤ r) :
    IsOpen (Good F U l r) :=
  isOpen_iff_mem_nhds.mpr fun x hx => by
    obtain ⟨δ, hδ, _, _, _, _, _, hgood, _⟩ := local_taylor hU hF hlr hx
    exact Filter.mem_of_superset (closedBall_mem_nhds x hδ) hgood

/-- **Strict differentiability of the flow map** at every good initial value, with the transit
map of the variational equation as derivative. -/
theorem hasStrictFDerivAt_flow (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) (hlr : l ≤ r)
    {x₀ : E} (h0 : x₀ ∈ Good F U l r) :
    HasStrictFDerivAt (flow F U l r) (dflow F U l r x₀) x₀ := by
  obtain ⟨δ, hδ, C, hC, K, hK, hKb, hgood, hT⟩ := local_taylor hU hF hlr h0
  have hcont := continuous_coef hU hF hlr (fsol_spec h0).2
  refine HasStrictFDerivAt.of_isLittleO ?_
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hC1 : 0 < C + 1 := by linarith
  have hη : 0 < min δ (ε / (C + 1) / 2) := lt_min hδ (by positivity)
  have hn : closedBall x₀ (min δ (ε / (C + 1) / 2)) ×ˢ closedBall x₀ (min δ (ε / (C + 1) / 2))
      ∈ 𝓝 (x₀, x₀) :=
    prod_mem_nhds (closedBall_mem_nhds _ hη) (closedBall_mem_nhds _ hη)
  filter_upwards [hn] with p hp
  obtain ⟨hp1, hp2⟩ := hp
  have hsub : closedBall x₀ (min δ (ε / (C + 1) / 2)) ⊆ closedBall x₀ δ :=
    closedBall_subset_closedBall (min_le_left _ _)
  have hs := linSol_spec hcont (p.1 - p.2)
  have hb := hT p.2 (hsub hp2) p.1 (hsub hp1) _
    (fun t ht => linSol_hasDerivAt hcont (p.1 - p.2) ht) hs.1
  rw [dflow_apply]
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have ha : ‖p.1 - x₀‖ ≤ ε / (C + 1) / 2 :=
    (mem_closedBall_iff_norm.mp hp1).trans (min_le_right _ _)
  have ha' : ‖p.2 - x₀‖ ≤ ε / (C + 1) / 2 :=
    (mem_closedBall_iff_norm.mp hp2).trans (min_le_right _ _)
  have hsum : ‖p.2 - x₀‖ + ‖p.1 - x₀‖ ≤ ε / (C + 1) := by
    linarith [add_halves (ε / (C + 1))]
  calc C * (‖p.2 - x₀‖ + ‖p.1 - x₀‖) ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hsum hC
    _ ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ hC1]
      nlinarith

/-- **Lipschitz estimate for the derivative of the flow at a good initial value.** -/
theorem norm_dflow_sub_le (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) (hlr : l ≤ r) {x₀ : E}
    (h0 : x₀ ∈ Good F U l r) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ x ∈ ball x₀ δ, x ∈ Good F U l r ∧
      ‖dflow F U l r x - dflow F U l r x₀‖ ≤ 2 * C * ‖x - x₀‖ := by
  obtain ⟨δ, hδ, C, hC, K, hK, hKb, hgood, hT⟩ := local_taylor hU hF hlr h0
  have hcont := continuous_coef hU hF hlr (fsol_spec h0).2
  refine ⟨δ / 2, half_pos hδ, C, hC, fun x hx => ?_⟩
  rw [mem_ball, dist_eq_norm] at hx
  have hxδ : x ∈ closedBall x₀ δ := by
    rw [mem_closedBall_iff_norm]; linarith
  have hxg := hgood x hxδ
  refine ⟨hxg, ?_⟩
  have hfx := (hasStrictFDerivAt_flow hU hF hlr hxg).hasFDerivAt
  refine norm_sub_le_of_approx (κ := C) (by positivity) (half_pos hδ) hfx fun y hy => ?_
  rw [mem_ball, dist_eq_norm] at hy
  have htri : ‖y - x₀‖ ≤ ‖y - x‖ + ‖x - x₀‖ := by
    rw [← sub_add_sub_cancel y x x₀]; exact norm_add_le _ _
  have hyδ : y ∈ closedBall x₀ δ := by
    rw [mem_closedBall_iff_norm]; linarith
  have hs := linSol_spec hcont (y - x)
  have hb := hT x hxδ y hyδ _ (fun t ht => linSol_hasDerivAt hcont (y - x) ht) hs.1
  rw [dflow_apply]
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  nlinarith [norm_nonneg (y - x), norm_nonneg (x - x₀)]

/-- **The derivative of the flow is continuous** on the good initial values. -/
theorem continuousOn_dflow (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) (hlr : l ≤ r) :
    ContinuousOn (dflow F U l r) (Good F U l r) := fun x₀ h0 => by
  obtain ⟨δ, hδ, C, hC, h⟩ := norm_dflow_sub_le hU hF hlr h0
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε => ?_)
  have hC1 : 0 < 2 * C + 1 := by linarith
  refine ⟨min δ (ε / (2 * C + 1)), lt_min hδ (by positivity), fun x hx => ?_⟩
  have hxb : x ∈ ball x₀ δ := by
    rw [mem_ball]; exact hx.trans_le (min_le_left _ _)
  have hd : ‖x - x₀‖ < ε / (2 * C + 1) := by
    rw [← dist_eq_norm]; exact hx.trans_le (min_le_right _ _)
  rw [dist_eq_norm]
  calc ‖dflow F U l r x - dflow F U l r x₀‖ ≤ 2 * C * ‖x - x₀‖ := (h x hxb).2
    _ ≤ (2 * C + 1) * ‖x - x₀‖ := by nlinarith [norm_nonneg (x - x₀)]
    _ < (2 * C + 1) * (ε / (2 * C + 1)) := mul_lt_mul_of_pos_left hd hC1
    _ = ε := by field_simp

/-- **The flow map is `C¹`** on the open set of good initial values. -/
theorem contDiffOn_flow (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) (hlr : l ≤ r) :
    ContDiffOn ℝ 1 (flow F U l r) (Good F U l r) := by
  have hd : ∀ x ∈ Good F U l r, HasFDerivAt (flow F U l r) (dflow F U l r x) x := fun x hx =>
    (hasStrictFDerivAt_flow hU hF hlr hx).hasFDerivAt
  have key := (contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (n := 0) (f := flow F U l r)
    (isOpen_good hU hF hlr)).mpr
    ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, fun h => by simp at h,
      contDiffOn_zero.mpr ((continuousOn_dflow hU hF hlr).congr fun x hx => (hd x hx).fderiv)⟩
  simpa using key

/-- **The derivative solves the variational equation**: `dflow x v` is the value at `r` of a
solution of the variational equation along the solution through `x`, with value `v` at `l`. -/
theorem exists_variation_dflow (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) (hlr : l ≤ r)
    {x : E} (hx : x ∈ Good F U l r) (v : E) :
    ∃ w : ℝ → E, w l = v ∧
      (∀ t ∈ Icc l r, HasDerivAt w (fderiv ℝ F (fsol F U l r x t) (w t)) t) ∧
      w r = dflow F U l r x v := by
  have hcont := continuous_coef hU hF hlr (fsol_spec hx).2
  exact ⟨_, (linSol_spec hcont v).1, fun t ht => linSol_hasDerivAt hcont v ht,
    (dflow_apply F U l r x v).symm⟩

/-- **The derivative is determined by the variational equation.** -/
theorem dflow_eq_of_variation (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) (hlr : l ≤ r)
    {x : E} (hx : x ∈ Good F U l r) {v : E} {w : ℝ → E}
    (hw : ∀ t ∈ Icc l r, HasDerivAt w (fderiv ℝ F (fsol F U l r x t) (w t)) t)
    (hw0 : w l = v) : dflow F U l r x v = w r := by
  obtain ⟨δ, hδ, C, hC, K, hK, hKb, hgood, hT⟩ := local_taylor hU hF hlr hx
  have hcont := continuous_coef hU hF hlr (fsol_spec hx).2
  have hs := linSol_spec hcont v
  have hL : ∀ t ∈ Ico l r, LipschitzOnWith K.toNNReal
      (fun z => fderiv ℝ F (fsol F U l r x t) z) univ := fun t ht =>
    ((fderiv ℝ F (fsol F U l r x t)).lipschitz.weaken (by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hK]
      exact hKb t (Ico_subset_Icc_self ht))).lipschitzOnWith
  have heq := ODE_solution_unique_of_mem_Icc_right hL
    (fun t _ => (hs.2 t).continuousAt.continuousWithinAt)
    (fun t ht => (linSol_hasDerivAt hcont v (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun _ _ => mem_univ _)
    (fun t ht => (hw t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hw t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun _ _ => mem_univ _) (by rw [hs.1, hw0])
  rw [dflow_apply]
  exact heq ⟨hlr, le_rfl⟩

end General

section Reduced

open CollinearScattering.Reduced

/-- The regular states, the domain of the reduced field. -/
abbrev Reg : Set (Fin 6 → ℝ) := {w | (State.ofVec w).Regular}

/-- A solution of the reduced equations starts a good initial value on every interval. -/
theorem reduced_good {q : ℝ → State} (hq : IsSol q) (l r : ℝ) :
    (q l).toVec ∈ Good fieldVec Reg l r :=
  ⟨fun t => (q t).toVec, rfl, fun t _ => hq.hasDerivAt_toVec t, fun t _ => hq.reg t⟩

theorem reduced_fsol_eqOn {q : ℝ → State} (hq : IsSol q) (l r : ℝ) :
    ∀ t ∈ Icc l r, fsol fieldVec Reg l r (q l).toVec t = (q t).toVec :=
  fsol_eqOn isOpen_regular contDiffOn_two_fieldVec
    ⟨fun t _ => hq.hasDerivAt_toVec t, fun t _ => hq.reg t⟩ rfl

/-- The flow map sends a point of a solution to the point at the later time. -/
theorem reduced_flow_eq {q : ℝ → State} (hq : IsSol q) {l r : ℝ} (hlr : l ≤ r) :
    flow fieldVec Reg l r (q l).toVec = (q r).toVec :=
  reduced_fsol_eqOn hq l r r ⟨hlr, le_rfl⟩

/-- The derivative of the reduced flow along a solution is the transit map. -/
theorem reduced_dflow_eq {q : ℝ → State} (hq : IsSol q) {l r : ℝ} (hlr : l ≤ r) :
    dflow fieldVec Reg l r (q l).toVec = transit q l r := by
  ext1 v
  have hs := FlowTaylor.varSol_spec hq l v
  rw [transit_def]
  refine dflow_eq_of_variation isOpen_regular contDiffOn_two_fieldVec hlr (reduced_good hq l r)
    (fun t ht => ?_) hs.2
  rw [reduced_fsol_eqOn hq l r t ht]
  exact hs.1 t

/-- **Strict differentiability of the reduced flow along a solution**, with the transit map of
the variational equation as derivative. -/
theorem reduced_hasStrictFDerivAt {q : ℝ → State} (hq : IsSol q) {l r : ℝ} (hlr : l ≤ r) :
    HasStrictFDerivAt (flow fieldVec Reg l r) (transit q l r) (q l).toVec := by
  rw [← reduced_dflow_eq hq hlr]
  exact hasStrictFDerivAt_flow isOpen_regular contDiffOn_two_fieldVec hlr (reduced_good hq l r)

/-- **The reduced flow is `C¹`** on the open set of initial values whose solution stays regular
on `[l, r]`. -/
theorem reduced_contDiffOn {l r : ℝ} (hlr : l ≤ r) :
    IsOpen (Good fieldVec Reg l r) ∧ ContDiffOn ℝ 1 (flow fieldVec Reg l r) (Good fieldVec Reg l r) ∧
      ContinuousOn (dflow fieldVec Reg l r) (Good fieldVec Reg l r) :=
  ⟨isOpen_good isOpen_regular contDiffOn_two_fieldVec hlr,
    contDiffOn_flow isOpen_regular contDiffOn_two_fieldVec hlr,
    continuousOn_dflow isOpen_regular contDiffOn_two_fieldVec hlr⟩

end Reduced

end CollinearScattering.FlowDeriv
