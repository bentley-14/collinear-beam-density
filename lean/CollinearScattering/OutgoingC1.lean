/-
The outgoing velocities are differentiable in the state.

For a collision-free Newtonian motion of three unit masses (`G = 1`) on `[ts, ∞)` whose
velocities tend to pairwise distinct limits, the map `outV` sending a state to the limit of the
velocities of the motion it starts is differentiable at the state at `ts`. Its derivative is the
limit of the velocity part of the derivative of the time `u` flow map, that is the limit of `Jd`
for the Jacobi field with the given initial value.

* `norm_daccel_le`: the linearized acceleration is at most `24 ‖J‖ / d³` when all separations
  are at least `d`.
* `jacobi_cauchy`: along separations growing linearly, `Jd` is uniformly Cauchy at rate
  `1 / (A + (u - S))` (no bootstrap: the maximum of `‖Jd‖` on a compact interval is controlled
  by itself).
* `outgoing_hasFDerivAt`: the main statement; also every state near the reference one starts a
  motion that exists for all forward time, and its outgoing velocities are pairwise distinct.
* `outV_eq`: `outV` evaluates the outgoing velocities of any Newtonian motion through the state.
-/
import CollinearScattering.NewtonFlow
import CollinearScattering.ForwardGlobal
import CollinearScattering.PhysicalKernel

open Set Filter Topology Metric

namespace CollinearScattering.OutgoingC1

open FullImage FlowDeriv NewtonFlow

/-- The outgoing velocities of the motion started at a state. -/
noncomputable def outV (x : Cfg × Cfg) : Cfg :=
  limUnder atTop (fun u => (flow nfield Ufree 0 u x).2)

/-! ## The linearized acceleration -/

lemma norm_daccel_le {x J : Cfg} {d : ℝ} (hd : 0 < d)
    (hsep : ∀ i j, i ≠ j → d ≤ ‖x j - x i‖) :
    ‖(fun i => daccel 1 (fun _ => 1) x J i)‖ ≤ 24 * ‖J‖ / d ^ 3 := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  unfold daccel
  rw [one_smul]
  calc _ ≤ ∑ j, ‖(if j = i then (0 : Pt) else
          ((fun _ => (1 : ℝ)) j / ‖x j - x i‖ ^ 3) • (J j - J i) -
          (3 * (fun _ => (1 : ℝ)) j * inner ℝ (x j - x i) (J j - J i) / ‖x j - x i‖ ^ 5) •
            (x j - x i))‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, 8 * ‖J‖ / d ^ 3 := Finset.sum_le_sum fun j _ => ?_
    _ = 24 * ‖J‖ / d ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  split_ifs with h
  · rw [norm_zero]; positivity
  · have hR : ‖J j - J i‖ ≤ 2 * ‖J‖ := by
      have h1 := norm_le_pi_norm J j
      have h2 := norm_le_pi_norm J i
      have h3 := norm_sub_le (J j) (J i)
      linarith
    have := PK.term_bound (x := J j - J i) (y := x j - x i) (mj := 1) (R := 2 * ‖J‖) (δt := d)
      zero_le_one (hsep i j (Ne.symm h)) hd hR
    exact this.trans (le_of_eq (by ring))

/-! ## The Cauchy estimate for `Jd` -/

lemma jacobi_cauchy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J Jd Jdd : ℝ → E}
    {S U A K : ℝ} (hA : 0 < A) (hK : 0 ≤ K) (hKA : 2 * K ≤ A) (hSU : S ≤ U)
    (hJ : ∀ x ∈ Icc S U, HasDerivAt J (Jd x) x) (hJd : ∀ x ∈ Icc S U, HasDerivAt Jd (Jdd x) x)
    (hb : ∀ x ∈ Icc S U, ‖Jdd x‖ ≤ K * ‖J x‖ / (A + (x - S)) ^ 3) :
    ∀ u₁ ∈ Icc S U, ∀ u₂ ∈ Icc u₁ U,
      ‖Jd u₂ - Jd u₁‖ ≤ 2 * K * (‖J S‖ / A + ‖Jd S‖) / (A + (u₁ - S)) := by
  have hcont : ContinuousOn (fun x => ‖Jd x‖) (Icc S U) := fun x hx =>
    (hJd x hx).continuousAt.norm.continuousWithinAt
  obtain ⟨xm, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hSU) hcont
  have hmax' : ∀ t ∈ Icc S U, ‖Jd t‖ ≤ ‖Jd xm‖ := fun t ht => isMaxOn_iff.1 hmax t ht
  set B := ‖Jd xm‖ with hBdef
  set a₀ := ‖J S‖ / A with ha₀def
  have hB0 : 0 ≤ B := norm_nonneg _
  have ha₀ : 0 ≤ a₀ := by positivity
  have hJS : ‖J S‖ = a₀ * A := by rw [ha₀def]; field_simp
  -- the positions grow at most linearly
  have hJx : ∀ x ∈ Icc S U, ‖J x‖ ≤ (a₀ + B) * (A + (x - S)) := by
    intro x hx
    have h1 := CollinearScattering.norm_sub_le_of_norm_deriv_le (f := J) (f' := Jd)
      (B := fun t => B * t) (B' := fun _ => B) hx.1
      (fun t ht => hJ t ⟨ht.1, ht.2.trans hx.2⟩)
      (fun t _ => by simpa using (hasDerivAt_id t).const_mul B)
      (fun t ht => hmax' t ⟨ht.1, ht.2.trans hx.2⟩)
    have h2 := norm_le_norm_add_norm_sub' (J x) (J S)
    have h3 : 0 ≤ a₀ * (x - S) := mul_nonneg ha₀ (sub_nonneg.2 hx.1)
    have h4 : 0 ≤ B * A := mul_nonneg hB0 hA.le
    nlinarith
  set C := K * (a₀ + B) with hCdef
  have hC : 0 ≤ C := mul_nonneg hK (add_nonneg ha₀ hB0)
  have hstep : ∀ u₁ ∈ Icc S U, ∀ u₂ ∈ Icc u₁ U,
      ‖Jd u₂ - Jd u₁‖ ≤ C / (A + (u₁ - S)) - C / (A + (u₂ - S)) := by
    intro u₁ hu₁ u₂ hu₂
    have hsub : ∀ t ∈ Icc u₁ u₂, t ∈ Icc S U := fun t ht =>
      ⟨hu₁.1.trans ht.1, ht.2.trans hu₂.2⟩
    have h := CollinearScattering.norm_sub_le_of_norm_deriv_le (f := Jd) (f' := Jdd)
      (B := fun t => -(C / (A + (t - S)))) (B' := fun t => C / (A + (t - S)) ^ 2) hu₂.1
      (fun t ht => hJd t (hsub t ht))
      (fun t ht => by
        have hσ : 0 < A + (t - S) := by linarith [(hsub t ht).1]
        have h1 : HasDerivAt (fun t => A + (t - S)) 1 t := by
          simpa using ((hasDerivAt_id t).sub_const S).const_add A
        have h2 := ((hasDerivAt_const t C).div h1 hσ.ne').neg
        exact h2.congr_deriv (by ring))
      (fun t ht => by
        have hσ : 0 < A + (t - S) := by linarith [(hsub t ht).1]
        calc ‖Jdd t‖ ≤ K * ‖J t‖ / (A + (t - S)) ^ 3 := hb t (hsub t ht)
          _ ≤ K * ((a₀ + B) * (A + (t - S))) / (A + (t - S)) ^ 3 := by
              gcongr; exact hJx t (hsub t ht)
          _ = C / (A + (t - S)) ^ 2 := by rw [hCdef]; field_simp)
    linarith
  have hBle : B ≤ 2 * ‖Jd S‖ + a₀ := by
    have h := hstep S ⟨le_rfl, hSU⟩ xm ⟨hxm.1, hxm.2⟩
    simp only [sub_self, add_zero] at h
    have h3 := norm_le_norm_add_norm_sub' (Jd xm) (Jd S)
    have h4 : 0 ≤ C / (A + (xm - S)) := div_nonneg hC (by linarith [hxm.1])
    have h5 : C / A ≤ (a₀ + B) / 2 := by
      rw [div_le_iff₀ hA, hCdef]
      nlinarith [mul_le_mul_of_nonneg_left hKA (add_nonneg ha₀ hB0)]
    linarith
  intro u₁ hu₁ u₂ hu₂
  have h := hstep u₁ hu₁ u₂ hu₂
  have hσ₁ : 0 < A + (u₁ - S) := by linarith [hu₁.1]
  have hσ₂ : 0 < A + (u₂ - S) := by linarith [hu₁.1, hu₂.1]
  have hC2 : 0 ≤ C / (A + (u₂ - S)) := div_nonneg hC hσ₂.le
  calc ‖Jd u₂ - Jd u₁‖ ≤ C / (A + (u₁ - S)) := by linarith
    _ ≤ 2 * K * (a₀ + ‖Jd S‖) / (A + (u₁ - S)) := by
        apply div_le_div_of_nonneg_right _ hσ₁.le
        rw [hCdef]
        nlinarith [mul_le_mul_of_nonneg_left hBle hK]

/-! ## Distinct configurations form an open set -/

lemma isOpen_distinct : IsOpen {c : Cfg | ∀ i j, i ≠ j → c i ≠ c j} := by
  have e : {c : Cfg | ∀ i j, i ≠ j → c i ≠ c j} = ⋂ i, ⋂ j, {c : Cfg | i ≠ j → c i ≠ c j} := by
    ext c; simp
  rw [e]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases h : i = j
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, forall_const]
    exact isOpen_ne_fun (continuous_apply i) (continuous_apply j)

/-! ## Motions through a state -/

/-- A Newtonian motion from time `t₀` on is the flow of its state at `t₀`. -/
lemma flow_eq_of_newton {Q P : ℝ → Cfg} {t₀ : ℝ}
    (hfree : ∀ t, t₀ ≤ t → ∀ i j, i ≠ j → Q t i ≠ Q t j)
    (hv : ∀ t, t₀ ≤ t → HasDerivAt Q (P t) t)
    (hn : ∀ t, t₀ ≤ t → HasDerivAt P (accel 1 (fun _ => 1) (Q t)) t) {u : ℝ} (_hu : 0 ≤ u) :
    (Q t₀, P t₀) ∈ Good nfield Ufree 0 u ∧
      ∀ t ∈ Icc 0 u, fsol nfield Ufree 0 u (Q t₀, P t₀) t = (Q (t₀ + t), P (t₀ + t)) := by
  have hy : IsSolIn nfield Ufree 0 u (fun s => (Q (t₀ + s), P (t₀ + s))) := by
    refine ⟨fun t ht => ?_, fun t ht => hfree (t₀ + t) (by linarith [ht.1])⟩
    have ht' : t₀ ≤ t₀ + t := by linarith [ht.1]
    exact HasDerivAt.comp_const_add t₀ t ((hv _ ht').prodMk (hn _ ht'))
  have h0 : (fun s => (Q (t₀ + s), P (t₀ + s))) 0 = (Q t₀, P t₀) := by simp
  exact ⟨⟨_, h0, hy⟩, fsol_eqOn isOpen_Ufree contDiffOn_nfield hy h0⟩

/-- **`outV` evaluates the outgoing velocities** of any Newtonian motion through the state. -/
theorem outV_eq {Q P : ℝ → Cfg} {t₀ : ℝ} {c : Cfg}
    (hfree : ∀ t, t₀ ≤ t → ∀ i j, i ≠ j → Q t i ≠ Q t j)
    (hv : ∀ t, t₀ ≤ t → HasDerivAt Q (P t) t)
    (hn : ∀ t, t₀ ≤ t → HasDerivAt P (accel 1 (fun _ => 1) (Q t)) t)
    (hP : Tendsto P atTop (𝓝 c)) : outV (Q t₀, P t₀) = c := by
  have h : Tendsto (fun u => (flow nfield Ufree 0 u (Q t₀, P t₀)).2) atTop (𝓝 c) := by
    have h1 : Tendsto (fun u => P (t₀ + u)) atTop (𝓝 c) :=
      hP.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with u hu
    have := (flow_eq_of_newton hfree hv hn hu).2 u ⟨hu, le_rfl⟩
    unfold flow
    rw [this]
  exact h.limUnder_eq

/-! ## The main statement -/

/-- **The outgoing velocities are differentiable in the state.** Let `(q, p)` be a collision-free
Newtonian motion on `[ts, ∞)` with velocities tending to pairwise distinct limits. Then `outV`
has a derivative `D` at `(q ts, p ts)`; `D V` is the limit of the velocity part of
`dflow 0 u (q ts, p ts) V` (the limit of `Jd` for the Jacobi field with initial value `V`).
Every state near `(q ts, p ts)` starts a motion for all forward time, whose velocities tend to
`outV`, pairwise distinct. -/
theorem outgoing_hasFDerivAt {q p : ℝ → Cfg} {b : Cfg} {ts : ℝ}
    (hfree : ∀ t, ts ≤ t → ∀ i j, i ≠ j → q t i ≠ q t j)
    (hv : ∀ t, ts ≤ t → HasDerivAt q (p t) t)
    (hn : ∀ t, ts ≤ t → HasDerivAt p (accel 1 (fun _ => 1) (q t)) t)
    (hout : Tendsto p atTop (𝓝 b)) (hb : ∀ i j, i ≠ j → b i ≠ b j) :
    ∃ D : (Cfg × Cfg) →L[ℝ] Cfg, HasFDerivAt outV D (q ts, p ts) ∧
      (∀ V, Tendsto (fun u => (dflow nfield Ufree 0 u (q ts, p ts) V).2) atTop (𝓝 (D V))) ∧
      ∀ᶠ x in 𝓝 (q ts, p ts), (∀ u, 0 ≤ u → x ∈ Good nfield Ufree 0 u) ∧
        Tendsto (fun u => (flow nfield Ufree 0 u x).2) atTop (𝓝 (outV x)) ∧
        ∀ i j, i ≠ j → outV x i ≠ outV x j := by
  set x₀ : Cfg × Cfg := (q ts, p ts) with hx₀
  obtain ⟨ε, hε, hεd⟩ : ∃ ε > 0, ∀ c : Cfg, ‖c - b‖ < ε → ∀ i j, i ≠ j → c i ≠ c j := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_distinct b hb
    exact ⟨ε, hε, fun c hc => hball (by rw [mem_ball, dist_eq_norm]; exact hc)⟩
  obtain ⟨rc, hrc, δ, hδ, κ, hκ, R, hR, s₁, hs₁, hX⟩ :=
    ForwardGlobal.forward_global (G := 1) (m := fun _ => 1) zero_le_one
      (fun _ => zero_le_one) hfree hv hn hout hb hε
  -- the solutions near the reference state
  have hsol : ∀ x : Cfg × Cfg, ‖x - x₀‖ < δ → ∃ X : ℝ → Cfg × Cfg, X 0 = x ∧
      (∀ u, 0 ≤ u → IsSolIn nfield Ufree 0 u X) ∧
      (∀ u, s₁ ≤ u → ∀ i j, i ≠ j → κ * (R + (u - s₁)) ≤ ‖(X u).1 j - (X u).1 i‖) ∧
      ∃ b' : Cfg, Tendsto (fun u => (X u).2) atTop (𝓝 b') ∧ ‖b' - b‖ < ε := by
    intro x hx
    obtain ⟨X, hX0, hcut, hsep, hlin, b', hb', hb'b⟩ := hX x hx
    refine ⟨X, hX0, fun u _ => ⟨fun t ht => ?_, fun t ht => ?_⟩, hlin, b', hb', hb'b⟩
    · have e : cutField 1 (fun _ => 1) rc (X t) = nfield (X t) := by
        show ((X t).2, accelCut 1 (fun _ => 1) rc (X t).1) = ((X t).2, accel 1 (fun _ => 1) (X t).1)
        rw [accelCut_eq (fun i j hij => (hsep t ht.1 i j hij).le)]
      rw [← e]
      exact hcut t
    · intro i j hij h
      have := hsep t ht.1 i j hij
      rw [h, sub_self, norm_zero] at this
      linarith
  have hgood : ∀ x : Cfg × Cfg, ‖x - x₀‖ < δ → ∃ X : ℝ → Cfg × Cfg, X 0 = x ∧
      (∀ u, 0 ≤ u → x ∈ Good nfield Ufree 0 u ∧ IsSolIn nfield Ufree 0 u X ∧
        ∀ t ∈ Icc 0 u, fsol nfield Ufree 0 u x t = X t) ∧
      (∀ u, s₁ ≤ u → ∀ i j, i ≠ j → κ * (R + (u - s₁)) ≤ ‖(X u).1 j - (X u).1 i‖) ∧
      Tendsto (fun u => (flow nfield Ufree 0 u x).2) atTop (𝓝 (outV x)) ∧ ‖outV x - b‖ < ε := by
    intro x hx
    obtain ⟨X, hX0, hS, hlin, b', hb', hb'b⟩ := hsol x hx
    have hall : ∀ u, 0 ≤ u → x ∈ Good nfield Ufree 0 u ∧ IsSolIn nfield Ufree 0 u X ∧
        ∀ t ∈ Icc 0 u, fsol nfield Ufree 0 u x t = X t := fun u hu =>
      ⟨⟨X, hX0, hS u hu⟩, hS u hu, fsol_eqOn isOpen_Ufree contDiffOn_nfield (hS u hu) hX0⟩
    have hT : Tendsto (fun u => (flow nfield Ufree 0 u x).2) atTop (𝓝 b') := by
      refine hb'.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with u hu
      unfold flow
      rw [(hall u hu).2.2 u ⟨hu, le_rfl⟩]
    have hO : outV x = b' := hT.limUnder_eq
    exact ⟨X, hX0, hall, hlin, by rw [hO]; exact hT, by rw [hO]; exact hb'b⟩
  have hx₀δ : ‖x₀ - x₀‖ < δ := by rw [sub_self, norm_zero]; exact hδ
  -- constants
  set K : ℝ := 24 / κ ^ 3 with hKdef
  have hK : 0 ≤ K := by positivity
  set S : ℝ := s₁ + 2 * K with hSdef
  set A : ℝ := R + 2 * K with hAdef
  have hA : 0 < A := by positivity
  have hS0 : 0 ≤ S := by positivity
  have hx₀S : x₀ ∈ Good nfield Ufree 0 S := by
    obtain ⟨X, -, hall, -⟩ := hgood x₀ hx₀δ
    exact (hall S hS0).1
  have hcS : ContinuousAt (dflow nfield Ufree 0 S) x₀ :=
    (continuousOn_dflow isOpen_Ufree contDiffOn_nfield hS0).continuousAt
      ((isOpen_good isOpen_Ufree contDiffOn_nfield hS0).mem_nhds hx₀S)
  set W₀ : ℝ := ‖dflow nfield Ufree 0 S x₀‖ + 1 with hW₀def
  have hW₀ : 0 ≤ W₀ := by positivity
  set Cst : ℝ := 2 * K * (1 / A + 1) * W₀ with hCstdef
  have hCst : 0 ≤ Cst := by positivity
  have hN : ∀ᶠ y in 𝓝 x₀, ‖y - x₀‖ < δ ∧ ‖dflow nfield Ufree 0 S y‖ < W₀ :=
    (Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun y hy => by rwa [dist_eq_norm] at hy⟩).and
      (hcS.norm.eventually_lt continuousAt_const (lt_add_one _))
  -- the derivative of the velocity part of the flow
  set f' : ℝ → Cfg × Cfg → (Cfg × Cfg) →L[ℝ] Cfg := fun u y =>
    (ContinuousLinearMap.snd ℝ Cfg Cfg).comp (dflow nfield Ufree 0 u y) with hf'def
  -- the key estimate
  have hkey : ∀ y : Cfg × Cfg, ‖y - x₀‖ < δ → ‖dflow nfield Ufree 0 S y‖ < W₀ →
      ∀ u₁ u₂, S ≤ u₁ → u₁ ≤ u₂ → ‖f' u₂ y - f' u₁ y‖ ≤ Cst / (A + (u₁ - S)) := by
    intro y hyδ hyW u₁ u₂ hu₁ h12
    obtain ⟨X, -, hall, hlin, -, -⟩ := hgood y hyδ
    have hu₁0 : 0 ≤ u₁ := hS0.trans hu₁
    have hu₂0 : 0 ≤ u₂ := hu₁0.trans h12
    have hσ₁ : 0 < A + (u₁ - S) := by linarith
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hCst hσ₁.le) fun v => ?_
    obtain ⟨w, hw0, hw, hwu⟩ :=
      exists_variation_dflow isOpen_Ufree contDiffOn_nfield hu₂0 (hall u₂ hu₂0).1 v
    have hw' : ∀ t ∈ Icc 0 u₂, HasDerivAt w (fderiv ℝ nfield (X t) (w t)) t := by
      intro t ht
      rw [← (hall u₂ hu₂0).2.2 t ht]
      exact hw t ht
    have hdfl : ∀ u, 0 ≤ u → u ≤ u₂ → dflow nfield Ufree 0 u y v = w u := by
      intro u hu hu2
      refine dflow_eq_of_variation isOpen_Ufree contDiffOn_nfield hu (hall u hu).1
        (fun t ht => ?_) hw0
      rw [(hall u hu).2.2 t ht]
      exact hw' t ⟨ht.1, ht.2.trans hu2⟩
    have hjac : ∀ t ∈ Icc 0 u₂, HasDerivAt (fun s => (w s).1) (w t).2 t ∧
        HasDerivAt (fun s => (w s).2) (fun i => daccel 1 (fun _ => 1) (X t).1 (w t).1 i) t := by
      intro t ht
      obtain ⟨h1, h2⟩ := jacobi_of_hasDerivAt ((hall u₂ hu₂0).2.1.2 t ht) (hw' t ht)
      exact ⟨hasDerivAt_pi.2 h1, hasDerivAt_pi.2 h2⟩
    have hsubI : ∀ t ∈ Icc S u₂, t ∈ Icc 0 u₂ := fun t ht => ⟨hS0.trans ht.1, ht.2⟩
    have hc := jacobi_cauchy (J := fun s => (w s).1) (Jd := fun s => (w s).2)
      (Jdd := fun t => fun i => daccel 1 (fun _ => 1) (X t).1 (w t).1 i) (S := S) (U := u₂)
      hA hK (by rw [hAdef]; linarith) (hu₁.trans h12)
      (fun t ht => (hjac t (hsubI t ht)).1) (fun t ht => (hjac t (hsubI t ht)).2)
      (fun t ht => by
        have hσ : 0 < A + (t - S) := by linarith [ht.1]
        have hd : 0 < κ * (A + (t - S)) := mul_pos hκ hσ
        have he : A + (t - S) = R + (t - s₁) := by rw [hAdef, hSdef]; ring
        have hsep : ∀ i j, i ≠ j → κ * (A + (t - S)) ≤ ‖(X t).1 j - (X t).1 i‖ := by
          rw [he]
          exact hlin t (by linarith [ht.1])
        calc _ ≤ 24 * ‖(w t).1‖ / (κ * (A + (t - S))) ^ 3 := norm_daccel_le hd hsep
          _ = K * ‖(w t).1‖ / (A + (t - S)) ^ 3 := by
              rw [hKdef, mul_pow]; field_simp)
      u₁ ⟨hu₁, h12⟩ u₂ ⟨h12, le_rfl⟩
    have hwS : ‖w S‖ ≤ W₀ * ‖v‖ := by
      rw [← hdfl S hS0 (hu₁.trans h12)]
      exact ((dflow nfield Ufree 0 S y).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hyW.le (norm_nonneg v))
    have h1 : ‖(w S).1‖ ≤ W₀ * ‖v‖ := (norm_fst_le _).trans hwS
    have h2 : ‖(w S).2‖ ≤ W₀ * ‖v‖ := (norm_snd_le _).trans hwS
    show ‖(dflow nfield Ufree 0 u₂ y v).2 - (dflow nfield Ufree 0 u₁ y v).2‖ ≤ _
    rw [hdfl u₂ hu₂0 le_rfl, hdfl u₁ hu₁0 h12]
    calc _ ≤ 2 * K * (‖(w S).1‖ / A + ‖(w S).2‖) / (A + (u₁ - S)) := hc
      _ ≤ 2 * K * (W₀ * ‖v‖ / A + W₀ * ‖v‖) / (A + (u₁ - S)) := by gcongr
      _ = Cst / (A + (u₁ - S)) * ‖v‖ := by rw [hCstdef]; ring
  -- decay of the bound
  have hσtop : Tendsto (fun u : ℝ => A + (u - S)) atTop atTop :=
    tendsto_atTop_atTop.2 fun c => ⟨c - A + S, fun u hu => by linarith⟩
  have hdecay : Tendsto (fun u : ℝ => Cst / (A + (u - S))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hσtop
  have hsmall : ∀ e > 0, ∃ N, S ≤ N ∧ ∀ u, N ≤ u → Cst / (A + (u - S)) < e := by
    intro e he
    obtain ⟨N, hN⟩ := ((hdecay.eventually (gt_mem_nhds he)).and
      (eventually_ge_atTop S)).exists_forall_of_atTop
    refine ⟨N, (hN N le_rfl).2, fun u hu => (hN u hu).1⟩
  -- the limit of the derivatives
  set L : Cfg × Cfg → (Cfg × Cfg) →L[ℝ] Cfg := fun y => limUnder atTop (fun u => f' u y)
    with hLdef
  have hlim : ∀ y : Cfg × Cfg, ‖y - x₀‖ < δ → ‖dflow nfield Ufree 0 S y‖ < W₀ →
      Tendsto (fun u => f' u y) atTop (𝓝 (L y)) ∧
      ∀ u, S ≤ u → ‖L y - f' u y‖ ≤ Cst / (A + (u - S)) := by
    intro y hyδ hyW
    have hcs : CauchySeq (fun u => f' u y) := by
      refine Metric.cauchySeq_iff'.2 fun e he => ?_
      obtain ⟨N, hNS, hNe⟩ := hsmall e he
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm]
      exact (hkey y hyδ hyW N n hNS hn).trans_lt (hNe N le_rfl)
    have hT : Tendsto (fun u => f' u y) atTop (𝓝 (L y)) :=
      tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcs)
    refine ⟨hT, fun u hu => ?_⟩
    refine le_of_tendsto ((hT.sub_const (f' u y)).norm) ?_
    filter_upwards [eventually_ge_atTop u] with n hn
    exact hkey y hyδ hyW u n hu hn
  have hx₀N : ‖x₀ - x₀‖ < δ ∧ ‖dflow nfield Ufree 0 S x₀‖ < W₀ := ⟨hx₀δ, lt_add_one _⟩
  -- the derivative of the outgoing velocities
  have hD : HasFDerivAt outV (L x₀) x₀ := by
    refine hasFDerivAt_of_tendstoUniformlyOnFilter
      (f := fun u y => (flow nfield Ufree 0 u y).2) (f' := f') (l := atTop) ?_ ?_ ?_
    · refine Metric.tendstoUniformlyOnFilter_iff.2 fun e he => ?_
      obtain ⟨N, hNS, hNe⟩ := hsmall e he
      filter_upwards [(eventually_ge_atTop N).prod_mk hN] with n hn
      obtain ⟨hnN, hyδ, hyW⟩ := hn
      rw [dist_eq_norm]
      exact ((hlim n.2 hyδ hyW).2 n.1 (hNS.trans hnN)).trans_lt (hNe n.1 hnN)
    · filter_upwards [(eventually_ge_atTop (0 : ℝ)).prod_mk hN] with n hn
      obtain ⟨hn0, hyδ, -⟩ := hn
      obtain ⟨X, -, hall, -⟩ := hgood n.2 hyδ
      exact (hasStrictFDerivAt_flow isOpen_Ufree contDiffOn_nfield hn0
        (hall n.1 hn0).1).hasFDerivAt.snd
    · filter_upwards [hN] with y hy
      obtain ⟨X, -, -, -, hT, -⟩ := hgood y hy.1
      exact hT
  refine ⟨L x₀, hD, fun V => ?_, ?_⟩
  · have hT := (hlim x₀ hx₀N.1 hx₀N.2).1
    have := ((ContinuousLinearMap.apply ℝ Cfg V).continuous.tendsto _).comp hT
    exact this
  · filter_upwards [hN] with y hy
    obtain ⟨X, -, hall, -, hT, hyb⟩ := hgood y hy.1
    exact ⟨fun u hu => (hall u hu).1, hT, hεd _ hyb⟩

end CollinearScattering.OutgoingC1
