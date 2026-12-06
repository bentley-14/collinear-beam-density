/-
Members of the family near a member.

* `Xst ΨL s χ`: the physical state at the entrance with parameters `(s, χ)`.
* `member_of_forward`: if the forward motion from `Xst ΨL s χ` exists for all time with pairwise
  distinct outgoing velocities, then `(s, χ)` is in the domain of the family: the box orbit is
  extended a little, reversed, reconstructed back to the Lagrange collision
  (`CollisionMember.exists_collision`), and glued to the forward motion.
* `eventually_member`: every `(s, χ)` near a member `(s₀, χ₀)` strictly inside the box is a
  member, with outcome `outV (Xst ΨL s χ)`.
-/
import CollinearScattering.CollisionMember

open Filter Topology Set Metric

namespace CollinearScattering.CollisionFamily

open Reduced GlobalGluing LagrangeEjection EjectionFamily FullImage FlowDeriv NewtonFlow
  OutgoingC1 CollisionOrbit CollisionMember

noncomputable section

/-- The physical state at the entrance with parameters `(s, χ)`. -/
def Xst (ΨL : LagrangeFrame.E3 → LagrangeFrame.E3) (s : LagrangeFrame.E3) (χ : ℝ) : Cfg × Cfg :=
  (reconQ (revLin (boxPt ΨL s)) (Complex.exp (χ * Complex.I)),
    reconP (revLin (boxPt ΨL s)) (Complex.exp (χ * Complex.I)))

/-- The reduced orbit of the ejection before the entrance (`τ ≤ 0`), from the box orbit
(constant for `τ ≥ 0`). -/
def yb (ρL : ℝ) (ΨL : LagrangeFrame.E3 → LagrangeFrame.E3) (s : LagrangeFrame.E3) :
    ℝ → Fin 6 → ℝ :=
  fun τ => revLin (borb ρL ΨL s (max (-τ) 0))

/-- The first Jacobi vector along it, `exp (i χ)` at the entrance. -/
def Zb (ρL : ℝ) (ΨL : LagrangeFrame.E3 → LagrangeFrame.E3) (s : LagrangeFrame.E3) (χ : ℝ) :
    ℝ → ℂ :=
  jacobiAlong (yb ρL ΨL s) 0 (Complex.exp (χ * Complex.I))

lemma jacobiAlong_congr {y y' : ℝ → Fin 6 → ℝ} (h : ∀ τ ≤ 0, y τ = y' τ) (c : ℂ) {τ : ℝ}
    (hτ : τ ≤ 0) : jacobiAlong y 0 c τ = jacobiAlong y' 0 c τ := by
  unfold jacobiAlong
  congr 2
  refine intervalIntegral.integral_congr fun σ hσ => ?_
  rw [Set.mem_uIcc] at hσ
  have : σ ≤ 0 := by rcases hσ with h1 | h1 <;> linarith [h1.1, h1.2]
  show (State.ofVec (y σ)).β₁ = (State.ofVec (y' σ)).β₁
  rw [h σ this]

/-! ## The forward flow as a motion -/

lemma flow_eq_sol {X : Cfg × Cfg} {U' : ℝ} {Y : ℝ → Cfg × Cfg}
    (hY : IsSolIn nfield Ufree 0 U' Y) (hY0 : Y 0 = X) {v : ℝ} (hv : v ∈ Icc 0 U') :
    flow nfield Ufree 0 v X = Y v := by
  have hYv : IsSolIn nfield Ufree 0 v Y :=
    ⟨fun t ht => hY.1 t ⟨ht.1, ht.2.trans hv.2⟩, fun t ht => hY.2 t ⟨ht.1, ht.2.trans hv.2⟩⟩
  exact fsol_eqOn isOpen_Ufree contDiffOn_nfield hYv hY0 v ⟨hv.1, le_rfl⟩

lemma flow_hasDerivAt {X : Cfg × Cfg} (hX : ∀ u, 0 ≤ u → X ∈ Good nfield Ufree 0 u) {u : ℝ}
    (hu : 0 < u) :
    HasDerivAt (fun u => flow nfield Ufree 0 u X) (nfield (flow nfield Ufree 0 u X)) u ∧
      flow nfield Ufree 0 u X ∈ Ufree := by
  obtain ⟨hY0, hY⟩ := fsol_spec (hX (u + 1) (by linarith))
  set Y := fsol nfield Ufree 0 (u + 1) X
  have heq : ∀ v ∈ Icc 0 (u + 1), flow nfield Ufree 0 v X = Y v := fun v hv =>
    flow_eq_sol hY hY0 hv
  have hu' : u ∈ Icc 0 (u + 1) := ⟨hu.le, by linarith⟩
  rw [heq u hu']
  refine ⟨(hY.1 u hu').congr_of_eventuallyEq ?_, hY.2 u hu'⟩
  filter_upwards [Ioo_mem_nhds hu (show u < u + 1 by linarith)] with v hv
  exact heq v ⟨hv.1.le, hv.2.le⟩

lemma flow_zero {X : Cfg × Cfg} (hX : ∀ u, 0 ≤ u → X ∈ Good nfield Ufree 0 u) :
    flow nfield Ufree 0 0 X = X := by
  obtain ⟨hY0, hY⟩ := fsol_spec (hX 1 zero_le_one)
  rw [flow_eq_sol hY hY0 ⟨le_rfl, zero_le_one⟩, hY0]

lemma isSolIn_of_newtonAt {Q P : ℝ → Cfg} {a b : ℝ} (h : ∀ t ∈ Icc a b, NewtonAt Q P t) :
    IsSolIn nfield Ufree a b (fun t => (Q t, P t)) := by
  refine ⟨fun t ht => ?_, fun t ht => (h t ht).free⟩
  have h1 : HasDerivAt Q (P t) t := hasDerivAt_pi.2 fun i => (h t ht).vel i
  have h2 : HasDerivAt P (accel 1 (fun _ => 1) (Q t)) t :=
    hasDerivAt_pi.2 fun i => (h t ht).newton i
  exact h1.prodMk h2

lemma jacobi_shift {q p Q P : ℝ → Fin 3 → Pt} {t t' : ℝ} (hq : q t = Q t') (hp : p t = P t') :
    redVec q p t = redVec Q P t' ∧ jacobiZ₁ q t = jacobiZ₁ Q t' ∧
      jacobiZ₂ q t = jacobiZ₂ Q t' := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [redVec, jacobiZ₁, jacobiZ₂, hq, hp]

lemma sum_three (x : Fin 3 → Pt) : ∑ i, x i = x 0 + x 1 + x 2 := Fin.sum_univ_three x

/-! ## Members from forward motions -/

/-- **A box point whose forward motion is hyperbolic is a member.** -/
theorem member_of_forward {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hBL : LBox ℓL LL ρL ΦL ΨL) {s : LagrangeFrame.E3}
    (hs : ‖s‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL) (χ : ℝ)
    (hX : ∀ u, 0 ≤ u → Xst ΨL s χ ∈ Good nfield Ufree 0 u)
    (hXl : Tendsto (fun u => (flow nfield Ufree 0 u (Xst ΨL s χ)).2) atTop
      (𝓝 (outV (Xst ΨL s χ))))
    (hXd : ∀ i j, i ≠ j → outV (Xst ΨL s χ) i ≠ outV (Xst ΨL s χ) j) :
    ∃ q p : ℝ → Fin 3 → Pt, IsMember ΨL s χ q p ∧ Out ΨL s χ = outV (Xst ΨL s χ) ∧
      NewtonOn 1 (fun _ => 1) q p (Ioi 0) ∧
      ∃ tt : ℝ → ℝ, StrictMonoOn tt (Iic 0) ∧ Tendsto tt atBot (𝓝 0) ∧
        (∀ τ ≤ 0, 0 < tt τ ∧
          HasDerivAt tt (bigR (Zb ρL ΨL s χ τ)
            ((State.ofVec (yb ρL ΨL s τ)).ζ * Zb ρL ΨL s χ τ)) τ ∧
          q (tt τ) = reconQ (yb ρL ΨL s τ) (Zb ρL ΨL s χ τ) ∧
          p (tt τ) = reconP (yb ρL ΨL s τ) (Zb ρL ΨL s χ τ)) ∧
        q (tt 0) = (Xst ΨL s χ).1 ∧ p (tt 0) = (Xst ΨL s χ).2 := by
  obtain ⟨η, hη, y, hyb, hyd⟩ := borb_extend hBL hs
  set ye : ℝ → Fin 6 → ℝ := fun τ => revLin (y (-τ)) with hye
  have hyed : ∀ τ < η, HasDerivAt ye (fieldVec (ye τ)) τ ∧ (State.ofVec (ye τ)).Regular := by
    intro τ hτ
    have hτ' : -η < -τ := by linarith
    refine ⟨?_, ?_⟩
    · have h1 : HasDerivAt (fun τ => y (-τ)) (-(fieldVec (y (-τ)))) τ :=
        Cone.hasDerivAt_comp_neg (hyd (-τ) hτ').1
      have h2 := (LinearMap.toContinuousLinearMap revLin).hasFDerivAt.comp_hasDerivAt τ h1
      refine h2.congr_deriv ?_
      show revLin (-(fieldVec (y (-τ)))) = fieldVec (revLin (y (-τ)))
      rw [map_neg, fieldVec_revLin]
    · show (State.ofVec (revLin (y (-τ)))).Regular
      rw [ofVec_revLin]
      exact (hyd (-τ) hτ').2
  have hκ := kap_pos hBL
  have hK : 0 ≤ Cw * (1 + LL) * ‖s‖ := by
    have := hBL.hL; have := Cw_nonneg; positivity
  have hnear : ∀ τ ≤ 0, ‖ye τ - Ep‖ ≤ Cw * (1 + LL) * ‖s‖ * Real.exp (kap ℓL LL * τ) := by
    intro τ hτ
    have h := borb_near hBL hs (τ := -τ) (by linarith)
    rw [← hyb (-τ) (by linarith)] at h
    show ‖revLin (y (-τ)) - revLin Lminus.toVec‖ ≤ _
    rw [← map_sub, norm_revLin]
    rwa [neg_mul_neg] at h
  have hc : Complex.exp (χ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨Tm, Tb, Q, P, hTm, hTb, hN, hQ0, hP0, hred0, hZ0, hcoll, hζ, T, hTmono, hT0, hTlim,
    hTd, hTrec, hTb'⟩ := exists_collision hη hκ hK hyed hnear hc
  have hye0 : ye 0 = revLin (boxPt ΨL s) := by
    show revLin (y (-0)) = _
    rw [neg_zero, hyb 0 le_rfl, borb_zero hBL hs]
  have hX0 : Xst ΨL s χ = (Q 0, P 0) := by
    rw [hQ0, hP0, hye0]; rfl
  set ts := -Tm with hts
  have hts0 : 0 < ts := by linarith
  set X := Xst ΨL s χ
  -- the two pieces
  set U : Set ℝ := Ioo 0 (Tb - Tm)
  set V : Set ℝ := Ioi ts
  have hU : NewtonOn 1 (fun _ => 1) (fun t => Q (t + Tm)) (fun t => P (t + Tm)) U := by
    intro t ht
    have h := (hN (t + Tm) ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
    exact ⟨h.free, fun i => HasDerivAt.comp_add_const t Tm (h.vel i),
      fun i => HasDerivAt.comp_add_const t Tm (h.newton i)⟩
  have hV : NewtonOn 1 (fun _ => 1) (fun t => (flow nfield Ufree 0 (t - ts) X).1)
      (fun t => (flow nfield Ufree 0 (t - ts) X).2) V := by
    intro t ht
    have ht' : 0 < t - ts := by have : ts < t := ht; linarith
    obtain ⟨hd, hfree⟩ := flow_hasDerivAt hX ht'
    have hd' := HasDerivAt.comp_sub_const t ts hd
    have h1 := (hasFDerivAt_fst.comp_hasDerivAt t hd')
    have h2 := (hasFDerivAt_snd.comp_hasDerivAt t hd')
    refine ⟨hfree, fun i => ?_, fun i => ?_⟩
    · exact (hasDerivAt_pi.1 h1) i
    · exact (hasDerivAt_pi.1 h2) i
  -- agreement
  set ε := Tb / 2 with hε
  have hε0 : 0 < ε := by linarith
  have hagree : flow nfield Ufree 0 ε X = (Q ε, P ε) := by
    have hsol := isSolIn_of_newtonAt (Q := Q) (P := P) (a := 0) (b := ε) fun t ht =>
      (hN t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
    rw [flow_eq_sol hsol hX0.symm ⟨hε0.le, le_rfl⟩]
  have ht₁ : ts + ε ∈ U ∩ V :=
    ⟨⟨by linarith, by linarith⟩, show ts < ts + ε by linarith⟩
  have e1 : ts + ε + Tm = ε := by rw [hts]; ring
  have e2 : ts + ε - ts = ε := by ring
  obtain ⟨q, p, hNqp, hEU, hEV⟩ := glue (G := 1) (m := fun _ => 1) zero_le_one
    (fun _ => zero_le_one) isOpen_Ioo isOpen_Ioi
    (((convex_Ioo _ _).inter (convex_Ioi _)).isPreconnected) ht₁ hU hV
    (by show Q (ts + ε + Tm) = (flow nfield Ufree 0 (ts + ε - ts) X).1
        rw [e1, e2, hagree])
    (by show P (ts + ε + Tm) = (flow nfield Ufree 0 (ts + ε - ts) X).2
        rw [e1, e2, hagree])
  have hpos : ∀ t, 0 < t → t ∈ U ∪ V := by
    intro t ht
    by_cases h : t ≤ ts
    · exact Or.inl ⟨ht, by linarith⟩
    · exact Or.inr (show ts < t by linarith)
  have htsU : ts ∈ U := ⟨hts0, by linarith⟩
  have hqts : q ts = Q 0 := by rw [(hEU ts htsU).1]; show Q (ts + Tm) = Q 0; rw [hts]; ring_nf
  have hpts : p ts = P 0 := by rw [(hEU ts htsU).2]; show P (ts + Tm) = P 0; rw [hts]; ring_nf
  -- conservation
  have hPd : ∀ t, 0 < t → HasDerivAt (fun u => ∑ i, p u i) 0 t := by
    intro t ht
    have h1 := HasDerivAt.sum (u := Finset.univ) (A := fun i u => p u i)
      (A' := fun i => accel 1 (fun _ => 1) (q t) i) (fun i _ => (hNqp t (hpos t ht)).2.2 i)
    rwa [sum_accel_unit] at h1
  have hmom : ∀ t, 0 < t → ∑ i, p t i = 0 := by
    intro t ht
    rw [eq_of_hasDerivAt_zero_pos hPd ht hts0, sum_three, hpts]
    exact (hN 0 ⟨hTm, hTb⟩).2
  have hQd : ∀ t, 0 < t → HasDerivAt (fun u => ∑ i, q u i) 0 t := by
    intro t ht
    have h1 := HasDerivAt.sum (u := Finset.univ) (A := fun i u => q u i)
      (A' := fun i => p t i) (fun i _ => (hNqp t (hpos t ht)).2.1 i)
    rwa [hmom t ht] at h1
  have hcm : ∀ t, 0 < t → ∑ i, q t i = 0 := by
    intro t ht
    rw [eq_of_hasDerivAt_zero_pos hQd ht hts0, sum_three, hqts]
    exact (hN 0 ⟨hTm, hTb⟩).1.cm
  -- the limits
  have hshift : Tendsto (fun t => t + Tm) (𝓝[>] 0) (𝓝[>] Tm) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := ((continuous_add_const Tm).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [zero_add] at this
    · filter_upwards [self_mem_nhdsWithin] with t ht
      show Tm < t + Tm
      have : (0 : ℝ) < t := ht
      linarith
  have hnearU : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ U := Ioo_mem_nhdsGT (by linarith)
  have hns : MVBridge.IsEjectionNoShape 1 (fun _ => 1) q p (outV X) := by
    refine ⟨fun t ht => (hNqp t (hpos t ht)).1, fun t ht => (hNqp t (hpos t ht)).2.1,
      fun t ht => (hNqp t (hpos t ht)).2.2, fun i => ?_, fun i => ?_⟩
    · refine ((hcoll i).comp hshift).congr' ?_
      filter_upwards [hnearU] with t ht
      exact (congrFun (hEU t ht).1 i).symm
    · have h1 : Tendsto (fun t => t - ts) atTop atTop := tendsto_atTop_add_const_right _ _
        tendsto_id
      have h2 := (tendsto_pi_nhds.1 (hXl.comp h1)) i
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop ts] with t ht
      exact (congrFun (hEV t ht).2 i).symm
  have hEj : ShapeLimit.Ej q p (outV X) := ⟨hns, hmom, hcm⟩
  have hratio : Tendsto (fun t => jacobiZ₂ q t / jacobiZ₁ q t) (𝓝[>] 0) (𝓝 (-Complex.I)) := by
    refine (hζ.comp hshift).congr' ?_
    filter_upwards [hnearU] with t ht
    obtain ⟨-, h1, h2⟩ := jacobi_shift (hEU t ht).1 (hEU t ht).2
    show jacobiZ₂ Q (t + Tm) / jacobiZ₁ Q (t + Tm) = _
    rw [h1, h2]
  obtain ⟨ψ, hej⟩ := hEj.isEjection_lagrange hXd hratio
  have hbsum : ∑ i, outV X i = 0 := by
    have h1 : Tendsto (fun u => ∑ i, p u i) atTop (𝓝 (∑ i, outV X i)) :=
      tendsto_finsetSum _ fun i _ => hej.outgoing i
    have h2 : Tendsto (fun u => ∑ i, p u i) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      exact (hmom u hu).symm
    exact tendsto_nhds_unique h1 h2
  have hmem : IsMember ΨL s χ q p := by
    refine ⟨⟨ψ, outV X, hej, hbsum, hXd⟩, ⟨ts, hts0, ?_, ?_⟩⟩
    · obtain ⟨h1, -, -⟩ := jacobi_shift hqts hpts
      rw [LagrangeSide.redVec_negV, h1, hred0, hye0, revLin_revLin]
    · obtain ⟨-, h1, -⟩ := jacobi_shift hqts hpts
      rw [h1, hZ0]
  -- the representation before the entrance
  have hyy : ∀ τ ≤ 0, ye τ = yb ρL ΨL s τ := fun τ hτ => by
    show revLin (y (-τ)) = revLin (borb ρL ΨL s (max (-τ) 0))
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ -τ), hyb (-τ) (by linarith)]
  have hZZ : ∀ τ ≤ 0, jacobiAlong ye 0 (Complex.exp (χ * Complex.I)) τ = Zb ρL ΨL s χ τ :=
    fun τ hτ => jacobiAlong_congr hyy _ hτ
  have hTpos : ∀ τ ≤ 0, Tm < T τ := fun τ hτ => lt_of_lim hTmono hTlim (by linarith)
  have hTle : ∀ τ ≤ 0, T τ ≤ 0 := fun τ hτ => by
    rw [← hT0]; exact hTmono.monotoneOn (show τ < η by linarith) (show (0 : ℝ) < η from hη) hτ
  have hUτ : ∀ τ ≤ 0, T τ - Tm ∈ U := fun τ hτ =>
    ⟨by linarith [hTpos τ hτ], by linarith [hTle τ hτ]⟩
  refine ⟨q, p, hmem, Out_eq hmem hej, hNqp.mono fun t ht => hpos t ht,
    fun τ => T τ - Tm, fun a ha b hb hab => ?_, ?_, fun τ hτ => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact sub_lt_sub_right (hTmono (show a < η by linarith [show a ≤ 0 from ha])
      (show b < η by linarith [show b ≤ 0 from hb]) hab) Tm
  · have := hTlim.sub_const Tm
    rwa [sub_self] at this
  · linarith [hTpos τ hτ]
  · have := (hTd τ (by linarith)).sub_const Tm
    rwa [hZZ τ hτ, hyy τ hτ] at this
  · rw [(hEU _ (hUτ τ hτ)).1, sub_add_cancel, (hTrec τ (by linarith)).1, hZZ τ hτ, hyy τ hτ]
  · rw [(hEU _ (hUτ τ hτ)).2, sub_add_cancel, (hTrec τ (by linarith)).2, hZZ τ hτ, hyy τ hτ]
  · show q (T 0 - Tm) = X.1
    rw [hT0, zero_sub, ← hts, hqts, hX0]
  · show p (T 0 - Tm) = X.2
    rw [hT0, zero_sub, ← hts, hpts, hX0]

/-! ## Members near a member -/

lemma continuousAt_Ψ {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hBL : LBox ℓL LL ρL ΦL ΨL) {s₀ : LagrangeFrame.E3}
    (hs₀ : ‖s₀‖ + ℓL * ρL / LagrangeFrame.bL < ρL) : ContinuousAt ΨL s₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hr : 0 < ρL - ℓL * ρL / LagrangeFrame.bL - ‖s₀‖ := by linarith
  have hLL : 0 ≤ LL := hBL.hL.le
  refine ⟨min (ρL - ℓL * ρL / LagrangeFrame.bL - ‖s₀‖) (ε / (LL + 1)),
    lt_min hr (by positivity), fun {s} hs => ?_⟩
  have hs1 : dist s s₀ < ρL - ℓL * ρL / LagrangeFrame.bL - ‖s₀‖ :=
    lt_of_lt_of_le hs (min_le_left _ _)
  have hs2 : dist s s₀ < ε / (LL + 1) := lt_of_lt_of_le hs (min_le_right _ _)
  rw [dist_eq_norm] at hs1 hs2 ⊢
  have hadm : ‖s‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL := by
    have := norm_sub_norm_le s s₀
    linarith
  calc ‖ΨL s - ΨL s₀‖ ≤ LL * ‖s - s₀‖ := hBL.Ψlip s s₀ hadm hs₀.le
    _ ≤ (LL + 1) * ‖s - s₀‖ := by nlinarith [norm_nonneg (s - s₀)]
    _ < (LL + 1) * (ε / (LL + 1)) := mul_lt_mul_of_pos_left hs2 (by linarith)
    _ = ε := by field_simp

lemma continuousAt_Xst {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hBL : LBox ℓL LL ρL ΦL ΨL) {s₀ : LagrangeFrame.E3}
    (hs₀ : ‖s₀‖ + ℓL * ρL / LagrangeFrame.bL < ρL) (χ₀ : ℝ) :
    ContinuousAt (fun z : LagrangeFrame.E3 × ℝ => Xst ΨL z.1 z.2) (s₀, χ₀) := by
  have hb : ContinuousAt (fun z : LagrangeFrame.E3 × ℝ => revLin (boxPt ΨL z.1)) (s₀, χ₀) := by
    have h1 : ContinuousAt (fun z : LagrangeFrame.E3 × ℝ => (ΨL z.1, z.1)) (s₀, χ₀) :=
      ((continuousAt_Ψ hBL hs₀).comp continuousAt_fst).prodMk continuousAt_fst
    have h2 : Continuous (fun w : LagrangeFrame.E3 × LagrangeFrame.E3 =>
        revLin (Lminus.toVec + LagrangeFrame.frame.symm w)) :=
      (LinearMap.continuous_of_finiteDimensional revLin).comp
        (continuous_const.add LagrangeFrame.frame.symm.continuous)
    exact h2.continuousAt.comp h1
  have he : Continuous (fun z : LagrangeFrame.E3 × ℝ => Complex.exp (z.2 * Complex.I)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
      continuous_const)
  have hr := continuousAt_recon (w₀ := revLin (boxPt ΨL s₀))
    (z₀ := Complex.exp (χ₀ * Complex.I)) (Complex.exp_ne_zero _)
  have h3 : ContinuousAt (fun z : LagrangeFrame.E3 × ℝ =>
      (revLin (boxPt ΨL z.1), Complex.exp (z.2 * Complex.I))) (s₀, χ₀) :=
    hb.prodMk he.continuousAt
  exact ContinuousAt.comp_of_eq hr h3 rfl

/-- **Members near a member.** -/
theorem eventually_member {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hBL : LBox ℓL LL ρL ΦL ΨL) {s₀ : LagrangeFrame.E3} {χ₀ : ℝ} {q₀ p₀ : ℝ → Fin 3 → Pt}
    (hmem : IsMember ΨL s₀ χ₀ q₀ p₀) (hs₀ : ‖s₀‖ + ℓL * ρL / LagrangeFrame.bL < ρL) :
    ∀ᶠ z in 𝓝 (s₀, χ₀), ‖z.1‖ + ℓL * ρL / LagrangeFrame.bL < ρL ∧
      (∀ u, 0 ≤ u → Xst ΨL z.1 z.2 ∈ Good nfield Ufree 0 u) ∧
      Tendsto (fun u => (flow nfield Ufree 0 u (Xst ΨL z.1 z.2)).2) atTop
        (𝓝 (outV (Xst ΨL z.1 z.2))) ∧
      ∀ i j, i ≠ j → outV (Xst ΨL z.1 z.2) i ≠ outV (Xst ΨL z.1 z.2) j := by
  obtain ⟨ψ, b, hej, -, hd⟩ := hmem.ejection
  obtain ⟨ts, hts, hq, hp⟩ := hmem.state
  have hfree : ∀ t, ts ≤ t → ∀ i j, i ≠ j → q₀ t i ≠ q₀ t j := fun t ht =>
    hej.collisionFree t (by linarith)
  have hv : ∀ t, ts ≤ t → HasDerivAt q₀ (p₀ t) t := fun t ht =>
    hasDerivAt_pi.2 fun i => hej.velocity t (by linarith) i
  have hn : ∀ t, ts ≤ t → HasDerivAt p₀ (accel 1 (fun _ => 1) (q₀ t)) t := fun t ht =>
    hasDerivAt_pi.2 fun i => hej.newton t (by linarith) i
  have hout : Tendsto p₀ atTop (𝓝 b) := tendsto_pi_nhds.2 hej.outgoing
  obtain ⟨-, -, -, hev⟩ := outgoing_hasFDerivAt hfree hv hn hout hd
  have hX : (q₀ ts, p₀ ts) = Xst ΨL s₀ χ₀ := by rw [hq, hp]; rfl
  rw [hX] at hev
  have h1 := (continuousAt_Xst hBL hs₀ χ₀).eventually hev
  have h2 : ∀ᶠ z in 𝓝 (s₀, χ₀), ‖(z : LagrangeFrame.E3 × ℝ).1‖ + ℓL * ρL / LagrangeFrame.bL
      < ρL :=
    ((continuous_fst.norm.add continuous_const).continuousAt).eventually_lt
      continuousAt_const hs₀
  filter_upwards [h1, h2] with z hz1 hz2
  exact ⟨hz2, hz1⟩

end

end CollinearScattering.CollisionFamily
