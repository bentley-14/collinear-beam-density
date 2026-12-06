/-
**Statement T.** At a member of the family strictly inside the box, with `boxPt ΨL s₀ 2 ≠ 0`,
every vector `v` in the kernel of the derivative of the outcome map is represented by a kernel
field, zero only if `v` is.

Let `X' t = (q' t, p' t)` be the member, `ts` its entrance time, `V = DX v` and `W` the
solution of the variational equation with `W ts = V`. Along `z_n = z₀ + h_n v` the members have
entrance times `ts_n` with `|ts_n - ts| = O(h_n)` (`Rep.tt0_sub`); along a subsequence
`(ts_n - ts) / h_n → c`. The field is `K = W - c • nfield ∘ X'` (the time translation field is a
solution of the variational equation).

* For `t < ts` the reversed flow from `Xst z_n` over `ts - t` gives the state of the member `n`
  at the time `t + (ts_n - ts)`, so its difference quotients tend to `W t` (`quotient_limit`).
  Subtracting the difference quotient of `q'` (`slope_limit`), the quotients of the positions
  at equal time tend to `(K t).1`, and they are bounded by `C t^(2/3)` uniformly in `n`
  (`Rep.pos_sub_time`).
* Forward, `K (ts + u) = dflow u (K ts)`, so the velocity part tends to
  `DV (K ts) = DV V - c DV (nfield (X' ts)) = 0`: `DV V = 0` is the kernel condition, and
  `DV (nfield (X' ts)) = 0` because `outV` is constant along the motion.
* If `(K t).1 = 0` for all `t > 0` then `K ts = 0`, so `V = c • nfield (Xst ΨL s₀ χ₀)` and
  `v = 0` by `TangentInj.eq_zero_of_dX`.
-/
import CollinearScattering.TangentInj
import CollinearScattering.TangentDerivative
import CollinearScattering.CollisionEstimates2

open Filter Topology Set

namespace CollinearScattering.TangentKernel

open Reduced GlobalGluing LagrangeEjection EjectionFamily FullImage FlowDeriv NewtonFlow
  OutgoingC1 CollisionOrbit CollisionMember CollisionFamily CollisionEstimates TangentInj

noncomputable section

/-! ## Sums of the bodies -/

def S1 : (Cfg × Cfg) →L[ℝ] Pt := ∑ i : Fin 3, (pr i).comp (ContinuousLinearMap.fst ℝ Cfg Cfg)
def S2 : (Cfg × Cfg) →L[ℝ] Pt := ∑ i : Fin 3, (pr i).comp (ContinuousLinearMap.snd ℝ Cfg Cfg)

lemma S1_apply (X : Cfg × Cfg) : S1 X = ∑ i, X.1 i := by simp [S1, pr]
lemma S2_apply (X : Cfg × Cfg) : S2 X = ∑ i, X.2 i := by simp [S2, pr]

lemma sum_fderiv_snd {X : Cfg × Cfg} (hX : X ∈ Ufree) (V : Cfg × Cfg) :
    ∑ i, (fderiv ℝ nfield X V).2 i = 0 := by
  have hd : HasFDerivAt nfield (fderiv ℝ nfield X) X :=
    ((contDiffAt_nfield hX).differentiableAt (by norm_num)).hasFDerivAt
  have h1 := S2.hasFDerivAt.comp X hd
  have h0 : (⇑S2 ∘ nfield) = fun _ => (0 : Pt) := by
    funext Y
    simp only [Function.comp, S2_apply, nfield]
    exact sum_accel_unit _
  rw [h0] at h1
  have h2 := h1.unique (hasFDerivAt_const (0 : Pt) X)
  have h3 := congrArg (fun L : (Cfg × Cfg) →L[ℝ] Pt => L V) h2
  simpa [S2_apply] using h3

lemma sum_fderiv_fst {X : Cfg × Cfg} (hX : X ∈ Ufree) (V : Cfg × Cfg) :
    ∑ i, (fderiv ℝ nfield X V).1 i = ∑ i, V.2 i := by
  rw [fderiv_nfield hX]; rfl

lemma Xst_centred (ΨL : LagrangeFrame.E3 → LagrangeFrame.E3) (s : LagrangeFrame.E3) (χ : ℝ) :
    S1 (Xst ΨL s χ) = 0 ∧ S2 (Xst ΨL s χ) = 0 := by
  rw [S1_apply, S2_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  exact ⟨bodies_cm _ _, bodies_cm _ _⟩

/-! ## Solutions of the variational equation along a motion -/

section Orbit

variable {X₀ : ℝ → Cfg × Cfg}

lemma orbit_of_newtonOn {q p : ℝ → Cfg} (h : NewtonOn 1 (fun _ => 1) q p (Ioi 0)) :
    ∀ t > 0, HasDerivAt (fun s => (q s, p s)) (nfield (q t, p t)) t ∧ (q t, p t) ∈ Ufree :=
  fun t ht => ⟨(hasDerivAt_pi.2 (h t ht).2.1).prodMk (hasDerivAt_pi.2 (h t ht).2.2), (h t ht).1⟩

variable (hX : ∀ t > 0, HasDerivAt X₀ (nfield (X₀ t)) t ∧ X₀ t ∈ Ufree)
include hX

lemma exists_jacobi {t₁ : ℝ} (ht₁ : 0 < t₁) (V : Cfg × Cfg) :
    ∃ W : ℝ → Cfg × Cfg, W t₁ = V ∧ ∀ t > 0, HasDerivAt W (fderiv ℝ nfield (X₀ t) (W t)) t := by
  have hfd : ContinuousOn (fderiv ℝ nfield) Ufree :=
    contDiffOn_nfield.continuousOn_fderiv_of_isOpen isOpen_Ufree (by norm_num)
  have hc : Continuous fun σ => X₀ (Real.exp σ) :=
    continuous_iff_continuousAt.2 fun σ =>
      (hX _ (Real.exp_pos σ)).1.continuousAt.comp Real.continuous_exp.continuousAt
  have hM : Continuous fun σ => Real.exp σ • fderiv ℝ nfield (X₀ (Real.exp σ)) :=
    Real.continuous_exp.smul (hfd.comp_continuous hc fun σ => (hX _ (Real.exp_pos σ)).2)
  obtain ⟨Y, hY0, hY⟩ := FlowTaylor.exists_linear_solution hM (Real.log t₁) V
  refine ⟨fun t => Y (Real.log t), hY0, fun t ht => ?_⟩
  have h1 := (hY (Real.log t)).scomp t (Real.hasDerivAt_log ht.ne')
  refine h1.congr_deriv ?_
  simp only [Real.exp_log ht, ContinuousLinearMap.smul_apply, smul_smul, inv_mul_cancel₀ ht.ne',
    one_smul]

lemma nfield_jacobi {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => nfield (X₀ s)) (fderiv ℝ nfield (X₀ t) (nfield (X₀ t))) t :=
  ((contDiffAt_nfield (hX t ht).2).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    (hX t ht).1

lemma centred_of {K : ℝ → Cfg × Cfg} (hK : ∀ t > 0, HasDerivAt K (fderiv ℝ nfield (X₀ t) (K t)) t)
    {t₁ : ℝ} (ht₁ : 0 < t₁) (h1 : S1 (K t₁) = 0) (h2 : S2 (K t₁) = 0) {t : ℝ} (ht : 0 < t) :
    S1 (K t) = 0 := by
  have hd2 : ∀ s, 0 < s → HasDerivAt (fun s => S2 (K s)) 0 s := fun s hs => by
    have := S2.hasFDerivAt.comp_hasDerivAt s (hK s hs)
    rw [S2_apply, sum_fderiv_snd (hX s hs).2] at this
    exact this
  have hc2 : ∀ s, 0 < s → S2 (K s) = 0 := fun s hs => by
    rw [eq_of_hasDerivAt_zero_pos hd2 hs ht₁, h2]
  have hd1 : ∀ s, 0 < s → HasDerivAt (fun s => S1 (K s)) 0 s := fun s hs => by
    have := S1.hasFDerivAt.comp_hasDerivAt s (hK s hs)
    rw [S1_apply, sum_fderiv_fst (hX s hs).2, ← S2_apply, hc2 s hs] at this
    exact this
  rw [eq_of_hasDerivAt_zero_pos hd1 ht ht₁, h1]

lemma DV_nfield {ts : ℝ} (hts : 0 < ts) {DV : (Cfg × Cfg) →L[ℝ] Cfg}
    (hDV : HasFDerivAt outV DV (X₀ ts)) {b : Cfg} (hc : ∀ t > 0, outV (X₀ t) = b) :
    DV (nfield (X₀ ts)) = 0 := by
  have h1 := hDV.comp_hasDerivAt ts (hX ts hts).1
  have h2 : HasDerivAt (outV ∘ X₀) 0 ts :=
    (hasDerivAt_const ts b).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hts] with t ht
      exact hc t ht)
  exact h1.unique h2

lemma fwd_dflow {W : ℝ → Cfg × Cfg} (hW : ∀ t > 0, HasDerivAt W (fderiv ℝ nfield (X₀ t) (W t)) t)
    {ts u : ℝ} (hts : 0 < ts) (hu : 0 ≤ u) :
    dflow nfield Ufree 0 u (X₀ ts) (W ts) = W (ts + u) := by
  have hy : IsSolIn nfield Ufree 0 u (fun σ => X₀ (ts + σ)) :=
    ⟨fun σ hσ => HasDerivAt.comp_const_add ts σ (hX _ (by linarith [hσ.1])).1,
      fun σ hσ => (hX _ (by linarith [hσ.1])).2⟩
  have h0 : (fun σ => X₀ (ts + σ)) 0 = X₀ ts := by simp
  have heq := fsol_eqOn isOpen_Ufree contDiffOn_nfield hy h0
  rw [dflow_eq_of_variation isOpen_Ufree contDiffOn_nfield hu ⟨_, h0, hy⟩
    (w := fun σ => W (ts + σ)) (fun σ hσ => by
      rw [heq σ hσ]; exact HasDerivAt.comp_const_add ts σ (hW _ (by linarith [hσ.1])))
    (by simp)]

lemma jd_tendsto {K : ℝ → Cfg × Cfg}
    (hK : ∀ t > 0, HasDerivAt K (fderiv ℝ nfield (X₀ t) (K t)) t) {ts : ℝ} (hts : 0 < ts)
    {DV : (Cfg × Cfg) →L[ℝ] Cfg}
    (hlim : ∀ V, Tendsto (fun u => (dflow nfield Ufree 0 u (X₀ ts) V).2) atTop (𝓝 (DV V))) :
    Tendsto (fun t => (K t).2) atTop (𝓝 (DV (K ts))) := by
  have h1 := (hlim (K ts)).comp (tendsto_atTop_add_const_right atTop (-ts) tendsto_id)
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop ts] with t ht
  simp only [Function.comp, id]
  rw [fwd_dflow hX hK hts (by linarith : (0 : ℝ) ≤ t + -ts)]
  congr 2
  ring

end Orbit

/-! ## Time reversal -/

def Rc : (Cfg × Cfg) →L[ℝ] (Cfg × Cfg) :=
  (ContinuousLinearMap.id ℝ Cfg).prodMap (-ContinuousLinearMap.id ℝ Cfg)

lemma Rc_apply (X : Cfg × Cfg) : Rc X = (X.1, -X.2) := rfl

lemma Rc_mem {X : Cfg × Cfg} (hX : X ∈ Ufree) : Rc X ∈ Ufree := by
  intro i j hij
  rw [Rc_apply]
  exact hX i j hij

lemma nfield_R (X : Cfg × Cfg) : nfield (Rc X) = -Rc (nfield X) := by
  simp [Rc_apply, nfield]

lemma fderiv_R {X : Cfg × Cfg} (hX : X ∈ Ufree) (U : Cfg × Cfg) :
    fderiv ℝ nfield (Rc X) (Rc U) = -Rc (fderiv ℝ nfield X U) := by
  rw [fderiv_nfield (Rc_mem hX), fderiv_nfield hX]
  simp [Rc_apply, dfield]

section Back

variable {X₀ : ℝ → Cfg × Cfg} (hX : ∀ t > 0, HasDerivAt X₀ (nfield (X₀ t)) t ∧ X₀ t ∈ Ufree)
include hX

lemma back_flow {ts t : ℝ} (ht : 0 < t) (hts : t ≤ ts) :
    Rc (X₀ ts) ∈ Good nfield Ufree 0 (ts - t) ∧
      flow nfield Ufree 0 (ts - t) (Rc (X₀ ts)) = Rc (X₀ t) ∧
      ∀ σ ∈ Icc 0 (ts - t), fsol nfield Ufree 0 (ts - t) (Rc (X₀ ts)) σ = Rc (X₀ (ts - σ)) := by
  have hy : IsSolIn nfield Ufree 0 (ts - t) (fun σ => Rc (X₀ (ts - σ))) := by
    refine ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩
    · have hpos : 0 < ts - σ := by linarith [hσ.2]
      have h1 := HasDerivAt.comp_const_sub ts σ (hX _ hpos).1
      have h2 := Rc.hasFDerivAt.comp_hasDerivAt σ h1
      exact h2.congr_deriv (by rw [map_neg, nfield_R])
    · have hpos : 0 < ts - σ := by linarith [hσ.2]
      exact Rc_mem (hX _ hpos).2
  have h0 : (fun σ => Rc (X₀ (ts - σ))) 0 = Rc (X₀ ts) := by simp
  have heq := fsol_eqOn isOpen_Ufree contDiffOn_nfield hy h0
  refine ⟨⟨_, h0, hy⟩, ?_, heq⟩
  show fsol nfield Ufree 0 (ts - t) (Rc (X₀ ts)) (ts - t) = _
  rw [heq (ts - t) ⟨by linarith, le_rfl⟩]
  simp

lemma back_dflow {W : ℝ → Cfg × Cfg}
    (hW : ∀ t > 0, HasDerivAt W (fderiv ℝ nfield (X₀ t) (W t)) t) {ts t : ℝ} (ht : 0 < t)
    (hts : t ≤ ts) :
    dflow nfield Ufree 0 (ts - t) (Rc (X₀ ts)) (Rc (W ts)) = Rc (W t) := by
  obtain ⟨hgood, -, heq⟩ := back_flow hX ht hts
  rw [dflow_eq_of_variation isOpen_Ufree contDiffOn_nfield (by linarith) hgood
    (w := fun σ => Rc (W (ts - σ))) (fun σ hσ => ?_) (by simp)]
  · simp
  · have hpos : 0 < ts - σ := by linarith [hσ.2]
    rw [heq σ hσ]
    have h1 := HasDerivAt.comp_const_sub ts σ (hW _ hpos)
    have h2 := Rc.hasFDerivAt.comp_hasDerivAt σ h1
    exact h2.congr_deriv (by rw [map_neg, fderiv_R (hX _ hpos).2])

/-- **Difference quotients through the reversed flow.** -/
lemma quotient_limit {W : ℝ → Cfg × Cfg}
    (hW : ∀ t > 0, HasDerivAt W (fderiv ℝ nfield (X₀ t) (W t)) t) {ts t : ℝ} (ht : 0 < t)
    (hts : t ≤ ts) {g : ℝ → Cfg × Cfg} (hg : HasDerivAt g (W ts) 0) (hg0 : g 0 = X₀ ts)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0)
    {X : ℕ → ℝ → Cfg × Cfg}
    (hXn : ∀ n, ∀ t > 0, HasDerivAt (X n) (nfield (X n t)) t ∧ X n t ∈ Ufree)
    {T : ℕ → ℝ} (hT : ∀ n, X n (T n) = g (h n)) (hpos : ∀ᶠ n in atTop, 0 < t + (T n - ts)) :
    Tendsto (fun n => (h n)⁻¹ • ((X n (t + (T n - ts))).1 - (X₀ t).1)) atTop (𝓝 (W t).1) := by
  obtain ⟨hgood, hflow0, -⟩ := back_flow hX ht hts
  have hdf := back_dflow hX hW ht hts
  have hF : HasFDerivAt (flow nfield Ufree 0 (ts - t))
      (dflow nfield Ufree 0 (ts - t) (Rc (X₀ ts))) (Rc (X₀ ts)) :=
    (hasStrictFDerivAt_flow isOpen_Ufree contDiffOn_nfield (by linarith) hgood).hasFDerivAt
  have hRg : HasDerivAt (fun k => Rc (g k)) (Rc (W ts)) 0 := Rc.hasFDerivAt.comp_hasDerivAt 0 hg
  have hf : HasDerivAt (fun k => flow nfield Ufree 0 (ts - t) (Rc (g k))) (Rc (W t)) 0 := by
    rw [← hdf]; exact hF.comp_hasDerivAt_of_eq 0 hRg (by rw [hg0])
  have hsl := hf.tendsto_slope_zero
  have hh' : Tendsto h atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hh, Eventually.of_forall hne⟩
  have h1 := (continuous_fst.tendsto _).comp (hsl.comp hh')
  have e : (Rc (W t)).1 = (W t).1 := by rw [Rc_apply]
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [hpos] with n hn
  have hb := (back_flow (hXn n) hn (by linarith : t + (T n - ts) ≤ T n)).2.1
  have e2 : T n - (t + (T n - ts)) = ts - t := by ring
  rw [e2, hT n] at hb
  simp only [Function.comp, zero_add]
  rw [hb, hg0, hflow0, Rc_apply, Rc_apply]
  simp

end Back

/-- **Difference quotients at a shifted time.** -/
lemma slope_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {f' : E}
    {t : ℝ} (hf : HasDerivAt f f' t) {h δ : ℕ → ℝ} {c : ℝ} (hne : ∀ n, h n ≠ 0)
    (hδ : Tendsto δ atTop (𝓝 0)) (hr : Tendsto (fun n => δ n / h n) atTop (𝓝 c)) :
    Tendsto (fun n => (h n)⁻¹ • (f (t + δ n) - f t)) atTop (𝓝 (c • f')) := by
  classical
  set S := Function.update (fun d : ℝ => d⁻¹ • (f (t + d) - f t)) 0 f' with hSdef
  have hS : ContinuousAt S 0 := continuousAt_update_same.2 hf.tendsto_slope_zero
  have e : S 0 = f' := by simp [S]
  have h1 : Tendsto (fun n => S (δ n)) atTop (𝓝 f') := by
    have := hS.tendsto.comp hδ
    rwa [e] at this
  refine (hr.smul h1).congr fun n => ?_
  by_cases h0 : δ n = 0
  · simp [h0]
  · simp only [S, Function.update_of_ne h0]
    rw [smul_smul]
    congr 1
    field_simp

/-! ## The members near the base point -/

section Members

variable {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}

lemma yb_at {s : LagrangeFrame.E3} {τ : ℝ} (hτ : τ ≤ 0) :
    yb ρL ΨL s τ = revLin (borb ρL ΨL s (-τ)) := by
  unfold yb; rw [max_eq_left (by linarith)]

lemma yb_cont (hBL : LBox ℓL LL ρL ΦL ΨL) {s : LagrangeFrame.E3}
    (hs : ‖s‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL) : Continuous (yb ρL ΨL s) := by
  refine continuous_iff_continuousAt.2 fun τ => ?_
  have h1 : ContinuousAt (fun τ : ℝ => max (-τ) 0) τ :=
    (continuous_neg.max continuous_const).continuousAt
  have h2 : ContinuousAt (borb ρL ΨL s) (max (-τ) 0) :=
    (borb_hasDerivAt hBL hs (le_max_right _ _)).continuousAt
  exact revCL.continuous.continuousAt.comp (ContinuousAt.comp (f := fun τ : ℝ => max (-τ) 0) h2 h1)

lemma yb_near (hBL : LBox ℓL LL ρL ΦL ΨL) {s s₀ : LagrangeFrame.E3}
    (hs : ‖s‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL) (hss : ‖s - s₀‖ ≤ 1) {τ : ℝ} (hτ : τ ≤ 0) :
    ‖yb ρL ΨL s τ - Ep‖ ≤ Cw * (1 + LL) * (‖s₀‖ + 1) * Real.exp (kap ℓL LL * τ) := by
  rw [yb_at hτ]
  show ‖revLin (borb ρL ΨL s (-τ)) - revLin Lminus.toVec‖ ≤ _
  rw [← map_sub, norm_revLin]
  have h1 := borb_near hBL hs (neg_nonneg.2 hτ)
  have e : -kap ℓL LL * -τ = kap ℓL LL * τ := by ring
  rw [e] at h1
  have hsn : ‖s‖ ≤ ‖s₀‖ + 1 := by have := norm_sub_norm_le s s₀; linarith
  have hc : 0 ≤ Cw * (1 + LL) := mul_nonneg Cw_nonneg (by linarith [hBL.hL])
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsn hc)
    (Real.exp_pos _).le)

lemma yb_sub (hBL : LBox ℓL LL ρL ΦL ΨL) {s s' : LagrangeFrame.E3}
    (hs : ‖s‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL) (hs' : ‖s'‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL)
    {τ : ℝ} (hτ : τ ≤ 0) :
    ‖yb ρL ΨL s τ - yb ρL ΨL s' τ‖ ≤ Cw * (1 + LL) * ‖s - s'‖ * Real.exp (kap ℓL LL * τ) := by
  rw [yb_at hτ, yb_at hτ, ← map_sub, norm_revLin]
  have h1 := borb_sub hBL hs hs' (neg_nonneg.2 hτ)
  have e : -kap ℓL LL * -τ = kap ℓL LL * τ := by ring
  rwa [e] at h1

lemma rep_near (hBL : LBox ℓL LL ρL ΦL ΨL) {s₀ : LagrangeFrame.E3} {z : LagrangeFrame.E3 × ℝ}
    (hz : ‖z.1‖ + ℓL * ρL / LagrangeFrame.bL < ρL ∧
      (∀ u, 0 ≤ u → Xst ΨL z.1 z.2 ∈ Good nfield Ufree 0 u) ∧
      Tendsto (fun u => (flow nfield Ufree 0 u (Xst ΨL z.1 z.2)).2) atTop
        (𝓝 (outV (Xst ΨL z.1 z.2))) ∧
      ∀ i j, i ≠ j → outV (Xst ΨL z.1 z.2) i ≠ outV (Xst ΨL z.1 z.2) j)
    (hzs : ‖z.1 - s₀‖ ≤ 1) :
    ∃ q p tt, Rep (yb ρL ΨL z.1) z.2 tt q p (Cw * (1 + LL) * (‖s₀‖ + 1)) (kap ℓL LL) ∧
      q (tt 0) = (Xst ΨL z.1 z.2).1 ∧ p (tt 0) = (Xst ΨL z.1 z.2).2 ∧
      IsMember ΨL z.1 z.2 q p := by
  obtain ⟨hz1, hX, hXl, hXd⟩ := hz
  obtain ⟨q, p, hmem, -, hN, tt, hmono, hlim, hall, hq0, hp0⟩ :=
    member_of_forward hBL hz1.le z.2 hX hXl hXd
  exact ⟨q, p, tt, ⟨yb_cont hBL hz1.le, fun τ hτ => yb_near hBL hz1.le hzs hτ, hmono, hlim,
    fun τ hτ => (hall τ hτ).1, fun τ hτ => (hall τ hτ).2.1, fun τ hτ => (hall τ hτ).2.2.1,
    fun τ hτ => (hall τ hτ).2.2.2, hN⟩, hq0, hp0, hmem⟩

end Members

lemma cT_nonneg {K κ : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ) : 0 ≤ cT K κ := by
  unfold cT; have := cD_nonneg hK hκ; have := lamC_pos; positivity

lemma cQ_nonneg {K κ : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ) : 0 ≤ cQ K κ := by
  have h1 : 0 ≤ cW K κ := by
    unfold cW; have := cV_nonneg (κ := κ) hK; have := r0_pos (K := K) (κ := κ); positivity
  have h2 := cT_nonneg hK hκ
  have h3 := cD_nonneg hK hκ
  have h4 := Kb_nonneg
  unfold cQ
  exact div_nonneg (by positivity) (Real.rpow_nonneg r0_pos.le _)

/-! ## Statement T -/

set_option maxHeartbeats 1000000 in
theorem tangent : TangentStatement := by
  intro ℓL LL ρL ΦL ΨL hBL s₀ χ₀ q p hmem hs₀ ha
  obtain ⟨DX, DV, hDX, hDV, hOut, hlim⟩ := TangentDerivative.out_hasFDerivAt hBL hmem hs₀
  refine ⟨DV.comp DX, hOut, fun v hv => ?_⟩
  have hv' : DV (DX v) = 0 := hv
  set κ := kap ℓL LL with hκdef
  have hκ : 0 < κ := kap_pos hBL
  have hLL : 0 ≤ LL := hBL.hL.le
  have hCw : 0 ≤ Cw * (1 + LL) := mul_nonneg Cw_nonneg (by linarith)
  set K := Cw * (1 + LL) * (‖s₀‖ + 1) with hKdef
  have hK : 0 ≤ K := mul_nonneg hCw (by positivity)
  have hev := eventually_member hBL hmem hs₀
  -- the base member
  obtain ⟨q', p', tt', hrep0', hq0, hp0, hmem0⟩ :=
    rep_near hBL (s₀ := s₀) (z := (s₀, χ₀)) hev.self_of_nhds (by simp)
  have hrep0 : Rep (yb ρL ΨL s₀) χ₀ tt' q' p' K κ := hrep0'
  set ts := tt' 0 with htsdef
  have hts : 0 < ts := hrep0.pos 0 le_rfl
  have hX' := orbit_of_newtonOn hrep0.newton
  have hX'ts : (q' ts, p' ts) = Xst ΨL s₀ χ₀ := Prod.ext hq0 hp0
  obtain ⟨W, hW0, hW⟩ := exists_jacobi hX' hts (DX v)
  obtain ⟨-, hEj⟩ := Ej_spec hmem0
  obtain ⟨ψ, b, hej, -, -⟩ := hmem0.ejection
  have hconst : ∀ t > 0, outV (q' t, p' t) = b := fun t ht =>
    outV_eq (fun s hs => hej.collisionFree s (by linarith))
      (fun s hs => hasDerivAt_pi.2 (hej.velocity s (by linarith)))
      (fun s hs => hasDerivAt_pi.2 (hej.newton s (by linarith))) (tendsto_pi_nhds.2 hej.outgoing)
  rw [← hX'ts] at hDV hlim
  have hDVN := DV_nfield hX' hts hDV hconst
  -- the sequence of parameters
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set C₁ := 1 + 2 * (Cw * (1 + LL)) / κ with hC₁def
  have hC₁ : 0 ≤ C₁ := by positivity
  set M := (C₁ + 1) * (‖v‖ + 1) with hMdef
  have hvM : ‖v‖ ≤ M := by nlinarith [norm_nonneg v]
  have hCvM : C₁ * ‖v‖ ≤ M := by nlinarith [norm_nonneg v]
  have hM : 0 < M := by positivity
  set m := min ε 1 with hmdef
  have hm : 0 < m := lt_min hε one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  have hmε : m ≤ ε := min_le_left _ _
  set η := m / (2 * M) with hηdef
  have hη : 0 < η := by positivity
  have hηM : η * M = m / 2 := by rw [hηdef]; field_simp
  set hs : ℕ → ℝ := fun n => η / (n + 1) with hsdef
  have hs_pos : ∀ n, 0 < hs n := fun n => by positivity
  have hs_le : ∀ n, hs n ≤ η := fun n =>
    div_le_self hη.le (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
  have hs_lim : Tendsto hs atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul η
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    simp only [hsdef]; ring
  have hsmall : ∀ n, hs n * ‖v‖ ≤ m / 2 ∧ C₁ * ‖v‖ * hs n ≤ m / 2 := fun n => by
    have h1 : hs n * M ≤ η * M := mul_le_mul_of_nonneg_right (hs_le n) hM.le
    have h2 := hs_pos n
    constructor <;> nlinarith
  set zs : ℕ → LagrangeFrame.E3 × ℝ := fun n => (s₀, χ₀) + hs n • v with hzsdef
  have hzs1 : ∀ n, (zs n).1 - s₀ = hs n • v.1 := fun n => by simp [hzsdef]
  have hzs2 : ∀ n, (zs n).2 - χ₀ = hs n * v.2 := fun n => by simp [hzsdef]
  have hn1 : ∀ n, ‖(zs n).1 - s₀‖ ≤ hs n * ‖v‖ := fun n => by
    rw [hzs1, norm_smul, Real.norm_of_nonneg (hs_pos n).le]
    exact mul_le_mul_of_nonneg_left (norm_fst_le v) (hs_pos n).le
  have hn2 : ∀ n, |(zs n).2 - χ₀| ≤ hs n * ‖v‖ := fun n => by
    rw [hzs2, abs_mul, abs_of_pos (hs_pos n)]
    have := norm_snd_le v
    rw [Real.norm_eq_abs] at this
    exact mul_le_mul_of_nonneg_left this (hs_pos n).le
  have hcond := fun n => hball (y := zs n) (by
    rw [dist_eq_norm]
    have : zs n - (s₀, χ₀) = hs n • v := by simp [hzsdef]
    rw [this, norm_smul, Real.norm_of_nonneg (hs_pos n).le]
    linarith [(hsmall n).1])
  have hex : ∀ n, ∃ Q P TT, Rep (yb ρL ΨL (zs n).1) (zs n).2 TT Q P K κ ∧
      Q (TT 0) = (Xst ΨL (zs n).1 (zs n).2).1 ∧ P (TT 0) = (Xst ΨL (zs n).1 (zs n).2).2 :=
    fun n => by
      obtain ⟨Q, P, TT, h1, h2, h3, -⟩ := rep_near hBL (s₀ := s₀) (hcond n)
        ((hn1 n).trans (by linarith [(hsmall n).1]))
      exact ⟨Q, P, TT, h1, h2, h3⟩
  choose Q P TT hrep hQ0 hP0 using hex
  -- the comparison with the base member
  set dn : ℕ → ℝ := fun n => Cw * (1 + LL) * ‖(zs n).1 - s₀‖ with hdndef
  have hdn0 : ∀ n, 0 ≤ dn n := fun n => mul_nonneg hCw (norm_nonneg _)
  have hdn : ∀ n, ∀ τ ≤ 0, ‖yb ρL ΨL (zs n).1 τ - yb ρL ΨL s₀ τ‖ ≤ dn n * Real.exp (κ * τ) :=
    fun n τ hτ => yb_sub hBL (hcond n).1.le hs₀.le hτ
  set B := C₁ * ‖v‖ with hBdef
  have hH : ∀ n, |(zs n).2 - χ₀| + 2 * dn n / κ ≤ B * hs n := fun n => by
    have h2 : dn n ≤ Cw * (1 + LL) * (hs n * ‖v‖) := mul_le_mul_of_nonneg_left (hn1 n) hCw
    have h3 : 2 * dn n / κ ≤ 2 * (Cw * (1 + LL) * (hs n * ‖v‖)) / κ :=
      div_le_div_of_nonneg_right (by linarith) hκ.le
    have e : B * hs n = hs n * ‖v‖ + 2 * (Cw * (1 + LL) * (hs n * ‖v‖)) / κ := by
      rw [hBdef, hC₁def]; field_simp
    linarith [hn2 n]
  have hH1 : ∀ n, |(zs n).2 - χ₀| + 2 * dn n / κ ≤ 1 := fun n =>
    (hH n).trans (by linarith [(hsmall n).2])
  have hcT := cT_nonneg hK hκ
  have hδ : ∀ n, |TT n 0 - ts| ≤ cT K κ * B * hs n := fun n => by
    have := (hrep n).tt0_sub hrep0 hκ hK (hdn0 n) (hdn n) (hH1 n)
    calc |TT n 0 - ts| ≤ cT K κ * (|(zs n).2 - χ₀| + 2 * dn n / κ) := this
      _ ≤ cT K κ * (B * hs n) := mul_le_mul_of_nonneg_left (hH n) hcT
      _ = cT K κ * B * hs n := by ring
  have hratio : ∀ n, (TT n 0 - ts) / hs n ∈ Metric.closedBall (0 : ℝ) (cT K κ * B) := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div,
      abs_of_pos (hs_pos n), div_le_iff₀ (hs_pos n)]
    exact hδ n
  obtain ⟨c, -, φ, hφ, hc⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hratio
  have hφlim : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hhφ : Tendsto (fun n => hs (φ n)) atTop (𝓝 0) := hs_lim.comp hφlim
  have hδφ : Tendsto (fun n => TT (φ n) 0 - ts) atTop (𝓝 0) := by
    refine squeeze_zero_norm (f := fun n => TT (φ n) 0 - ts)
      (a := fun n => cT K κ * B * hs (φ n)) (fun n => by rw [Real.norm_eq_abs]; exact hδ (φ n)) ?_
    have := hhφ.const_mul (cT K κ * B)
    rwa [mul_zero] at this
  -- the kernel field
  set Kf : ℝ → Cfg × Cfg := fun t => W t - c • nfield (q' t, p' t) with hKfdef
  have hKf : ∀ t > 0, HasDerivAt Kf (fderiv ℝ nfield (q' t, p' t) (Kf t)) t := fun t ht => by
    have := (hW t ht).sub ((nfield_jacobi hX' ht).const_smul c)
    refine this.congr_deriv ?_
    rw [hKfdef, map_sub, map_smul]
  have hKts : Kf ts = DX v - c • nfield (Xst ΨL s₀ χ₀) := by
    rw [hKfdef]; simp only; rw [hW0, hX'ts]
  have hS1DX : S1 (DX v) = 0 ∧ S2 (DX v) = 0 := by
    have key : ∀ S : (Cfg × Cfg) →L[ℝ] Pt,
        (∀ s χ, S (Xst ΨL s χ) = 0) → S (DX v) = 0 := fun S hS => by
      have h1 := S.hasFDerivAt.comp (s₀, χ₀) hDX
      have e : (⇑S ∘ fun z : LagrangeFrame.E3 × ℝ => Xst ΨL z.1 z.2) = fun _ => 0 :=
        funext fun z => hS z.1 z.2
      rw [e] at h1
      have h2 := h1.unique (hasFDerivAt_const (0 : Pt) (s₀, χ₀))
      have h3 := congrArg (fun L : (LagrangeFrame.E3 × ℝ) →L[ℝ] Pt => L v) h2
      simpa using h3
    exact ⟨key S1 fun s χ => (Xst_centred ΨL s χ).1, key S2 fun s χ => (Xst_centred ΨL s χ).2⟩
  refine ⟨fun t => (Kf t).1, fun t => (Kf t).2, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- deriv
    intro t ht i
    exact (jacobi_of_hasDerivAt (y := fun s => (q' s, p' s)) (hX' t ht).2 (hKf t ht)).1 i
  · -- jacobi
    intro t ht i
    have := (jacobi_of_hasDerivAt (y := fun s => (q' s, p' s)) (hX' t ht).2 (hKf t ht)).2 i
    rw [(hEj t ht).1]
    exact this
  · -- centred
    intro t ht
    show ∑ i, (1 : ℝ) • (Kf t).1 i = 0
    simp only [one_smul]
    rw [← S1_apply]
    refine centred_of hX' hKf hts ?_ ?_ ht
    · rw [hKts, map_sub, map_smul, hS1DX.1, S1_apply]
      show 0 - c • ∑ i, (Xst ΨL s₀ χ₀).2 i = 0
      rw [← S2_apply, (Xst_centred ΨL s₀ χ₀).2, smul_zero, sub_zero]
    · rw [hKts, map_sub, map_smul, hS1DX.2, S2_apply]
      show 0 - c • ∑ i, accel 1 (fun _ => 1) (Xst ΨL s₀ χ₀).1 i = 0
      rw [sum_accel_unit, smul_zero, sub_zero]
  · -- collision
    refine ⟨cQ K κ * B, min (r0 K κ) ts, lt_min r0_pos hts, fun t ht i => ?_⟩
    have ht0 : 0 < t := ht.1
    have htr : t < r0 K κ := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have htts : t < ts := lt_of_lt_of_le ht.2 (min_le_right _ _)
    have hshift : Tendsto (fun n => t + (TT (φ n) 0 - ts)) atTop (𝓝 t) := by
      simpa using hδφ.const_add t
    have hev1 : ∀ᶠ n in atTop, t + (TT (φ n) 0 - ts) ∈ Ioo 0 (r0 K κ) :=
      hshift (Ioo_mem_nhds ht0 htr)
    have hg : HasDerivAt (fun k : ℝ => Xst ΨL ((s₀, χ₀) + k • v).1 ((s₀, χ₀) + k • v).2)
        (W ts) 0 := by
      rw [hW0]
      have hd0 : HasFDerivAt (fun z : LagrangeFrame.E3 × ℝ => Xst ΨL z.1 z.2) DX
          ((s₀, χ₀) + (0 : ℝ) • v) := by rw [zero_smul, add_zero]; exact hDX
      exact hd0.comp_hasDerivAt (0 : ℝ) (line_hasDerivAt (s₀, χ₀) v)
    have hg0 : (fun k : ℝ => Xst ΨL ((s₀, χ₀) + k • v).1 ((s₀, χ₀) + k • v).2) 0
        = (q' ts, p' ts) := by
      rw [hX'ts]
      show Xst ΨL ((s₀, χ₀) + (0 : ℝ) • v).1 ((s₀, χ₀) + (0 : ℝ) • v).2 = Xst ΨL s₀ χ₀
      rw [zero_smul, add_zero]
    have hA := quotient_limit hX' hW ht0 htts.le hg hg0 hhφ (fun n => (hs_pos (φ n)).ne')
      (X := fun n s => (Q (φ n) s, P (φ n) s)) (fun n => orbit_of_newtonOn (hrep (φ n)).newton)
      (T := fun n => TT (φ n) 0) (fun n => by
        show (Q (φ n) (TT (φ n) 0), P (φ n) (TT (φ n) 0)) = Xst ΨL (zs (φ n)).1 (zs (φ n)).2
        exact Prod.ext (hQ0 (φ n)) (hP0 (φ n)))
      (hev1.mono fun n hn => hn.1)
    have hq'd : HasDerivAt q' (p' t) t := hasDerivAt_pi.2 (hrep0.newton t ht0).2.1
    have hE := slope_limit hq'd (fun n => (hs_pos (φ n)).ne') hδφ hc
    have hlimJ : Tendsto (fun n => (hs (φ n))⁻¹ •
        (Q (φ n) (t + (TT (φ n) 0 - ts)) - q' (t + (TT (φ n) 0 - ts)))) atTop
        (𝓝 ((Kf t).1)) := by
      have e : (Kf t).1 = (W t).1 - c • p' t := by
        show (W t - c • nfield (q' t, p' t)).1 = (W t).1 - c • p' t
        rw [Prod.fst_sub, Prod.smul_fst]; rfl
      rw [e]
      refine (hA.sub hE).congr fun n => ?_
      simp only
      rw [← smul_sub]
      congr 1
      abel
    have hnl := ((continuous_apply i).continuousAt.tendsto.comp hlimJ).norm
    have hbl : Tendsto (fun n => cQ K κ * B * (t + (TT (φ n) 0 - ts)) ^ ((2 : ℝ) / 3)) atTop
        (𝓝 (cQ K κ * B * t ^ ((2 : ℝ) / 3))) :=
      ((Real.continuousAt_rpow_const t _ (Or.inl ht0.ne')).tendsto.comp hshift).const_mul _
    have hcQ := cQ_nonneg hK hκ
    refine le_of_tendsto_of_tendsto hnl hbl ?_
    filter_upwards [hev1] with n hn
    set s := t + (TT (φ n) 0 - ts)
    have h1 := (hrep (φ n)).pos_sub_time hrep0 hκ hK (hdn0 _) (hdn _) (hH1 _) ⟨hn.1, hn.2.le⟩ i
    have hsp : 0 ≤ s ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hn.1.le _
    have h2 : cQ K κ * (|(zs (φ n)).2 - χ₀| + 2 * dn (φ n) / κ) * s ^ ((2 : ℝ) / 3)
        ≤ cQ K κ * (B * hs (φ n)) * s ^ ((2 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hH _) hcQ) hsp
    have hpos := hs_pos (φ n)
    show ‖((hs (φ n))⁻¹ • (Q (φ n) s - q' s)) i‖ ≤ cQ K κ * B * s ^ ((2 : ℝ) / 3)
    rw [Pi.smul_apply, Pi.sub_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
    calc (hs (φ n))⁻¹ * ‖Q (φ n) s i - q' s i‖
        ≤ (hs (φ n))⁻¹ * (cQ K κ * (B * hs (φ n)) * s ^ ((2 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.2 hpos.le)
      _ = cQ K κ * B * s ^ ((2 : ℝ) / 3) := by field_simp
  · -- outgoing
    intro i
    have h1 := jd_tendsto hX' hKf hts hlim
    have h2 : DV (Kf ts) = 0 := by
      rw [hKts, map_sub, map_smul, hv', ← hX'ts, hDVN, smul_zero, sub_zero]
    rw [h2] at h1
    exact (tendsto_pi_nhds.1 h1) i
  · -- injectivity
    intro hJ
    have hJ0 : ∀ t > 0, (Kf t).1 = 0 := fun t ht => funext (hJ t ht)
    have hd : HasDerivAt (fun s => (Kf s).1) ((Kf ts).2) ts :=
      hasDerivAt_pi.2 (jacobi_of_hasDerivAt (y := fun s => (q' s, p' s)) (hX' ts hts).2
        (hKf ts hts)).1
    have hz : HasDerivAt (fun s => (Kf s).1) 0 ts :=
      (hasDerivAt_const ts (0 : Cfg)).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hts] with s hs
        exact hJ0 s hs)
    have h2 : (Kf ts).2 = 0 := hd.unique hz
    have hK0 : Kf ts = 0 := Prod.ext (hJ0 ts hts) h2
    rw [hKts] at hK0
    exact eq_zero_of_dX hBL hs₀ ha hDX v c (sub_eq_zero.1 hK0)

end

end CollinearScattering.TangentKernel
