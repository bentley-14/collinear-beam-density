import CollinearScattering.ChainFamily
import CollinearScattering.EndToEnd
import CollinearScattering.OrbitsInBalls

/-!
# Common box times for a window

The orbits of a certified interval are, for `t ≤ 0`, on the frozen box at `L⁻` and, after the
total duration of the pieces, on the frozen box at `E⁺` (`ExplicitCertifiedInterval.OrbitSpec`).
The Perron decay on these boxes (`Perron.exists_unstable_manifold_of_fderiv`,
`exists_stable_manifold_of_fderiv`, as in `rotation_enclosure`) is uniform in the parameter, and
the total duration is bounded on the compact parameter interval. Hence every ball around `L⁻`
(resp. `E⁺`) is entered by all orbits of the interval before (resp. after) one common time. Over
finitely many intervals the times are combined, and the box ends follow from `Box.pastEnd`,
`Box.futureEnd`.

* `past_ball`, `fut_ball`: one interval.
* `window_past_ball`, `window_fut_ball`: finitely many intervals.
* `pastEnd_of_ball`, `futureEnd_of_ball`: the ends, with `A₀`, `B₀` the derivatives of the graphs.
* `window_ends`: a common `τL` and a common threshold for `τE`.
-/

open Set Filter Topology Metric

namespace CollinearScattering.ChainCommonEnds

open CollinearScattering CollinearScattering.Reduced CollinearScattering.EndToEnd
open CollinearScattering.ConnectingData

noncomputable section

/-- A common threshold below for finitely many monotone properties. -/
theorem exists_common_le (K : ℕ) (P : ℕ → ℝ → Prop)
    (hmono : ∀ k T T', T' ≤ T → P k T → P k T') (h : ∀ k ≤ K, ∃ T, P k T) :
    ∃ T, ∀ k ≤ K, P k T := by
  induction K with
  | zero =>
    obtain ⟨T, hT⟩ := h 0 le_rfl
    exact ⟨T, fun k hk => by rw [Nat.le_zero.mp hk]; exact hT⟩
  | succ n ih =>
    obtain ⟨T₁, h₁⟩ := ih fun k hk => h k (hk.trans n.le_succ)
    obtain ⟨T₂, h₂⟩ := h (n + 1) le_rfl
    refine ⟨min T₁ T₂, fun k hk => ?_⟩
    rcases Nat.lt_or_ge k (n + 1) with hk' | hk'
    · exact hmono k _ _ (min_le_left _ _) (h₁ k (Nat.lt_succ_iff.mp hk'))
    · rw [le_antisymm hk hk']
      exact hmono _ _ _ (min_le_right _ _) h₂

/-- A common threshold above for finitely many monotone properties. -/
theorem exists_common_ge (K : ℕ) (P : ℕ → ℝ → Prop)
    (hmono : ∀ k T T', T ≤ T' → P k T → P k T') (h : ∀ k ≤ K, ∃ T, P k T) :
    ∃ T, ∀ k ≤ K, P k T := by
  obtain ⟨T, hT⟩ := exists_common_le K (fun k T => P k (-T))
    (fun k T T' hT' hP => hmono k _ _ (neg_le_neg hT') hP)
    (fun k hk => by obtain ⟨T, hT⟩ := h k hk; exact ⟨-T, by rwa [neg_neg]⟩)
  exact ⟨-T, hT⟩

/-- **One interval, the past.** All orbits are in the `r` ball around `L⁻` before one time. -/
theorem past_ball {I : Set ℝ} (F : ExplicitCertifiedInterval I) :
    ∀ r > 0, ∃ T ≤ (0 : ℝ), ∀ σ ∈ I, ∀ t ≤ T, ‖F.orbit σ t - Lminus.toVec‖ ≤ r := by
  intro r hr
  obtain ⟨h₁, ⟨hL₁, hL₁a, hL₁b⟩, -, -⟩ := F.rest
  obtain ⟨Φ, -, hΦ, -, -⟩ := Perron.exists_unstable_manifold_of_fderiv h₁ hL₁ hL₁a hL₁b
  set κ := RadiusLminus.aL - CertificateExplicit.ellL F.ρ₁ - CertificateExplicit.ellL F.ρ₁ * F.L₁
    with hκdef
  have hκ : 0 < κ := by rw [hκdef]; linarith
  set N := ‖(RadiusLminus.frame.symm :
    RadiusLminus.E3 × RadiusLminus.E3 →L[ℝ] (Fin 6 → ℝ))‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  set M := N * ((1 + F.L₁) * F.ρ₁) with hM
  have hlim : Tendsto (fun t : ℝ => M * Real.exp (κ * t)) atBot (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hκ)).const_mul M
    simpa using h
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.mp (hlim.eventually (ge_mem_nhds hr))
  refine ⟨min T₀ 0, min_le_right _ _, fun σ hσ t ht => ?_⟩
  have ht0 : t ≤ 0 := ht.trans (min_le_right _ _)
  obtain ⟨-, hpast, -, -⟩ := F.orbit_spec hσ
  obtain ⟨-, hcone, hdec⟩ := hΦ _ _ (F.o₁ σ hσ) (F.hbase₁ σ hσ)
  have hu0 : ‖F.u₁ σ 0‖ ≤ F.ρ₁ := by
    have h := (F.o₁ σ hσ).mem 0 le_rfl
    rw [mem_closedBall_zero_iff] at h
    exact (norm_fst_le _).trans h
  have h1 : ‖(F.u₁ σ t, F.s₁ σ t)‖ ≤ (1 + F.L₁) * ‖F.u₁ σ t‖ := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · nlinarith [norm_nonneg (F.u₁ σ t)]
    · nlinarith [hcone t ht0, norm_nonneg (F.u₁ σ t)]
  have h2 := hdec t ht0
  rw [sub_zero] at h2
  have he := (Real.exp_pos (κ * t)).le
  have h3 : ‖F.u₁ σ t‖ ≤ F.ρ₁ * Real.exp (κ * t) :=
    h2.trans (mul_le_mul_of_nonneg_right hu0 he)
  rw [hpast t ht0, add_sub_cancel_left]
  have hop : ‖RadiusLminus.frame.symm (F.u₁ σ t, F.s₁ σ t)‖ ≤ N * ‖(F.u₁ σ t, F.s₁ σ t)‖ :=
    (RadiusLminus.frame.symm : RadiusLminus.E3 × RadiusLminus.E3 →L[ℝ] (Fin 6 → ℝ)).le_opNorm _
  have h4 : ‖(F.u₁ σ t, F.s₁ σ t)‖ ≤ (1 + F.L₁) * F.ρ₁ * Real.exp (κ * t) := by
    calc ‖(F.u₁ σ t, F.s₁ σ t)‖ ≤ (1 + F.L₁) * ‖F.u₁ σ t‖ := h1
      _ ≤ (1 + F.L₁) * (F.ρ₁ * Real.exp (κ * t)) :=
          mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = _ := by ring
  calc ‖RadiusLminus.frame.symm (F.u₁ σ t, F.s₁ σ t)‖
      ≤ N * ((1 + F.L₁) * F.ρ₁ * Real.exp (κ * t)) :=
        hop.trans (mul_le_mul_of_nonneg_left h4 hN0)
    _ = M * Real.exp (κ * t) := by rw [hM]; ring
    _ ≤ r := hT₀ t (ht.trans (min_le_left _ _))

/-- **One interval, the future.** All orbits are in the `r` ball around `E⁺` after one time
(the total duration of the pieces is bounded on the compact parameter interval). -/
theorem fut_ball {a b : ℝ} (hab : a ≤ b) (F : ExplicitCertifiedInterval (Icc a b)) :
    ∀ r > 0, ∃ T ≥ (0 : ℝ), ∀ σ ∈ Icc a b, ∀ t ≥ T, ‖F.orbit σ t - Eplus.toVec‖ ≤ r := by
  intro r hr
  obtain ⟨-, -, h₂, ⟨hL₂, hL₂a, hL₂b⟩⟩ := F.rest
  obtain ⟨Ψ, -, hΨ, -, -⟩ := Perron.exists_stable_manifold_of_fderiv h₂ hL₂ hL₂a hL₂b
  set κ := RadiusEplus.bE - CertificateExplicit.ellE F.ρ₂ - CertificateExplicit.ellE F.ρ₂ * F.L₂
    with hκdef
  have hκ : 0 < κ := by rw [hκdef]; linarith
  -- the total duration is bounded
  have hT : ∀ i < F.N, F.lc i = true → 0 ≤ F.T i := fun i hi h1 =>
    (F.hLC a ⟨le_rfl, hab⟩ i hi h1).1.nonneg
  have hdc : ∀ i < F.N, ContinuousOn (fun σ => F.dur σ i) (Icc a b) :=
    LCFlowContinuity.hdc_of_flow
      (fun i _ h1 => ⟨F.dR i, fun σ _ => ExplicitCertifiedInterval.dur_red h1⟩) hT
      (fun i _ h1 σ _ => ExplicitCertifiedInterval.dur_lc h1) (ExplicitCertifiedInterval.hyc (F := F))
  have hsum : ContinuousOn (fun σ => ∑ j ∈ Finset.range F.N, F.dur σ j) (Icc a b) :=
    continuousOn_finsetSum _ fun j hj => hdc j (Finset.mem_range.mp hj)
  obtain ⟨S, hS⟩ := isCompact_Icc.bddAbove_image hsum
  set N := ‖(RadiusEplus.frame.symm :
    RadiusEplus.E2 × RadiusEplus.E4 →L[ℝ] (Fin 6 → ℝ))‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  set M := N * ((1 + F.L₂) * F.ρ₂) with hM
  have hlim : Tendsto (fun t : ℝ => M * Real.exp (-(κ * t))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hκ)).const_mul M
    simpa [Function.comp_def] using h
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hlim.eventually (ge_mem_nhds hr))
  refine ⟨max 0 (S + max T₀ 0), le_max_left _ _, fun σ hσ t ht => ?_⟩
  set D := ∑ j ∈ Finset.range F.N, F.dur σ j with hD
  have hDS : D ≤ S := hS ⟨σ, hσ, rfl⟩
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun j hj =>
    (ExplicitCertifiedInterval.seg hσ (Finset.mem_range.mp hj)).1
  have htS : S + max T₀ 0 ≤ t := (le_max_right _ _).trans ht
  have htD : D ≤ t := by linarith [le_max_right T₀ 0]
  have ht' : 0 ≤ t - D := by linarith
  obtain ⟨-, -, -, hfut⟩ := F.orbit_spec hσ
  obtain ⟨-, hcone, hdec⟩ := hΨ _ _ (F.o₂ σ hσ) (F.hbase₂ σ hσ)
  have hs0 : ‖F.s₂ σ 0‖ ≤ F.ρ₂ := by
    have h := (F.o₂ σ hσ).mem 0 le_rfl
    rw [mem_closedBall_zero_iff] at h
    exact (norm_snd_le _).trans h
  have h1 : ‖(F.u₂ σ (t - D), F.s₂ σ (t - D))‖ ≤ (1 + F.L₂) * ‖F.s₂ σ (t - D)‖ := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · nlinarith [hcone _ ht', norm_nonneg (F.s₂ σ (t - D))]
    · nlinarith [norm_nonneg (F.s₂ σ (t - D))]
  have hexp : Real.exp (-κ * (t - D)) ≤ Real.exp (-(κ * (t - S))) := by
    rw [Real.exp_le_exp]; nlinarith
  have h3 : ‖F.s₂ σ (t - D)‖ ≤ F.ρ₂ * Real.exp (-(κ * (t - S))) :=
    (hdec _ ht').trans (mul_le_mul hs0 hexp (Real.exp_pos _).le F.hρ₂)
  rw [hfut t htD, add_sub_cancel_left]
  have hop : ‖RadiusEplus.frame.symm (F.u₂ σ (t - D), F.s₂ σ (t - D))‖ ≤
      N * ‖(F.u₂ σ (t - D), F.s₂ σ (t - D))‖ :=
    (RadiusEplus.frame.symm : RadiusEplus.E2 × RadiusEplus.E4 →L[ℝ] (Fin 6 → ℝ)).le_opNorm _
  have h4 : ‖(F.u₂ σ (t - D), F.s₂ σ (t - D))‖ ≤
      (1 + F.L₂) * F.ρ₂ * Real.exp (-(κ * (t - S))) := by
    calc ‖(F.u₂ σ (t - D), F.s₂ σ (t - D))‖ ≤ (1 + F.L₂) * ‖F.s₂ σ (t - D)‖ := h1
      _ ≤ (1 + F.L₂) * (F.ρ₂ * Real.exp (-(κ * (t - S)))) :=
          mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = _ := by ring
  calc ‖RadiusEplus.frame.symm (F.u₂ σ (t - D), F.s₂ σ (t - D))‖
      ≤ N * ((1 + F.L₂) * F.ρ₂ * Real.exp (-(κ * (t - S)))) :=
        hop.trans (mul_le_mul_of_nonneg_left h4 hN0)
    _ = M * Real.exp (-(κ * (t - S))) := by rw [hM]; ring
    _ ≤ r := hT₀ (t - S) (by linarith [le_max_left T₀ 0])

/-- **Finitely many intervals, the past.** -/
theorem window_past_ball (K : ℕ) (J : ℕ → Set ℝ) (q : ℕ → ℝ → ℝ → Fin 6 → ℝ)
    (hq : ∀ k ≤ K, ∀ r > 0, ∃ T ≤ (0 : ℝ), ∀ σ ∈ J k, ∀ t ≤ T, ‖q k σ t - Lminus.toVec‖ ≤ r)
    {S : Set ℝ} {Q : ℝ → ℝ → Fin 6 → ℝ} (hmem : ∀ θ ∈ S, ∃ k ≤ K, ∃ σ ∈ J k, Q θ = q k σ) :
    ∀ r > 0, ∃ T ≤ (0 : ℝ), ∀ θ ∈ S, ∀ t ≤ T, ‖Q θ t - Lminus.toVec‖ ≤ r := by
  intro r hr
  obtain ⟨T, hT⟩ := exists_common_le K
    (fun k T => T ≤ 0 ∧ ∀ σ ∈ J k, ∀ t ≤ T, ‖q k σ t - Lminus.toVec‖ ≤ r)
    (fun k T T' h hP => ⟨h.trans hP.1, fun σ hσ t ht => hP.2 σ hσ t (ht.trans h)⟩)
    (fun k hk => by obtain ⟨T, h1, h2⟩ := hq k hk r hr; exact ⟨T, h1, h2⟩)
  refine ⟨min T 0, min_le_right _ _, fun θ hθ t ht => ?_⟩
  obtain ⟨k, hk, σ, hσ, he⟩ := hmem θ hθ
  rw [he]
  exact (hT k hk).2 σ hσ t (ht.trans (min_le_left _ _))

/-- **Finitely many intervals, the future.** -/
theorem window_fut_ball (K : ℕ) (J : ℕ → Set ℝ) (q : ℕ → ℝ → ℝ → Fin 6 → ℝ)
    (hq : ∀ k ≤ K, ∀ r > 0, ∃ T ≥ (0 : ℝ), ∀ σ ∈ J k, ∀ t ≥ T, ‖q k σ t - Eplus.toVec‖ ≤ r)
    {S : Set ℝ} {Q : ℝ → ℝ → Fin 6 → ℝ} (hmem : ∀ θ ∈ S, ∃ k ≤ K, ∃ σ ∈ J k, Q θ = q k σ) :
    ∀ r > 0, ∃ T ≥ (0 : ℝ), ∀ θ ∈ S, ∀ t ≥ T, ‖Q θ t - Eplus.toVec‖ ≤ r := by
  intro r hr
  obtain ⟨T, hT⟩ := exists_common_ge K
    (fun k T => 0 ≤ T ∧ ∀ σ ∈ J k, ∀ t ≥ T, ‖q k σ t - Eplus.toVec‖ ≤ r)
    (fun k T T' h hP => ⟨hP.1.trans h, fun σ hσ t ht => hP.2 σ hσ t (h.trans ht)⟩)
    (fun k hk => by obtain ⟨T, h1, h2⟩ := hq k hk r hr; exact ⟨T, h1, h2⟩)
  refine ⟨max T 0, le_max_right _ _, fun θ hθ t ht => ?_⟩
  obtain ⟨k, hk, σ, hσ, he⟩ := hmem θ hθ
  rw [he]
  exact (hT k hk).2 σ hσ t ((le_max_left _ _).trans ht)

variable {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
  {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}

/-- **The past end from a ball**, with `A₀` the derivative of the unstable graph. -/
theorem pastEnd_of_ball
    (hBL : ConnectingData.Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A
      LagrangeFrame.D (√6 / 2) LagrangeFrame.bL ℓL LL ρL ΦL ΨL)
    {y : ℝ → Fin 6 → ℝ} (hy : ∀ t, HasDerivAt y (fieldVec (y t)) t) {τ : ℝ}
    (hball : ∀ t ≤ τ, ‖LagrangeFrame.frame (y t - Lminus.toVec)‖ ≤
      (ρL - ℓL * ρL / (√6 / 2)) / 2) :
    PastEnd fieldVec y Lminus.toVec LagrangeFrame.frame (√6 / 2) ℓL ρL LL ΦL τ
      (fderiv ℝ ΦL (LagrangeFrame.frame (y τ - Lminus.toVec)).1) := by
  obtain ⟨A₀, hP⟩ := hBL.pastEnd
    (EjectionOrbitReduced.backwardOrbit_of_ball LagrangeFrame.frame (fun t _ => hy t) hball)
  rwa [hP.deriv.fderiv]

/-- **The future end from a ball**, with `B₀` the derivative of the stable graph. -/
theorem futureEnd_of_ball
    (hBE : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      vE (vE / 4) ℓE LE ρE ΦE ΨE)
    {y : ℝ → Fin 6 → ℝ} (hy : ∀ t, HasDerivAt y (fieldVec (y t)) t) {τ : ℝ}
    (hball : ∀ t ≥ τ, ‖EulerFrame.frame (y t - Eplus.toVec)‖ ≤
      (ρE - ℓE * ρE / (vE / 4)) / 2) :
    FutureEnd fieldVec y Eplus.toVec EulerFrame.frame (vE / 4) ℓE ρE LE ΨE τ
      (fderiv ℝ ΨE (EulerFrame.frame (y τ - Eplus.toVec)).2) := by
  obtain ⟨B₀, hF⟩ := hBE.futureEnd
    (OrbitsInBalls.forwardOrbit_of_ball EulerFrame.frame (fun t _ => hy t) hball)
  rwa [hF.deriv.fderiv]

/-- A ball in `Fin 6 → ℝ` small enough for a given ball in adapted coordinates. -/
lemma frame_ball {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : (Fin 6 → ℝ) ≃L[ℝ] X) {r : ℝ} (hr : 0 < r) :
    ∃ r' > 0, ∀ v : Fin 6 → ℝ, ‖v‖ ≤ r' → ‖W v‖ ≤ r := by
  set N := ‖(W : (Fin 6 → ℝ) →L[ℝ] X)‖
  have hN : 0 ≤ N := norm_nonneg _
  refine ⟨r / (N + 1), by positivity, fun v hv => ?_⟩
  calc ‖W v‖ ≤ N * ‖v‖ := (W : (Fin 6 → ℝ) →L[ℝ] X).le_opNorm v
    _ ≤ N * (r / (N + 1)) := mul_le_mul_of_nonneg_left hv hN
    _ ≤ r := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-- **Common box times for a window.** From uniform ball entries at both ends, one past
time `τL ≤ 0` and one threshold `τE₀ ≥ 0` after which every time is a common future time. -/
theorem window_ends (hB : ReducedShadow.Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE)
    {S : Set ℝ} {Q : ℝ → ℝ → Fin 6 → ℝ}
    (hsol : ∀ θ ∈ S, ∀ t, HasDerivAt (Q θ) (fieldVec (Q θ t)) t)
    (hpastB : ∀ r > 0, ∃ T ≤ (0 : ℝ), ∀ θ ∈ S, ∀ t ≤ T, ‖Q θ t - Lminus.toVec‖ ≤ r)
    (hfutB : ∀ r > 0, ∃ T ≥ (0 : ℝ), ∀ θ ∈ S, ∀ t ≥ T, ‖Q θ t - Eplus.toVec‖ ≤ r) :
    ∃ τL ≤ (0 : ℝ), ∃ τE₀ ≥ (0 : ℝ),
      (∀ θ ∈ S, PastEnd fieldVec (Q θ) Lminus.toVec LagrangeFrame.frame (√6 / 2) ℓL ρL LL ΦL
        τL (fderiv ℝ ΦL (LagrangeFrame.frame (Q θ τL - Lminus.toVec)).1)) ∧
      ∀ τE ≥ τE₀, ∀ θ ∈ S, FutureEnd fieldVec (Q θ) Eplus.toVec EulerFrame.frame (vE / 4) ℓE ρE
        LE ΨE τE (fderiv ℝ ΨE (EulerFrame.frame (Q θ τE - Eplus.toVec)).2) := by
  have hBL := hB.hBL
  have hBE := hB.hBE
  obtain ⟨rL, hrL, HL⟩ := frame_ball LagrangeFrame.frame
    (inner_pos hBL.rest.ha hBL.rest.hℓa hBL.hρ)
  obtain ⟨rE, hrE, HE⟩ := frame_ball EulerFrame.frame
    (inner_pos hBE.rest.hb hBE.rest.hℓb hBE.hρ)
  obtain ⟨τL, hτL, hL⟩ := hpastB rL hrL
  obtain ⟨τE₀, hτE₀, hE⟩ := hfutB rE hrE
  refine ⟨τL, hτL, τE₀, hτE₀, fun θ hθ => ?_, fun τE hτE θ hθ => ?_⟩
  · exact pastEnd_of_ball hBL (hsol θ hθ) fun t ht => HL _ (hL θ hθ t ht)
  · exact futureEnd_of_ball hBE (hsol θ hθ) fun t ht => HE _ (hE θ hθ t (hτE.trans ht))

end

end CollinearScattering.ChainCommonEnds
