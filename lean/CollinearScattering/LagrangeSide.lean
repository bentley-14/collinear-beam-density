import CollinearScattering.OrbitsInBalls
import CollinearScattering.ConnectingData
import CollinearScattering.PassageRotation
import CollinearScattering.EjectionRotation
import CollinearScattering.EnergyTangency
import CollinearScattering.LongitudinalSign

/-!
# The Lagrange side of the shadowing argument

Data at the start of the reduced shadowing orbit, from a hyperbolic ejection.

* (L1) `entrance_data`: for an ejection with configuration `lagrange0`, a small physical time
  `t*` whose reversed reduced state lies on the local stable manifold of `Lminus`, with an
  admissible stable coordinate `sL`, and with `0 < Gvec`. Also `IsEjection.energy_eq`: the energy
  of an ejection is `(1/2) Σ |b_i|²`.
* (L2) `physical_close_of_reduced`: closeness of the physical state from closeness of the reduced
  vector, the direction of the first Jacobi vector, and equality of the energies.
* (L3) `transport_back`: continuous dependence along the reversed ejection between `t*` and `t₀`.
* (L4) rotations and the angle of the first Jacobi vector.
-/

namespace CollinearScattering.LagrangeSide

open Set Filter Topology Reduced GlobalGluing LagrangeEjection

noncomputable section

/-! ## Reversal of the velocities -/

/-- The velocities negated. -/
def negV (p : ℝ → Fin 3 → Pt) : ℝ → Fin 3 → Pt := fun u i => -p u i

lemma jacobiZ₁_negV (p : ℝ → Fin 3 → Pt) (t : ℝ) : jacobiZ₁ (negV p) t = -jacobiZ₁ p t := by
  unfold jacobiZ₁ negV
  rw [map_neg, map_neg]
  ring

lemma jacobiZ₂_negV (p : ℝ → Fin 3 → Pt) (t : ℝ) : jacobiZ₂ (negV p) t = -jacobiZ₂ p t := by
  unfold jacobiZ₂ negV
  rw [map_neg]
  ring

lemma toState_neg (Z₁ Z₂ V₁ V₂ : ℂ) :
    toState Z₁ Z₂ (-V₁) (-V₂) = (toState Z₁ Z₂ V₁ V₂).rev := by
  unfold toState State.rev
  simp only [mul_neg, neg_div, Complex.neg_re, Complex.neg_im]

/-- **The reduced vector of the reversed state** `(q t, -p t)` is `revLin` of the reduced vector
of `(q t, p t)`. -/
theorem redVec_negV (q p : ℝ → Fin 3 → Pt) (t : ℝ) :
    redVec q (negV p) t = revLin (redVec q p t) := by
  unfold redVec
  rw [jacobiZ₁_negV, jacobiZ₂_negV, toState_neg, toVec_rev]

/-- `revState` of `LongitudinalSign.lean` is the same object. -/
theorem revState_toVec (q p : ℝ → Fin 3 → Pt) (t : ℝ) :
    (LongitudinalSign.revState q p t).toVec = redVec q (negV p) t := rfl

lemma State.G_rev (s : State) : s.rev.G = s.G := by
  unfold State.G State.rev
  simp only [neg_sq]
  rfl

lemma Gvec_revLin (w : Fin 6 → ℝ) : Gvec (revLin w) = Gvec w := by
  unfold Gvec
  rw [ofVec_revLin, State.G_rev]

lemma energy_neg (Z₁ Z₂ V₁ V₂ : ℂ) : energy Z₁ Z₂ (-V₁) (-V₂) = energy Z₁ Z₂ V₁ V₂ := by
  unfold energy
  rw [Complex.normSq_neg, Complex.normSq_neg]

/-! ## The energy of an ejection -/

variable {q p : ℝ → Fin 3 → Pt} {L b : Fin 3 → Pt}

/-- The total momentum of an ejection with `Σ b = 0` is zero. -/
theorem _root_.CollinearScattering.IsEjection.momentum_zero (h : IsEjection 1 (fun _ => 1) q p L b) (hb : ∑ i, b i = 0)
    {t : ℝ} (ht : 0 < t) : p t 0 + p t 1 + p t 2 = 0 := by
  have hPd : ∀ s, 0 < s → HasDerivAt (fun u => ∑ i, p u i) 0 s := by
    intro s hs
    have h1 := HasDerivAt.sum (u := Finset.univ) (A := fun i u => p u i)
      (A' := fun i => accel 1 (fun _ => 1) (q s) i) (fun i _ => h.newton s hs i)
    rwa [sum_accel_unit] at h1
  have h1 : Tendsto (fun u => ∑ i, p u i) atTop (𝓝 (∑ i, b i)) :=
    tendsto_finsetSum _ fun i _ => h.outgoing i
  have h2 : Tendsto (fun u => ∑ i, p u i) atTop (𝓝 (∑ i, p t i)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact eq_of_hasDerivAt_zero_pos hPd ht hu
  have h3 := tendsto_nhds_unique h2 h1
  rw [hb, Fin.sum_univ_three] at h3
  exact h3

/-- The energy along an ejection, as a function of time. -/
def ejEnergy (q p : ℝ → Fin 3 → Pt) (t : ℝ) : ℝ :=
  energy (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)

/-- **The energy of an ejection is the kinetic energy at infinity:** `h = (1/2) Σ |b_i|²`. -/
theorem _root_.CollinearScattering.IsEjection.energy_eq (h : IsEjection 1 (fun _ => 1) q p L b) (hb : ∑ i, b i = 0)
    (hdist : ∀ i j, i ≠ j → b i ≠ b j) {t : ℝ} (ht : 0 < t) :
    ejEnergy q p t = (‖b 0‖ ^ 2 + ‖b 1‖ ^ 2 + ‖b 2‖ ^ 2) / 2 := by
  have hN : ∀ s, 0 < s → NewtonAt q p s := fun s hs => h.newtonAt hb hs
  have hEd : ∀ s, 0 < s → HasDerivAt
      (fun u => (toState (jacobiZ₁ q u) (jacobiZ₂ q u) (jacobiZ₁ p u) (jacobiZ₂ p u)).G
        / (toState (jacobiZ₁ q u) (jacobiZ₂ q u) (jacobiZ₁ p u) (jacobiZ₂ p u)).N
        / size (jacobiZ₁ q u) (jacobiZ₂ q u)) 0 s := by
    intro s hs
    have h0 := (hN s hs).Z₁_ne_zero
    have hg := (flowAt_of_newtonAt (hN s hs)).hasDerivAt_g
    have hs' := hasDerivAt_size' (hN s hs).hasDerivAt_Z₁ (hN s hs).hasDerivAt_Z₂ h0
    refine (hg.div hs' (size_pos (jacobiZ₂ q s) h0).ne').congr_deriv ?_
    ring
  have hE : ∀ s, 0 < s →
      (toState (jacobiZ₁ q s) (jacobiZ₂ q s) (jacobiZ₁ p s) (jacobiZ₂ p s)).G
        / (toState (jacobiZ₁ q s) (jacobiZ₂ q s) (jacobiZ₁ p s) (jacobiZ₂ p s)).N
        / size (jacobiZ₁ q s) (jacobiZ₂ q s) = ejEnergy q p s := by
    intro s hs
    have h0 := (hN s hs).Z₁_ne_zero
    rw [toState_G (V₁ := jacobiZ₁ p s) (V₂ := jacobiZ₂ p s) h0 (hN s hs).A_ne_zero
      (hN s hs).B_ne_zero, mul_assoc,
      mul_div_cancel_left₀ _ (State.N_pos _).ne',
      mul_div_cancel_left₀ _ (size_pos (jacobiZ₂ q s) h0).ne']
    rfl
  -- the energy as kinetic minus potential
  have hsplit : ∀ s, 0 < s → ejEnergy q p s
      = (‖p s 0‖ ^ 2 + ‖p s 1‖ ^ 2 + ‖p s 2‖ ^ 2) / 2
        - (‖q s 2 - q s 0‖⁻¹ + ‖q s 1 - q s 0‖⁻¹ + ‖q s 1 - q s 2‖⁻¹) := by
    intro s hs
    have hA : ‖(a0 : ℂ) * jacobiZ₂ q s + b0 * jacobiZ₁ q s‖ = ‖q s 1 - q s 0‖ := by
      rw [(hN s hs).jacobi_A, ← map_sub toC, abs_toC]
    have hB : ‖(a0 : ℂ) * jacobiZ₂ q s - b0 * jacobiZ₁ q s‖ = ‖q s 1 - q s 2‖ := by
      rw [(hN s hs).jacobi_B, ← map_sub toC, abs_toC]
    have hZ : ‖jacobiZ₁ q s‖ = b0 * ‖q s 2 - q s 0‖ := by
      unfold jacobiZ₁
      rw [norm_mul, Complex.norm_of_nonneg b0_pos.le, ← map_sub toC, abs_toC]
    have h2 : b0 / (b0 * ‖q s 2 - q s 0‖) = ‖q s 2 - q s 0‖⁻¹ := by
      rw [div_mul_eq_div_div, div_self b0_pos.ne', one_div]
    have hK := PassageRotation.kinetic_jacobi (p s) (h.momentum_zero hb hs)
    unfold ejEnergy energy
    rw [hA, hB, hZ, h2, one_div, one_div]
    unfold jacobiZ₁ jacobiZ₂
    rw [hK]
  -- the limits of the two parts
  have hsep : ∀ i j, i ≠ j → Tendsto (fun s => ‖q s i - q s j‖⁻¹) atTop (𝓝 0) := by
    intro i j hij
    have h1 := tendsto_norm_atTop_of_tendsto_deriv (d := fun s => q s i - q s j)
      (d' := fun s => p s i - p s j) (w := b i - b j)
      (fun s hs => (h.velocity s hs i).sub (h.velocity s hs j))
      ((h.outgoing i).sub (h.outgoing j)) (sub_ne_zero.mpr (hdist i j hij))
    exact tendsto_inv_atTop_zero.comp h1
  have hU : Tendsto (fun s => ‖q s 2 - q s 0‖⁻¹ + ‖q s 1 - q s 0‖⁻¹ + ‖q s 1 - q s 2‖⁻¹)
      atTop (𝓝 0) := by
    have h1 := ((hsep 2 0 (by decide)).add (hsep 1 0 (by decide))).add (hsep 1 2 (by decide))
    rw [add_zero, add_zero] at h1
    exact h1
  have hK : Tendsto (fun s => (‖p s 0‖ ^ 2 + ‖p s 1‖ ^ 2 + ‖p s 2‖ ^ 2) / 2) atTop
      (𝓝 ((‖b 0‖ ^ 2 + ‖b 1‖ ^ 2 + ‖b 2‖ ^ 2) / 2)) :=
    (((((h.outgoing 0).norm.pow 2).add ((h.outgoing 1).norm.pow 2)).add
      ((h.outgoing 2).norm.pow 2)).div_const 2)
  have hlim : Tendsto (ejEnergy q p) atTop
      (𝓝 ((‖b 0‖ ^ 2 + ‖b 1‖ ^ 2 + ‖b 2‖ ^ 2) / 2)) := by
    have h1 := hK.sub hU
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [hsplit s hs]
  have hconst : Tendsto (ejEnergy q p) atTop (𝓝 (ejEnergy q p t)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [← hE t ht, ← hE s hs]
    exact eq_of_hasDerivAt_zero_pos hEd ht hs
  exact tendsto_nhds_unique hconst hlim

/-- The energy of an ejection with distinct outgoing velocities summing to zero is positive. -/
theorem _root_.CollinearScattering.IsEjection.energy_pos (h : IsEjection 1 (fun _ => 1) q p L b) (hb : ∑ i, b i = 0)
    (hdist : ∀ i j, i ≠ j → b i ≠ b j) {t : ℝ} (ht : 0 < t) : 0 < ejEnergy q p t := by
  rw [h.energy_eq hb hdist ht]
  have h01 : b 0 ≠ b 1 := hdist 0 1 (by decide)
  have : b 0 ≠ 0 ∨ b 1 ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact h01 (hc.1.trans hc.2.symm)
  rcases this with h0 | h1
  · have := norm_pos_iff.mpr h0
    positivity
  · have := norm_pos_iff.mpr h1
    positivity

/-- **`G > 0` along an ejection.** -/
theorem _root_.CollinearScattering.IsEjection.G_pos (h : IsEjection 1 (fun _ => 1) q p L b) (hb : ∑ i, b i = 0)
    (hdist : ∀ i j, i ≠ j → b i ≠ b j) {t : ℝ} (ht : 0 < t) : 0 < Gvec (redVec q p t) := by
  have hN := h.newtonAt hb ht
  have h0 := hN.Z₁_ne_zero
  unfold Gvec redVec
  rw [State.ofVec_toVec, toState_G (V₁ := jacobiZ₁ p t) (V₂ := jacobiZ₂ p t) h0 hN.A_ne_zero
    hN.B_ne_zero]
  have := h.energy_pos hb hdist ht
  have := (State.N_pos (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)))
  have := size_pos (jacobiZ₂ q t) h0
  unfold ejEnergy at *
  exact mul_pos (mul_pos (by assumption) (by assumption)) (by assumption)

/-! ## (L1) Entrance data from the ejection -/

/-- **(L1) Entrance data.** (The shift `τs ≥ 1` keeps `θ t* ≤ -1 < 0`.) Let `(q, p)` be a hyperbolic ejection of three unit masses with
limiting configuration `lagrange0`, `Σ b = 0` and pairwise distinct `b`, and let a box at `Lminus`
of radius `ρL` be given. For every `t₁ > 0` there is a time `0 < t* ≤ t₁` (here `ts`) such that the
reduced vector `wL` of the reversed state `(q t*, -p t*)` has adapted coordinates `(ΨL sL, sL)` with
`sL` admissible, and `0 < Gvec wL`. The reduced orbit of the reversed motion, from `wL` on, is a
forward orbit in the box (in the rescaled time `τ`, with `y (θ t) = redVec q p t`, `θ t* = -τs`). -/
theorem entrance_data {q p : ℝ → Fin 3 → Pt} {b : Fin 3 → Pt}
    (h : IsEjection 1 (fun _ => 1) q p lagrange0 b) (hb : ∑ i, b i = 0)
    (hdist : ∀ i j, i ≠ j → b i ≠ b j)
    {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hBL : ConnectingData.Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A
      LagrangeFrame.D (√6 / 2) LagrangeFrame.bL ℓL LL ρL ΦL ΨL)
    {t₁ : ℝ} (ht₁ : 0 < t₁) :
    ∃ (θ : ℝ → ℝ) (y : ℝ → Fin 6 → ℝ) (τs ts : ℝ) (sL : LagrangeFrame.E3),
      0 < ts ∧ ts ≤ t₁ ∧ 1 ≤ τs ∧ θ ts = -τs ∧
      StrictMonoOn θ (Ioi 0) ∧ Tendsto θ (𝓝[>] 0) atBot ∧
      (∀ t, 0 < t → HasDerivAt θ (bigR (jacobiZ₁ q t) (jacobiZ₂ q t))⁻¹ t) ∧
      (∀ t, 0 < t → y (θ t) = redVec q p t) ∧
      (∀ τ ≥ 0, HasDerivAt (fun τ => revLin (y (-τ))) (fieldVec (revLin (y (-τ)))) τ) ∧
      Tendsto (fun τ => revLin (y (-τ))) atTop (𝓝 Lminus.toVec) ∧
      Cone.ForwardOrbit (adaptedU fieldVec Lminus.toVec LagrangeFrame.frame)
        (adaptedS fieldVec Lminus.toVec LagrangeFrame.frame)
        (Metric.closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL)
        (fun τ => (LagrangeFrame.frame (revLin (y (-(τ + τs))) - Lminus.toVec)).1)
        (fun τ => (LagrangeFrame.frame (revLin (y (-(τ + τs))) - Lminus.toVec)).2) 0 ∧
      sL = (LagrangeFrame.frame (revLin (y (-(0 + τs))) - Lminus.toVec)).2 ∧
      redVec q (negV p) ts = revLin (redVec q p ts) ∧
      LagrangeFrame.frame (redVec q (negV p) ts - Lminus.toVec) = (ΨL sL, sL) ∧
      Lminus.toVec + LagrangeFrame.frame.symm (ΨL sL, sL) = redVec q (negV p) ts ∧
      ‖sL‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL ∧
      0 < Gvec (Lminus.toVec + LagrangeFrame.frame.symm (ΨL sL, sL)) ∧
      0 < ejEnergy q p ts := by
  have hbL : 0 < LagrangeFrame.bL := by
    have := LagrangeFrame.half_lt_bL
    have : 0 < √6 / 2 := by positivity
    linarith
  have hρL := hBL.hρ
  have hℓ := hBL.hℓ
  have hgap := hBL.gapb
  have hfrac : ℓL * ρL / LagrangeFrame.bL < ρL := by
    rw [div_lt_iff₀ hbL]
    nlinarith
  obtain ⟨ρ', hρ'⟩ : ∃ ρ', ρ' = ρL - ℓL * ρL / LagrangeFrame.bL := ⟨_, rfl⟩
  have hρ'0 : 0 < ρ' := by rw [hρ']; linarith
  have hρ'L : ρ' ≤ ρL := by
    have : 0 ≤ ℓL * ρL / LagrangeFrame.bL := by positivity
    rw [hρ']; linarith
  obtain ⟨θ, y, r, τ₁, hτ₁, hmono, -, hbot, hθd, hy, -, -, hyL, hlimL, ho⟩ :=
    OrbitsInBalls.lagrange_collision_forwardOrbit h hb hdist hρ'0
  have hθc : ContinuousOn θ (Ioi 0) := fun t ht => (hθd t ht).continuousAt.continuousWithinAt
  obtain ⟨τs, hτsdef⟩ : ∃ τs, τs = max (max τ₁ (-θ t₁)) 1 := ⟨_, rfl⟩
  have hτs1 : τ₁ ≤ τs := by
    rw [hτsdef]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hτs2 : -θ t₁ ≤ τs := by
    rw [hτsdef]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hτs3 : 1 ≤ τs := by rw [hτsdef]; exact le_max_right _ _
  obtain ⟨ts, hts, hθts⟩ := EjectionOrbitReduced.exists_time_eq hθc hbot ht₁ (τ := -τs)
    (by linarith)
  -- the forward orbit from `τs`
  have hmem' : ∀ τ ≥ τs, ‖LagrangeFrame.frame (revLin (y (-τ)) - Lminus.toVec)‖ ≤ ρ' := by
    intro τ hτ
    have hm := ho.mem (τ - τ₁) (by linarith)
    rw [mem_closedBall_zero_iff, sub_add_cancel] at hm
    exact hm
  have hfo := OrbitsInBalls.forwardOrbit_of_ball (F := fieldVec) (p := Lminus.toVec)
    LagrangeFrame.frame (y := fun τ => revLin (y (-τ))) (τ₁ := τs) (ρ := ρL)
    (fun τ hτ => hyL τ (by linarith)) (fun τ hτ => (hmem' τ hτ).trans hρ'L)
  have hadm : ‖(LagrangeFrame.frame (revLin (y (-(0 + τs))) - Lminus.toVec)).2‖
      + ℓL * ρL / LagrangeFrame.bL ≤ ρL := by
    have h1 := hmem' (0 + τs) (by linarith)
    have h2 := norm_snd_le (LagrangeFrame.frame (revLin (y (-(0 + τs))) - Lminus.toVec))
    rw [hρ'] at h1
    linarith
  obtain ⟨hΨ, -, -⟩ := hBL.Ψuniq _ _ hfo hadm
  have hw : revLin (y (-(0 + τs))) = redVec q (negV p) ts := by
    rw [redVec_negV, zero_add, ← hθts, hy ts hts.1]
    rfl
  have hframe : LagrangeFrame.frame (redVec q (negV p) ts - Lminus.toVec)
      = (ΨL (LagrangeFrame.frame (revLin (y (-(0 + τs))) - Lminus.toVec)).2,
        (LagrangeFrame.frame (revLin (y (-(0 + τs))) - Lminus.toVec)).2) := by
    rw [← hΨ, ← hw]
  have hsymm : Lminus.toVec + LagrangeFrame.frame.symm
      (ΨL (LagrangeFrame.frame (revLin (y (-(0 + τs))) - Lminus.toVec)).2,
        (LagrangeFrame.frame (revLin (y (-(0 + τs))) - Lminus.toVec)).2)
      = redVec q (negV p) ts := by
    rw [← hframe, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]
  refine ⟨θ, y, τs, ts, _, hts.1, hts.2, hτs3, hθts, hmono, hbot, hθd,
    fun t ht => hy t ht, hyL, hlimL, hfo, rfl, redVec_negV q p ts, hframe, hsymm, hadm,
    ?_, h.energy_pos hb hdist hts.1⟩
  rw [hsymm, redVec_negV, Gvec_revLin]
  exact h.G_pos hb hdist hts.1

/-! ## (L2) Physical closeness from reduced closeness, direction and energy -/

/-- The direction `z / |z|` of a complex number (`0` for `z = 0`). -/
def dir (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

lemma abs_dir_le (z : ℂ) : ‖dir z‖ ≤ 1 := by
  unfold dir
  rw [norm_div, Complex.norm_of_nonneg (norm_nonneg z)]
  rcases eq_or_ne (‖z‖) 0 with h | h
  · rw [h, div_zero]; norm_num
  · rw [div_self h]

lemma abs_dir {z : ℂ} (hz : z ≠ 0) : ‖dir z‖ = 1 := by
  unfold dir
  rw [norm_div, Complex.norm_of_nonneg (norm_nonneg z),
    div_self (by simpa using hz)]

lemma abs_mul_dir (z : ℂ) : (‖z‖ : ℂ) * dir z = z := by
  unfold dir
  rcases eq_or_ne z 0 with h | h
  · rw [h]; simp
  · have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (by simpa using h)
    field_simp

/-- `|z - z₀| ≤ ||z| - |z₀|| + |z₀| |dir z - dir z₀|`. -/
lemma abs_sub_le_dir (z z₀ : ℂ) :
    ‖z - z₀‖ ≤ |‖z‖ - ‖z₀‖|
      + ‖z₀‖ * ‖dir z - dir z₀‖ := by
  have e : z - z₀ = ((‖z‖ - ‖z₀‖ : ℝ) : ℂ) * dir z
      + (‖z₀‖ : ℂ) * (dir z - dir z₀) := by
    have h1 := abs_mul_dir z
    have h2 := abs_mul_dir z₀
    push_cast
    linear_combination -h1 + h2
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_dir_le z)
  · rw [norm_mul, Complex.norm_of_nonneg (norm_nonneg z₀)]

/-- **(L2) Physical closeness from the reduced state, the direction of `Z₁` and the energy.**
Let the reference state `(q₀ t₀, p₀ t₀)` have centre of mass and total momentum zero, no collision
and nonzero energy. For every `ε > 0` there is `η > 0` such that every motion `(Q, P)` with
`NewtonAt Q P s`, total momentum zero at `s`, the same energy, reduced vector `η`-close and
direction of the first Jacobi vector `η`-close is `ε`-close in positions and velocities. -/
theorem physical_close_of_reduced {q₀ p₀ : ℝ → Fin 3 → Pt} {t₀ : ℝ}
    (hcm₀ : q₀ t₀ 0 + q₀ t₀ 1 + q₀ t₀ 2 = 0) (hmom₀ : p₀ t₀ 0 + p₀ t₀ 1 + p₀ t₀ 2 = 0)
    (hfree₀ : ∀ i j, i ≠ j → q₀ t₀ i ≠ q₀ t₀ j) (hh : ejEnergy q₀ p₀ t₀ ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (Q P : ℝ → Fin 3 → Pt) (s : ℝ), NewtonAt Q P s →
      P s 0 + P s 1 + P s 2 = 0 → ejEnergy Q P s = ejEnergy q₀ p₀ t₀ →
      ‖redVec Q P s - redVec q₀ p₀ t₀‖ < η →
      ‖dir (jacobiZ₁ Q s) - dir (jacobiZ₁ q₀ t₀)‖ < η →
      ‖Q s - q₀ t₀‖ < ε ∧ ‖P s - p₀ t₀‖ < ε := by
  have h0 : jacobiZ₁ q₀ t₀ ≠ 0 :=
    mul_ne_zero b0_ne_c (sub_ne_zero.mpr fun h' => hfree₀ 2 0 (by decide) (toC_injective h'))
  have hA : (a0 : ℂ) * jacobiZ₂ q₀ t₀ + b0 * jacobiZ₁ q₀ t₀ ≠ 0 := by
    have e : (a0 : ℂ) * jacobiZ₂ q₀ t₀ + b0 * jacobiZ₁ q₀ t₀ = toC (q₀ t₀ 1) - toC (q₀ t₀ 0) :=
      CollinearScattering.jacobi_A (q := fun _ => q₀ t₀) (fun _ => hcm₀) t₀
    rw [e]
    exact sub_ne_zero.mpr fun h' => hfree₀ 1 0 (by decide) (toC_injective h')
  have hB : (a0 : ℂ) * jacobiZ₂ q₀ t₀ - b0 * jacobiZ₁ q₀ t₀ ≠ 0 := by
    have e : (a0 : ℂ) * jacobiZ₂ q₀ t₀ - b0 * jacobiZ₁ q₀ t₀ = toC (q₀ t₀ 1) - toC (q₀ t₀ 2) :=
      CollinearScattering.jacobi_B (q := fun _ => q₀ t₀) (fun _ => hcm₀) t₀
    rw [e]
    exact sub_ne_zero.mpr fun h' => hfree₀ 1 2 (by decide) (toC_injective h')
  obtain ⟨η₀, hη₀, hphys⟩ := physical_state_continuous hcm₀ hmom₀ h0 hε
  obtain ⟨η₁, hη₁, habs⟩ := PassageRotation.abs_Z₁_close_of_ref h0 hA hB hh
    (ε := η₀ / 2) (by positivity)
  obtain ⟨c, hc⟩ : ∃ c, c = ‖jacobiZ₁ q₀ t₀‖ + 1 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  refine ⟨min (min η₀ η₁) (η₀ / (2 * c)), by positivity, fun Q P s hN hmom hE hw hd => ?_⟩
  have hw0 : ‖redVec Q P s - redVec q₀ p₀ t₀‖ < η₀ :=
    hw.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hw1 : ‖redVec Q P s - redVec q₀ p₀ t₀‖ < η₁ :=
    hw.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hd1 : ‖dir (jacobiZ₁ Q s) - dir (jacobiZ₁ q₀ t₀)‖ < η₀ / (2 * c) :=
    hd.trans_le (min_le_right _ _)
  have h1 := habs _ _ _ _ hN.Z₁_ne_zero hN.A_ne_zero hN.B_ne_zero hE hw1
  have h2 : ‖jacobiZ₁ q₀ t₀‖ * ‖dir (jacobiZ₁ Q s) - dir (jacobiZ₁ q₀ t₀)‖
      ≤ η₀ / 2 := by
    have h3 : ‖jacobiZ₁ q₀ t₀‖ ≤ c := by rw [hc]; linarith
    calc ‖jacobiZ₁ q₀ t₀‖ * ‖dir (jacobiZ₁ Q s) - dir (jacobiZ₁ q₀ t₀)‖
        ≤ c * (η₀ / (2 * c)) := mul_le_mul h3 hd1.le (by positivity) hc0.le
      _ = η₀ / 2 := by field_simp; try ring
  have hz : ‖jacobiZ₁ Q s - jacobiZ₁ q₀ t₀‖ < η₀ := by
    have := abs_sub_le_dir (jacobiZ₁ Q s) (jacobiZ₁ q₀ t₀)
    linarith
  exact hphys Q P s hN.cm hmom hN.Z₁_ne_zero hw0 hz

/-- **(L2) for the reversed ejection.** The reference is the reversed state `(q t*, -p t*)` of
an ejection; closeness is to `(q t*, -p t*)`. -/
theorem ejection_physical_close {q p : ℝ → Fin 3 → Pt} {L b : Fin 3 → Pt}
    (h : IsEjection 1 (fun _ => 1) q p L b) (hb : ∑ i, b i = 0)
    (hdist : ∀ i j, i ≠ j → b i ≠ b j) {ts : ℝ} (hts : 0 < ts) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (Q P : ℝ → Fin 3 → Pt) (s : ℝ), NewtonAt Q P s →
      P s 0 + P s 1 + P s 2 = 0 → ejEnergy Q P s = ejEnergy q p ts →
      ‖redVec Q P s - redVec q (negV p) ts‖ < η →
      ‖dir (jacobiZ₁ Q s) - dir (jacobiZ₁ q ts)‖ < η →
      ‖Q s - q ts‖ < ε ∧ ‖P s + p ts‖ < ε := by
  have hN := h.newtonAt hb hts
  have hmom : negV p ts 0 + negV p ts 1 + negV p ts 2 = 0 := by
    have := h.momentum_zero hb hts
    unfold negV
    rw [← neg_add, ← neg_add, this, neg_zero]
  have hE : ejEnergy q (negV p) ts = ejEnergy q p ts := by
    unfold ejEnergy
    rw [jacobiZ₁_negV, jacobiZ₂_negV, energy_neg]
  have hh : ejEnergy q (negV p) ts ≠ 0 := by
    rw [hE]; exact (h.energy_pos hb hdist hts).ne'
  obtain ⟨η, hη, H⟩ := physical_close_of_reduced hN.cm hmom hN.free hh hε
  refine ⟨η, hη, fun Q P s hNs hmoms hEs hw hd => ?_⟩
  obtain ⟨h1, h2⟩ := H Q P s hNs hmoms (hEs.trans hE.symm) hw hd
  refine ⟨h1, ?_⟩
  have e : P s - negV p ts = P s + p ts := by
    funext i
    simp [negV, sub_neg_eq_add]
  rwa [e] at h2

/-! ## (L3) Transport of the closeness along the reversed ejection -/

/-- **(L3) Transport from `t*` to `t₀`.** Let `(q, p)` be an ejection and `0 < t* ≤ t₀`. For every
`δ > 0` there is `ε > 0` such that every motion `(Q, P)` without collision on an open set of times
`V ⊇ [s - (t₀ - t*), s]` which is `ε`-close to the reversed state `(q t*, -p t*)` at the time `s`
is `δ`-close to `(q t₀, -p t₀)` at the time `s - (t₀ - t*)`. -/
theorem transport_back {G : ℝ} {m : Fin 3 → ℝ} (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    {q p : ℝ → Fin 3 → Pt} {L b : Fin 3 → Pt} (hej : IsEjection G m q p L b) {ts t₀ : ℝ}
    (hts : 0 < ts) (hlt : ts ≤ t₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (Q P : ℝ → Fin 3 → Pt) (V : Set ℝ) (s : ℝ), IsOpen V →
      Icc (s - (t₀ - ts)) s ⊆ V → GlobalGluing.NewtonOn G m Q P V →
      ‖Q s - q ts‖ < ε → ‖P s + p ts‖ < ε →
      ‖Q (s - (t₀ - ts)) - q t₀‖ < δ ∧ ‖P (s - (t₀ - ts)) + p t₀‖ < δ := by
  obtain ⟨T, hTdef⟩ : ∃ T, T = t₀ - ts := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hTdef]; linarith
  -- the separations of the ejection on `[ts, t₀]`
  have hqc : ∀ i, ContinuousOn (fun t => q t i) (Icc ts t₀) := fun i t ht =>
    (hej.velocity t (lt_of_lt_of_le hts ht.1) i).continuousAt.continuousWithinAt
  have hmin : ∀ k : Fin 3 × Fin 3, ∃ r : ℝ, 0 < r ∧
      (k.1 ≠ k.2 → ∀ t ∈ Icc ts t₀, r ≤ ‖q t k.2 - q t k.1‖) := by
    intro k
    by_cases hk : k.1 = k.2
    · exact ⟨1, one_pos, fun h => (h hk).elim⟩
    · have hc : ContinuousOn (fun t => ‖q t k.2 - q t k.1‖) (Icc ts t₀) :=
        ((hqc k.2).sub (hqc k.1)).norm
      obtain ⟨τ, hτ, hτmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlt) hc
      exact ⟨‖q τ k.2 - q τ k.1‖, norm_pos_iff.mpr (sub_ne_zero.mpr
        (hej.collisionFree τ (lt_of_lt_of_le hts hτ.1) k.1 k.2 hk).symm),
        fun _ t ht => isMinOn_iff.mp hτmin t ht⟩
  choose rr hrr0 hrr using hmin
  obtain ⟨r0, hr0, hr0le⟩ := exists_pos_le_of_finite (ι := Fin 3 × Fin 3) (fun _ => True) rr
    (fun k _ => hrr0 k)
  have hsepq : ∀ t ∈ Icc ts t₀, ∀ i j, i ≠ j → r0 ≤ ‖q t j - q t i‖ := fun t ht i j hij =>
    le_trans (hr0le (i, j) trivial) (hrr (i, j) hij t ht)
  obtain ⟨rc, hrcdef⟩ : ∃ rc : ℝ, rc = r0 / 4 := ⟨_, rfl⟩
  have hrc0 : 0 < rc := by rw [hrcdef]; positivity
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = Real.exp (cutK G m rc * T) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hEdef]; exact Real.exp_pos _
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min (r0 / 4) (δ / 2) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρdef]; exact lt_min (by positivity) (by positivity)
  have hρr : ρ ≤ r0 / 4 := by rw [hρdef]; exact min_le_left _ _
  have hρδ : ρ ≤ δ / 2 := by rw [hρdef]; exact min_le_right _ _
  refine ⟨ρ / E, div_pos hρ0 hE0, fun Q P V s hV hIV hNV hQ hP => ?_⟩
  -- the truncated solution through the reversed state
  obtain ⟨X, hX0, hX⟩ := exists_cutSolution (n := 3) (G := G) (m := m) hG hm hrc0
    ((Q s, -P s) : PS 3)
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ → PS 3, Y = fun t => (q (ts + t), p (ts + t)) := ⟨_, rfl⟩
  have hY1 : ∀ t, (Y t).1 = q (ts + t) := fun t => by rw [hYdef]
  have hY2 : ∀ t, (Y t).2 = p (ts + t) := fun t => by rw [hYdef]
  have hYd : ∀ t ∈ Icc 0 T, HasDerivAt Y (cutField G m rc (Y t)) t := by
    intro t ht
    have htpos : 0 < ts + t := by linarith [ht.1]
    have hmem : ts + t ∈ Icc ts t₀ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hq1 : HasDerivAt q (p (ts + t)) (ts + t) := hasDerivAt_pi.2 (hej.velocity _ htpos)
    have hp1 : HasDerivAt p (accel G m (q (ts + t))) (ts + t) :=
      hasDerivAt_pi.2 (hej.newton _ htpos)
    have hq2 : HasDerivAt (fun τ => q (ts + τ)) (p (ts + t)) t := hq1.comp_const_add ts t
    have hp2 : HasDerivAt (fun τ => p (ts + τ)) (accel G m (q (ts + t))) t :=
      hp1.comp_const_add ts t
    have hcut : accelCut G m rc (q (ts + t)) = accel G m (q (ts + t)) :=
      accelCut_eq fun i j hij => le_trans (by linarith) (hsepq _ hmem i j hij)
    rw [hYdef]
    show HasDerivAt (fun τ => ((q (ts + τ), p (ts + τ)) : PS 3))
      (p (ts + t), accelCut G m rc (q (ts + t))) t
    rw [hcut]
    exact hq2.prodMk hp2
  have hlip : ∀ _ : ℝ, LipschitzWith ⟨cutK G m rc, (cutK_pos hG hm hrc0).le⟩
      (cutField G m rc) := fun _ =>
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm]
      exact cutField_lipschitz hG hm hrc0 x y
  have h0 : ‖X 0 - Y 0‖ ≤ ρ / E := by
    rw [hX0, hYdef]
    show ‖((Q s, -P s) : PS 3) - (q (ts + 0), p (ts + 0))‖ ≤ ρ / E
    rw [add_zero, Prod.mk_sub_mk, Prod.norm_def]
    have e : -P s - p ts = -(P s + p ts) := by abel
    rw [e, norm_neg]
    exact max_le hQ.le hP.le
  have hgron : ∀ t ∈ Icc 0 T, ‖X t - Y t‖ ≤ ρ := by
    intro t ht
    have key := dist_le_of_trajectories_ODE (v := fun _ => cutField G m rc) (f := X) (g := Y)
      (a := 0) (b := T) (δ := ρ / E) hlip
      (fun s _ => (hX s).continuousAt.continuousWithinAt)
      (fun s _ => (hX s).hasDerivWithinAt)
      (fun s hs => (hYd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hYd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
      (by rw [dist_eq_norm]; exact h0) t ht
    rw [dist_eq_norm] at key
    have h1 : Real.exp (cutK G m rc * (t - 0)) ≤ E := by
      rw [hEdef]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) (cutK_pos hG hm hrc0).le
    calc ‖X t - Y t‖ ≤ ρ / E * Real.exp (cutK G m rc * (t - 0)) := key
      _ ≤ ρ / E * E := mul_le_mul_of_nonneg_left h1 (div_pos hρ0 hE0).le
      _ = ρ := div_mul_cancel₀ _ hE0.ne'
  have hXq : ∀ t ∈ Icc 0 T, ‖(X t).1 - q (ts + t)‖ ≤ ρ := fun t ht => by
    have h := norm_fst_le (X t - Y t)
    rw [Prod.fst_sub, hY1] at h
    exact le_trans h (hgron t ht)
  have hXp : ∀ t ∈ Icc 0 T, ‖(X t).2 - p (ts + t)‖ ≤ ρ := fun t ht => by
    have h := norm_snd_le (X t - Y t)
    rw [Prod.snd_sub, hY2] at h
    exact le_trans h (hgron t ht)
  have hsepX : ∀ t ∈ Icc 0 T, ∀ i j, i ≠ j → r0 / 2 ≤ ‖(X t).1 j - (X t).1 i‖ := by
    intro t ht i j hij
    have hmem : ts + t ∈ Icc ts t₀ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := hsepq _ hmem i j hij
    have hj : ‖(X t).1 j - q (ts + t) j‖ ≤ ρ :=
      le_trans (norm_le_pi_norm ((X t).1 - q (ts + t)) j) (hXq t ht)
    have hi : ‖(X t).1 i - q (ts + t) i‖ ≤ ρ :=
      le_trans (norm_le_pi_norm ((X t).1 - q (ts + t)) i) (hXq t ht)
    have e : q (ts + t) j - q (ts + t) i = ((X t).1 j - (X t).1 i)
        - (((X t).1 j - q (ts + t) j) - ((X t).1 i - q (ts + t) i)) := by abel
    have h3 : ‖q (ts + t) j - q (ts + t) i‖ ≤ ‖(X t).1 j - (X t).1 i‖
        + (‖(X t).1 j - q (ts + t) j‖ + ‖(X t).1 i - q (ts + t) i‖) := by
      rw [e]
      exact le_trans (norm_sub_le _ _) (add_le_add le_rfl (norm_sub_le _ _))
    linarith
  -- the open set where the truncated solution is separated and the motion is defined
  obtain ⟨U, hUdef⟩ : ∃ U : Set ℝ, U = {u | ∀ i j, i ≠ j → rc < ‖(X u).1 j - (X u).1 i‖} ∩
      {u | s - u ∈ V} := ⟨_, rfl⟩
  have hXc : Continuous (fun u => (X u).1) :=
    continuous_iff_continuousAt.2 fun u => (hX.hasDerivAt_fst u).continuousAt
  have hUopen : IsOpen U := by
    rw [hUdef]
    refine IsOpen.inter ?_ (hV.preimage (continuous_const.sub continuous_id))
    rw [isOpen_iff_mem_nhds]
    intro u hu
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun t h => (h hij).elim
    · have hc : ContinuousAt (fun t => ‖(X t).1 j - (X t).1 i‖) u :=
        ((continuousAt_pi.1 hXc.continuousAt j).sub (continuousAt_pi.1 hXc.continuousAt i)).norm
      exact (hc.eventually (lt_mem_nhds (hu i j hij))).mono fun t ht _ => ht
  have hIU : Icc 0 T ⊆ U := by
    intro u hu
    rw [hUdef]
    refine ⟨fun i j hij => ?_, hIV ⟨by linarith [hu.2, hTdef], by linarith [hu.1]⟩⟩
    have := hsepX u hu i j hij
    rw [hrcdef]
    linarith
  have h0I : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT0⟩
  obtain ⟨K, hKdef⟩ : ∃ K : Set ℝ, K = connectedComponentIn U 0 := ⟨_, rfl⟩
  have hKopen : IsOpen K := by rw [hKdef]; exact hUopen.connectedComponentIn
  have hKpc : IsPreconnected K := by rw [hKdef]; exact isPreconnected_connectedComponentIn
  have hIK : Icc 0 T ⊆ K := by
    rw [hKdef]; exact isPreconnected_Icc.subset_connectedComponentIn h0I hIU
  have hKU : K ⊆ U := by rw [hKdef]; exact connectedComponentIn_subset _ _
  -- both motions satisfy Newton's equations on `K`
  have hNX : GlobalGluing.NewtonOn G m (fun u => (X u).1) (fun u => (X u).2) K := by
    intro u hu
    have hs : ∀ i j, i ≠ j → rc < ‖(X u).1 j - (X u).1 i‖ := by
      have := hKU hu
      rw [hUdef] at this
      exact this.1
    refine ⟨fun i j hij h => ?_, fun i => hasDerivAt_pi.1 (hX.hasDerivAt_fst u) i, fun i => ?_⟩
    · have h' : (X u).1 i = (X u).1 j := h
      have h3 := hs i j hij
      rw [h', sub_self, norm_zero] at h3
      linarith
    · have h3 := hasDerivAt_pi.1 (hX.hasDerivAt_snd u) i
      rwa [accelCut_eq fun i j hij => (hs i j hij).le] at h3
  have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => s - x) (-1) t := fun t => by
    simpa using (hasDerivAt_id t).const_sub s
  have hNQ : GlobalGluing.NewtonOn G m (fun u => Q (s - u)) (fun u => -P (s - u)) K := by
    intro u hu
    have hsV : s - u ∈ V := by
      have := hKU hu
      rw [hUdef] at this
      exact this.2
    obtain ⟨h1, h2, h3⟩ := hNV (s - u) hsV
    refine ⟨fun i j hij => h1 i j hij, fun i => ?_, fun i => ?_⟩
    · have h := (h2 i).scomp u (hd u)
      simpa [Function.comp_def] using h
    · have h := ((h3 i).scomp u (hd u)).fun_neg
      first
        | simpa [Function.comp_def] using h
        | (simp only [Function.comp_def] at h; exact h)
  have heq := GlobalGluing.NewtonOn.eqOn hG hm hNX hNQ hKopen hKpc (hIK h0I)
    (by rw [hX0, sub_zero]) (by rw [hX0, sub_zero]) T (hIK ⟨hT0, le_rfl⟩)
  obtain ⟨e1, e2⟩ := heq
  have hTm : T ∈ Icc 0 T := ⟨hT0, le_rfl⟩
  have ht0 : ts + T = t₀ := by rw [hTdef]; ring
  have h1 := hXq T hTm
  have h2 := hXp T hTm
  rw [ht0, e1] at h1
  rw [ht0, e2] at h2
  rw [← hTdef]
  have e : -P (s - T) - p t₀ = -(P (s - T) + p t₀) := by abel
  rw [e, norm_neg] at h2
  exact ⟨by linarith, by linarith⟩

/-- **(L3) for global solutions.** -/
theorem transport_back_solution {G : ℝ} {m : Fin 3 → ℝ} (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    {q p : ℝ → Fin 3 → Pt} {L b : Fin 3 → Pt} (hej : IsEjection G m q p L b) {ts t₀ : ℝ}
    (hts : 0 < ts) (hlt : ts ≤ t₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (Q P : ℝ → Fin 3 → Pt) (s : ℝ), IsSolution G m Q P →
      ‖Q s - q ts‖ < ε → ‖P s + p ts‖ < ε →
      ‖Q (s - (t₀ - ts)) - q t₀‖ < δ ∧ ‖P (s - (t₀ - ts)) + p t₀‖ < δ := by
  obtain ⟨ε, hε, H⟩ := transport_back hG hm hej hts hlt hδ
  exact ⟨ε, hε, fun Q P s hsol hQ hP => H Q P univ s isOpen_univ (subset_univ _)
    (GlobalGluing.newtonOn_of_isSolution hsol univ) hQ hP⟩

/-- **(L3) Corollary for the final assembly.** To produce, for the ejection `(q, p)` and given
`t₀ > 0`, `δ > 0`, a solution as in the conclusion of `BeamAccumulationRev`, it suffices to produce
one that passes within `ε` of `(q t*, -p t*)` for the `ε` given here, for any `0 < t* ≤ t₀`. -/
theorem beamRev_of_near {G : ℝ} {m : Fin 3 → ℝ} (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    {q p : ℝ → Fin 3 → Pt} {L b : Fin 3 → Pt} (hej : IsEjection G m q p L b) {ts t₀ : ℝ}
    (hts : 0 < ts) (hlt : ts ≤ t₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ a : Fin 3 → Pt,
      (∃ (Q P : ℝ → Fin 3 → Pt) (s : ℝ), IsSolution G m Q P ∧
        (∀ i, Tendsto (fun t => P t i) atTop (𝓝 (-a i))) ∧ ‖Q s - q ts‖ < ε ∧ ‖P s + p ts‖ < ε) →
      ∃ (Q P : ℝ → Fin 3 → Pt) (s : ℝ), IsSolution G m Q P ∧
        (∀ i, Tendsto (fun t => P t i) atTop (𝓝 (-a i))) ∧ ‖Q s - q t₀‖ < δ ∧ ‖P s + p t₀‖ < δ := by
  obtain ⟨ε, hε, H⟩ := transport_back_solution hG hm hej hts hlt hδ
  refine ⟨ε, hε, fun a ⟨Q, P, s, hsol, hlim, hQ, hP⟩ => ?_⟩
  obtain ⟨h1, h2⟩ := H Q P s hsol hQ hP
  exact ⟨Q, P, s - (t₀ - ts), hsol, hlim, h1, h2⟩

/-! ## (L4) Rotations and the direction of the first Jacobi vector -/

lemma toC_rot (θ : ℝ) (z : Pt) : toC (rot θ z) = Complex.exp (θ * Complex.I) * toC z := by
  have h1 : toC (rot θ z) = ⟨Real.cos θ * z 0 - Real.sin θ * z 1,
      Real.cos θ * z 1 + Real.sin θ * z 0⟩ := by
    show (⟨rot θ z 0, rot θ z 1⟩ : ℂ) = _
    simp [rot, perp]
    ring_nf
  rw [h1, Complex.exp_mul_I]
  apply Complex.ext
  · simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, toC]
  · simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, toC]

lemma jacobiZ₁_rot (θ : ℝ) (q : ℝ → Fin 3 → Pt) (t : ℝ) :
    jacobiZ₁ (fun u i => rot θ (q u i)) t = Complex.exp (θ * Complex.I) * jacobiZ₁ q t := by
  unfold jacobiZ₁
  rw [toC_rot, toC_rot]
  ring

lemma jacobiZ₂_rot (θ : ℝ) (q : ℝ → Fin 3 → Pt) (t : ℝ) :
    jacobiZ₂ (fun u i => rot θ (q u i)) t = Complex.exp (θ * Complex.I) * jacobiZ₂ q t := by
  unfold jacobiZ₂
  rw [toC_rot]
  ring

lemma normSq_exp_I (θ : ℝ) : Complex.normSq (Complex.exp (θ * Complex.I)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- The reduced vector is invariant under a rotation of the motion. -/
theorem redVec_rot (θ : ℝ) (q p : ℝ → Fin 3 → Pt) (t : ℝ) :
    redVec (fun u i => rot θ (q u i)) (fun u i => rot θ (p u i)) t = redVec q p t := by
  unfold redVec
  rw [jacobiZ₁_rot, jacobiZ₂_rot, jacobiZ₁_rot, jacobiZ₂_rot,
    LongitudinalSign.toState_mul_unit _ _ _ _ _ (normSq_exp_I θ)]

lemma dir_mul (z c : ℂ) : dir (z * c) = dir z * dir c := by
  unfold dir
  rw [norm_mul, Complex.ofReal_mul, mul_div_mul_comm]

lemma dir_exp_I (θ : ℝ) : dir (Complex.exp (θ * Complex.I)) = Complex.exp (θ * Complex.I) := by
  unfold dir
  rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one]

lemma dir_exp (w : ℂ) : dir (Complex.exp w) = Complex.exp (w.im * Complex.I) := by
  have e : Complex.exp w = (Real.exp w.re : ℂ) * Complex.exp (w.im * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  rw [e, mul_comm, dir_mul, dir_exp_I]
  have h : dir (Real.exp w.re : ℂ) = 1 := by
    unfold dir
    rw [Complex.norm_of_nonneg (Real.exp_pos _).le]
    exact div_self (by exact_mod_cast (Real.exp_pos _).ne')
  rw [h, mul_one]

/-- The direction of `Z₁` turns by the angle `θ` under a rotation of the motion. -/
theorem dir_jacobiZ₁_rot (θ : ℝ) (q : ℝ → Fin 3 → Pt) (t : ℝ) :
    dir (jacobiZ₁ (fun u i => rot θ (q u i)) t)
      = Complex.exp (θ * Complex.I) * dir (jacobiZ₁ q t) := by
  rw [jacobiZ₁_rot, dir_mul, dir_exp_I]

/-- **(L4) Rotating an ejection to the configuration `lagrange0`.** An ejection with
configuration `rot θ lagrange0`, rotated by `-θ`, is an ejection with configuration `lagrange0`,
with the same hypotheses on the outgoing velocities, the same reduced vectors (also of the reversed
states) and first Jacobi vector turned by `-θ`. -/
theorem rotate_to_lagrange0 {G : ℝ} {m : Fin 3 → ℝ} {q p : ℝ → Fin 3 → Pt} {b : Fin 3 → Pt}
    {θ : ℝ} (h : IsEjection G m q p (fun i => rot θ (lagrange0 i)) b) :
    IsEjection G m (fun t i => rot (-θ) (q t i)) (fun t i => rot (-θ) (p t i)) lagrange0
        (fun i => rot (-θ) (b i)) ∧
      ((∑ i, b i = 0) → ∑ i, rot (-θ) (b i) = 0) ∧
      ((∀ i j, i ≠ j → b i ≠ b j) → ∀ i j, i ≠ j → rot (-θ) (b i) ≠ rot (-θ) (b j)) ∧
      (∀ t, redVec (fun t i => rot (-θ) (q t i)) (fun t i => rot (-θ) (p t i)) t
        = redVec q p t) ∧
      (∀ t, redVec (fun t i => rot (-θ) (q t i)) (negV fun t i => rot (-θ) (p t i)) t
        = redVec q (negV p) t) ∧
      (∀ t, jacobiZ₁ (fun t i => rot (-θ) (q t i)) t
        = Complex.exp ((-θ : ℝ) * Complex.I) * jacobiZ₁ q t) ∧
      (∀ t, dir (jacobiZ₁ (fun t i => rot (-θ) (q t i)) t)
        = Complex.exp ((-θ : ℝ) * Complex.I) * dir (jacobiZ₁ q t)) := by
  refine ⟨?_, fun hb => ?_, fun hd i j hij he => hd i j hij (rot_injective _ he),
    fun t => redVec_rot _ q p t, fun t => ?_, fun t => jacobiZ₁_rot _ q t,
    fun t => dir_jacobiZ₁_rot _ q t⟩
  · have h1 := h.rotate (-θ)
    have h2 : (fun i => rot (-θ) (rot θ (lagrange0 i))) = lagrange0 := by
      funext i
      rw [rot_rot, neg_add_cancel, rot_zero]
    rw [h2] at h1
    exact h1
  · have e : ∑ i, rot (-θ) (b i) = rotCLM (-θ) (∑ i, b i) := by
      rw [map_sum]; rfl
    rw [e, hb, map_zero]
  · have e : (negV fun t i => rot (-θ) (p t i)) = fun t i => rot (-θ) (negV p t i) := by
      funext t i
      unfold negV
      exact (map_neg (rotCLM (-θ)) (p t i)).symm
    rw [e]
    exact redVec_rot _ q (negV p) t

/-- **(L4) The direction of `Z₁` at the collision.** Along an ejection with limiting
configuration `L` (with `L 2 ≠ L 0`), the direction of the first Jacobi vector tends to that of
`Z₁` of `L` as `t → 0⁺`. -/
theorem dir_tendsto_collision {G : ℝ} {m : Fin 3 → ℝ} {q p : ℝ → Fin 3 → Pt} {L b : Fin 3 → Pt}
    (h : IsEjection G m q p L b) (hL : L 2 ≠ L 0) :
    Tendsto (fun t => dir (jacobiZ₁ q t)) (𝓝[>] 0)
      (𝓝 (dir ((b0 : ℂ) * (toC (L 2) - toC (L 0))))) := by
  have hc : ∀ i, Tendsto (fun t => (((configSize (q t))⁻¹ : ℝ) : ℂ) * toC (q t i)) (𝓝[>] 0)
      (𝓝 (toC (L i))) := by
    intro i
    have h1 := (toCL.continuous.tendsto (L i)).comp (h.shape i)
    refine h1.congr fun t => ?_
    show toC ((configSize (q t))⁻¹ • q t i) = _
    rw [map_smul, Complex.real_smul]
  have h1 : Tendsto (fun t => (b0 : ℂ) * ((((configSize (q t))⁻¹ : ℝ) : ℂ) * toC (q t 2)
      - (((configSize (q t))⁻¹ : ℝ) : ℂ) * toC (q t 0))) (𝓝[>] 0)
      (𝓝 ((b0 : ℂ) * (toC (L 2) - toC (L 0)))) :=
    ((hc 2).sub (hc 0)).const_mul _
  have hne : (b0 : ℂ) * (toC (L 2) - toC (L 0)) ≠ 0 :=
    mul_ne_zero b0_ne_c (sub_ne_zero.mpr fun h' => hL (toC_injective h'))
  have hcont : ContinuousAt dir ((b0 : ℂ) * (toC (L 2) - toC (L 0))) := by
    unfold dir
    refine continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
      ?_
    exact_mod_cast (norm_pos_iff.mpr hne).ne'
  refine (hcont.tendsto.comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hpos := LagrangeEjection.configSize_pos (h.collisionFree t ht 0 1 (by decide))
  have e : (b0 : ℂ) * ((((configSize (q t))⁻¹ : ℝ) : ℂ) * toC (q t 2)
      - (((configSize (q t))⁻¹ : ℝ) : ℂ) * toC (q t 0))
      = jacobiZ₁ q t * (((configSize (q t))⁻¹ : ℝ) : ℂ) := by
    unfold jacobiZ₁; ring
  show dir ((b0 : ℂ) * ((((configSize (q t))⁻¹ : ℝ) : ℂ) * toC (q t 2)
      - (((configSize (q t))⁻¹ : ℝ) : ℂ) * toC (q t 0))) = dir (jacobiZ₁ q t)
  rw [e, dir_mul]
  have h2 : dir (((configSize (q t))⁻¹ : ℝ) : ℂ) = 1 := by
    unfold dir
    rw [Complex.norm_of_nonneg (inv_pos.mpr hpos).le]
    exact div_self (by exact_mod_cast (inv_pos.mpr hpos).ne')
  rw [h2, mul_one]

lemma lagrange0_Z₁ : (b0 : ℂ) * (toC (lagrange0 2) - toC (lagrange0 0)) = (b0 : ℂ) := by
  have e : toC (lagrange0 2) - toC (lagrange0 0) = 1 := by
    rw [LagrangeEjection.toC_lagrange0_two, LagrangeEjection.toC_lagrange0_zero]
    apply Complex.ext
    · norm_num
    · norm_num
  rw [e, mul_one]

/-- For the configuration `rot θ lagrange0` the limiting direction is `exp (i θ)`. -/
theorem dir_collision_rot (θ : ℝ) :
    dir ((b0 : ℂ) * (toC (rot θ (lagrange0 2)) - toC (rot θ (lagrange0 0))))
      = Complex.exp (θ * Complex.I) := by
  rw [toC_rot, toC_rot, ← mul_sub, mul_left_comm, lagrange0_Z₁, dir_mul, dir_exp_I]
  have h : dir (b0 : ℂ) = 1 := by
    unfold dir
    rw [Complex.norm_of_nonneg b0_pos.le]
    exact div_self b0_ne_c
  rw [h, mul_one]

lemma lagrange_rot_ne (θ : ℝ) : rot θ (lagrange0 2) ≠ rot θ (lagrange0 0) := by
  intro h
  have h1 := congrArg toC (rot_injective θ h)
  have h2 := lagrange0_Z₁
  rw [h1, sub_self, mul_zero] at h2
  exact b0_ne_c h2.symm

/-- **(L4) Transport of `Z₁` along the reduced orbit, between two finite times.** If the reduced
orbit `y` in the rescaled time `θ` (with `θ' = 1/R`, `y (θ u) = redVec q p u`) is continuous on an
open set containing `[θ t, θ t']`, then `Z₁(t') = Z₁(t) exp (∫_{θ t}^{θ t'} β₁)`. -/
theorem jacobiZ₁_transport {q p : ℝ → Fin 3 → Pt} {θ : ℝ → ℝ} {y : ℝ → Fin 6 → ℝ} {t t' : ℝ}
    (htt : t ≤ t') (hN : ∀ u ∈ Icc t t', NewtonAt q p u)
    (hθd : ∀ u ∈ Icc t t', HasDerivAt θ (bigR (jacobiZ₁ q u) (jacobiZ₂ q u))⁻¹ u)
    (hy : ∀ u ∈ Icc t t', y (θ u) = redVec q p u)
    (hθI : ∀ u ∈ Icc t t', θ u ∈ Icc (θ t) (θ t'))
    {S : Set ℝ} (hS : IsOpen S) (hIS : Icc (θ t) (θ t') ⊆ S) (hyc : ∀ σ ∈ S, ContinuousAt y σ) :
    jacobiZ₁ q t' = jacobiZ₁ q t * Complex.exp (∫ σ in θ t..θ t', (State.ofVec (y σ)).β₁) := by
  set β : ℝ → ℂ := fun σ => (State.ofVec (y σ)).β₁ with hβdef
  have hβc : ∀ σ ∈ S, ContinuousAt β σ := fun σ hσ =>
    (GlobalGluing.continuous_mk 2 3).continuousAt.comp (hyc σ hσ)
  have hle : θ t ≤ θ t' := (hθI t' ⟨htt, le_rfl⟩).1
  have hint : ∀ x ∈ Icc (θ t) (θ t'), IntervalIntegrable β MeasureTheory.volume (θ t) x := by
    intro x hx
    refine ContinuousOn.intervalIntegrable fun σ hσ => (hβc σ (hIS ?_)).continuousWithinAt
    rw [uIcc_of_le hx.1] at hσ
    exact ⟨hσ.1, hσ.2.trans hx.2⟩
  have hmeas : ∀ x ∈ S, StronglyMeasurableAtFilter β (𝓝 x) :=
    ContinuousAt.stronglyMeasurableAtFilter hS hβc
  set g : ℝ → ℂ := fun u => ∫ σ in θ t..θ u, β σ with hgdef
  have hg : ∀ u ∈ Icc t t', HasDerivAt g
      ((bigR (jacobiZ₁ q u) (jacobiZ₂ q u))⁻¹ • β (θ u)) u := by
    intro u hu
    have h1 := intervalIntegral.integral_hasDerivAt_right (hint _ (hθI u hu))
      (hmeas _ (hIS (hθI u hu))) (hβc _ (hIS (hθI u hu)))
    exact h1.scomp u (hθd u hu)
  set F : ℝ → ℂ := fun u => jacobiZ₁ q u * Complex.exp (-g u) with hFdef
  have hF : ∀ u ∈ Icc t t', HasDerivAt F 0 u := by
    intro u hu
    have h1 := ((hN u hu).hasDerivAt_Z₁).mul ((hg u hu).neg.cexp)
    refine h1.congr_deriv ?_
    have h0 := (hN u hu).Z₁_ne_zero
    have hR : ((bigR (jacobiZ₁ q u) (jacobiZ₂ q u) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (bigR_pos _ h0).ne'
    have hβu : β (θ u) = (bigR (jacobiZ₁ q u) (jacobiZ₂ q u) : ℂ) * jacobiZ₁ p u / jacobiZ₁ q u := by
      rw [hβdef]
      simp only
      rw [hy u hu]
      unfold redVec
      rw [State.ofVec_toVec]
      rfl
    rw [hβu, Complex.real_smul, Complex.ofReal_inv]
    field_simp
    try ring
  have hFc : ContinuousOn F (Icc t t') := fun u hu => (hF u hu).continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hFc
    (fun u hu => (hF u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt) t' ⟨htt, le_rfl⟩
  have hgt : g t = 0 := by rw [hgdef]; simp
  simp only [hFdef, hgt, neg_zero, Complex.exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- **(L4) The direction of `Z₁` between two finite times:**
`dir Z₁(t') = dir Z₁(t) exp (i ∫_{θ t}^{θ t'} b)` with `b = y 3 = Im β₁`. -/
theorem dir_transport {q p : ℝ → Fin 3 → Pt} {θ : ℝ → ℝ} {y : ℝ → Fin 6 → ℝ} {t t' : ℝ}
    (htt : t ≤ t') (hN : ∀ u ∈ Icc t t', NewtonAt q p u)
    (hθd : ∀ u ∈ Icc t t', HasDerivAt θ (bigR (jacobiZ₁ q u) (jacobiZ₂ q u))⁻¹ u)
    (hy : ∀ u ∈ Icc t t', y (θ u) = redVec q p u)
    (hθI : ∀ u ∈ Icc t t', θ u ∈ Icc (θ t) (θ t'))
    {S : Set ℝ} (hS : IsOpen S) (hIS : Icc (θ t) (θ t') ⊆ S) (hyc : ∀ σ ∈ S, ContinuousAt y σ) :
    dir (jacobiZ₁ q t') = dir (jacobiZ₁ q t)
      * Complex.exp ((∫ σ in θ t..θ t', y σ 3 : ℝ) * Complex.I) := by
  rw [jacobiZ₁_transport htt hN hθd hy hθI hS hIS hyc, dir_mul, dir_exp]
  have hle : θ t ≤ θ t' := (hθI t' ⟨htt, le_rfl⟩).1
  rw [PassageRotation.im_integral_β₁]
  intro σ hσ
  rw [uIcc_of_le hle] at hσ
  exact (hyc σ (hIS hσ)).continuousWithinAt

lemma lagrange0_ne : lagrange0 2 ≠ lagrange0 0 := by
  intro h
  have h2 := lagrange0_Z₁
  rw [h, sub_self, mul_zero] at h2
  exact b0_ne_c h2.symm

lemma dir_b0 : dir (b0 : ℂ) = 1 := by
  unfold dir
  rw [Complex.norm_of_nonneg b0_pos.le]
  exact div_self b0_ne_c

/-- **(L4) The angle of the entrance point.** For an ejection with configuration `lagrange0`, with
the data of `entrance_data`: the coordinate `b` of the reduced orbit of the reversed motion,
`bL τ = (revLin (y (-(τ + τs)))) 3` (the coordinate `b` along the forward orbit in the box from
`(ΨL sL, sL)`), is integrable on `(0, ∞)`, and the direction of the first Jacobi vector at `t*` is
`exp (-i IS)` with `IS = ∫_{(0,∞)} bL`. -/
theorem entrance_angle {q p : ℝ → Fin 3 → Pt} {b : Fin 3 → Pt}
    (h : IsEjection 1 (fun _ => 1) q p lagrange0 b) (hb : ∑ i, b i = 0)
    (hdist : ∀ i j, i ≠ j → b i ≠ b j)
    {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hBL : ConnectingData.Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A
      LagrangeFrame.D (√6 / 2) LagrangeFrame.bL ℓL LL ρL ΦL ΨL)
    {t₁ : ℝ} (ht₁ : 0 < t₁) :
    ∃ (θ : ℝ → ℝ) (y : ℝ → Fin 6 → ℝ) (τs ts : ℝ) (sL : LagrangeFrame.E3),
      0 < ts ∧ ts ≤ t₁ ∧ 1 ≤ τs ∧ θ ts = -τs ∧
      (∀ t, 0 < t → y (θ t) = redVec q p t) ∧
      Cone.ForwardOrbit (adaptedU fieldVec Lminus.toVec LagrangeFrame.frame)
        (adaptedS fieldVec Lminus.toVec LagrangeFrame.frame)
        (Metric.closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL)
        (fun τ => (LagrangeFrame.frame (revLin (y (-(τ + τs))) - Lminus.toVec)).1)
        (fun τ => (LagrangeFrame.frame (revLin (y (-(τ + τs))) - Lminus.toVec)).2) 0 ∧
      sL = (LagrangeFrame.frame (revLin (y (-(0 + τs))) - Lminus.toVec)).2 ∧
      LagrangeFrame.frame (redVec q (negV p) ts - Lminus.toVec) = (ΨL sL, sL) ∧
      ‖sL‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL ∧
      0 < Gvec (Lminus.toVec + LagrangeFrame.frame.symm (ΨL sL, sL)) ∧
      0 < ejEnergy q p ts ∧
      MeasureTheory.IntegrableOn (fun τ => revLin (y (-(τ + τs))) 3) (Ioi 0) ∧
      dir (jacobiZ₁ q ts)
        = Complex.exp ((-(∫ τ in Ioi 0, revLin (y (-(τ + τs))) 3) : ℝ) * Complex.I) := by
  obtain ⟨θ, y, τs, ts, sL, hts0, hts1, hτs, hθts, hmono, hbot, hθd, hy, hyL, -, hfo, hsL, -,
    hframe, -, hadm, hG, hE⟩ := entrance_data h hb hdist hBL ht₁
  refine ⟨θ, y, τs, ts, sL, hts0, hts1, hτs, hθts, hy, hfo, hsL, hframe, hadm, hG, hE, ?_⟩
  set bL : ℝ → ℝ := fun τ => revLin (y (-(τ + τs))) 3 with hbLdef
  -- exponential decay of `bL`
  have hadm' := hadm
  rw [hsL] at hadm'
  obtain ⟨-, hus, hsd⟩ := hBL.Ψuniq _ _ hfo hadm'
  obtain ⟨c, hcdef⟩ : ∃ c, c = LagrangeFrame.bL - ℓL - ℓL * LL := ⟨_, rfl⟩
  have hc : 0 < c := by have := hBL.hLs2; rw [hcdef]; linarith
  have hLL := hBL.hL
  obtain ⟨C, hCdef⟩ : ∃ C, C = ‖(LagrangeFrame.frame.symm :
      LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ))‖ * ((LL + 1) * ‖sL‖) := ⟨_, rfl⟩
  have hL3 : Lminus.toVec 3 = 0 := rfl
  have hbound : ∀ τ ≥ 0, ‖bL τ‖ ≤ C * Real.exp (-c * τ) := by
    intro τ hτ
    set z := LagrangeFrame.frame (revLin (y (-(τ + τs))) - Lminus.toVec) with hz
    have e : bL τ = (LagrangeFrame.frame.symm z) 3 := by
      rw [hz, ContinuousLinearEquiv.symm_apply_apply, hbLdef]
      simp only [Pi.sub_apply, hL3, sub_zero]
    have h1 : ‖(LagrangeFrame.frame.symm z) 3‖ ≤ ‖LagrangeFrame.frame.symm z‖ :=
      norm_le_pi_norm _ 3
    have h2 : ‖LagrangeFrame.frame.symm z‖ ≤ ‖(LagrangeFrame.frame.symm :
        LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ))‖ * ‖z‖ :=
      (LagrangeFrame.frame.symm : LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ)).le_opNorm z
    have h3 : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
      rw [Prod.norm_def]
      exact max_le (by linarith [norm_nonneg z.2]) (by linarith [norm_nonneg z.1])
    have h4 : ‖z.1‖ ≤ LL * ‖z.2‖ := hus τ hτ
    have h5 : ‖z.2‖ ≤ ‖sL‖ * Real.exp (-c * τ) := by
      have := hsd τ hτ
      rw [hsL]
      rw [hcdef]
      exact this
    have h6 : ‖z‖ ≤ (LL + 1) * (‖sL‖ * Real.exp (-c * τ)) := by
      have := norm_nonneg z.2
      nlinarith
    rw [e]
    calc ‖(LagrangeFrame.frame.symm z) 3‖
        ≤ ‖(LagrangeFrame.frame.symm :
          LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ))‖ * ‖z‖ := h1.trans h2
      _ ≤ ‖(LagrangeFrame.frame.symm :
          LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ))‖
            * ((LL + 1) * (‖sL‖ * Real.exp (-c * τ))) :=
          mul_le_mul_of_nonneg_left h6 (norm_nonneg _)
      _ = C * Real.exp (-c * τ) := by rw [hCdef]; ring
  -- continuity of `bL` and of `y` on `(-∞, 0)`
  have hbLc : ∀ τ ≥ 0, ContinuousAt bL τ := by
    intro τ hτ
    have h1 := (hyL (τ + τs) (by linarith)).continuousAt
    have h2 : ContinuousAt (fun τ' => revLin (y (-(τ' + τs)))) τ :=
      ContinuousAt.comp (g := fun τ => revLin (y (-τ))) (f := fun τ' => τ' + τs) h1
        (continuous_id.add continuous_const).continuousAt
    exact (continuous_apply 3).continuousAt.comp h2
  have hyc : ∀ σ ∈ Iio (0 : ℝ), ContinuousAt y σ := by
    intro σ hσ
    have hσ' : σ < 0 := hσ
    have h1 := (hyL (-σ) (by linarith)).continuousAt
    have h2 : ContinuousAt (fun σ' => revEquiv (revLin (y (-(-σ'))))) σ :=
      revEquiv.continuous.continuousAt.comp (h1.comp continuous_neg.continuousAt)
    have e : (fun σ' => revEquiv (revLin (y (-(-σ'))))) = y := by
      funext σ'
      rw [neg_neg, OrbitsInBalls.revEquiv_eq, revLin_revLin]
    rw [e] at h2
    exact h2
  -- integrability
  have hint : MeasureTheory.IntegrableOn bL (Ioi 0) := by
    refine MeasureTheory.Integrable.mono'
      ((exp_neg_integrableOn_Ioi 0 hc).const_mul C) ?_ ?_
    · exact (ContinuousOn.aestronglyMeasurable (fun τ hτ => (hbLc τ (le_of_lt hτ)).continuousWithinAt)
        measurableSet_Ioi)
    · exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ =>
        hbound τ (le_of_lt hτ)
  refine ⟨hint, ?_⟩
  -- the relation at finite times
  have hfin : ∀ t ∈ Ioc 0 ts, dir (jacobiZ₁ q ts)
      = dir (jacobiZ₁ q t) * Complex.exp ((-(∫ τ in (0 : ℝ)..(-τs - θ t), bL τ) : ℝ)
        * Complex.I) := by
    intro t ht
    have hθI : ∀ u ∈ Icc t ts, θ u ∈ Icc (θ t) (θ ts) := fun u hu =>
      ⟨hmono.monotoneOn ht.1 (lt_of_lt_of_le ht.1 hu.1) hu.1,
        hmono.monotoneOn (lt_of_lt_of_le ht.1 hu.1) hts0 hu.2⟩
    have hIS : Icc (θ t) (θ ts) ⊆ Iio 0 := fun σ hσ => by
      have := hσ.2
      rw [hθts] at this
      show σ < 0
      linarith
    have hdt := dir_transport (t := t) (t' := ts) ht.2
      (fun u hu => h.newtonAt hb (lt_of_lt_of_le ht.1 hu.1))
      (fun u hu => hθd u (lt_of_lt_of_le ht.1 hu.1))
      (fun u hu => hy u (lt_of_lt_of_le ht.1 hu.1)) hθI isOpen_Iio hIS hyc
    have hfun : (fun σ => y σ 3) = fun σ => -bL (-τs - σ) := by
      funext σ
      rw [hbLdef]
      show y σ 3 = -(revLin (y (-((-τs - σ) + τs))) 3)
      rw [show -((-τs - σ) + τs) = σ by ring, revLin_apply]
      simp [revSign]
    have hI : (∫ σ in θ t..θ ts, y σ 3) = -(∫ τ in (0 : ℝ)..(-τs - θ t), bL τ) := by
      rw [hfun, intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left, hθts,
        sub_self]
    rw [hI] at hdt
    exact hdt
  -- the limit `t → 0⁺`
  have hA : Tendsto (fun t => dir (jacobiZ₁ q t)) (𝓝[>] 0) (𝓝 1) := by
    have h1 := dir_tendsto_collision h lagrange0_ne
    rw [lagrange0_Z₁, dir_b0] at h1
    exact h1
  have hB : Tendsto (fun t => -τs - θ t) (𝓝[>] 0) atTop := by
    have h1 := tendsto_neg_atBot_atTop.comp hbot
    exact tendsto_atTop_add_const_left _ (-τs) (by simpa [Function.comp_def] using h1)
  have hC := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint hB
  have hD : Tendsto (fun t => dir (jacobiZ₁ q t)
      * Complex.exp ((-(∫ τ in (0 : ℝ)..(-τs - θ t), bL τ) : ℝ) * Complex.I)) (𝓝[>] 0)
      (𝓝 (1 * Complex.exp ((-(∫ τ in Ioi 0, bL τ) : ℝ) * Complex.I))) := by
    refine hA.mul ?_
    have h1 := (Complex.continuous_ofReal.tendsto _).comp hC.neg
    exact (Complex.continuous_exp.tendsto _).comp (h1.mul_const Complex.I)
  rw [one_mul] at hD
  have hconst : Tendsto (fun t => dir (jacobiZ₁ q t)
      * Complex.exp ((-(∫ τ in (0 : ℝ)..(-τs - θ t), bL τ) : ℝ) * Complex.I)) (𝓝[>] 0)
      (𝓝 (dir (jacobiZ₁ q ts))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hts0] with t ht
    exact hfin t ht
  exact tendsto_nhds_unique hconst hD

/-- **(L4) The angle of the entrance point for the configuration `rot θ₀ lagrange0`.** Rotating
the ejection by `-θ₀` (`rotate_to_lagrange0`) and applying `entrance_angle`: the same reduced data
(the reduced vectors of the original ejection are those of the rotated one), and the direction of
`Z₁` at `t*` is `exp (i θ₀) exp (-i IS)`. -/
theorem entrance_angle_rot {q p : ℝ → Fin 3 → Pt} {b : Fin 3 → Pt} {θ₀ : ℝ}
    (h : IsEjection 1 (fun _ => 1) q p (fun i => rot θ₀ (lagrange0 i)) b) (hb : ∑ i, b i = 0)
    (hdist : ∀ i j, i ≠ j → b i ≠ b j)
    {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hBL : ConnectingData.Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A
      LagrangeFrame.D (√6 / 2) LagrangeFrame.bL ℓL LL ρL ΦL ΨL)
    {t₁ : ℝ} (ht₁ : 0 < t₁) :
    ∃ (θ : ℝ → ℝ) (y : ℝ → Fin 6 → ℝ) (τs ts : ℝ) (sL : LagrangeFrame.E3),
      0 < ts ∧ ts ≤ t₁ ∧ 1 ≤ τs ∧ θ ts = -τs ∧
      (∀ t, 0 < t → y (θ t) = redVec q p t) ∧
      Cone.ForwardOrbit (adaptedU fieldVec Lminus.toVec LagrangeFrame.frame)
        (adaptedS fieldVec Lminus.toVec LagrangeFrame.frame)
        (Metric.closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL)
        (fun τ => (LagrangeFrame.frame (revLin (y (-(τ + τs))) - Lminus.toVec)).1)
        (fun τ => (LagrangeFrame.frame (revLin (y (-(τ + τs))) - Lminus.toVec)).2) 0 ∧
      sL = (LagrangeFrame.frame (revLin (y (-(0 + τs))) - Lminus.toVec)).2 ∧
      LagrangeFrame.frame (redVec q (negV p) ts - Lminus.toVec) = (ΨL sL, sL) ∧
      ‖sL‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL ∧
      0 < Gvec (Lminus.toVec + LagrangeFrame.frame.symm (ΨL sL, sL)) ∧
      0 < ejEnergy q p ts ∧
      MeasureTheory.IntegrableOn (fun τ => revLin (y (-(τ + τs))) 3) (Ioi 0) ∧
      dir (jacobiZ₁ q ts) = Complex.exp (θ₀ * Complex.I)
        * Complex.exp ((-(∫ τ in Ioi 0, revLin (y (-(τ + τs))) 3) : ℝ) * Complex.I) := by
  obtain ⟨h', hb', hd', hred, hredn, -, hdir⟩ := rotate_to_lagrange0 h
  obtain ⟨θ, y, τs, ts, sL, hts0, hts1, hτs, hθts, hy, hfo, hsL, hframe, hadm, hG, -, hint,
    hang⟩ := entrance_angle h' (hb' hb) (hd' hdist) hBL ht₁
  refine ⟨θ, y, τs, ts, sL, hts0, hts1, hτs, hθts, fun t ht => (hy t ht).trans (hred t), hfo,
    hsL, by rw [← hredn ts]; exact hframe, hadm, hG, h.energy_pos hb hdist hts0, hint, ?_⟩
  rw [← hang, hdir, ← mul_assoc, ← Complex.exp_add]
  push_cast
  rw [neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]

end

end CollinearScattering.LagrangeSide
