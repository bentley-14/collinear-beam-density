import CollinearScattering.EulerEjection
import CollinearScattering.RotationLimit
import CollinearScattering.GlobalGluing
import CollinearScattering.Symmetry
import CollinearScattering.NearCollisionDensity

/-!
# Euler ejections are collinear

An ejection from total collision whose limiting configuration is an Euler configuration with the
middle body at the centre of mass is collinear for all time, so its outgoing velocities are
collinear. Three unit masses, `G = 1`.

* (X1) `euler_backward_stable_zero`: along every backward orbit in the box at `Eplus` with
  admissible unstable coordinate, all three stable coordinates `0, 1, 2` vanish (the reflection
  argument of `RotationLimit.euler_backward_b_zero`, for every coordinate changed by `Rs`); so the
  state has `y = b = d = 0` (`euler_backward_ybd_zero`).
* `ejection_reduced_collinear_at`: some time `t₁ > 0` of an Euler ejection has reduced state with
  `y = b = d = 0` (from (X1) and (E2) `EulerEjection.ejection_backwardOrbit_Eplus`).
* (X3) `collinear_of_reduced`: if the reduced state of the ejection at one time has
  `y = b = d = 0`, then positions and velocities at that time lie on one line `ℝ e` through the
  origin; the reflection in that line maps the motion to a motion, which agrees with it at that
  time, hence at every positive time (`GlobalGluing.NewtonOn.eqOn`); so every position, velocity
  and outgoing velocity lies on the line, and the reduced state has `y = b = d = 0` at every time.
* (X2) `ejection_reduced_ybd_zero`: the reduced state of an Euler ejection has `y = b = d = 0` at
  every positive time.
* (X4) `euler_ejection_not_nonCollinear`, `rot_euler_ejection_not_nonCollinear`.
-/

namespace CollinearScattering.EulerExclusion

open Set Filter Topology Metric
open CollinearScattering.Reduced CollinearScattering.ConnectingData CollinearScattering.PassageBVP
open CollinearScattering.PassageData CollinearScattering.TransitDefect
open CollinearScattering.PassageRotation CollinearScattering.RotationLimit
open CollinearScattering.EulerEjection CollinearScattering.GlobalGluing

noncomputable section

/-! ## (X1) The unstable manifold of `Eplus` is collinear in all stable coordinates -/

/-- At time `0`, a backward orbit in the box at `Eplus` with admissible unstable coordinate has
stable coordinates `0, 1, 2` equal to zero. -/
theorem euler_backward_stable_zero0 {a b ℓ L ρ : ℝ} {Φ : EulerFrame.E2 → EulerFrame.E4}
    {Ψ : EulerFrame.E4 → EulerFrame.E2}
    (hB : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      a b ℓ L ρ Φ Ψ) {u : ℝ → EulerFrame.E2} {s : ℝ → EulerFrame.E4}
    (o : Cone.BackwardOrbit (adaptedU fieldVec Eplus.toVec EulerFrame.frame)
      (adaptedS fieldVec Eplus.toVec EulerFrame.frame)
      (closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ) u s 0)
    (hu : ‖u 0‖ + ℓ * ρ / a ≤ ρ) : s 0 0 = 0 ∧ s 0 1 = 0 ∧ s 0 2 = 0 := by
  have h1 := (hB.Φuniq u s o hu).1
  have h2 := (hB.Φuniq u (fun t => Rs (s t)) (reflect_backward o) hu).1
  have h3 : Rs (s 0) = s 0 := h2.trans h1.symm
  have e0 := congrArg (fun y : EulerFrame.E4 => y 0) h3
  have e1 := congrArg (fun y : EulerFrame.E4 => y 1) h3
  have e2 := congrArg (fun y : EulerFrame.E4 => y 2) h3
  simp only [Rs_0, Rs_1, Rs_2] at e0 e1 e2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **(X1) The unstable manifold of `Eplus` is collinear:** along every backward orbit in the box
at `Eplus` with admissible unstable coordinate, the stable coordinates `0, 1, 2` vanish. -/
theorem euler_backward_stable_zero {a b ℓ L ρ : ℝ} {Φ : EulerFrame.E2 → EulerFrame.E4}
    {Ψ : EulerFrame.E4 → EulerFrame.E2}
    (hB : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      a b ℓ L ρ Φ Ψ) {u : ℝ → EulerFrame.E2} {s : ℝ → EulerFrame.E4}
    (o : Cone.BackwardOrbit (adaptedU fieldVec Eplus.toVec EulerFrame.frame)
      (adaptedS fieldVec Eplus.toVec EulerFrame.frame)
      (closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ) u s 0)
    (hu : ‖u 0‖ + ℓ * ρ / a ≤ ρ) : ∀ t ≤ 0, s t 0 = 0 ∧ s t 1 = 0 ∧ s t 2 = 0 := by
  intro t ht
  have hdec := (hB.Φuniq u s o hu).2.2 t ht
  have hrate : 0 < a - ℓ - ℓ * L := by linarith [hB.hLu2]
  have hexp : Real.exp ((a - ℓ - ℓ * L) * (t - 0)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hrate.le (by linarith))
  have hut : ‖u t‖ ≤ ‖u 0‖ :=
    hdec.trans (mul_le_of_le_one_right (norm_nonneg _) hexp)
  have h := euler_backward_stable_zero0 hB (backward_shift o ht) (by
    show ‖u (0 + t)‖ + ℓ * ρ / a ≤ ρ
    rw [zero_add]; linarith)
  simp only [zero_add] at h
  exact h

/-- **(X1), in the state coordinates:** the states `Eplus + frame⁻¹ (u t, s t)` of such a backward
orbit have `y = b = d = 0`. -/
theorem euler_backward_ybd_zero {a b ℓ L ρ : ℝ} {Φ : EulerFrame.E2 → EulerFrame.E4}
    {Ψ : EulerFrame.E4 → EulerFrame.E2}
    (hB : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      a b ℓ L ρ Φ Ψ) {u : ℝ → EulerFrame.E2} {s : ℝ → EulerFrame.E4}
    (o : Cone.BackwardOrbit (adaptedU fieldVec Eplus.toVec EulerFrame.frame)
      (adaptedS fieldVec Eplus.toVec EulerFrame.frame)
      (closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ) u s 0)
    (hu : ‖u 0‖ + ℓ * ρ / a ≤ ρ) :
    ∀ t ≤ 0, (Eplus.toVec + EulerFrame.frame.symm (u t, s t)) 1 = 0 ∧
      (Eplus.toVec + EulerFrame.frame.symm (u t, s t)) 3 = 0 ∧
      (Eplus.toVec + EulerFrame.frame.symm (u t, s t)) 5 = 0 := by
  intro t ht
  obtain ⟨h0, h1, h2⟩ := euler_backward_stable_zero hB o hu t ht
  have e1 := ptE_1 (u t, s t)
  have e3 := ptE_3 (u t, s t)
  have e5 := ptE_5 (u t, s t)
  unfold ptE at e1 e3 e5
  dsimp only at e1 e3 e5
  rw [h0] at e1
  rw [h2] at e3
  rw [h0, h1] at e5
  refine ⟨e1, e3, ?_⟩
  rw [e5]; ring

/-! ## One time of an Euler ejection with `y = b = d = 0` -/

variable {q p : ℝ → Fin 3 → Pt} {L b : Fin 3 → Pt}

lemma ptE_frame (w : Fin 6 → ℝ) : ptE (EulerFrame.frame (w - Eplus.toVec)) = w := by
  unfold ptE
  rw [ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]

/-- Some positive time of an ejection with middle body at the centre of the limiting
configuration has reduced state with `y = b = d = 0`. -/
theorem ejection_reduced_collinear_at (h : IsEjection 1 (fun _ => 1) q p L b) (hL1 : L 1 = 0)
    (hL02 : L 0 ≠ L 2) (hb : ∑ i, b i = 0) (hdist : ∀ i j, i ≠ j → b i ≠ b j) :
    ∃ t₁ > 0,
      (toState (jacobiZ₁ q t₁) (jacobiZ₂ q t₁) (jacobiZ₁ p t₁) (jacobiZ₂ p t₁)).y = 0 ∧
      (toState (jacobiZ₁ q t₁) (jacobiZ₂ q t₁) (jacobiZ₁ p t₁) (jacobiZ₂ p t₁)).b = 0 ∧
      (toState (jacobiZ₁ q t₁) (jacobiZ₂ q t₁) (jacobiZ₁ p t₁) (jacobiZ₂ p t₁)).d = 0 := by
  obtain ⟨ℓ, Lc, -, -, -, ρ₁, hρ₁, H⟩ := setup_Eplus (L₀ := 1) one_pos
  obtain ⟨-, Φ, Ψ, hB⟩ := H ρ₁ hρ₁ le_rfl
  obtain ⟨θ, y, -, s₁, hs₁, hmono, -, -, -, hy, -, -, -, -, hlim, o⟩ :=
    ejection_backwardOrbit_Eplus h hL1 hL02 hb hdist hρ₁
  have hv := vE_pos
  have hgap : 2 * ℓ < vE := hB.gapa
  have hℓ := hB.hℓ
  have hε : 0 < ρ₁ - ℓ * ρ₁ / vE := by
    have : ℓ * ρ₁ / vE < ρ₁ := by
      rw [div_lt_iff₀ hv]
      have : ℓ * ρ₁ < vE * ρ₁ := mul_lt_mul_of_pos_right (by linarith) hρ₁
      linarith
    linarith
  have hT : Tendsto (fun t => EulerFrame.frame (y (θ t) - Eplus.toVec)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (EulerFrame.frame.continuous.tendsto _).comp (hlim.sub_const Eplus.toVec)
    rw [sub_self, map_zero] at h1
    exact h1
  obtain ⟨t₁, ht₁s, ht₁⟩ :=
    ((hT.eventually (ball_mem_nhds 0 hε)).and (Ioo_mem_nhdsGT hs₁)).exists
  have hθ : θ t₁ < θ s₁ := hmono (mem_Ioi.mpr ht₁.1) (mem_Ioi.mpr hs₁) ht₁.2
  have hτ : θ t₁ - θ s₁ ≤ 0 := by linarith
  have o' := backward_shift o hτ
  have e : ∀ τ, τ + (θ t₁ - θ s₁) + θ s₁ = τ + θ t₁ := fun τ => by ring
  simp only [e] at o'
  have hsmall : ‖EulerFrame.frame (y (θ t₁) - Eplus.toVec)‖ < ρ₁ - ℓ * ρ₁ / vE := by
    have := mem_ball_zero_iff.mp ht₁s
    exact this
  have hu : ‖(EulerFrame.frame (y (0 + θ t₁) - Eplus.toVec)).1‖ + ℓ * ρ₁ / vE ≤ ρ₁ := by
    rw [zero_add]
    have := norm_fst_le (EulerFrame.frame (y (θ t₁) - Eplus.toVec))
    linarith
  obtain ⟨h0, h1, h2⟩ := euler_backward_ybd_zero hB o' hu 0 le_rfl
  simp only [zero_add, Prod.mk.eta] at h0 h1 h2
  have hw : Eplus.toVec + EulerFrame.frame.symm (EulerFrame.frame (y (θ t₁) - Eplus.toVec))
      = y (θ t₁) := ptE_frame _
  rw [hw, hy t₁ ht₁.1] at h0 h1 h2
  exact ⟨t₁, ht₁.1, h0, h1, h2⟩

/-! ## (X3) From the reduced state to a line of positions and velocities -/

lemma toC_re' (v : Pt) : (toC v).re = v 0 := rfl
lemma toC_im' (v : Pt) : (toC v).im = v 1 := rfl

lemma im_div_eq (w z : ℂ) :
    (w / z).im = (w.im * z.re - w.re * z.im) / Complex.normSq z := by
  rw [Complex.div_im, sub_div]

lemma cross_of_im_div {w z : ℂ} (hz : z ≠ 0) (h : (w / z).im = 0) :
    w.im * z.re - w.re * z.im = 0 := by
  rw [im_div_eq] at h
  rcases div_eq_zero_iff.mp h with h1 | h1
  · exact h1
  · exact absurd h1 (Complex.normSq_pos.mpr hz).ne'

lemma im_div_of_cross {w z : ℂ} (h : w.im * z.re - w.re * z.im = 0) : (w / z).im = 0 := by
  rw [im_div_eq, h, zero_div]

lemma im_div_of_real_mul {R : ℝ} (hR : R ≠ 0) {V Z : ℂ} (h : ((R : ℂ) * V / Z).im = 0) :
    (V / Z).im = 0 := by
  rw [mul_div_assoc, Complex.im_ofReal_mul] at h
  rcases mul_eq_zero.mp h with h1 | h1
  · exact absurd h1 hR
  · exact h1

lemma real_mul_im_div {R : ℝ} {V Z : ℂ} (h : (V / Z).im = 0) : ((R : ℂ) * V / Z).im = 0 := by
  rw [mul_div_assoc, Complex.im_ofReal_mul, h, mul_zero]

/-- A vector with zero cross product with `e ≠ 0` is on the line `ℝ e`. -/
lemma mem_span_of_cross {e v : Pt} (he : e ≠ 0) (h : e 0 * v 1 - e 1 * v 0 = 0) :
    v ∈ (ℝ ∙ e) := by
  have hS : 0 < e 0 ^ 2 + e 1 ^ 2 := by
    by_contra hc
    push_neg at hc
    apply he
    have h0 : e 0 ^ 2 = 0 := by linarith [sq_nonneg (e 0), sq_nonneg (e 1)]
    have h1 : e 1 ^ 2 = 0 := by linarith [sq_nonneg (e 0), sq_nonneg (e 1)]
    have h0' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
    have h1' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
    ext i
    fin_cases i
    · simp [h0']
    · simp [h1']
  refine Submodule.mem_span_singleton.mpr ⟨(e 0 * v 0 + e 1 * v 1) / (e 0 ^ 2 + e 1 ^ 2), ?_⟩
  ext i
  fin_cases i
  · show (e 0 * v 0 + e 1 * v 1) / (e 0 ^ 2 + e 1 ^ 2) * e 0 = v 0
    rw [div_mul_eq_mul_div, div_eq_iff hS.ne']
    linear_combination (e 1) * h
  · show (e 0 * v 0 + e 1 * v 1) / (e 0 ^ 2 + e 1 ^ 2) * e 1 = v 1
    rw [div_mul_eq_mul_div, div_eq_iff hS.ne']
    linear_combination (-(e 0)) * h

/-- Coordinates of a point of the line `ℝ e`. -/
lemma coords_of_mem_span {e v : Pt} (h : v ∈ (ℝ ∙ e)) :
    ∃ c : ℝ, v 0 = c * e 0 ∧ v 1 = c * e 1 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  refine ⟨c, ?_, ?_⟩
  · rw [← hc]; rfl
  · rw [← hc]; rfl

/-- Three vectors on one line through the origin are not `NonCollinear`. -/
theorem not_nonCollinear_of_mem_span {e : Pt} {b : Fin 3 → Pt} (h : ∀ i, b i ∈ (ℝ ∙ e)) :
    ¬ NonCollinear b := by
  obtain ⟨c0, h0⟩ := Submodule.mem_span_singleton.mp (h 0)
  obtain ⟨c1, h1⟩ := Submodule.mem_span_singleton.mp (h 1)
  obtain ⟨c2, h2⟩ := Submodule.mem_span_singleton.mp (h 2)
  unfold NonCollinear
  push_neg
  rw [← h0, ← h1, ← h2]
  simp [perp, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- The total momentum of an ejection with zero total outgoing momentum is zero. -/
lemma momentum_zero (h : IsEjection 1 (fun _ => 1) q p L b) (hb : ∑ i, b i = 0) {s : ℝ}
    (hs : 0 < s) : p s 0 + p s 1 + p s 2 = 0 := by
  have hPd : ∀ s, 0 < s → HasDerivAt (fun u => ∑ i, p u i) 0 s := by
    intro s hs
    have h1 := HasDerivAt.sum (u := Finset.univ) (A := fun i u => p u i)
      (A' := fun i => accel 1 (fun _ => 1) (q s) i) (fun i _ => h.newton s hs i)
    rwa [LagrangeEjection.sum_accel_unit] at h1
  have h1 : Tendsto (fun u => ∑ i, p u i) atTop (𝓝 (∑ i, b i)) :=
    tendsto_finsetSum _ fun i _ => h.outgoing i
  have h2 : Tendsto (fun u => ∑ i, p u i) atTop (𝓝 (∑ i, p s i)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact LagrangeEjection.eq_of_hasDerivAt_zero_pos hPd hs hu
  have h3 := tendsto_nhds_unique h2 h1
  rw [hb, Fin.sum_univ_three] at h3
  exact h3

/-- The reduced state of a motion whose positions and velocities at time `t` lie on one line
through the origin has `y = b = d = 0`. -/
theorem reduced_ybd_of_mem_span {e : Pt} {t : ℝ} (hq : ∀ i, q t i ∈ (ℝ ∙ e))
    (hp : ∀ i, p t i ∈ (ℝ ∙ e)) :
    (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).y = 0 ∧
      (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).b = 0 ∧
      (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).d = 0 := by
  obtain ⟨c0, x00, x01⟩ := coords_of_mem_span (hq 0)
  obtain ⟨c1, x10, x11⟩ := coords_of_mem_span (hq 1)
  obtain ⟨c2, x20, x21⟩ := coords_of_mem_span (hq 2)
  obtain ⟨d0, v00, v01⟩ := coords_of_mem_span (hp 0)
  obtain ⟨d1, v10, v11⟩ := coords_of_mem_span (hp 1)
  obtain ⟨d2, v20, v21⟩ := coords_of_mem_span (hp 2)
  have key : ∀ w z : ℂ, (∃ α : ℝ, w.re = α * e 0 ∧ w.im = α * e 1) →
      (∃ β : ℝ, z.re = β * e 0 ∧ z.im = β * e 1) → (w / z).im = 0 := by
    rintro w z ⟨α, hw0, hw1⟩ ⟨β, hz0, hz1⟩
    apply im_div_of_cross
    rw [hw0, hw1, hz0, hz1]
    ring
  have hZ1 : ∃ β : ℝ, (jacobiZ₁ q t).re = β * e 0 ∧ (jacobiZ₁ q t).im = β * e 1 := by
    refine ⟨b0 * (c2 - c0), ?_, ?_⟩
    · simp only [jacobiZ₁, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, toC_re', toC_im', x00, x20]
      ring
    · simp only [jacobiZ₁, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, toC_re', toC_im', x01, x21]
      ring
  have hZ2 : ∃ α : ℝ, (jacobiZ₂ q t).re = α * e 0 ∧ (jacobiZ₂ q t).im = α * e 1 := by
    refine ⟨a0 * c1, ?_, ?_⟩
    · simp only [jacobiZ₂, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, toC_re',
        toC_im', x10, x11]
      ring
    · simp only [jacobiZ₂, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, toC_re',
        toC_im', x10, x11]
      ring
  have hV1 : ∃ α : ℝ, (jacobiZ₁ p t).re = α * e 0 ∧ (jacobiZ₁ p t).im = α * e 1 := by
    refine ⟨b0 * (d2 - d0), ?_, ?_⟩
    · simp only [jacobiZ₁, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, toC_re', toC_im', v00, v20]
      ring
    · simp only [jacobiZ₁, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, toC_re', toC_im', v01, v21]
      ring
  have hV2 : ∃ α : ℝ, (jacobiZ₂ p t).re = α * e 0 ∧ (jacobiZ₂ p t).im = α * e 1 := by
    refine ⟨a0 * d1, ?_, ?_⟩
    · simp only [jacobiZ₂, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, toC_re',
        toC_im', v10, v11]
      ring
    · simp only [jacobiZ₂, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, toC_re',
        toC_im', v10, v11]
      ring
  refine ⟨key _ _ hZ2 hZ1, ?_, ?_⟩
  · exact real_mul_im_div (key _ _ hV1 hZ1)
  · exact real_mul_im_div (key _ _ hV2 hZ1)

/-- **(X3)** If the reduced state of an ejection (three unit masses, total outgoing momentum
zero) has `y = b = d = 0` at one positive time, then there is a line `ℝ e` through the origin
that contains every position and every velocity at every positive time and every outgoing
velocity. -/
theorem line_of_reduced (h : IsEjection 1 (fun _ => 1) q p L b) (hb : ∑ i, b i = 0)
    {t₁ : ℝ} (ht₁ : 0 < t₁)
    (hy : (toState (jacobiZ₁ q t₁) (jacobiZ₂ q t₁) (jacobiZ₁ p t₁) (jacobiZ₂ p t₁)).y = 0)
    (hβ₁ : (toState (jacobiZ₁ q t₁) (jacobiZ₂ q t₁) (jacobiZ₁ p t₁) (jacobiZ₂ p t₁)).b = 0)
    (hβ₂ : (toState (jacobiZ₁ q t₁) (jacobiZ₂ q t₁) (jacobiZ₁ p t₁) (jacobiZ₂ p t₁)).d = 0) :
    ∃ e : Pt, e ≠ 0 ∧ (∀ t > 0, ∀ i, q t i ∈ (ℝ ∙ e) ∧ p t i ∈ (ℝ ∙ e)) ∧
      ∀ i, b i ∈ (ℝ ∙ e) := by
  have hN := h.newtonAt hb ht₁
  have hz := hN.Z₁_ne_zero
  have hR : bigR (jacobiZ₁ q t₁) (jacobiZ₂ q t₁) ≠ 0 := (bigR_pos _ hz).ne'
  have c1 := cross_of_im_div hz hy
  have c2 := cross_of_im_div hz (im_div_of_real_mul hR hβ₁)
  have c3 := cross_of_im_div hz (im_div_of_real_mul hR hβ₂)
  simp only [jacobiZ₁, jacobiZ₂, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, toC_re', toC_im'] at c1 c2 c3
  have hab : a0 * b0 ≠ 0 := mul_ne_zero a0_pos.ne' b0_pos.ne'
  have hbb : b0 * b0 ≠ 0 := mul_ne_zero b0_pos.ne' b0_pos.ne'
  -- the line through bodies `0` and `2`
  set e : Pt := q t₁ 2 - q t₁ 0 with he_def
  have he : e ≠ 0 := sub_ne_zero.mpr (h.collisionFree t₁ ht₁ 2 0 (by decide))
  have he0 : e 0 = q t₁ 2 0 - q t₁ 0 0 := rfl
  have he1 : e 1 = q t₁ 2 1 - q t₁ 0 1 := rfl
  have cm0 : q t₁ 0 0 + q t₁ 1 0 + q t₁ 2 0 = 0 := by
    have := congrArg (fun v : Pt => v 0) hN.cm
    simpa using this
  have cm1 : q t₁ 0 1 + q t₁ 1 1 + q t₁ 2 1 = 0 := by
    have := congrArg (fun v : Pt => v 1) hN.cm
    simpa using this
  have hPm := momentum_zero h hb ht₁
  have pm0 : p t₁ 0 0 + p t₁ 1 0 + p t₁ 2 0 = 0 := by
    have := congrArg (fun v : Pt => v 0) hPm
    simpa using this
  have pm1 : p t₁ 0 1 + p t₁ 1 1 + p t₁ 2 1 = 0 := by
    have := congrArg (fun v : Pt => v 1) hPm
    simpa using this
  -- cross products with `e`
  have kq1 : e 0 * q t₁ 1 1 - e 1 * q t₁ 1 0 = 0 := by
    have k : a0 * b0 * (e 0 * q t₁ 1 1 - e 1 * q t₁ 1 0) = 0 := by
      rw [he0, he1]; linear_combination c1
    exact (mul_eq_zero.mp k).resolve_left hab
  have kq0 : e 0 * q t₁ 0 1 - e 1 * q t₁ 0 0 = 0 := by
    rw [he0, he1] at kq1 ⊢
    linear_combination (-1 / 2 : ℝ) * kq1 + (q t₁ 0 1 + q t₁ 1 1 / 2) * cm0
      - (q t₁ 0 0 + q t₁ 1 0 / 2) * cm1
  have kq2 : e 0 * q t₁ 2 1 - e 1 * q t₁ 2 0 = 0 := by
    rw [he0, he1] at kq0 ⊢
    linear_combination kq0
  have kpd : e 0 * (p t₁ 2 1 - p t₁ 0 1) - e 1 * (p t₁ 2 0 - p t₁ 0 0) = 0 := by
    have k : b0 * b0 * (e 0 * (p t₁ 2 1 - p t₁ 0 1) - e 1 * (p t₁ 2 0 - p t₁ 0 0)) = 0 := by
      rw [he0, he1]; linear_combination c2
    exact (mul_eq_zero.mp k).resolve_left hbb
  have kp1 : e 0 * p t₁ 1 1 - e 1 * p t₁ 1 0 = 0 := by
    have k : a0 * b0 * (e 0 * p t₁ 1 1 - e 1 * p t₁ 1 0) = 0 := by
      rw [he0, he1]; linear_combination c3
    exact (mul_eq_zero.mp k).resolve_left hab
  have kp0 : e 0 * p t₁ 0 1 - e 1 * p t₁ 0 0 = 0 := by
    linear_combination (1 / 2 : ℝ) * e 0 * pm1 - (1 / 2 : ℝ) * e 1 * pm0 - (1 / 2 : ℝ) * kp1
      - (1 / 2 : ℝ) * kpd
  have kp2 : e 0 * p t₁ 2 1 - e 1 * p t₁ 2 0 = 0 := by
    linear_combination kp0 + kpd
  have hq₁ : ∀ i, q t₁ i ∈ (ℝ ∙ e) := by
    intro i
    fin_cases i
    · exact mem_span_of_cross he kq0
    · exact mem_span_of_cross he kq1
    · exact mem_span_of_cross he kq2
  have hp₁ : ∀ i, p t₁ i ∈ (ℝ ∙ e) := by
    intro i
    fin_cases i
    · exact mem_span_of_cross he kp0
    · exact mem_span_of_cross he kp1
    · exact mem_span_of_cross he kp2
  -- the reflection in the line maps the motion to a motion
  set K : Submodule ℝ Pt := ℝ ∙ e with hK
  set Lc : Pt →L[ℝ] Pt := (Submodule.reflection K).toContinuousLinearEquiv.toContinuousLinearMap with hLc
  have hLapp : ∀ x, Lc x = Submodule.reflection K x := fun x => rfl
  have hLn : ∀ x, ‖Lc x‖ = ‖x‖ := fun x => (Submodule.reflection K).norm_map x
  have N1 : NewtonOn 1 (fun _ => 1) q p (Ioi 0) :=
    fun t ht => ⟨h.collisionFree t ht, h.velocity t ht, h.newton t ht⟩
  have N2 : NewtonOn 1 (fun _ => 1) (fun t i => Lc (q t i)) (fun t i => Lc (p t i)) (Ioi 0) := by
    intro t ht
    refine ⟨fun i j hij hq => h.collisionFree t ht i j hij ?_, fun i => ?_, fun i => ?_⟩
    · simp only [hLapp] at hq
      exact (Submodule.reflection K).injective hq
    · exact Lc.hasFDerivAt.comp_hasDerivAt t (h.velocity t ht i)
    · show HasDerivAt (fun s => Lc (p s i)) (accel 1 (fun _ => 1) (fun j => Lc (q t j)) i) t
      rw [accel_map Lc hLn]
      exact Lc.hasFDerivAt.comp_hasDerivAt t (h.newton t ht i)
  have hagree := NewtonOn.eqOn (G := 1) (m := fun _ => 1) zero_le_one (fun _ => zero_le_one)
    N1 N2 isOpen_Ioi (convex_Ioi 0).isPreconnected (mem_Ioi.mpr ht₁)
    (funext fun i => by rw [hLapp]; exact (Submodule.reflection_mem_subspace_eq_self (hq₁ i)).symm)
    (funext fun i => by rw [hLapp]; exact (Submodule.reflection_mem_subspace_eq_self (hp₁ i)).symm)
  have hall : ∀ t > 0, ∀ i, q t i ∈ K ∧ p t i ∈ K := by
    intro t ht i
    obtain ⟨h1, h2⟩ := hagree t ht
    have e1 := congrFun h1 i
    have e2 := congrFun h2 i
    simp only [hLapp] at e1 e2
    exact ⟨(Submodule.reflection_eq_self_iff _).mp e1.symm, (Submodule.reflection_eq_self_iff _).mp e2.symm⟩
  refine ⟨e, he, hall, fun i => ?_⟩
  have t1 : Tendsto (fun t => Lc (p t i)) atTop (𝓝 (Lc (b i))) :=
    (Lc.continuous.tendsto _).comp (h.outgoing i)
  have t2 : Tendsto (fun t => Lc (p t i)) atTop (𝓝 (b i)) := by
    refine (h.outgoing i).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact congrFun (hagree t ht).2 i
  have e3 := tendsto_nhds_unique t1 t2
  rw [hLapp] at e3
  exact (Submodule.reflection_eq_self_iff _).mp e3

/-- **(X3)** The outgoing velocities of such an ejection are not `NonCollinear`. -/
theorem collinear_of_reduced (h : IsEjection 1 (fun _ => 1) q p L b) (hb : ∑ i, b i = 0)
    {t₁ : ℝ} (ht₁ : 0 < t₁)
    (hy : (toState (jacobiZ₁ q t₁) (jacobiZ₂ q t₁) (jacobiZ₁ p t₁) (jacobiZ₂ p t₁)).y = 0)
    (hβ₁ : (toState (jacobiZ₁ q t₁) (jacobiZ₂ q t₁) (jacobiZ₁ p t₁) (jacobiZ₂ p t₁)).b = 0)
    (hβ₂ : (toState (jacobiZ₁ q t₁) (jacobiZ₂ q t₁) (jacobiZ₁ p t₁) (jacobiZ₂ p t₁)).d = 0) :
    ¬ NonCollinear b := by
  obtain ⟨e, -, -, hb'⟩ := line_of_reduced h hb ht₁ hy hβ₁ hβ₂
  exact not_nonCollinear_of_mem_span hb'

/-! ## (X2) and (X4) -/

/-- **(X2)** An ejection of three unit masses whose limiting configuration has the middle body at
the origin and the other two distinct, with total outgoing momentum zero and pairwise distinct
outgoing velocities, is collinear: there is a line `ℝ e` through the origin containing all
positions and velocities at all positive times and all outgoing velocities, and its reduced state
has `y = b = d = 0` at every positive time. -/
theorem ejection_reduced_ybd_zero (h : IsEjection 1 (fun _ => 1) q p L b) (hL1 : L 1 = 0)
    (hL02 : L 0 ≠ L 2) (hb : ∑ i, b i = 0) (hdist : ∀ i j, i ≠ j → b i ≠ b j) :
    (∃ e : Pt, e ≠ 0 ∧ (∀ t > 0, ∀ i, q t i ∈ (ℝ ∙ e) ∧ p t i ∈ (ℝ ∙ e)) ∧
      ∀ i, b i ∈ (ℝ ∙ e)) ∧
    ∀ t > 0,
      (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).y = 0 ∧
      (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).b = 0 ∧
      (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).d = 0 := by
  obtain ⟨t₁, ht₁, h0, h1, h2⟩ := ejection_reduced_collinear_at h hL1 hL02 hb hdist
  obtain ⟨e, he, hall, hb'⟩ := line_of_reduced h hb ht₁ h0 h1 h2
  exact ⟨⟨e, he, hall, hb'⟩, fun t ht =>
    reduced_ybd_of_mem_span (fun i => (hall t ht i).1) (fun i => (hall t ht i).2)⟩

/-- **(X4) Euler ejections have collinear outcomes.** For three unit masses (`G = 1`), an ejection
from total collision whose limiting configuration has body `1` at the origin and bodies `0`, `2`
distinct, with total outgoing momentum zero and pairwise distinct outgoing velocities, has
outgoing velocities that are not `NonCollinear`. -/
theorem euler_ejection_not_nonCollinear (h : IsEjection 1 (fun _ => 1) q p L b)
    (hL1 : L 1 = 0) (hL02 : L 0 ≠ L 2) (hb : ∑ i, b i = 0)
    (hdist : ∀ i j, i ≠ j → b i ≠ b j) : ¬ NonCollinear b := by
  obtain ⟨⟨e, -, -, hb'⟩, -⟩ := ejection_reduced_ybd_zero h hL1 hL02 hb hdist
  exact not_nonCollinear_of_mem_span hb'

/-- **(X4) for a rotation of `euler0`.** -/
theorem rot_euler_ejection_not_nonCollinear {ψ : ℝ}
    (h : IsEjection 1 (fun _ => 1) q p (fun i => rot ψ (euler0 i)) b) (hb : ∑ i, b i = 0)
    (hdist : ∀ i j, i ≠ j → b i ≠ b j) : ¬ NonCollinear b :=
  euler_ejection_not_nonCollinear h (rot_euler0_one ψ) (rot_euler0_ne ψ) hb hdist

end

end CollinearScattering.EulerExclusion
