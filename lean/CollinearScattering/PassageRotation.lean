import CollinearScattering.PassageMaps
import CollinearScattering.TailContinuity
import CollinearScattering.GlobalGluing

/-!
# Angle integrals along a long passage, and the size of the first Jacobi vector from the energy

Setting of `PassageBVP.lean`: `u' = A u + Nu (u, s)`, `s' = D s + Ns (u, s)` under `Perron.Hyp`
with `4 ℓ ≤ a + b`, `2 ℓ < a`, `2 ℓ < b`.

* (A1) `integral_passage_split`: for a passage `(u, s)` on `[0, T]`, the forward orbit with the
  same stable coordinate at the entrance and the backward orbit with the same unstable coordinate
  at the exit, and `f` Lipschitz with constant `K` on the ball,

    `|∫_0^T f(u, s) - ∫_0^{T/2} f(uS, sS) - ∫_{-T/2}^0 f(uU, sU)|
        ≤ K ρ T (exp(-(a - 2ℓ) T/2) + exp(-(b - 2ℓ) T/2))`.

  `integral_passage_split_improper`: with `f 0 = 0`, the orbit integrals over `(0, ∞)` and
  `(-∞, 0]` exist and the same difference with them is at most the bound above plus
  `K ρ exp(-(b - 2ℓ) T/2)/(b - 2ℓ) + K ρ exp(-(a - 2ℓ) T/2)/(a - 2ℓ)`.
  `integral_passage_split_exp`: the form `C (1 + T) exp(-c T)` with `c = min (a - 2ℓ) (b - 2ℓ)/2`.
* (A2) `forward_integral_lipschitz`, `backward_integral_lipschitz`: the orbit integrals over the
  half lines are Lipschitz in the stable (resp. unstable) starting value with constant
  `K / (b - 2ℓ)` (resp. `K / (a - 2ℓ)`). The underlying decay estimates
  `forward_orbits_close`, `backward_orbits_close` have the rates `b - 2ℓ`, `a - 2ℓ` and no cone
  constant: they are limits of `passage_diff_bound` on longer and longer intervals.
* (A3) `abs_integral_sub_le_of_close`, `abs_integral_b_sub_le`: on a finite interval, two curves
  that stay `η`-close give integrals of a `K`-Lipschitz function that differ by at most
  `K η (r - l)`; for the coordinate `Im β₁ = w 3` the constant is `1`.
  `im_integral_β₁`, `abs_jacobiAlong`: the argument change of `jacobiAlong` is the integral of
  `w 3` and its modulus is `|c| exp(∫ w 2)`.
* (B) `abs_Z₁_mul_energy`: for the Jacobi vectors of a state without collision,
  `|Z₁| h = G / (N √N)` with `h` the energy (`Reduced.energy`), `G, N` the energy relation and
  `1 + |ζ|²` of the reduced state; also `size_mul_energy` (`r h = G / N`) and `abs_Z₁_eq`
  (`|Z₁| = r / √N`). `continuousAt_GNrN` and `abs_Z₁_close`, `abs_jacobiZ₁_close`: for a fixed
  energy `h ≠ 0`, `|Z₁|` is a continuous function of the reduced vector, in `ε`-`η` form.
  `kinetic_jacobi`: `|V₁|² + |V₂|² = Σ |p_i|²` for velocities with total momentum zero, so the
  kinetic part of `Reduced.energy` is the physical kinetic energy of three unit masses.
-/

namespace CollinearScattering.PassageRotation

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Interval
open Perron PassageBVP

/-! ## Elementary lemmas -/

/-- If `x ≤ c + M exp(-κ (T - t₀))` for every `T ≥ t₀` with `κ > 0`, then `x ≤ c`. -/
lemma le_of_forall_exp_tail {x c M κ t₀ : ℝ} (hκ : 0 < κ)
    (h : ∀ T ≥ t₀, x ≤ c + M * Real.exp (-κ * (T - t₀))) : x ≤ c := by
  have h0 : Tendsto (fun T : ℝ => T - t₀) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id).congr (fun T => by
      simp [sub_eq_add_neg])
  have h1 : Tendsto (fun T : ℝ => κ * (T - t₀)) atTop atTop := h0.const_mul_atTop hκ
  have h2 : Tendsto (fun T : ℝ => Real.exp (-(κ * (T - t₀)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
  have h3 : Tendsto (fun T : ℝ => c + M * Real.exp (-κ * (T - t₀))) atTop (𝓝 (c + M * 0)) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
    refine h2.congr (fun T => ?_)
    rw [neg_mul]
  have h4 := ge_of_tendsto h3 (eventually_atTop.mpr ⟨t₀, h⟩)
  simpa using h4

/-- A function Lipschitz on a set is continuous on it. -/
lemma continuousOn_of_abs_le {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ} {S : Set E}
    {K : ℝ} (hK : 0 ≤ K) (hf : ∀ z ∈ S, ∀ w ∈ S, |f z - f w| ≤ K * ‖z - w‖) :
    ContinuousOn f S := by
  have hl : LipschitzOnWith ⟨K, hK⟩ f S :=
    LipschitzOnWith.of_dist_le_mul fun z hz w hw => by
      rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]; exact hf z hz w hw
  exact hl.continuousOn

/-- An integral over `(-∞, c]` of a function bounded by `C exp(κ (τ - c))`. -/
lemma abs_integral_Iic_le_at {g : ℝ → ℝ} {c C κ : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (hint : IntegrableOn g (Iic c)) (hb : ∀ τ ≤ c, |g τ| ≤ C * Real.exp (κ * (τ - c))) :
    |∫ τ in Iic c, g τ| ≤ C / κ := by
  have ht := (intervalIntegral_tendsto_integral_Iic c hint tendsto_id).abs
  refine le_of_tendsto ht (Filter.eventually_atBot.mpr ⟨c, fun b hb' => ?_⟩)
  simp only [id]
  have e : ∫ t in (0 : ℝ)..(c - b), g (b + t) = ∫ τ in b..c, g τ := by
    rw [intervalIntegral.integral_comp_add_left]
    simp
  rw [← e]
  have h := PassageBVP.abs_integral_le_of_two_exp (f := fun t => g (b + t)) (T := c - b)
    (c₁ := 0) (c₂ := C) (κ₁ := 1) (κ₂ := κ) (by linarith) one_pos hκ le_rfl hC
    (fun t ht' => by
      have h1 := hb (b + t) (by linarith [ht'.2])
      have e2 : κ * (b + t - c) = -κ * (c - b - t) := by ring
      rw [e2] at h1
      rw [zero_mul, zero_add]
      exact h1)
  rw [zero_div, zero_add] at h
  exact h

/-- A function continuous on `[0, ∞)` and bounded by `C exp(-κ τ)` there is integrable on
`(0, ∞)`. -/
lemma integrableOn_Ioi_of_bound {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) {C κ : ℝ}
    (hκ : 0 < κ) (hb : ∀ τ ≥ 0, |g τ| ≤ C * Real.exp (-κ * τ)) : IntegrableOn g (Ioi 0) := by
  have hi : IntegrableOn (fun τ : ℝ => C * Real.exp (-κ * τ)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hκ).const_mul C
  refine Integrable.mono' hi
    ((hg.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
  exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ => by
    rw [Real.norm_eq_abs]; exact hb τ (le_of_lt hτ))

/-- A function continuous on `(-∞, 0]` and bounded by `C exp(κ τ)` there is integrable on
`(-∞, 0]`. -/
lemma integrableOn_Iic_of_bound {g : ℝ → ℝ} (hg : ContinuousOn g (Iic 0)) {C κ : ℝ}
    (hκ : 0 < κ) (hb : ∀ τ ≤ 0, |g τ| ≤ C * Real.exp (κ * τ)) : IntegrableOn g (Iic 0) := by
  have hC : 0 ≤ C := by
    have h := hb 0 le_rfl
    simp only [mul_zero, Real.exp_zero, mul_one] at h
    exact le_trans (abs_nonneg _) h
  have ha : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  refine integrableOn_Iic_of_intervalIntegral_norm_bounded (C / κ) 0
    (fun n => ((hg.mono Icc_subset_Iic_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self) ha
    (Eventually.of_forall fun n => ?_)
  have hpq : -(n : ℝ) ≤ 0 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hw : Continuous fun τ : ℝ => C * Real.exp (κ * τ) := by fun_prop
  have hW : ∀ τ, HasDerivAt (fun τ : ℝ => C * Real.exp (κ * τ) / κ) (C * Real.exp (κ * τ)) τ := by
    intro τ
    have h := ((Cone.hasDerivAt_exp_mul κ τ).const_mul C).div_const κ
    convert h using 1
    all_goals try rfl
    field_simp
  have hgi : IntervalIntegrable (fun τ => ‖g τ‖) volume (-(n : ℝ)) 0 :=
    ((hg.mono (by
      rw [uIcc_of_le hpq]; exact Icc_subset_Iic_self)).norm).intervalIntegrable
  calc ∫ τ in -(n : ℝ)..0, ‖g τ‖
      ≤ ∫ τ in -(n : ℝ)..0, C * Real.exp (κ * τ) :=
        intervalIntegral.integral_mono_on hpq hgi
          (hw.intervalIntegrable _ _) (fun τ hτ => by
            rw [Real.norm_eq_abs]; exact hb τ hτ.2)
    _ = C * Real.exp (κ * 0) / κ - C * Real.exp (κ * -(n : ℝ)) / κ :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hW τ)
          (hw.intervalIntegrable _ _)
    _ ≤ C / κ := by
        have h4 : 0 ≤ C * Real.exp (κ * -(n : ℝ)) / κ :=
          div_nonneg (mul_nonneg hC (Real.exp_pos _).le) hκ.le
        have h5 : C * Real.exp (κ * 0) / κ = C / κ := by simp
        linarith

/-! ## Orbits on the manifolds -/

section Abstract

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {A : X →L[ℝ] X} {D : Y →L[ℝ] Y} {Nu : X × Y → X} {Ns : X × Y → Y} {a b ℓ ρ : ℝ}

/-- The rest point is a forward orbit. -/
lemma zero_forward (h : Hyp A D Nu Ns a b ℓ ρ) :
    Cone.ForwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
      (Metric.closedBall (0 : X × Y) ρ) (fun _ => (0 : X)) (fun _ => (0 : Y)) 0 := by
  have hNu0 : Nu ((0 : X), (0 : Y)) = 0 := h.hNu0
  have hNs0 : Ns ((0 : X), (0 : Y)) = 0 := h.hNs0
  refine ⟨fun t _ => ?_, fun t _ => ?_, fun t _ => h.zero_mem⟩
  · simp only [map_zero, zero_add, hNu0]; exact hasDerivAt_const t 0
  · simp only [map_zero, zero_add, hNs0]; exact hasDerivAt_const t 0

/-- The rest point is a backward orbit. -/
lemma zero_backward (h : Hyp A D Nu Ns a b ℓ ρ) :
    Cone.BackwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
      (Metric.closedBall (0 : X × Y) ρ) (fun _ => (0 : X)) (fun _ => (0 : Y)) 0 := by
  have hNu0 : Nu ((0 : X), (0 : Y)) = 0 := h.hNu0
  have hNs0 : Ns ((0 : X), (0 : Y)) = 0 := h.hNs0
  refine ⟨fun t _ => ?_, fun t _ => ?_, fun t _ => h.zero_mem⟩
  · simp only [map_zero, zero_add, hNu0]; exact hasDerivAt_const t 0
  · simp only [map_zero, zero_add, hNs0]; exact hasDerivAt_const t 0

/-- **Two forward orbits in the ball** approach each other at the rate `b - 2ℓ`, controlled by
the difference of their stable coordinates at time `0`. -/
theorem forward_orbits_close (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b)
    (ha2 : 2 * ℓ < a) {u₁ u₂ : ℝ → X} {s₁ s₂ : ℝ → Y}
    (o₁ : Cone.ForwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
      (Metric.closedBall (0 : X × Y) ρ) u₁ s₁ 0)
    (o₂ : Cone.ForwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
      (Metric.closedBall (0 : X × Y) ρ) u₂ s₂ 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖(u₁ t, s₁ t) - (u₂ t, s₂ t)‖ ≤ ‖s₁ 0 - s₂ 0‖ * Real.exp (-(b - 2 * ℓ) * t) := by
  refine le_of_forall_exp_tail (M := 2 * ρ) (t₀ := t) (by linarith : 0 < a - 2 * ℓ)
    (fun T hT => ?_)
  have h1 := passage_diff_bound h hgap (T := T) (fun τ hτ => o₁.du τ hτ.1)
    (fun τ hτ => o₁.ds τ hτ.1) (fun τ hτ => o₁.mem τ hτ.1) (fun τ hτ => o₂.du τ hτ.1)
    (fun τ hτ => o₂.ds τ hτ.1) (fun τ hτ => o₂.mem τ hτ.1) (t := t) ⟨ht, hT⟩
  have hT0 : 0 ≤ T := le_trans ht hT
  have e1 : ‖u₁ T‖ ≤ ρ :=
    (norm_fst_le (u₁ T, s₁ T)).trans (mem_closedBall_zero_iff.mp (o₁.mem T hT0))
  have e2 : ‖u₂ T‖ ≤ ρ :=
    (norm_fst_le (u₂ T, s₂ T)).trans (mem_closedBall_zero_iff.mp (o₂.mem T hT0))
  have hb : ‖u₁ T - u₂ T‖ ≤ 2 * ρ := by
    calc ‖u₁ T - u₂ T‖ ≤ ‖u₁ T‖ + ‖u₂ T‖ := norm_sub_le _ _
      _ ≤ 2 * ρ := by linarith
  have hE := mul_le_mul_of_nonneg_right hb (Real.exp_pos (-(a - 2 * ℓ) * (T - t))).le
  rw [Prod.mk_sub_mk, Prod.norm_def]
  exact le_trans h1 (by linarith)

/-- **Two backward orbits in the ball** approach each other as `t → -∞` at the rate `a - 2ℓ`,
controlled by the difference of their unstable coordinates at time `0`. -/
theorem backward_orbits_close (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b)
    (hb2 : 2 * ℓ < b) {u₁ u₂ : ℝ → X} {s₁ s₂ : ℝ → Y}
    (o₁ : Cone.BackwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
      (Metric.closedBall (0 : X × Y) ρ) u₁ s₁ 0)
    (o₂ : Cone.BackwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
      (Metric.closedBall (0 : X × Y) ρ) u₂ s₂ 0) {σ : ℝ} (hσ : σ ≤ 0) :
    ‖(u₁ σ, s₁ σ) - (u₂ σ, s₂ σ)‖ ≤ ‖u₁ 0 - u₂ 0‖ * Real.exp ((a - 2 * ℓ) * σ) := by
  refine le_of_forall_exp_tail (M := 2 * ρ) (t₀ := -σ) (by linarith : 0 < b - 2 * ℓ)
    (fun T hT => ?_)
  have hT0 : 0 ≤ T := by linarith
  have hd₁ : ∀ τ ∈ Icc 0 T, HasDerivAt (fun τ => u₁ (τ - T))
      (A (u₁ (τ - T)) + Nu (u₁ (τ - T), s₁ (τ - T))) τ := fun τ hτ =>
    (o₁.du (τ - T) (by linarith [hτ.2])).comp_sub_const τ T
  have hd₁' : ∀ τ ∈ Icc 0 T, HasDerivAt (fun τ => s₁ (τ - T))
      (D (s₁ (τ - T)) + Ns (u₁ (τ - T), s₁ (τ - T))) τ := fun τ hτ =>
    (o₁.ds (τ - T) (by linarith [hτ.2])).comp_sub_const τ T
  have hm₁ : ∀ τ ∈ Icc 0 T, (u₁ (τ - T), s₁ (τ - T)) ∈ Metric.closedBall (0 : X × Y) ρ :=
    fun τ hτ => o₁.mem (τ - T) (by linarith [hτ.2])
  have hd₂ : ∀ τ ∈ Icc 0 T, HasDerivAt (fun τ => u₂ (τ - T))
      (A (u₂ (τ - T)) + Nu (u₂ (τ - T), s₂ (τ - T))) τ := fun τ hτ =>
    (o₂.du (τ - T) (by linarith [hτ.2])).comp_sub_const τ T
  have hd₂' : ∀ τ ∈ Icc 0 T, HasDerivAt (fun τ => s₂ (τ - T))
      (D (s₂ (τ - T)) + Ns (u₂ (τ - T), s₂ (τ - T))) τ := fun τ hτ =>
    (o₂.ds (τ - T) (by linarith [hτ.2])).comp_sub_const τ T
  have hm₂ : ∀ τ ∈ Icc 0 T, (u₂ (τ - T), s₂ (τ - T)) ∈ Metric.closedBall (0 : X × Y) ρ :=
    fun τ hτ => o₂.mem (τ - T) (by linarith [hτ.2])
  have h1 := passage_diff_bound h hgap (u₁ := fun τ => u₁ (τ - T)) (s₁ := fun τ => s₁ (τ - T))
    (u₂ := fun τ => u₂ (τ - T)) (s₂ := fun τ => s₂ (τ - T)) hd₁ hd₁' hm₁ hd₂ hd₂' hm₂
    (t := σ + T) ⟨by linarith, by linarith⟩
  have e1 : σ + T - T = σ := by ring
  have e2 : (0 : ℝ) - T = -T := by ring
  have e3 : -(a - 2 * ℓ) * (T - (σ + T)) = (a - 2 * ℓ) * σ := by ring
  have e4 : -(b - 2 * ℓ) * (σ + T) = -(b - 2 * ℓ) * (T - -σ) := by ring
  simp only [e1, e2, e3, e4, sub_self] at h1
  have f1 : ‖s₁ (-T)‖ ≤ ρ :=
    (norm_snd_le (u₁ (-T), s₁ (-T))).trans (mem_closedBall_zero_iff.mp (o₁.mem (-T) (by linarith)))
  have f2 : ‖s₂ (-T)‖ ≤ ρ :=
    (norm_snd_le (u₂ (-T), s₂ (-T))).trans (mem_closedBall_zero_iff.mp (o₂.mem (-T) (by linarith)))
  have hb : ‖s₁ (-T) - s₂ (-T)‖ ≤ 2 * ρ := by
    calc ‖s₁ (-T) - s₂ (-T)‖ ≤ ‖s₁ (-T)‖ + ‖s₂ (-T)‖ := norm_sub_le _ _
      _ ≤ 2 * ρ := by linarith
  have hE := mul_le_mul_of_nonneg_right hb (Real.exp_pos (-(b - 2 * ℓ) * (T - -σ))).le
  rw [Prod.mk_sub_mk, Prod.norm_def]
  exact le_trans h1 (by linarith)

/-- Exponential decay of a forward orbit in the ball. -/
theorem forward_orbit_decay (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b)
    (ha2 : 2 * ℓ < a) {u : ℝ → X} {s : ℝ → Y}
    (o : Cone.ForwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
      (Metric.closedBall (0 : X × Y) ρ) u s 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖(u t, s t)‖ ≤ ‖s 0‖ * Real.exp (-(b - 2 * ℓ) * t) := by
  have h1 := forward_orbits_close h hgap ha2 o (zero_forward h) ht
  simp only [Prod.mk_sub_mk, sub_zero] at h1
  exact h1

/-- Exponential decay of a backward orbit in the ball. -/
theorem backward_orbit_decay (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b)
    (hb2 : 2 * ℓ < b) {u : ℝ → X} {s : ℝ → Y}
    (o : Cone.BackwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
      (Metric.closedBall (0 : X × Y) ρ) u s 0) {σ : ℝ} (hσ : σ ≤ 0) :
    ‖(u σ, s σ)‖ ≤ ‖u 0‖ * Real.exp ((a - 2 * ℓ) * σ) := by
  have h1 := backward_orbits_close h hgap hb2 o (zero_backward h) hσ
  simp only [Prod.mk_sub_mk, sub_zero] at h1
  exact h1

omit [CompleteSpace X] [CompleteSpace Y] in
lemma forward_continuousOn {u : ℝ → X} {s : ℝ → Y}
    (o : Cone.ForwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
      (Metric.closedBall (0 : X × Y) ρ) u s 0) :
    ContinuousOn (fun t => (u t, s t)) (Ici 0) := fun t ht =>
  ((o.du t ht).continuousAt.prodMk (o.ds t ht).continuousAt).continuousWithinAt

omit [CompleteSpace X] [CompleteSpace Y] in
lemma backward_continuousOn {u : ℝ → X} {s : ℝ → Y}
    (o : Cone.BackwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
      (Metric.closedBall (0 : X × Y) ρ) u s 0) :
    ContinuousOn (fun t => (u t, s t)) (Iic 0) := fun t ht =>
  ((o.du t ht).continuousAt.prodMk (o.ds t ht).continuousAt).continuousWithinAt

/-- Integrability of a function vanishing at the rest point along a forward orbit, with the
bound used for the tails. -/
theorem forward_integrable (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b)
    (ha2 : 2 * ℓ < a) (hb2 : 2 * ℓ < b) {u : ℝ → X} {s : ℝ → Y}
    (o : Cone.ForwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
      (Metric.closedBall (0 : X × Y) ρ) u s 0)
    {f : X × Y → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, ∀ w ∈ Metric.closedBall (0 : X × Y) ρ,
      |f z - f w| ≤ K * ‖z - w‖) (hf0 : f 0 = 0) :
    IntegrableOn (fun t => f (u t, s t)) (Ioi 0) ∧
      ∀ t ≥ 0, |f (u t, s t)| ≤ K * ‖s 0‖ * Real.exp (-(b - 2 * ℓ) * t) := by
  have hbd : ∀ t ≥ 0, |f (u t, s t)| ≤ K * ‖s 0‖ * Real.exp (-(b - 2 * ℓ) * t) := by
    intro t ht
    have h1 := hf _ (o.mem t ht) 0 h.zero_mem
    rw [hf0, sub_zero, sub_zero] at h1
    have h2 := forward_orbit_decay h hgap ha2 o ht
    calc |f (u t, s t)| ≤ K * ‖(u t, s t)‖ := h1
      _ ≤ K * (‖s 0‖ * Real.exp (-(b - 2 * ℓ) * t)) := mul_le_mul_of_nonneg_left h2 hK
      _ = K * ‖s 0‖ * Real.exp (-(b - 2 * ℓ) * t) := by ring
  have hc : ContinuousOn (fun t => f (u t, s t)) (Ici 0) :=
    (continuousOn_of_abs_le hK hf).comp (forward_continuousOn o) (fun t ht => o.mem t ht)
  exact ⟨integrableOn_Ioi_of_bound hc (by linarith) hbd, hbd⟩

/-- Integrability of a function vanishing at the rest point along a backward orbit, with the
bound used for the tails. -/
theorem backward_integrable (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b)
    (ha2 : 2 * ℓ < a) (hb2 : 2 * ℓ < b) {u : ℝ → X} {s : ℝ → Y}
    (o : Cone.BackwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
      (Metric.closedBall (0 : X × Y) ρ) u s 0)
    {f : X × Y → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, ∀ w ∈ Metric.closedBall (0 : X × Y) ρ,
      |f z - f w| ≤ K * ‖z - w‖) (hf0 : f 0 = 0) :
    IntegrableOn (fun t => f (u t, s t)) (Iic 0) ∧
      ∀ t ≤ 0, |f (u t, s t)| ≤ K * ‖u 0‖ * Real.exp ((a - 2 * ℓ) * t) := by
  have hbd : ∀ t ≤ 0, |f (u t, s t)| ≤ K * ‖u 0‖ * Real.exp ((a - 2 * ℓ) * t) := by
    intro t ht
    have h1 := hf _ (o.mem t ht) 0 h.zero_mem
    rw [hf0, sub_zero, sub_zero] at h1
    have h2 := backward_orbit_decay h hgap hb2 o ht
    calc |f (u t, s t)| ≤ K * ‖(u t, s t)‖ := h1
      _ ≤ K * (‖u 0‖ * Real.exp ((a - 2 * ℓ) * t)) := mul_le_mul_of_nonneg_left h2 hK
      _ = K * ‖u 0‖ * Real.exp ((a - 2 * ℓ) * t) := by ring
  have hc : ContinuousOn (fun t => f (u t, s t)) (Iic 0) :=
    (continuousOn_of_abs_le hK hf).comp (backward_continuousOn o) (fun t ht => o.mem t ht)
  exact ⟨integrableOn_Iic_of_bound hc (by linarith) hbd, hbd⟩

/-! ## (A1) The integral along a long passage -/

/-- **(A1) The integral along a passage splits into the integrals along the two limiting
orbits,** the forward orbit with the same stable coordinate at the entrance (over `[0, T/2]`) and
the backward orbit with the same unstable coordinate at the exit (over `[-T/2, 0]`), up to an
error exponentially small in the passage time. -/
theorem integral_passage_split (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b)
    (ha2 : 2 * ℓ < a) (hb2 : 2 * ℓ < b) {T : ℝ} (hT : 0 ≤ T)
    {u uS uU : ℝ → X} {s sS sU : ℝ → Y}
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (A (u t) + Nu (u t, s t)) t)
    (hs : ∀ t ∈ Icc 0 T, HasDerivAt s (D (s t) + Ns (u t, s t)) t)
    (hm : ∀ t ∈ Icc 0 T, (u t, s t) ∈ Metric.closedBall (0 : X × Y) ρ)
    (oS : Cone.ForwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
      (Metric.closedBall (0 : X × Y) ρ) uS sS 0) (hS0 : sS 0 = s 0)
    (oU : Cone.BackwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
      (Metric.closedBall (0 : X × Y) ρ) uU sU 0) (hU0 : uU 0 = u T)
    {f : X × Y → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, ∀ w ∈ Metric.closedBall (0 : X × Y) ρ,
      |f z - f w| ≤ K * ‖z - w‖) :
    |(∫ t in (0 : ℝ)..T, f (u t, s t)) - (∫ t in (0 : ℝ)..T / 2, f (uS t, sS t))
        - ∫ t in -(T / 2)..0, f (uU t, sU t)|
      ≤ K * ρ * T * (Real.exp (-(a - 2 * ℓ) * (T / 2)) + Real.exp (-(b - 2 * ℓ) * (T / 2))) := by
  have hT2 : 0 ≤ T / 2 := by linarith
  have hT2T : T / 2 ≤ T := by linarith
  have hρ := h.hρ
  have hfc := continuousOn_of_abs_le hK hf
  have hzc : ContinuousOn (fun t => (u t, s t)) (Icc 0 T) := fun t ht =>
    ((hu t ht).continuousAt.prodMk (hs t ht).continuousAt).continuousWithinAt
  have i1 : IntervalIntegrable (fun t => f (u t, s t)) volume 0 (T / 2) :=
    (hfc.comp (hzc.mono (Icc_subset_Icc_right hT2T))
      (fun t ht => hm t ⟨ht.1, ht.2.trans hT2T⟩)).intervalIntegrable_of_Icc hT2
  have i2 : IntervalIntegrable (fun t => f (u t, s t)) volume (T / 2) T :=
    (hfc.comp (hzc.mono (Icc_subset_Icc_left hT2))
      (fun t ht => hm t ⟨hT2.trans ht.1, ht.2⟩)).intervalIntegrable_of_Icc hT2T
  have i3 : IntervalIntegrable (fun t => f (uS t, sS t)) volume 0 (T / 2) :=
    (hfc.comp ((forward_continuousOn oS).mono Icc_subset_Ici_self)
      (fun t ht => oS.mem t ht.1)).intervalIntegrable_of_Icc hT2
  have hUc : ContinuousOn (fun t => (uU (t - T), sU (t - T))) (Icc (T / 2) T) :=
    (backward_continuousOn oU).comp (continuous_sub_right T).continuousOn (fun t ht => by
      show t - T ≤ 0
      linarith [ht.2])
  have i4 : IntervalIntegrable (fun t => f (uU (t - T), sU (t - T))) volume (T / 2) T :=
    (hfc.comp hUc (fun t ht => oU.mem (t - T) (by linarith [ht.2]))).intervalIntegrable_of_Icc
      hT2T
  have hcv : ∫ t in (T / 2)..T, f (uU (t - T), sU (t - T))
      = ∫ t in -(T / 2)..0, f (uU t, sU t) := by
    have hcv0 := intervalIntegral.integral_comp_sub_right (a := T / 2) (b := T)
      (f := fun σ => f (uU σ, sU σ)) T
    have e1 : T / 2 - T = -(T / 2) := by ring
    rw [e1, sub_self] at hcv0
    exact hcv0
  -- the pointwise estimates
  have bS : ∀ t ∈ Ι 0 (T / 2), ‖f (u t, s t) - f (uS t, sS t)‖
      ≤ K * (2 * ρ * Real.exp (-(a - 2 * ℓ) * (T / 2))) := by
    intro t ht
    rw [uIoc_of_le hT2] at ht
    have htI : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.trans hT2T⟩
    have h1 := passage_near_stable h hgap hu hs hm oS hS0 htI
    have q1 : (0 : ℝ) ≤ a - 2 * ℓ := by linarith
    have q2 : (0 : ℝ) ≤ T / 2 - t := by linarith [ht.2]
    have h2 : Real.exp (-(a - 2 * ℓ) * (T - t)) ≤ Real.exp (-(a - 2 * ℓ) * (T / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg q1 q2])
    have h3 : ‖(u t, s t) - (uS t, sS t)‖ ≤ 2 * ρ * Real.exp (-(a - 2 * ℓ) * (T / 2)) := by
      rw [Prod.mk_sub_mk, Prod.norm_def]
      exact le_trans (le_trans h1.1 h1.2) (mul_le_mul_of_nonneg_left h2 (by linarith))
    rw [Real.norm_eq_abs]
    exact le_trans (hf _ (hm t htI) _ (oS.mem t htI.1)) (mul_le_mul_of_nonneg_left h3 hK)
  have bU : ∀ t ∈ Ι (T / 2) T, ‖f (u t, s t) - f (uU (t - T), sU (t - T))‖
      ≤ K * (2 * ρ * Real.exp (-(b - 2 * ℓ) * (T / 2))) := by
    intro t ht
    rw [uIoc_of_le hT2T] at ht
    have htI : t ∈ Icc 0 T := ⟨hT2.trans ht.1.le, ht.2⟩
    have h1 := passage_near_unstable h hgap hu hs hm oU hU0 htI
    have q1 : (0 : ℝ) ≤ b - 2 * ℓ := by linarith
    have q2 : (0 : ℝ) ≤ t - T / 2 := by linarith [ht.1]
    have h2 : Real.exp (-(b - 2 * ℓ) * t) ≤ Real.exp (-(b - 2 * ℓ) * (T / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg q1 q2])
    have h3 : ‖(u t, s t) - (uU (t - T), sU (t - T))‖
        ≤ 2 * ρ * Real.exp (-(b - 2 * ℓ) * (T / 2)) := by
      rw [Prod.mk_sub_mk, Prod.norm_def]
      exact le_trans (le_trans h1.1 h1.2) (mul_le_mul_of_nonneg_left h2 (by linarith))
    rw [Real.norm_eq_abs]
    exact le_trans (hf _ (hm t htI) _ (oU.mem (t - T) (by linarith [ht.2])))
      (mul_le_mul_of_nonneg_left h3 hK)
  have I1 := intervalIntegral.norm_integral_le_of_norm_le_const bS
  have I2 := intervalIntegral.norm_integral_le_of_norm_le_const bU
  rw [intervalIntegral.integral_sub i1 i3, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ T / 2 - 0)] at I1
  rw [intervalIntegral.integral_sub i2 i4, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ T - T / 2)] at I2
  have key : (∫ t in (0 : ℝ)..T, f (u t, s t)) - (∫ t in (0 : ℝ)..T / 2, f (uS t, sS t))
        - ∫ t in -(T / 2)..0, f (uU t, sU t)
      = ((∫ t in (0 : ℝ)..T / 2, f (u t, s t)) - ∫ t in (0 : ℝ)..T / 2, f (uS t, sS t))
        + ((∫ t in (T / 2)..T, f (u t, s t)) - ∫ t in (T / 2)..T, f (uU (t - T), sU (t - T))) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, hcv]
    ring
  rw [key]
  have e1 : K * (2 * ρ * Real.exp (-(a - 2 * ℓ) * (T / 2))) * (T / 2 - 0)
      = K * ρ * T * Real.exp (-(a - 2 * ℓ) * (T / 2)) := by ring
  have e2 : K * (2 * ρ * Real.exp (-(b - 2 * ℓ) * (T / 2))) * (T - T / 2)
      = K * ρ * T * Real.exp (-(b - 2 * ℓ) * (T / 2)) := by ring
  rw [e1] at I1
  rw [e2] at I2
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ K * ρ * T * Real.exp (-(a - 2 * ℓ) * (T / 2))
          + K * ρ * T * Real.exp (-(b - 2 * ℓ) * (T / 2)) := add_le_add I1 I2
    _ = _ := by ring

/-- **(A1) with the improper integrals.** For `f` vanishing at the rest point, the integrals of
`f` along the forward orbit over `(0, ∞)` and along the backward orbit over `(-∞, 0]` exist,
and the integral along the passage differs from their sum by an exponentially small amount. -/
theorem integral_passage_split_improper (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b)
    (ha2 : 2 * ℓ < a) (hb2 : 2 * ℓ < b) {T : ℝ} (hT : 0 ≤ T)
    {u uS uU : ℝ → X} {s sS sU : ℝ → Y}
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (A (u t) + Nu (u t, s t)) t)
    (hs : ∀ t ∈ Icc 0 T, HasDerivAt s (D (s t) + Ns (u t, s t)) t)
    (hm : ∀ t ∈ Icc 0 T, (u t, s t) ∈ Metric.closedBall (0 : X × Y) ρ)
    (oS : Cone.ForwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
      (Metric.closedBall (0 : X × Y) ρ) uS sS 0) (hS0 : sS 0 = s 0)
    (oU : Cone.BackwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
      (Metric.closedBall (0 : X × Y) ρ) uU sU 0) (hU0 : uU 0 = u T)
    {f : X × Y → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, ∀ w ∈ Metric.closedBall (0 : X × Y) ρ,
      |f z - f w| ≤ K * ‖z - w‖) (hf0 : f 0 = 0) :
    IntegrableOn (fun t => f (uS t, sS t)) (Ioi 0) ∧
      IntegrableOn (fun t => f (uU t, sU t)) (Iic 0) ∧
      |(∫ t in (0 : ℝ)..T, f (u t, s t)) - (∫ t in Ioi 0, f (uS t, sS t))
          - ∫ t in Iic 0, f (uU t, sU t)|
        ≤ K * ρ * T * (Real.exp (-(a - 2 * ℓ) * (T / 2)) + Real.exp (-(b - 2 * ℓ) * (T / 2)))
          + K * ρ * Real.exp (-(b - 2 * ℓ) * (T / 2)) / (b - 2 * ℓ)
          + K * ρ * Real.exp (-(a - 2 * ℓ) * (T / 2)) / (a - 2 * ℓ) := by
  obtain ⟨iS, bS⟩ := forward_integrable h hgap ha2 hb2 oS hK hf hf0
  obtain ⟨iU, bU⟩ := backward_integrable h hgap ha2 hb2 oU hK hf hf0
  refine ⟨iS, iU, ?_⟩
  have hfin := integral_passage_split h hgap ha2 hb2 hT hu hs hm oS hS0 oU hU0 hK hf
  have hT2 : 0 ≤ T / 2 := by linarith
  have hρ := h.hρ
  have hsplitS : ∫ t in Ioi 0, f (uS t, sS t)
      = (∫ t in (0 : ℝ)..T / 2, f (uS t, sS t)) + ∫ t in Ioi (T / 2), f (uS t, sS t) := by
    rw [intervalIntegral.integral_of_le hT2, ← setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (iS.mono_set Ioc_subset_Ioi_self) (iS.mono_set (Ioi_subset_Ioi hT2)),
      Ioc_union_Ioi_eq_Ioi hT2]
  have hsplitU : ∫ t in Iic 0, f (uU t, sU t)
      = (∫ t in -(T / 2)..0, f (uU t, sU t)) + ∫ t in Iic (-(T / 2)), f (uU t, sU t) := by
    rw [← intervalIntegral.integral_Iic_sub_Iic
      (iU.mono_set (Iic_subset_Iic.mpr (by linarith))) iU]
    ring
  have hs0 : ‖sS 0‖ ≤ ρ :=
    (norm_snd_le (uS 0, sS 0)).trans (mem_closedBall_zero_iff.mp (oS.mem 0 le_rfl))
  have hu0 : ‖uU 0‖ ≤ ρ :=
    (norm_fst_le (uU 0, sU 0)).trans (mem_closedBall_zero_iff.mp (oU.mem 0 le_rfl))
  have hKρ : 0 ≤ K * ρ := mul_nonneg hK hρ
  have tS : |∫ t in Ioi (T / 2), f (uS t, sS t)|
      ≤ K * ρ * Real.exp (-(b - 2 * ℓ) * (T / 2)) / (b - 2 * ℓ) := by
    refine Reduced.abs_integral_Ioi_le (a := T / 2) (by linarith)
      (mul_nonneg hKρ (Real.exp_pos _).le) (iS.mono_set (Ioi_subset_Ioi hT2)) (fun τ hτ => ?_)
    have h1 := bS τ (le_trans hT2 hτ)
    have h2 : K * ‖sS 0‖ * Real.exp (-(b - 2 * ℓ) * τ) ≤ K * ρ * Real.exp (-(b - 2 * ℓ) * τ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs0 hK) (Real.exp_pos _).le
    have e : Real.exp (-(b - 2 * ℓ) * τ)
        = Real.exp (-(b - 2 * ℓ) * (T / 2)) * Real.exp (-(b - 2 * ℓ) * (τ - T / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e] at h1 h2
    linarith
  have tU : |∫ t in Iic (-(T / 2)), f (uU t, sU t)|
      ≤ K * ρ * Real.exp (-(a - 2 * ℓ) * (T / 2)) / (a - 2 * ℓ) := by
    refine abs_integral_Iic_le_at (c := -(T / 2)) (by linarith)
      (mul_nonneg hKρ (Real.exp_pos _).le) (iU.mono_set (Iic_subset_Iic.mpr (by linarith)))
      (fun τ hτ => ?_)
    have h1 := bU τ (le_trans hτ (by linarith))
    have h2 : K * ‖uU 0‖ * Real.exp ((a - 2 * ℓ) * τ) ≤ K * ρ * Real.exp ((a - 2 * ℓ) * τ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu0 hK) (Real.exp_pos _).le
    have e : Real.exp ((a - 2 * ℓ) * τ)
        = Real.exp (-(a - 2 * ℓ) * (T / 2)) * Real.exp ((a - 2 * ℓ) * (τ - -(T / 2))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e] at h1 h2
    linarith
  rw [hsplitS, hsplitU]
  obtain ⟨l1, r1⟩ := abs_le.mp hfin
  obtain ⟨l2, r2⟩ := abs_le.mp tS
  obtain ⟨l3, r3⟩ := abs_le.mp tU
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **(A1) in the form `C (1 + T) exp(-c T)`,** with `c = min (a - 2ℓ) (b - 2ℓ) / 2`. -/
theorem integral_passage_split_exp (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b)
    (ha2 : 2 * ℓ < a) (hb2 : 2 * ℓ < b) {T : ℝ} (hT : 0 ≤ T)
    {u uS uU : ℝ → X} {s sS sU : ℝ → Y}
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (A (u t) + Nu (u t, s t)) t)
    (hs : ∀ t ∈ Icc 0 T, HasDerivAt s (D (s t) + Ns (u t, s t)) t)
    (hm : ∀ t ∈ Icc 0 T, (u t, s t) ∈ Metric.closedBall (0 : X × Y) ρ)
    (oS : Cone.ForwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
      (Metric.closedBall (0 : X × Y) ρ) uS sS 0) (hS0 : sS 0 = s 0)
    (oU : Cone.BackwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
      (Metric.closedBall (0 : X × Y) ρ) uU sU 0) (hU0 : uU 0 = u T)
    {f : X × Y → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, ∀ w ∈ Metric.closedBall (0 : X × Y) ρ,
      |f z - f w| ≤ K * ‖z - w‖) (hf0 : f 0 = 0) :
    |(∫ t in (0 : ℝ)..T, f (u t, s t)) - (∫ t in Ioi 0, f (uS t, sS t))
        - ∫ t in Iic 0, f (uU t, sU t)|
      ≤ K * ρ * (2 * T + 1 / (a - 2 * ℓ) + 1 / (b - 2 * ℓ))
          * Real.exp (-(min (a - 2 * ℓ) (b - 2 * ℓ) / 2) * T) := by
  have h1 := (integral_passage_split_improper h hgap ha2 hb2 hT hu hs hm oS hS0 oU hU0 hK hf
    hf0).2.2
  have hρ := h.hρ
  have hKρ : 0 ≤ K * ρ := mul_nonneg hK hρ
  have hα : 0 < a - 2 * ℓ := by linarith
  have hβ : 0 < b - 2 * ℓ := by linarith
  have hm1 := min_le_left (a - 2 * ℓ) (b - 2 * ℓ)
  have hm2 := min_le_right (a - 2 * ℓ) (b - 2 * ℓ)
  have ea : Real.exp (-(a - 2 * ℓ) * (T / 2))
      ≤ Real.exp (-(min (a - 2 * ℓ) (b - 2 * ℓ) / 2) * T) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have eb : Real.exp (-(b - 2 * ℓ) * (T / 2))
      ≤ Real.exp (-(min (a - 2 * ℓ) (b - 2 * ℓ) / 2) * T) :=
    Real.exp_le_exp.mpr (by nlinarith)
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(min (a - 2 * ℓ) (b - 2 * ℓ) / 2) * T) := ⟨_, rfl⟩
  rw [← hE] at ea eb ⊢
  have hKρT : 0 ≤ K * ρ * T := mul_nonneg hKρ hT
  have k1 : K * ρ * T * (Real.exp (-(a - 2 * ℓ) * (T / 2)) + Real.exp (-(b - 2 * ℓ) * (T / 2)))
      ≤ K * ρ * T * (E + E) := mul_le_mul_of_nonneg_left (add_le_add ea eb) hKρT
  have k2 : K * ρ * Real.exp (-(b - 2 * ℓ) * (T / 2)) / (b - 2 * ℓ)
      ≤ K * ρ * E / (b - 2 * ℓ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left eb hKρ) hβ.le
  have k3 : K * ρ * Real.exp (-(a - 2 * ℓ) * (T / 2)) / (a - 2 * ℓ)
      ≤ K * ρ * E / (a - 2 * ℓ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ea hKρ) hα.le
  have e : K * ρ * (2 * T + 1 / (a - 2 * ℓ) + 1 / (b - 2 * ℓ)) * E
      = K * ρ * T * (E + E) + K * ρ * E / (b - 2 * ℓ) + K * ρ * E / (a - 2 * ℓ) := by ring
  rw [e]
  linarith

/-! ## (A2) Dependence of the orbit integrals on the starting values -/

/-- **(A2), forward orbits.** The integral over `(0, ∞)` along a forward orbit in the ball is
Lipschitz in the stable coordinate at time `0`, with constant `K / (b - 2ℓ)`. -/
theorem forward_integral_lipschitz (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b)
    (ha2 : 2 * ℓ < a) (hb2 : 2 * ℓ < b) {u₁ u₂ : ℝ → X} {s₁ s₂ : ℝ → Y}
    (o₁ : Cone.ForwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
      (Metric.closedBall (0 : X × Y) ρ) u₁ s₁ 0)
    (o₂ : Cone.ForwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
      (Metric.closedBall (0 : X × Y) ρ) u₂ s₂ 0)
    {f : X × Y → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, ∀ w ∈ Metric.closedBall (0 : X × Y) ρ,
      |f z - f w| ≤ K * ‖z - w‖) (hf0 : f 0 = 0) :
    |(∫ t in Ioi 0, f (u₁ t, s₁ t)) - ∫ t in Ioi 0, f (u₂ t, s₂ t)|
      ≤ K * ‖s₁ 0 - s₂ 0‖ / (b - 2 * ℓ) := by
  obtain ⟨i₁, -⟩ := forward_integrable h hgap ha2 hb2 o₁ hK hf hf0
  obtain ⟨i₂, -⟩ := forward_integrable h hgap ha2 hb2 o₂ hK hf hf0
  rw [← integral_sub i₁ i₂]
  refine Reduced.abs_integral_Ioi_le (a := 0) (by linarith) (mul_nonneg hK (norm_nonneg _))
    (i₁.sub i₂) (fun τ hτ => ?_)
  rw [sub_zero]
  have h1 := forward_orbits_close h hgap ha2 o₁ o₂ hτ
  calc |f (u₁ τ, s₁ τ) - f (u₂ τ, s₂ τ)| ≤ K * ‖(u₁ τ, s₁ τ) - (u₂ τ, s₂ τ)‖ :=
        hf _ (o₁.mem τ hτ) _ (o₂.mem τ hτ)
    _ ≤ K * (‖s₁ 0 - s₂ 0‖ * Real.exp (-(b - 2 * ℓ) * τ)) := mul_le_mul_of_nonneg_left h1 hK
    _ = K * ‖s₁ 0 - s₂ 0‖ * Real.exp (-(b - 2 * ℓ) * τ) := by ring

/-- **(A2), backward orbits.** The integral over `(-∞, 0]` along a backward orbit in the ball is
Lipschitz in the unstable coordinate at time `0`, with constant `K / (a - 2ℓ)`. -/
theorem backward_integral_lipschitz (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b)
    (ha2 : 2 * ℓ < a) (hb2 : 2 * ℓ < b) {u₁ u₂ : ℝ → X} {s₁ s₂ : ℝ → Y}
    (o₁ : Cone.BackwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
      (Metric.closedBall (0 : X × Y) ρ) u₁ s₁ 0)
    (o₂ : Cone.BackwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
      (Metric.closedBall (0 : X × Y) ρ) u₂ s₂ 0)
    {f : X × Y → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, ∀ w ∈ Metric.closedBall (0 : X × Y) ρ,
      |f z - f w| ≤ K * ‖z - w‖) (hf0 : f 0 = 0) :
    |(∫ t in Iic 0, f (u₁ t, s₁ t)) - ∫ t in Iic 0, f (u₂ t, s₂ t)|
      ≤ K * ‖u₁ 0 - u₂ 0‖ / (a - 2 * ℓ) := by
  obtain ⟨i₁, -⟩ := backward_integrable h hgap ha2 hb2 o₁ hK hf hf0
  obtain ⟨i₂, -⟩ := backward_integrable h hgap ha2 hb2 o₂ hK hf hf0
  rw [← integral_sub i₁ i₂]
  refine Reduced.abs_integral_Iic_le (by linarith) (mul_nonneg hK (norm_nonneg _))
    (i₁.sub i₂) (fun τ hτ => ?_)
  have h1 := backward_orbits_close h hgap hb2 o₁ o₂ hτ
  calc |f (u₁ τ, s₁ τ) - f (u₂ τ, s₂ τ)| ≤ K * ‖(u₁ τ, s₁ τ) - (u₂ τ, s₂ τ)‖ :=
        hf _ (o₁.mem τ hτ) _ (o₂.mem τ hτ)
    _ ≤ K * (‖u₁ 0 - u₂ 0‖ * Real.exp ((a - 2 * ℓ) * τ)) := mul_le_mul_of_nonneg_left h1 hK
    _ = K * ‖u₁ 0 - u₂ 0‖ * Real.exp ((a - 2 * ℓ) * τ) := by ring

end Abstract

/-! ## (A3) Finite time continuity of the transit integral -/

/-- **(A3)** Two curves on `[l, r]` that stay `η`-close in a set where `g` is `K`-Lipschitz give
integrals of `g` that differ by at most `K η (r - l)`. -/
theorem abs_integral_sub_le_of_close {E : Type*} [NormedAddCommGroup E] {y y' : ℝ → E}
    {l r : ℝ} (hlr : l ≤ r) (hy : ContinuousOn y (Icc l r)) (hy' : ContinuousOn y' (Icc l r))
    {S : Set E} (hyS : ∀ t ∈ Icc l r, y t ∈ S) (hyS' : ∀ t ∈ Icc l r, y' t ∈ S)
    {g : E → ℝ} {K η : ℝ} (hK : 0 ≤ K) (hg : ∀ z ∈ S, ∀ w ∈ S, |g z - g w| ≤ K * ‖z - w‖)
    (hη : ∀ t ∈ Icc l r, ‖y t - y' t‖ ≤ η) :
    |(∫ t in l..r, g (y t)) - ∫ t in l..r, g (y' t)| ≤ K * η * (r - l) := by
  have hgc := continuousOn_of_abs_le hK hg
  have i1 : IntervalIntegrable (fun t => g (y t)) volume l r :=
    (hgc.comp hy hyS).intervalIntegrable_of_Icc hlr
  have i2 : IntervalIntegrable (fun t => g (y' t)) volume l r :=
    (hgc.comp hy' hyS').intervalIntegrable_of_Icc hlr
  rw [← intervalIntegral.integral_sub i1 i2, ← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := r) (C := K * η)
    (f := fun t => g (y t) - g (y' t)) (fun t ht => by
      rw [uIoc_of_le hlr] at ht
      have htI : t ∈ Icc l r := ⟨ht.1.le, ht.2⟩
      rw [Real.norm_eq_abs]
      exact le_trans (hg _ (hyS t htI) _ (hyS' t htI))
        (mul_le_mul_of_nonneg_left (hη t htI) hK))
  rwa [abs_of_nonneg (sub_nonneg.mpr hlr)] at h

open Reduced in
/-- **(A3) for the angle.** For two solutions of `y' = fieldVec y` on `[l, r]` that stay
`η`-close, the integrals of `Im β₁` (the coordinate `b = w 3`, whose integral is the change of
`arg Z₁`) differ by at most `η (r - l)`. -/
theorem abs_integral_b_sub_le {y y' : ℝ → Fin 6 → ℝ} {l r η : ℝ} (hlr : l ≤ r)
    (hy : ∀ t ∈ Icc l r, HasDerivAt y (fieldVec (y t)) t)
    (hy' : ∀ t ∈ Icc l r, HasDerivAt y' (fieldVec (y' t)) t)
    (hη : ∀ t ∈ Icc l r, ‖y t - y' t‖ ≤ η) :
    |(∫ t in l..r, (State.ofVec (y t)).b) - ∫ t in l..r, (State.ofVec (y' t)).b|
      ≤ η * (r - l) := by
  have h := abs_integral_sub_le_of_close (S := univ) (g := fun w : Fin 6 → ℝ => w 3) (K := 1)
    hlr (fun t ht => (hy t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hy' t ht).continuousAt.continuousWithinAt) (fun _ _ => mem_univ _)
    (fun _ _ => mem_univ _) zero_le_one (fun z _ w _ => by
      rw [one_mul, ← Real.norm_eq_abs]
      exact norm_le_pi_norm (z - w) 3) hη
  rw [one_mul] at h
  exact h

open Reduced in
/-- The imaginary part of the integral of `β₁` is the integral of the coordinate `w 3`. -/
lemma im_integral_β₁ {y : ℝ → Fin 6 → ℝ} {τ₁ τ : ℝ} (hc : ContinuousOn y (uIcc τ₁ τ)) :
    (∫ σ in τ₁..τ, (State.ofVec (y σ)).β₁).im = ∫ σ in τ₁..τ, y σ 3 := by
  have hint : IntervalIntegrable (fun σ => (State.ofVec (y σ)).β₁) volume τ₁ τ :=
    ((GlobalGluing.continuous_mk 2 3).comp_continuousOn hc).intervalIntegrable
  have e := Complex.imCLM.intervalIntegral_comp_comm hint
  simp only [Complex.imCLM_apply] at e
  rw [← e]
  rfl

open Reduced in
/-- The real part of the integral of `β₁` is the integral of the coordinate `w 2`. -/
lemma re_integral_β₁ {y : ℝ → Fin 6 → ℝ} {τ₁ τ : ℝ} (hc : ContinuousOn y (uIcc τ₁ τ)) :
    (∫ σ in τ₁..τ, (State.ofVec (y σ)).β₁).re = ∫ σ in τ₁..τ, y σ 2 := by
  have hint : IntervalIntegrable (fun σ => (State.ofVec (y σ)).β₁) volume τ₁ τ :=
    ((GlobalGluing.continuous_mk 2 3).comp_continuousOn hc).intervalIntegrable
  have e := Complex.reCLM.intervalIntegral_comp_comm hint
  simp only [Complex.reCLM_apply] at e
  rw [← e]
  rfl

/-- **The modulus of the reconstructed first Jacobi vector:** `|Z₁(τ)| = |c| exp(∫ Re β₁)`. -/
lemma abs_jacobiAlong {y : ℝ → Fin 6 → ℝ} {τ₁ τ : ℝ} (hc : ContinuousOn y (uIcc τ₁ τ)) (c : ℂ) :
    ‖GlobalGluing.jacobiAlong y τ₁ c τ‖
      = ‖c‖ * Real.exp (∫ σ in τ₁..τ, y σ 2) := by
  unfold GlobalGluing.jacobiAlong
  rw [norm_mul, Complex.norm_exp, re_integral_β₁ hc]

/-! ## (B) The size of the first Jacobi vector from the energy -/

section Energy

open Reduced Complex

/-- The reduced state of a configuration without collision is regular. -/
lemma toState_regular {Z₁ Z₂ V₁ V₂ : ℂ} (h0 : Z₁ ≠ 0) (hA : (a0 : ℂ) * Z₂ + b0 * Z₁ ≠ 0)
    (hB : (a0 : ℂ) * Z₂ - b0 * Z₁ ≠ 0) : (toState Z₁ Z₂ V₁ V₂).Regular := by
  refine ⟨?_, ?_⟩
  · rw [State.P_eq, toState_ζ]
    refine Complex.normSq_pos.mpr fun hz => hA ?_
    have e : (a0 : ℂ) * Z₂ + b0 * Z₁ = ((a0 : ℂ) * (Z₂ / Z₁) + b0) * Z₁ := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ h0]
    rw [e, hz, zero_mul]
  · rw [State.M_eq, toState_ζ]
    refine Complex.normSq_pos.mpr fun hz => hB ?_
    have e : (a0 : ℂ) * Z₂ - b0 * Z₁ = ((a0 : ℂ) * (Z₂ / Z₁) - b0) * Z₁ := by
      rw [sub_mul, mul_assoc, div_mul_cancel₀ _ h0]
    rw [e, hz, zero_mul]

/-- `|Z₁| = r / √N` with `N = 1 + |ζ|²`. -/
theorem abs_Z₁_eq {Z₁ : ℂ} (Z₂ V₁ V₂ : ℂ) (h0 : Z₁ ≠ 0) :
    ‖Z₁‖ = size Z₁ Z₂ / (toState Z₁ Z₂ V₁ V₂).rN := by
  have hs := (size_pos Z₂ h0).ne'
  have ha := (abs_pos' h0).ne'
  rw [toState_rN Z₂ V₁ V₂ h0]
  field_simp

/-- **The size times the energy is a function of the reduced state:** `r h = G / N`. -/
theorem size_mul_energy {Z₁ Z₂ V₁ V₂ : ℂ} (h0 : Z₁ ≠ 0) (hA : (a0 : ℂ) * Z₂ + b0 * Z₁ ≠ 0)
    (hB : (a0 : ℂ) * Z₂ - b0 * Z₁ ≠ 0) :
    size Z₁ Z₂ * energy Z₁ Z₂ V₁ V₂ = (toState Z₁ Z₂ V₁ V₂).G / (toState Z₁ Z₂ V₁ V₂).N := by
  have hN := (toState Z₁ Z₂ V₁ V₂).N_pos.ne'
  rw [toState_G (V₁ := V₁) (V₂ := V₂) h0 hA hB, mul_assoc, mul_div_cancel_left₀ _ hN]

/-- **(B) The modulus of the first Jacobi vector times the energy is a function of the reduced
state:** `|Z₁| h = G / (N √N)`. -/
theorem abs_Z₁_mul_energy {Z₁ Z₂ V₁ V₂ : ℂ} (h0 : Z₁ ≠ 0) (hA : (a0 : ℂ) * Z₂ + b0 * Z₁ ≠ 0)
    (hB : (a0 : ℂ) * Z₂ - b0 * Z₁ ≠ 0) :
    ‖Z₁‖ * energy Z₁ Z₂ V₁ V₂
      = (toState Z₁ Z₂ V₁ V₂).G / ((toState Z₁ Z₂ V₁ V₂).N * (toState Z₁ Z₂ V₁ V₂).rN) := by
  have hN := (toState Z₁ Z₂ V₁ V₂).N_pos.ne'
  have hrN := (toState Z₁ Z₂ V₁ V₂).rN_pos.ne'
  rw [← div_div, ← size_mul_energy h0 hA hB,
    abs_Z₁_eq Z₂ V₁ V₂ h0]
  field_simp

/-- The function of the reduced vector that gives `|Z₁|` at the energy `h`:
`G / (N √N) / h`. -/
noncomputable def absZ₁Of (h : ℝ) (w : Fin 6 → ℝ) : ℝ :=
  (State.ofVec w).G / ((State.ofVec w).N * (State.ofVec w).rN) / h

/-- **(B) `|Z₁|` from the reduced vector and the energy.** -/
theorem abs_Z₁_eq_absZ₁Of {Z₁ Z₂ V₁ V₂ : ℂ} (h0 : Z₁ ≠ 0) (hA : (a0 : ℂ) * Z₂ + b0 * Z₁ ≠ 0)
    (hB : (a0 : ℂ) * Z₂ - b0 * Z₁ ≠ 0) (hh : energy Z₁ Z₂ V₁ V₂ ≠ 0) :
    ‖Z₁‖ = absZ₁Of (energy Z₁ Z₂ V₁ V₂) (toState Z₁ Z₂ V₁ V₂).toVec := by
  unfold absZ₁Of
  rw [State.ofVec_toVec, ← abs_Z₁_mul_energy h0 hA hB, mul_div_cancel_right₀ _ hh]

/-- **`G / (N √N)` is continuous at every regular reduced vector.** -/
theorem continuousAt_GNrN {w₀ : Fin 6 → ℝ} (hreg : (State.ofVec w₀).Regular) :
    ContinuousAt (fun w : Fin 6 → ℝ =>
      (State.ofVec w).G / ((State.ofVec w).N * (State.ofVec w).rN)) w₀ := by
  obtain ⟨hP, hM⟩ := hreg
  have cN : ContinuousAt (fun w : Fin 6 → ℝ => (State.ofVec w).N) w₀ := by
    show ContinuousAt (fun w : Fin 6 → ℝ => 1 + w 0 ^ 2 + w 1 ^ 2) w₀
    fun_prop
  have cP : ContinuousAt (fun w : Fin 6 → ℝ => (State.ofVec w).P) w₀ := by
    show ContinuousAt (fun w : Fin 6 → ℝ => (a0 * w 0 + b0) ^ 2 + (a0 * w 1) ^ 2) w₀
    fun_prop
  have cM : ContinuousAt (fun w : Fin 6 → ℝ => (State.ofVec w).M) w₀ := by
    show ContinuousAt (fun w : Fin 6 → ℝ => (a0 * w 0 - b0) ^ 2 + (a0 * w 1) ^ 2) w₀
    fun_prop
  have cK : ContinuousAt (fun w : Fin 6 → ℝ => ((State.ofVec w).a ^ 2 + (State.ofVec w).b ^ 2
      + (State.ofVec w).c ^ 2 + (State.ofVec w).d ^ 2) / 2) w₀ := by
    show ContinuousAt (fun w : Fin 6 → ℝ => (w 2 ^ 2 + w 3 ^ 2 + w 4 ^ 2 + w 5 ^ 2) / 2) w₀
    fun_prop
  have crN : ContinuousAt (fun w : Fin 6 → ℝ => (State.ofVec w).rN) w₀ :=
    Real.continuous_sqrt.continuousAt.comp cN
  have ciP : ContinuousAt (fun w : Fin 6 → ℝ => (State.ofVec w).iP) w₀ :=
    (Real.continuous_sqrt.continuousAt.comp cP).inv₀ (Real.sqrt_pos.mpr hP).ne'
  have ciM : ContinuousAt (fun w : Fin 6 → ℝ => (State.ofVec w).iM) w₀ :=
    (Real.continuous_sqrt.continuousAt.comp cM).inv₀ (Real.sqrt_pos.mpr hM).ne'
  have cG : ContinuousAt (fun w : Fin 6 → ℝ => (State.ofVec w).G) w₀ :=
    cK.sub ((cN.mul crN).mul ((continuousAt_const.add ciP).add ciM))
  exact cG.div (cN.mul crN) (mul_pos (State.N_pos _) (State.rN_pos _)).ne'

/-- **(B) Corollary in `ε`-`η` form.** At a fixed energy `h ≠ 0`, the modulus of the first Jacobi
vector is close to `absZ₁Of h w₀` as soon as the reduced vector is close to a regular `w₀`. -/
theorem abs_Z₁_close {h : ℝ} (hh : h ≠ 0) {w₀ : Fin 6 → ℝ} (hreg : (State.ofVec w₀).Regular)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ Z₁ Z₂ V₁ V₂ : ℂ, Z₁ ≠ 0 → (a0 : ℂ) * Z₂ + b0 * Z₁ ≠ 0 →
      (a0 : ℂ) * Z₂ - b0 * Z₁ ≠ 0 → energy Z₁ Z₂ V₁ V₂ = h →
      ‖(toState Z₁ Z₂ V₁ V₂).toVec - w₀‖ < η → |‖Z₁‖ - absZ₁Of h w₀| < ε := by
  have hc : ContinuousAt (absZ₁Of h) w₀ := (continuousAt_GNrN hreg).div_const h
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨η, hη, fun Z₁ Z₂ V₁ V₂ h0 hA hB hE hw => ?_⟩
  have e := abs_Z₁_eq_absZ₁Of (V₁ := V₁) (V₂ := V₂) h0 hA hB (by rw [hE]; exact hh)
  rw [hE] at e
  rw [e, ← Real.dist_eq]
  exact hball (by rw [dist_eq_norm]; exact hw)

/-- **(B) for two physical states of the same nonzero energy.** If the reference state has
Jacobi vectors without collision and energy `h ≠ 0`, every `ε > 0` has an `η > 0` such that
every state of the same energy without collision whose reduced vector is `η`-close has `|Z₁|`
within `ε` of the reference one. -/
theorem abs_Z₁_close_of_ref {Z₁₀ Z₂₀ V₁₀ V₂₀ : ℂ} (h00 : Z₁₀ ≠ 0)
    (hA0 : (a0 : ℂ) * Z₂₀ + b0 * Z₁₀ ≠ 0) (hB0 : (a0 : ℂ) * Z₂₀ - b0 * Z₁₀ ≠ 0)
    (hh : energy Z₁₀ Z₂₀ V₁₀ V₂₀ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ Z₁ Z₂ V₁ V₂ : ℂ, Z₁ ≠ 0 → (a0 : ℂ) * Z₂ + b0 * Z₁ ≠ 0 →
      (a0 : ℂ) * Z₂ - b0 * Z₁ ≠ 0 → energy Z₁ Z₂ V₁ V₂ = energy Z₁₀ Z₂₀ V₁₀ V₂₀ →
      ‖(toState Z₁ Z₂ V₁ V₂).toVec - (toState Z₁₀ Z₂₀ V₁₀ V₂₀).toVec‖ < η →
      |‖Z₁‖ - ‖Z₁₀‖| < ε := by
  have hreg : (State.ofVec (toState Z₁₀ Z₂₀ V₁₀ V₂₀).toVec).Regular := by
    rw [State.ofVec_toVec]; exact toState_regular h00 hA0 hB0
  obtain ⟨η, hη, H⟩ := abs_Z₁_close hh hreg hε
  refine ⟨η, hη, fun Z₁ Z₂ V₁ V₂ h0 hA hB hE hw => ?_⟩
  rw [abs_Z₁_eq_absZ₁Of h00 hA0 hB0 hh]
  exact H Z₁ Z₂ V₁ V₂ h0 hA hB hE hw

/-- **(B) in the variables of `GlobalGluing`.** For motions satisfying Newton's equations at the
times considered (`NewtonAt`: no collision, centre of mass zero), with the same energy `h ≠ 0`,
closeness of the reduced vectors `redVec` gives closeness of `|Z₁|`. -/
theorem abs_jacobiZ₁_close {q₀ p₀ : ℝ → Fin 3 → Pt} {t₀ : ℝ} (hN₀ : NewtonAt q₀ p₀ t₀)
    (hh : energy (jacobiZ₁ q₀ t₀) (jacobiZ₂ q₀ t₀) (jacobiZ₁ p₀ t₀) (jacobiZ₂ p₀ t₀) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (q p : ℝ → Fin 3 → Pt) (t : ℝ), NewtonAt q p t →
      energy (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)
        = energy (jacobiZ₁ q₀ t₀) (jacobiZ₂ q₀ t₀) (jacobiZ₁ p₀ t₀) (jacobiZ₂ p₀ t₀) →
      ‖GlobalGluing.redVec q p t - GlobalGluing.redVec q₀ p₀ t₀‖ < η →
      |‖jacobiZ₁ q t‖ - ‖jacobiZ₁ q₀ t₀‖| < ε := by
  obtain ⟨η, hη, H⟩ := abs_Z₁_close_of_ref hN₀.Z₁_ne_zero hN₀.A_ne_zero hN₀.B_ne_zero hh hε
  exact ⟨η, hη, fun q p t hN hE hw =>
    H _ _ _ _ hN.Z₁_ne_zero hN.A_ne_zero hN.B_ne_zero hE hw⟩

/-- **The kinetic part of `Reduced.energy` is the physical kinetic energy:** for three velocities
with total momentum zero, `|V₁|² + |V₂|² = Σ |p_i|²` with `V₁ = b0 (p₃ - p₁)`, `V₂ = a0 p₂`. -/
theorem kinetic_jacobi (x : Fin 3 → Pt) (hx : x 0 + x 1 + x 2 = 0) :
    Complex.normSq ((b0 : ℂ) * (toC (x 2) - toC (x 0))) + Complex.normSq ((a0 : ℂ) * toC (x 1))
      = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 := by
  have hc : toC (x 1) = -(toC (x 0) + toC (x 2)) := by
    have h1 : toC (x 0) + toC (x 1) + toC (x 2) = 0 := by
      rw [← map_add, ← map_add, hx, map_zero]
    linear_combination h1
  have hn : ∀ i, ‖x i‖ ^ 2 = Complex.normSq (toC (x i)) := fun i => by
    rw [← abs_toC, Complex.sq_norm]
  rw [hn 0, hn 1, hn 2, hc]
  have ha : a0 * a0 = 3 / 2 := by rw [← pow_two]; exact a0_sq
  have hb : b0 * b0 = 1 / 2 := by rw [← pow_two]; exact b0_sq
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.add_re, Complex.add_im, zero_mul, sub_zero, add_zero]
  linear_combination
    ((toC (x 2)).re * (toC (x 2)).re - 2 * (toC (x 2)).re * (toC (x 0)).re
      + (toC (x 0)).re * (toC (x 0)).re + (toC (x 2)).im * (toC (x 2)).im
      - 2 * (toC (x 2)).im * (toC (x 0)).im + (toC (x 0)).im * (toC (x 0)).im) * hb
    + ((toC (x 0)).re * (toC (x 0)).re + 2 * (toC (x 0)).re * (toC (x 2)).re
      + (toC (x 2)).re * (toC (x 2)).re + (toC (x 0)).im * (toC (x 0)).im
      + 2 * (toC (x 0)).im * (toC (x 2)).im + (toC (x 2)).im * (toC (x 2)).im) * ha

end Energy

end CollinearScattering.PassageRotation
