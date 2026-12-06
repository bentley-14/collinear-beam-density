import CollinearScattering.PassageBVP
import CollinearScattering.StableManifold

/-!
# Passage maps near a hyperbolic rest point

Setting of `Perron.lean` and `PassageBVP.lean`: `u' = A u + Nu (u, s)`, `s' = D s + Ns (u, s)`
under `Perron.Hyp`, and orbits that stay in the closed ball of radius `ρ` during `[0, T]`
(passages of duration `T`). Three facts that the matching argument needs.

* **Entrance** (`passage_near_stable`, `passage_entrance_near_graph`,
  `exists_stable_manifold_passage`). A passage and a forward orbit in the ball with the same
  stable coordinate at time `0` satisfy

    `max |u(t) - uS(t)| |s(t) - sS(t)| ≤ |u(T) - uS(T)| exp(-(a - 2ℓ)(T - t)) ≤ 2 ρ exp(-(a - 2ℓ)(T - t))`

  on `[0, T]`. With the stable manifold `u = Ψ s`: `|u(0) - Ψ (s(0))| ≤ 2 ρ exp(-(a - 2ℓ) T)`.
* **Exit** (`passage_near_unstable`, `passage_exit_near_graph`,
  `exists_unstable_manifold_passage`). A passage and a backward orbit in the ball with the same
  unstable coordinate at the exit satisfy

    `max |u(t) - uU(t - T)| |s(t) - sU(t - T)| ≤ |s(0) - sU(-T)| exp(-(b - 2ℓ) t) ≤ 2 ρ exp(-(b - 2ℓ) t)`

  on `[0, T]`. With the unstable manifold `s = Φ u`: `|s(T) - Φ (u(T))| ≤ 2 ρ exp(-(b - 2ℓ) T)`.
* **The passage maps** `passU`, `passS`: the entrance value `u(0)` and the exit value `s(T)` of
  the orbit of the boundary value problem with `s(0) = s₀`, `u(T) = u₁` (`passage_spec`,
  `pass_eq_of_passage`). They are Lipschitz in the data for a fixed duration (`passU_lipschitz`,
  `passS_lipschitz`), Lipschitz in the duration (`passU_duration_bound`, `passS_duration_bound`,
  `passU_duration_le`, `passS_duration_le`), and jointly continuous in `(T, s₀, u₁)` on the
  admissible set (`continuousOn_passU`, `continuousOn_passS`).

Everything follows from `passage_diff_bound`, which needs `4 ℓ ≤ a + b`.
-/

namespace CollinearScattering

open Set Filter Topology
open scoped RealInnerProductSpace

namespace PassageBVP

open Perron

/-! ### Definitions -/

section defs

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- `(u, s)` is a passage of duration `T` with data `(s₀, u₁)`: an orbit in the ball of radius `ρ`
on `[0, T]` with `s 0 = s₀` and `u T = u₁`. This is the conclusion of `exists_passage`. -/
def IsPassage (A : X →L[ℝ] X) (D : Y →L[ℝ] Y) (Nu : X × Y → X) (Ns : X × Y → Y) (ρ T : ℝ)
    (s₀ : Y) (u₁ : X) (u : ℝ → X) (s : ℝ → Y) : Prop :=
  (∀ t ∈ Icc 0 T, HasDerivAt u (A (u t) + Nu (u t, s t)) t) ∧
  (∀ t ∈ Icc 0 T, HasDerivAt s (D (s t) + Ns (u t, s t)) t) ∧
  (∀ t ∈ Icc 0 T, (u t, s t) ∈ Metric.closedBall (0 : X × Y) ρ) ∧ s 0 = s₀ ∧ u T = u₁

open Classical in
/-- A passage of duration `T` with data `(s₀, u₁)`, chosen with `Classical.choose` (the zero
curve if there is none). -/
noncomputable def passOrbit (A : X →L[ℝ] X) (D : Y →L[ℝ] Y) (Nu : X × Y → X) (Ns : X × Y → Y)
    (ρ T : ℝ) (s₀ : Y) (u₁ : X) : (ℝ → X) × (ℝ → Y) :=
  if hx : ∃ z : (ℝ → X) × (ℝ → Y), IsPassage A D Nu Ns ρ T s₀ u₁ z.1 z.2 then Classical.choose hx
  else (fun _ => 0, fun _ => 0)

/-- The entrance value of the unstable coordinate of the passage of duration `T` with data
`(s₀, u₁)`. -/
noncomputable def passU (A : X →L[ℝ] X) (D : Y →L[ℝ] Y) (Nu : X × Y → X) (Ns : X × Y → Y)
    (ρ T : ℝ) (s₀ : Y) (u₁ : X) : X :=
  (passOrbit A D Nu Ns ρ T s₀ u₁).1 0

/-- The exit value of the stable coordinate of the passage of duration `T` with data
`(s₀, u₁)`. -/
noncomputable def passS (A : X →L[ℝ] X) (D : Y →L[ℝ] Y) (Nu : X × Y → X) (Ns : X × Y → Y)
    (ρ T : ℝ) (s₀ : Y) (u₁ : X) : Y :=
  (passOrbit A D Nu Ns ρ T s₀ u₁).2 T

/-- If there is a passage with the given duration and data, the chosen curve is one. -/
lemma isPassage_passOrbit {A : X →L[ℝ] X} {D : Y →L[ℝ] Y} {Nu : X × Y → X} {Ns : X × Y → Y}
    {ρ T : ℝ} {s₀ : Y} {u₁ : X}
    (hx : ∃ (u : ℝ → X) (s : ℝ → Y), IsPassage A D Nu Ns ρ T s₀ u₁ u s) :
    IsPassage A D Nu Ns ρ T s₀ u₁ (passOrbit A D Nu Ns ρ T s₀ u₁).1
      (passOrbit A D Nu Ns ρ T s₀ u₁).2 := by
  obtain ⟨u, s, hus⟩ := hx
  have hx' : ∃ z : (ℝ → X) × (ℝ → Y), IsPassage A D Nu Ns ρ T s₀ u₁ z.1 z.2 := ⟨(u, s), hus⟩
  unfold passOrbit
  rw [dif_pos hx']
  exact Classical.choose_spec hx'

omit [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y] in
/-- Continuity within a set of triples `(T, s₀, u₁)` from a local Lipschitz bound. -/
lemma continuousWithinAt_of_local_bound {E : Type*} [NormedAddCommGroup E] {f : ℝ × Y × X → E}
    {S : Set (ℝ × Y × X)} {p : ℝ × Y × X} {K : ℝ}
    (hb : ∀ q ∈ S, |q.1 - p.1| ≤ 1 →
      ‖f q - f p‖ ≤ K * (|q.1 - p.1| + ‖q.2.1 - p.2.1‖ + ‖q.2.2 - p.2.2‖)) :
    ContinuousWithinAt f S p := by
  have hc1 : Continuous fun q : ℝ × Y × X => |q.1 - p.1| :=
    (continuous_fst.sub continuous_const).abs
  have hc2 : Continuous fun q : ℝ × Y × X => ‖q.2.1 - p.2.1‖ :=
    ((continuous_fst.comp continuous_snd).sub continuous_const).norm
  have hc3 : Continuous fun q : ℝ × Y × X => ‖q.2.2 - p.2.2‖ :=
    ((continuous_snd.comp continuous_snd).sub continuous_const).norm
  have hg : Continuous fun q : ℝ × Y × X =>
      K * (|q.1 - p.1| + ‖q.2.1 - p.2.1‖ + ‖q.2.2 - p.2.2‖) :=
    continuous_const.mul ((hc1.add hc2).add hc3)
  have e : K * (|p.1 - p.1| + ‖p.2.1 - p.2.1‖ + ‖p.2.2 - p.2.2‖) = 0 := by simp
  have hg0 : Tendsto (fun q : ℝ × Y × X =>
      K * (|q.1 - p.1| + ‖q.2.1 - p.2.1‖ + ‖q.2.2 - p.2.2‖)) (𝓝[S] p) (𝓝 0) := by
    have h1 : Tendsto (fun q : ℝ × Y × X =>
        K * (|q.1 - p.1| + ‖q.2.1 - p.2.1‖ + ‖q.2.2 - p.2.2‖)) (𝓝[S] p)
        (𝓝 (K * (|p.1 - p.1| + ‖p.2.1 - p.2.1‖ + ‖p.2.2 - p.2.2‖))) :=
      (hg.tendsto p).mono_left nhdsWithin_le_nhds
    rwa [e] at h1
  have h1 : ∀ᶠ q in 𝓝[S] p, |q.1 - p.1| < 1 := by
    have h3 : Tendsto (fun q : ℝ × Y × X => |q.1 - p.1|) (𝓝 p) (𝓝 (|p.1 - p.1|)) :=
      hc1.tendsto p
    rw [sub_self, abs_zero] at h3
    exact (h3.eventually (gt_mem_nhds one_pos)).filter_mono nhdsWithin_le_nhds
  show Tendsto f (𝓝[S] p) (𝓝 (f p))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg0
  filter_upwards [self_mem_nhdsWithin, h1] with q hqS hq1
  exact hb q hqS hq1.le

end defs

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {A : X →L[ℝ] X} {D : Y →L[ℝ] Y} {Nu : X × Y → X} {Ns : X × Y → Y} {a b ℓ ρ : ℝ}

/-! ### The speed of an orbit in the ball -/

/-- The unstable coordinate of an orbit in the ball moves with speed at most `(|A| + ℓ) ρ`. -/
lemma norm_sub_le_speed_u (h : Hyp A D Nu Ns a b ℓ ρ) {p q : ℝ} (hpq : p ≤ q) {u : ℝ → X}
    {s : ℝ → Y} (hu : ∀ t ∈ Icc p q, HasDerivAt u (A (u t) + Nu (u t, s t)) t)
    (hm : ∀ t ∈ Icc p q, (u t, s t) ∈ Metric.closedBall (0 : X × Y) ρ) :
    ‖u q - u p‖ ≤ (‖A‖ + ℓ) * ρ * (q - p) := by
  refine norm_image_sub_le_of_norm_deriv_le_segment' (f := u)
    (f' := fun t => A (u t) + Nu (u t, s t)) (fun t ht => (hu t ht).hasDerivWithinAt)
    (fun t ht => ?_) q (right_mem_Icc.mpr hpq)
  have ht' : t ∈ Icc p q := Ico_subset_Icc_self ht
  have h1 : ‖A (u t)‖ ≤ ‖A‖ * ‖u t‖ := A.le_opNorm _
  have h2 : ‖u t‖ ≤ ρ := (norm_fst_le (u t, s t)).trans (mem_closedBall_zero_iff.mp (hm t ht'))
  have h3 : ‖Nu (u t, s t)‖ ≤ ℓ * ρ := h.norm_Nu_le (hm t ht')
  have h4 : 0 ≤ ‖A‖ := by positivity
  have h5 : ‖A‖ * ‖u t‖ ≤ ‖A‖ * ρ := mul_le_mul_of_nonneg_left h2 h4
  calc ‖A (u t) + Nu (u t, s t)‖ ≤ ‖A (u t)‖ + ‖Nu (u t, s t)‖ := norm_add_le _ _
    _ ≤ (‖A‖ + ℓ) * ρ := by linarith

/-- The stable coordinate of an orbit in the ball moves with speed at most `(|D| + ℓ) ρ`. -/
lemma norm_sub_le_speed_s (h : Hyp A D Nu Ns a b ℓ ρ) {p q : ℝ} (hpq : p ≤ q) {u : ℝ → X}
    {s : ℝ → Y} (hs : ∀ t ∈ Icc p q, HasDerivAt s (D (s t) + Ns (u t, s t)) t)
    (hm : ∀ t ∈ Icc p q, (u t, s t) ∈ Metric.closedBall (0 : X × Y) ρ) :
    ‖s q - s p‖ ≤ (‖D‖ + ℓ) * ρ * (q - p) := by
  refine norm_image_sub_le_of_norm_deriv_le_segment' (f := s)
    (f' := fun t => D (s t) + Ns (u t, s t)) (fun t ht => (hs t ht).hasDerivWithinAt)
    (fun t ht => ?_) q (right_mem_Icc.mpr hpq)
  have ht' : t ∈ Icc p q := Ico_subset_Icc_self ht
  have h1 : ‖D (s t)‖ ≤ ‖D‖ * ‖s t‖ := D.le_opNorm _
  have h2 : ‖s t‖ ≤ ρ := (norm_snd_le (u t, s t)).trans (mem_closedBall_zero_iff.mp (hm t ht'))
  have h3 : ‖Ns (u t, s t)‖ ≤ ℓ * ρ := h.norm_Ns_le (hm t ht')
  have h4 : 0 ≤ ‖D‖ := by positivity
  have h5 : ‖D‖ * ‖s t‖ ≤ ‖D‖ * ρ := mul_le_mul_of_nonneg_left h2 h4
  calc ‖D (s t) + Ns (u t, s t)‖ ≤ ‖D (s t)‖ + ‖Ns (u t, s t)‖ := norm_add_le _ _
    _ ≤ (‖D‖ + ℓ) * ρ := by linarith

/-! ### The entrance: a passage is close to the stable manifold -/

/-- **A passage follows the forward orbit with the same stable coordinate at the entrance,** up
to an error that is exponentially small away from the exit. -/
theorem passage_near_stable (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b) {T : ℝ}
    {u uS : ℝ → X} {s sS : ℝ → Y}
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (A (u t) + Nu (u t, s t)) t)
    (hs : ∀ t ∈ Icc 0 T, HasDerivAt s (D (s t) + Ns (u t, s t)) t)
    (hm : ∀ t ∈ Icc 0 T, (u t, s t) ∈ Metric.closedBall (0 : X × Y) ρ)
    (oS : Cone.ForwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
      (Metric.closedBall (0 : X × Y) ρ) uS sS 0)
    (h0 : sS 0 = s 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    max ‖u t - uS t‖ ‖s t - sS t‖ ≤ ‖u T - uS T‖ * Real.exp (-(a - 2 * ℓ) * (T - t)) ∧
      ‖u T - uS T‖ * Real.exp (-(a - 2 * ℓ) * (T - t))
        ≤ 2 * ρ * Real.exp (-(a - 2 * ℓ) * (T - t)) := by
  have hT : 0 ≤ T := le_trans ht.1 ht.2
  have h1 := passage_diff_bound h hgap hu hs hm (fun τ hτ => oS.du τ hτ.1)
    (fun τ hτ => oS.ds τ hτ.1) (fun τ hτ => oS.mem τ hτ.1) ht
  rw [h0, sub_self, norm_zero, zero_mul, zero_add] at h1
  refine ⟨h1, mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le⟩
  have e1 : ‖u T‖ ≤ ρ :=
    (norm_fst_le (u T, s T)).trans (mem_closedBall_zero_iff.mp (hm T ⟨hT, le_rfl⟩))
  have e2 : ‖uS T‖ ≤ ρ :=
    (norm_fst_le (uS T, sS T)).trans (mem_closedBall_zero_iff.mp (oS.mem T hT))
  calc ‖u T - uS T‖ ≤ ‖u T‖ + ‖uS T‖ := norm_sub_le _ _
    _ ≤ 2 * ρ := by linarith

/-- **The entrance point of a passage is exponentially close to the stable manifold.** Here `Ψ`
is any function whose graph carries forward orbits in the ball, as the first clause of
`exists_stable_manifold` provides. -/
theorem passage_entrance_near_graph (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b) {T : ℝ}
    (hT : 0 ≤ T) {Ψ : Y → X}
    (hΨ : ∀ s₀ : Y, ‖s₀‖ + ℓ * ρ / b ≤ ρ → ∃ (u : ℝ → X) (s : ℝ → Y),
      Cone.ForwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
        (Metric.closedBall (0 : X × Y) ρ) u s 0 ∧ s 0 = s₀ ∧ u 0 = Ψ s₀)
    {u : ℝ → X} {s : ℝ → Y}
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (A (u t) + Nu (u t, s t)) t)
    (hs : ∀ t ∈ Icc 0 T, HasDerivAt s (D (s t) + Ns (u t, s t)) t)
    (hm : ∀ t ∈ Icc 0 T, (u t, s t) ∈ Metric.closedBall (0 : X × Y) ρ)
    (hs0 : ‖s 0‖ + ℓ * ρ / b ≤ ρ) :
    ‖u 0 - Ψ (s 0)‖ ≤ 2 * ρ * Real.exp (-(a - 2 * ℓ) * T) := by
  obtain ⟨uS, sS, oS, hS0, hU0⟩ := hΨ (s 0) hs0
  have h1 := passage_near_stable h hgap hu hs hm oS hS0 (t := 0) ⟨le_rfl, hT⟩
  rw [sub_zero, hU0] at h1
  exact le_trans (le_trans (le_max_left _ _) h1.1) h1.2

/-- **The local stable manifold with the entrance estimate.** The function `Ψ` of
`exists_stable_manifold`, with its four properties, and in addition: every passage of duration
`T` enters within `2 ρ exp(-(a - 2ℓ) T)` of the graph `u = Ψ s`. -/
theorem exists_stable_manifold_passage (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b)
    {L : ℝ} (hL : 0 < L) (hL1 : ℓ < (a - ℓ) * L) (hL2 : ℓ * L < b - ℓ) :
    ∃ Ψ : Y → X,
      (∀ s₀ : Y, ‖s₀‖ + ℓ * ρ / b ≤ ρ → ∃ (u : ℝ → X) (s : ℝ → Y),
        Cone.ForwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
          (Metric.closedBall (0 : X × Y) ρ) u s 0 ∧ s 0 = s₀ ∧ u 0 = Ψ s₀) ∧
      (∀ (u : ℝ → X) (s : ℝ → Y),
        Cone.ForwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
          (Metric.closedBall (0 : X × Y) ρ) u s 0 → ‖s 0‖ + ℓ * ρ / b ≤ ρ →
        u 0 = Ψ (s 0) ∧ (∀ t ≥ 0, ‖u t‖ ≤ L * ‖s t‖) ∧
          ∀ t ≥ 0, ‖s t‖ ≤ ‖s 0‖ * Real.exp (-(b - ℓ - ℓ * L) * t)) ∧
      (∀ s₀ s₁ : Y, ‖s₀‖ + ℓ * ρ / b ≤ ρ → ‖s₁‖ + ℓ * ρ / b ≤ ρ →
        ‖Ψ s₀ - Ψ s₁‖ ≤ L * ‖s₀ - s₁‖) ∧
      Ψ 0 = 0 ∧
      ∀ (T : ℝ) (u : ℝ → X) (s : ℝ → Y), 0 ≤ T →
        (∀ t ∈ Icc 0 T, HasDerivAt u (A (u t) + Nu (u t, s t)) t) →
        (∀ t ∈ Icc 0 T, HasDerivAt s (D (s t) + Ns (u t, s t)) t) →
        (∀ t ∈ Icc 0 T, (u t, s t) ∈ Metric.closedBall (0 : X × Y) ρ) →
        ‖s 0‖ + ℓ * ρ / b ≤ ρ →
        ‖u 0 - Ψ (s 0)‖ ≤ 2 * ρ * Real.exp (-(a - 2 * ℓ) * T) := by
  obtain ⟨Ψ, hex, huniq, hlip, hΨ0⟩ := exists_stable_manifold h hL hL1 hL2
  exact ⟨Ψ, hex, huniq, hlip, hΨ0, fun T u s hT hu hs hm hs0 =>
    passage_entrance_near_graph h hgap hT hex hu hs hm hs0⟩

/-! ### The exit: a passage is close to the unstable manifold -/

/-- **A passage follows the backward orbit with the same unstable coordinate at the exit,** up to
an error that is exponentially small away from the entrance. -/
theorem passage_near_unstable (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b) {T : ℝ}
    {u uU : ℝ → X} {s sU : ℝ → Y}
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (A (u t) + Nu (u t, s t)) t)
    (hs : ∀ t ∈ Icc 0 T, HasDerivAt s (D (s t) + Ns (u t, s t)) t)
    (hm : ∀ t ∈ Icc 0 T, (u t, s t) ∈ Metric.closedBall (0 : X × Y) ρ)
    (oU : Cone.BackwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
      (Metric.closedBall (0 : X × Y) ρ) uU sU 0)
    (hT' : uU 0 = u T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    max ‖u t - uU (t - T)‖ ‖s t - sU (t - T)‖ ≤ ‖s 0 - sU (-T)‖ * Real.exp (-(b - 2 * ℓ) * t) ∧
      ‖s 0 - sU (-T)‖ * Real.exp (-(b - 2 * ℓ) * t) ≤ 2 * ρ * Real.exp (-(b - 2 * ℓ) * t) := by
  have hT : 0 ≤ T := le_trans ht.1 ht.2
  have hu2 : ∀ τ ∈ Icc 0 T, HasDerivAt (fun τ => uU (τ - T))
      (A (uU (τ - T)) + Nu (uU (τ - T), sU (τ - T))) τ := fun τ hτ =>
    (oU.du (τ - T) (by linarith [hτ.2])).comp_sub_const τ T
  have hs2 : ∀ τ ∈ Icc 0 T, HasDerivAt (fun τ => sU (τ - T))
      (D (sU (τ - T)) + Ns (uU (τ - T), sU (τ - T))) τ := fun τ hτ =>
    (oU.ds (τ - T) (by linarith [hτ.2])).comp_sub_const τ T
  have hm2 : ∀ τ ∈ Icc 0 T, (uU (τ - T), sU (τ - T)) ∈ Metric.closedBall (0 : X × Y) ρ :=
    fun τ hτ => oU.mem (τ - T) (by linarith [hτ.2])
  have h1 := passage_diff_bound h hgap hu hs hm (u₂ := fun τ => uU (τ - T))
    (s₂ := fun τ => sU (τ - T)) hu2 hs2 hm2 ht
  simp only [zero_sub, sub_self] at h1
  rw [hT', sub_self, norm_zero, zero_mul, add_zero] at h1
  refine ⟨h1, mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le⟩
  have e1 : ‖s 0‖ ≤ ρ :=
    (norm_snd_le (u 0, s 0)).trans (mem_closedBall_zero_iff.mp (hm 0 ⟨le_rfl, hT⟩))
  have e2 : ‖sU (-T)‖ ≤ ρ :=
    (norm_snd_le (uU (-T), sU (-T))).trans
      (mem_closedBall_zero_iff.mp (oU.mem (-T) (by linarith)))
  calc ‖s 0 - sU (-T)‖ ≤ ‖s 0‖ + ‖sU (-T)‖ := norm_sub_le _ _
    _ ≤ 2 * ρ := by linarith

/-- **The exit point of a passage is exponentially close to the unstable manifold.** Here `Φ` is
any function whose graph carries backward orbits in the ball, as the first clause of
`exists_unstable_manifold` provides. -/
theorem passage_exit_near_graph (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b) {T : ℝ}
    (hT : 0 ≤ T) {Φ : X → Y}
    (hΦ : ∀ u₀ : X, ‖u₀‖ + ℓ * ρ / a ≤ ρ → ∃ (u : ℝ → X) (s : ℝ → Y),
      Cone.BackwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
        (Metric.closedBall (0 : X × Y) ρ) u s 0 ∧ u 0 = u₀ ∧ s 0 = Φ u₀)
    {u : ℝ → X} {s : ℝ → Y}
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (A (u t) + Nu (u t, s t)) t)
    (hs : ∀ t ∈ Icc 0 T, HasDerivAt s (D (s t) + Ns (u t, s t)) t)
    (hm : ∀ t ∈ Icc 0 T, (u t, s t) ∈ Metric.closedBall (0 : X × Y) ρ)
    (huT : ‖u T‖ + ℓ * ρ / a ≤ ρ) :
    ‖s T - Φ (u T)‖ ≤ 2 * ρ * Real.exp (-(b - 2 * ℓ) * T) := by
  obtain ⟨uU, sU, oU, hU0, hS0⟩ := hΦ (u T) huT
  have h1 := passage_near_unstable h hgap hu hs hm oU hU0 (t := T) ⟨hT, le_rfl⟩
  rw [sub_self, hS0] at h1
  exact le_trans (le_trans (le_max_right _ _) h1.1) h1.2

/-- **The local unstable manifold with the exit estimate.** The function `Φ` of
`exists_unstable_manifold`, with its four properties, and in addition: every passage of duration
`T` leaves within `2 ρ exp(-(b - 2ℓ) T)` of the graph `s = Φ u`. -/
theorem exists_unstable_manifold_passage (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b)
    {L : ℝ} (hL : 0 < L) (hL1 : ℓ < (b - ℓ) * L) (hL2 : ℓ * L < a - ℓ) :
    ∃ Φ : X → Y,
      (∀ u₀ : X, ‖u₀‖ + ℓ * ρ / a ≤ ρ → ∃ (u : ℝ → X) (s : ℝ → Y),
        Cone.BackwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
          (Metric.closedBall (0 : X × Y) ρ) u s 0 ∧ u 0 = u₀ ∧ s 0 = Φ u₀) ∧
      (∀ (u : ℝ → X) (s : ℝ → Y),
        Cone.BackwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
          (Metric.closedBall (0 : X × Y) ρ) u s 0 → ‖u 0‖ + ℓ * ρ / a ≤ ρ →
        s 0 = Φ (u 0) ∧ (∀ t ≤ 0, ‖s t‖ ≤ L * ‖u t‖) ∧
          ∀ t ≤ 0, ‖u t‖ ≤ ‖u 0‖ * Real.exp ((a - ℓ - ℓ * L) * (t - 0))) ∧
      (∀ u₀ u₁ : X, ‖u₀‖ + ℓ * ρ / a ≤ ρ → ‖u₁‖ + ℓ * ρ / a ≤ ρ →
        ‖Φ u₀ - Φ u₁‖ ≤ L * ‖u₀ - u₁‖) ∧
      Φ 0 = 0 ∧
      ∀ (T : ℝ) (u : ℝ → X) (s : ℝ → Y), 0 ≤ T →
        (∀ t ∈ Icc 0 T, HasDerivAt u (A (u t) + Nu (u t, s t)) t) →
        (∀ t ∈ Icc 0 T, HasDerivAt s (D (s t) + Ns (u t, s t)) t) →
        (∀ t ∈ Icc 0 T, (u t, s t) ∈ Metric.closedBall (0 : X × Y) ρ) →
        ‖u T‖ + ℓ * ρ / a ≤ ρ →
        ‖s T - Φ (u T)‖ ≤ 2 * ρ * Real.exp (-(b - 2 * ℓ) * T) := by
  obtain ⟨Φ, hex, huniq, hlip, hΦ0⟩ := exists_unstable_manifold h hL hL1 hL2
  exact ⟨Φ, hex, huniq, hlip, hΦ0, fun T u s hT hu hs hm huT =>
    passage_exit_near_graph h hgap hT hex hu hs hm huT⟩

/-! ### The passage maps -/

/-- **The defining properties of the passage maps.** For admissible data the chosen orbit solves
the equations on `[0, T]`, stays in the ball, has `s 0 = s₀` and `u T = u₁`, and `passU`, `passS`
are its values `u 0` and `s T`. -/
theorem passage_spec (h : Hyp A D Nu Ns a b ℓ ρ) {T : ℝ} (hT : 0 ≤ T) {s₀ : Y} {u₁ : X}
    (hs₀ : ‖s₀‖ + ℓ * ρ / b ≤ ρ) (hu₁ : ‖u₁‖ + ℓ * ρ / a ≤ ρ) :
    ∃ (u : ℝ → X) (s : ℝ → Y),
      (∀ t ∈ Icc 0 T, HasDerivAt u (A (u t) + Nu (u t, s t)) t) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt s (D (s t) + Ns (u t, s t)) t) ∧
      (∀ t ∈ Icc 0 T, (u t, s t) ∈ Metric.closedBall (0 : X × Y) ρ) ∧ s 0 = s₀ ∧ u T = u₁ ∧
      passU A D Nu Ns ρ T s₀ u₁ = u 0 ∧ passS A D Nu Ns ρ T s₀ u₁ = s T := by
  obtain ⟨hu, hs, hm, h0, hT1⟩ := isPassage_passOrbit (A := A) (D := D) (Nu := Nu) (Ns := Ns)
    (ρ := ρ) (T := T) (s₀ := s₀) (u₁ := u₁) (exists_passage h hT hs₀ hu₁)
  exact ⟨_, _, hu, hs, hm, h0, hT1, rfl, rfl⟩

/-- **The passage maps of an arbitrary passage.** For `4 ℓ ≤ a + b` the orbit of the boundary
value problem is unique, so every orbit in the ball on `[0, T]` has entrance value
`u 0 = passU T (s 0) (u T)` and exit value `s T = passS T (s 0) (u T)`. No admissibility of the
data is needed here. -/
theorem pass_eq_of_passage (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b) {T : ℝ}
    (hT : 0 ≤ T) {u : ℝ → X} {s : ℝ → Y}
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (A (u t) + Nu (u t, s t)) t)
    (hs : ∀ t ∈ Icc 0 T, HasDerivAt s (D (s t) + Ns (u t, s t)) t)
    (hm : ∀ t ∈ Icc 0 T, (u t, s t) ∈ Metric.closedBall (0 : X × Y) ρ) :
    passU A D Nu Ns ρ T (s 0) (u T) = u 0 ∧ passS A D Nu Ns ρ T (s 0) (u T) = s T := by
  obtain ⟨hv, hr, hmv, hr0, hvT⟩ := isPassage_passOrbit (A := A) (D := D) (Nu := Nu) (Ns := Ns)
    (ρ := ρ) (T := T) (s₀ := s 0) (u₁ := u T) ⟨u, s, hu, hs, hm, rfl, rfl⟩
  have key := passage_unique h hgap hv hr hmv hu hs hm hr0 hvT
  exact ⟨(key 0 ⟨le_rfl, hT⟩).1, (key T ⟨hT, le_rfl⟩).2⟩

/-- **Lipschitz dependence of the entrance value on the data,** for a fixed duration. -/
theorem passU_lipschitz (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b) {T : ℝ} (hT : 0 ≤ T)
    {s₀ s₀' : Y} {u₁ u₁' : X} (hs₀ : ‖s₀‖ + ℓ * ρ / b ≤ ρ) (hu₁ : ‖u₁‖ + ℓ * ρ / a ≤ ρ)
    (hs₀' : ‖s₀'‖ + ℓ * ρ / b ≤ ρ) (hu₁' : ‖u₁'‖ + ℓ * ρ / a ≤ ρ) :
    ‖passU A D Nu Ns ρ T s₀ u₁ - passU A D Nu Ns ρ T s₀' u₁'‖
      ≤ ‖s₀ - s₀'‖ + ‖u₁ - u₁'‖ * Real.exp (-(a - 2 * ℓ) * T) := by
  obtain ⟨u, s, hu, hs, hm, h0, hT1, eU, -⟩ := passage_spec h hT hs₀ hu₁
  obtain ⟨u', s', hu', hs', hm', h0', hT1', eU', -⟩ := passage_spec h hT hs₀' hu₁'
  have h1 := passage_diff_bound h hgap hu hs hm hu' hs' hm' (t := 0) ⟨le_rfl, hT⟩
  rw [mul_zero, Real.exp_zero, mul_one, sub_zero, h0, h0', hT1, hT1'] at h1
  rw [eU, eU']
  exact le_trans (le_max_left _ _) h1

/-- **Lipschitz dependence of the exit value on the data,** for a fixed duration. -/
theorem passS_lipschitz (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b) {T : ℝ} (hT : 0 ≤ T)
    {s₀ s₀' : Y} {u₁ u₁' : X} (hs₀ : ‖s₀‖ + ℓ * ρ / b ≤ ρ) (hu₁ : ‖u₁‖ + ℓ * ρ / a ≤ ρ)
    (hs₀' : ‖s₀'‖ + ℓ * ρ / b ≤ ρ) (hu₁' : ‖u₁'‖ + ℓ * ρ / a ≤ ρ) :
    ‖passS A D Nu Ns ρ T s₀ u₁ - passS A D Nu Ns ρ T s₀' u₁'‖
      ≤ ‖s₀ - s₀'‖ * Real.exp (-(b - 2 * ℓ) * T) + ‖u₁ - u₁'‖ := by
  obtain ⟨u, s, hu, hs, hm, h0, hT1, -, eS⟩ := passage_spec h hT hs₀ hu₁
  obtain ⟨u', s', hu', hs', hm', h0', hT1', -, eS'⟩ := passage_spec h hT hs₀' hu₁'
  have h1 := passage_diff_bound h hgap hu hs hm hu' hs' hm' (t := T) ⟨hT, le_rfl⟩
  rw [sub_self, mul_zero, Real.exp_zero, mul_one, h0, h0', hT1, hT1'] at h1
  rw [eS, eS']
  exact le_trans (le_max_right _ _) h1

/-- The two duration estimates, proved together: the longer passage restricted to `[0, T]` is a
passage with the same `s₀` whose unstable coordinate at time `T` is within `(|A| + ℓ) ρ (T' - T)`
of `u₁`. -/
lemma pass_duration_core (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b) {T T' : ℝ}
    (hT : 0 ≤ T) (hTT' : T ≤ T') {s₀ : Y} {u₁ : X} (hs₀ : ‖s₀‖ + ℓ * ρ / b ≤ ρ)
    (hu₁ : ‖u₁‖ + ℓ * ρ / a ≤ ρ) :
    ‖passU A D Nu Ns ρ T' s₀ u₁ - passU A D Nu Ns ρ T s₀ u₁‖
        ≤ (‖A‖ + ℓ) * ρ * (T' - T) * Real.exp (-(a - 2 * ℓ) * T) ∧
      ‖passS A D Nu Ns ρ T' s₀ u₁ - passS A D Nu Ns ρ T s₀ u₁‖
        ≤ (‖A‖ + ℓ) * ρ * (T' - T) + (‖D‖ + ℓ) * ρ * (T' - T) := by
  have hT' : 0 ≤ T' := le_trans hT hTT'
  obtain ⟨v, r, hv, hr, hmv, hr0, hvT, eU', eS'⟩ := passage_spec h hT' hs₀ hu₁
  obtain ⟨u, s, hu, hs, hm, hs0, huT, eU, eS⟩ := passage_spec h hT hs₀ hu₁
  have hTI : Icc 0 T ⊆ Icc 0 T' := Icc_subset_Icc_right hTT'
  have hd : ∀ t ∈ Icc 0 T, max ‖v t - u t‖ ‖r t - s t‖
      ≤ ‖r 0 - s 0‖ * Real.exp (-(b - 2 * ℓ) * t)
        + ‖v T - u T‖ * Real.exp (-(a - 2 * ℓ) * (T - t)) := fun t ht =>
    passage_diff_bound h hgap (fun τ hτ => hv τ (hTI hτ)) (fun τ hτ => hr τ (hTI hτ))
      (fun τ hτ => hmv τ (hTI hτ)) hu hs hm ht
  have hvv : ‖v T' - v T‖ ≤ (‖A‖ + ℓ) * ρ * (T' - T) :=
    norm_sub_le_speed_u h hTT' (fun τ hτ => hv τ ⟨le_trans hT hτ.1, hτ.2⟩)
      (fun τ hτ => hmv τ ⟨le_trans hT hτ.1, hτ.2⟩)
  have hrr : ‖r T' - r T‖ ≤ (‖D‖ + ℓ) * ρ * (T' - T) :=
    norm_sub_le_speed_s h hTT' (fun τ hτ => hr τ ⟨le_trans hT hτ.1, hτ.2⟩)
      (fun τ hτ => hmv τ ⟨le_trans hT hτ.1, hτ.2⟩)
  have hΔ : ‖v T - u T‖ ≤ (‖A‖ + ℓ) * ρ * (T' - T) := by
    rw [huT, ← hvT, norm_sub_rev]
    exact hvv
  have hs00 : r 0 - s 0 = 0 := by rw [hr0, hs0, sub_self]
  constructor
  · have h1 := hd 0 ⟨le_rfl, hT⟩
    rw [hs00, norm_zero, zero_mul, zero_add, sub_zero] at h1
    rw [eU', eU]
    calc ‖v 0 - u 0‖ ≤ ‖v T - u T‖ * Real.exp (-(a - 2 * ℓ) * T) :=
          le_trans (le_max_left _ _) h1
      _ ≤ (‖A‖ + ℓ) * ρ * (T' - T) * Real.exp (-(a - 2 * ℓ) * T) :=
          mul_le_mul_of_nonneg_right hΔ (Real.exp_pos _).le
  · have h1 := hd T ⟨hT, le_rfl⟩
    rw [hs00, norm_zero, zero_mul, zero_add, sub_self, mul_zero, Real.exp_zero, mul_one] at h1
    have h2 : ‖r T - s T‖ ≤ ‖v T - u T‖ := le_trans (le_max_right _ _) h1
    rw [eS', eS]
    calc ‖r T' - s T‖ = ‖(r T' - r T) + (r T - s T)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖r T' - r T‖ + ‖r T - s T‖ := norm_add_le _ _
      _ ≤ (‖A‖ + ℓ) * ρ * (T' - T) + (‖D‖ + ℓ) * ρ * (T' - T) := by linarith

/-- **Dependence of the entrance value on the duration.** -/
theorem passU_duration_bound (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b) {T T' : ℝ}
    (hT : 0 ≤ T) (hTT' : T ≤ T') {s₀ : Y} {u₁ : X} (hs₀ : ‖s₀‖ + ℓ * ρ / b ≤ ρ)
    (hu₁ : ‖u₁‖ + ℓ * ρ / a ≤ ρ) :
    ‖passU A D Nu Ns ρ T' s₀ u₁ - passU A D Nu Ns ρ T s₀ u₁‖
      ≤ (‖A‖ + ℓ) * ρ * (T' - T) * Real.exp (-(a - 2 * ℓ) * T) :=
  (pass_duration_core h hgap hT hTT' hs₀ hu₁).1

/-- **Dependence of the exit value on the duration.** -/
theorem passS_duration_bound (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b) {T T' : ℝ}
    (hT : 0 ≤ T) (hTT' : T ≤ T') {s₀ : Y} {u₁ : X} (hs₀ : ‖s₀‖ + ℓ * ρ / b ≤ ρ)
    (hu₁ : ‖u₁‖ + ℓ * ρ / a ≤ ρ) :
    ‖passS A D Nu Ns ρ T' s₀ u₁ - passS A D Nu Ns ρ T s₀ u₁‖
      ≤ (‖A‖ + ‖D‖ + 2 * ℓ) * ρ * (T' - T) := by
  have h1 := (pass_duration_core h hgap hT hTT' hs₀ hu₁).2
  have e : (‖A‖ + ℓ) * ρ * (T' - T) + (‖D‖ + ℓ) * ρ * (T' - T)
      = (‖A‖ + ‖D‖ + 2 * ℓ) * ρ * (T' - T) := by ring
  rw [e] at h1
  exact h1

/-- The entrance value in the form `C (T' - T)` with `C = (|A| + |D| + 2ℓ) ρ`, for `2 ℓ ≤ a`. -/
theorem passU_duration_le (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b) (ha2 : 2 * ℓ ≤ a)
    {T T' : ℝ} (hT : 0 ≤ T) (hTT' : T ≤ T') {s₀ : Y} {u₁ : X} (hs₀ : ‖s₀‖ + ℓ * ρ / b ≤ ρ)
    (hu₁ : ‖u₁‖ + ℓ * ρ / a ≤ ρ) :
    ‖passU A D Nu Ns ρ T' s₀ u₁ - passU A D Nu Ns ρ T s₀ u₁‖
      ≤ (‖A‖ + ‖D‖ + 2 * ℓ) * ρ * (T' - T) := by
  have h1 := passU_duration_bound h hgap hT hTT' hs₀ hu₁
  have hd : 0 ≤ T' - T := sub_nonneg.mpr hTT'
  have hA0 : 0 ≤ ‖A‖ := by positivity
  have hD0 : 0 ≤ ‖D‖ := by positivity
  have h2 : Real.exp (-(a - 2 * ℓ) * T) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr ha2) hT])
  have h3 : 0 ≤ (‖A‖ + ℓ) * ρ * (T' - T) :=
    mul_nonneg (mul_nonneg (add_nonneg hA0 h.hℓ) h.hρ) hd
  have h4 : 0 ≤ (‖D‖ + ℓ) * ρ * (T' - T) :=
    mul_nonneg (mul_nonneg (add_nonneg hD0 h.hℓ) h.hρ) hd
  have h5 : (‖A‖ + ℓ) * ρ * (T' - T) * Real.exp (-(a - 2 * ℓ) * T)
      ≤ (‖A‖ + ℓ) * ρ * (T' - T) * 1 := mul_le_mul_of_nonneg_left h2 h3
  have e : (‖A‖ + ‖D‖ + 2 * ℓ) * ρ * (T' - T)
      = (‖A‖ + ℓ) * ρ * (T' - T) + (‖D‖ + ℓ) * ρ * (T' - T) := by ring
  rw [e]
  linarith

/-- The exit value in the form `2 C (T' - T)` with `C = (|A| + |D| + 2ℓ) ρ`. -/
theorem passS_duration_le (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b) {T T' : ℝ}
    (hT : 0 ≤ T) (hTT' : T ≤ T') {s₀ : Y} {u₁ : X} (hs₀ : ‖s₀‖ + ℓ * ρ / b ≤ ρ)
    (hu₁ : ‖u₁‖ + ℓ * ρ / a ≤ ρ) :
    ‖passS A D Nu Ns ρ T' s₀ u₁ - passS A D Nu Ns ρ T s₀ u₁‖
      ≤ 2 * ((‖A‖ + ‖D‖ + 2 * ℓ) * ρ) * (T' - T) := by
  have h1 := passS_duration_bound h hgap hT hTT' hs₀ hu₁
  have hA0 : 0 ≤ ‖A‖ := by positivity
  have hD0 : 0 ≤ ‖D‖ := by positivity
  have h2 : 0 ≤ (‖A‖ + ‖D‖ + 2 * ℓ) * ρ * (T' - T) :=
    mul_nonneg (mul_nonneg (by linarith [h.hℓ]) h.hρ) (sub_nonneg.mpr hTT')
  have e : 2 * ((‖A‖ + ‖D‖ + 2 * ℓ) * ρ) * (T' - T)
      = (‖A‖ + ‖D‖ + 2 * ℓ) * ρ * (T' - T) + (‖A‖ + ‖D‖ + 2 * ℓ) * ρ * (T' - T) := by ring
  rw [e]
  linarith

/-! ### Joint continuity -/

/-- **The entrance value is continuous in the duration and the data** on the admissible set. -/
theorem continuousOn_passU (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b) :
    ContinuousOn (fun p : ℝ × Y × X => passU A D Nu Ns ρ p.1 p.2.1 p.2.2)
      {p : ℝ × Y × X | 0 ≤ p.1 ∧ ‖p.2.1‖ + ℓ * ρ / b ≤ ρ ∧ ‖p.2.2‖ + ℓ * ρ / a ≤ ρ} := by
  intro p hp
  obtain ⟨hT, hs₀, hu₁⟩ := hp
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (|a - 2 * ℓ| * (p.1 + 1)) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; exact (Real.exp_pos _).le
  have hEb : ∀ τ : ℝ, 0 ≤ τ → τ ≤ p.1 + 1 → Real.exp (-(a - 2 * ℓ) * τ) ≤ E := by
    intro τ h0 h1
    rw [hE]
    apply Real.exp_le_exp.mpr
    have h2 : -(a - 2 * ℓ) ≤ |a - 2 * ℓ| := neg_le_abs _
    have h3 : 0 ≤ |a - 2 * ℓ| := abs_nonneg _
    nlinarith
  have hA0 : 0 ≤ ‖A‖ := by positivity
  have hC : 0 ≤ (‖A‖ + ℓ) * ρ := mul_nonneg (add_nonneg hA0 h.hℓ) h.hρ
  refine continuousWithinAt_of_local_bound (K := 1 + E + (‖A‖ + ℓ) * ρ * E)
    fun q hq hq1 => ?_
  obtain ⟨hT', hs₀', hu₁'⟩ := hq
  have hq1' := abs_le.mp hq1
  show ‖passU A D Nu Ns ρ q.1 q.2.1 q.2.2 - passU A D Nu Ns ρ p.1 p.2.1 p.2.2‖ ≤ _
  have hA := passU_lipschitz h hgap hT' hs₀' hu₁' hs₀ hu₁
  have hB : ‖passU A D Nu Ns ρ q.1 p.2.1 p.2.2 - passU A D Nu Ns ρ p.1 p.2.1 p.2.2‖
      ≤ (‖A‖ + ℓ) * ρ * |q.1 - p.1| * E := by
    rcases le_total p.1 q.1 with hle | hle
    · have h1 := passU_duration_bound h hgap hT hle hs₀ hu₁
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact le_trans h1 (mul_le_mul_of_nonneg_left (hEb p.1 hT (by linarith))
        (mul_nonneg hC (sub_nonneg.mpr hle)))
    · have h1 := passU_duration_bound h hgap hT' hle hs₀ hu₁
      rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      exact le_trans h1 (mul_le_mul_of_nonneg_left (hEb q.1 hT' (by linarith))
        (mul_nonneg hC (sub_nonneg.mpr hle)))
  have hEq : Real.exp (-(a - 2 * ℓ) * q.1) ≤ E := hEb q.1 hT' (by linarith [hq1'.2])
  have hx : 0 ≤ |q.1 - p.1| := abs_nonneg _
  have hy : 0 ≤ ‖q.2.1 - p.2.1‖ := norm_nonneg _
  have hz : 0 ≤ ‖q.2.2 - p.2.2‖ := norm_nonneg _
  have hzE : ‖q.2.2 - p.2.2‖ * Real.exp (-(a - 2 * ℓ) * q.1) ≤ ‖q.2.2 - p.2.2‖ * E :=
    mul_le_mul_of_nonneg_left hEq hz
  have hCE : 0 ≤ (‖A‖ + ℓ) * ρ * E := mul_nonneg hC hE0
  calc ‖passU A D Nu Ns ρ q.1 q.2.1 q.2.2 - passU A D Nu Ns ρ p.1 p.2.1 p.2.2‖
      = ‖(passU A D Nu Ns ρ q.1 q.2.1 q.2.2 - passU A D Nu Ns ρ q.1 p.2.1 p.2.2)
          + (passU A D Nu Ns ρ q.1 p.2.1 p.2.2 - passU A D Nu Ns ρ p.1 p.2.1 p.2.2)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ ‖passU A D Nu Ns ρ q.1 q.2.1 q.2.2 - passU A D Nu Ns ρ q.1 p.2.1 p.2.2‖
          + ‖passU A D Nu Ns ρ q.1 p.2.1 p.2.2 - passU A D Nu Ns ρ p.1 p.2.1 p.2.2‖ :=
        norm_add_le _ _
    _ ≤ (‖q.2.1 - p.2.1‖ + ‖q.2.2 - p.2.2‖ * E) + (‖A‖ + ℓ) * ρ * |q.1 - p.1| * E := by
        linarith
    _ ≤ (1 + E + (‖A‖ + ℓ) * ρ * E) * (|q.1 - p.1| + ‖q.2.1 - p.2.1‖ + ‖q.2.2 - p.2.2‖) := by
        nlinarith [mul_nonneg hE0 hx, mul_nonneg hE0 hy, mul_nonneg hCE hy, mul_nonneg hCE hz]

/-- **The exit value is continuous in the duration and the data** on the admissible set. -/
theorem continuousOn_passS (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b) :
    ContinuousOn (fun p : ℝ × Y × X => passS A D Nu Ns ρ p.1 p.2.1 p.2.2)
      {p : ℝ × Y × X | 0 ≤ p.1 ∧ ‖p.2.1‖ + ℓ * ρ / b ≤ ρ ∧ ‖p.2.2‖ + ℓ * ρ / a ≤ ρ} := by
  intro p hp
  obtain ⟨hT, hs₀, hu₁⟩ := hp
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (|b - 2 * ℓ| * (p.1 + 1)) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; exact (Real.exp_pos _).le
  have hEb : ∀ τ : ℝ, 0 ≤ τ → τ ≤ p.1 + 1 → Real.exp (-(b - 2 * ℓ) * τ) ≤ E := by
    intro τ h0 h1
    rw [hE]
    apply Real.exp_le_exp.mpr
    have h2 : -(b - 2 * ℓ) ≤ |b - 2 * ℓ| := neg_le_abs _
    have h3 : 0 ≤ |b - 2 * ℓ| := abs_nonneg _
    nlinarith
  have hA0 : 0 ≤ ‖A‖ := by positivity
  have hD0 : 0 ≤ ‖D‖ := by positivity
  have hC : 0 ≤ (‖A‖ + ‖D‖ + 2 * ℓ) * ρ := mul_nonneg (by linarith [h.hℓ]) h.hρ
  refine continuousWithinAt_of_local_bound (K := 1 + E + (‖A‖ + ‖D‖ + 2 * ℓ) * ρ)
    fun q hq hq1 => ?_
  obtain ⟨hT', hs₀', hu₁'⟩ := hq
  have hq1' := abs_le.mp hq1
  show ‖passS A D Nu Ns ρ q.1 q.2.1 q.2.2 - passS A D Nu Ns ρ p.1 p.2.1 p.2.2‖ ≤ _
  have hA := passS_lipschitz h hgap hT' hs₀' hu₁' hs₀ hu₁
  have hB : ‖passS A D Nu Ns ρ q.1 p.2.1 p.2.2 - passS A D Nu Ns ρ p.1 p.2.1 p.2.2‖
      ≤ (‖A‖ + ‖D‖ + 2 * ℓ) * ρ * |q.1 - p.1| := by
    rcases le_total p.1 q.1 with hle | hle
    · have h1 := passS_duration_bound h hgap hT hle hs₀ hu₁
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h1
    · have h1 := passS_duration_bound h hgap hT' hle hs₀ hu₁
      rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      exact h1
  have hEq : Real.exp (-(b - 2 * ℓ) * q.1) ≤ E := hEb q.1 hT' (by linarith [hq1'.2])
  have hx : 0 ≤ |q.1 - p.1| := abs_nonneg _
  have hy : 0 ≤ ‖q.2.1 - p.2.1‖ := norm_nonneg _
  have hz : 0 ≤ ‖q.2.2 - p.2.2‖ := norm_nonneg _
  have hyE : ‖q.2.1 - p.2.1‖ * Real.exp (-(b - 2 * ℓ) * q.1) ≤ ‖q.2.1 - p.2.1‖ * E :=
    mul_le_mul_of_nonneg_left hEq hy
  calc ‖passS A D Nu Ns ρ q.1 q.2.1 q.2.2 - passS A D Nu Ns ρ p.1 p.2.1 p.2.2‖
      = ‖(passS A D Nu Ns ρ q.1 q.2.1 q.2.2 - passS A D Nu Ns ρ q.1 p.2.1 p.2.2)
          + (passS A D Nu Ns ρ q.1 p.2.1 p.2.2 - passS A D Nu Ns ρ p.1 p.2.1 p.2.2)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ ‖passS A D Nu Ns ρ q.1 q.2.1 q.2.2 - passS A D Nu Ns ρ q.1 p.2.1 p.2.2‖
          + ‖passS A D Nu Ns ρ q.1 p.2.1 p.2.2 - passS A D Nu Ns ρ p.1 p.2.1 p.2.2‖ :=
        norm_add_le _ _
    _ ≤ (‖q.2.1 - p.2.1‖ * E + ‖q.2.2 - p.2.2‖) + (‖A‖ + ‖D‖ + 2 * ℓ) * ρ * |q.1 - p.1| := by
        linarith
    _ ≤ (1 + E + (‖A‖ + ‖D‖ + 2 * ℓ) * ρ)
          * (|q.1 - p.1| + ‖q.2.1 - p.2.1‖ + ‖q.2.2 - p.2.2‖) := by
        nlinarith [mul_nonneg hE0 hx, mul_nonneg hE0 hz, mul_nonneg hC hy, mul_nonneg hC hz]

end PassageBVP

end CollinearScattering
