import CollinearScattering.VariationCones

/-!
# Passage near a hyperbolic rest point: the boundary value problem with estimates

Setting of `Perron.lean`: `u' = A u + Nu (u, s)`, `s' = D s + Ns (u, s)` with `⟪x, A x⟫ ≥ a |x|²`,
`⟪y, D y⟫ ≤ -b |y|²` and `Nu`, `Ns` Lipschitz with constant `ℓ < min a b` on the closed ball of
radius `ρ` (`Perron.Hyp`). An orbit that passes near the rest point enters close to the stable
manifold and leaves close to the unstable manifold; it is not on either, so the manifold
theorems say nothing about it. What controls it is the boundary value problem (Shilnikov):
prescribe the stable coordinate at the entrance and the unstable coordinate at the exit.

* `exists_passage`: for every passage time `T ≥ 0`, every `s₀` with `|s₀| + ℓ ρ / b ≤ ρ` and every
  `u₁` with `|u₁| + ℓ ρ / a ≤ ρ` there is an orbit in the ball on `[0, T]` with `s 0 = s₀` and
  `u T = u₁`.
* `passage_diff_bound` (for `4 ℓ ≤ a + b`): two orbits in the ball on `[0, T]` satisfy

    `max |Δu(t)| |Δs(t)| ≤ |Δs(0)| exp(-(b - 2ℓ) t) + |Δu(T)| exp(-(a - 2ℓ)(T - t))`.

  Consequences: the orbit of the boundary value problem is unique (`passage_unique`), it depends
  on the data in a Lipschitz way with the same weights, and (`passage_bound`) its distance to the
  rest point is at most `|s₀| exp(-(b - 2ℓ) t) + |u₁| exp(-(a - 2ℓ)(T - t))`: small in the middle
  of a long passage, uniformly in `T`.
* `abs_integral_along_passage_le`: the integral over the passage of any function bounded by
  `K |z|` is at most `K |s₀| / (b - 2ℓ) + K |u₁| / (a - 2ℓ)`, whatever the passage time. For the
  three-body problem this is the bound for the angle turned during a passage (`Im β₁` vanishes at
  the rest points) and for the deviation of `log r` from its linear growth (`r' = v r`).

The existence proof is the contraction of `Perron.lean` on a finite interval; both components
are written with the same variation of constants operator `Uop` (shifted in time for `u`,
reversed in time for `s`). The estimates use the single-curve cone lemmas of `ConeCurves.lean`.
-/

namespace CollinearScattering

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Cone

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {u : ℝ → X} {s : ℝ → Y} {du : ℝ → X} {ds : ℝ → Y} {a b e₁ e₂ L : ℝ}

/-- Inside the cone `|u| ≤ L |s|` on an interval, `|s|` decays at least at the rate
`b - e₂ L`. -/
theorem CurveCone.s_decay_Icc {p q : ℝ} (h : CurveCone u s du ds (Icc p q) a b e₁ e₂)
    (he₂ : 0 ≤ e₂) (hcone : ∀ t ∈ Icc p q, ‖u t‖ ≤ L * ‖s t‖) (hpq : p ≤ q) :
    ‖s q‖ * Real.exp ((b - e₂ * L) * (q - p)) ≤ ‖s p‖ := by
  have hr : CurveCone (fun t => s (-t)) (fun t => u (-t)) (fun t => -ds (-t))
      (fun t => -du (-t)) (Icc (-q) (-p)) b a e₂ e₁ :=
    h.reverse.mono (fun t ht => by
      simp only [mem_Icc] at ht
      simp only [mem_setOf_eq, mem_Icc]
      constructor <;> linarith [ht.1, ht.2])
  have h1 := hr.u_growth (L := L) (convex_Icc (-q) (-p)) he₂
    (fun t ht => hcone (-t) (by
      simp only [mem_Icc] at ht ⊢
      constructor <;> linarith [ht.1, ht.2]))
    (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith : -q ≤ -p)
  have e : -p - -q = q - p := by ring
  simp only [neg_neg] at h1
  rw [e] at h1
  exact h1

lemma le_mul_exp_neg_of_mul_exp_le {x y c : ℝ} (h : x * Real.exp c ≤ y) :
    x ≤ y * Real.exp (-c) := by
  have e : Real.exp c * Real.exp (-c) = 1 := by
    rw [← Real.exp_add]
    simp
  calc x = x * Real.exp c * Real.exp (-c) := by rw [mul_assoc, e, mul_one]
    _ ≤ y * Real.exp (-c) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- **The two-cone bound.** A curve on `[0, T]` with the cone inequalities is controlled by its
stable part at time `0` and its unstable part at time `T`. -/
theorem CurveCone.two_cone_bound {T : ℝ} (h : CurveCone u s du ds (Icc 0 T) a b e₁ e₂)
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (hab : 0 ≤ a + b) (hK : e₂ + e₁ ≤ a + b) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    max ‖u t‖ ‖s t‖ ≤ ‖s 0‖ * Real.exp (-(b - e₂) * t)
      + ‖u T‖ * Real.exp (-(a - e₁) * (T - t)) := by
  have hK' : e₂ + (1 : ℝ) ^ 2 * e₁ ≤ (a + b) * 1 := by
    rw [one_pow, one_mul, mul_one]; exact hK
  have hA0 : 0 ≤ ‖s 0‖ * Real.exp (-(b - e₂) * t) :=
    mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hB0 : 0 ≤ ‖u T‖ * Real.exp (-(a - e₁) * (T - t)) :=
    mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  by_cases hex : ∃ t₀ ∈ Icc 0 t, ‖s t₀‖ ≤ ‖u t₀‖
  · -- from `t₀` on the curve is in the unstable cone, where `|u|` grows up to time `T`
    obtain ⟨t₀, ht₀, hc₀⟩ := hex
    have ht₀I : t₀ ∈ Icc 0 T := ⟨ht₀.1, le_trans ht₀.2 ht.2⟩
    have hcone : ∀ τ ∈ Icc t₀ T, ‖s τ‖ ≤ 1 * ‖u τ‖ := fun τ hτ =>
      h.cone_forward (convex_Icc 0 T) one_pos hab hK' ht₀I ⟨le_trans ht₀.1 hτ.1, hτ.2⟩ hτ.1
        (by rw [one_mul]; exact hc₀)
    have hg := (h.mono (Icc_subset_Icc_left ht₀.1)).u_growth (L := 1) (convex_Icc t₀ T) he₁
      hcone ⟨ht₀.2, ht.2⟩ (right_mem_Icc.mpr (le_trans ht₀.2 ht.2)) ht.2
    have hu := le_mul_exp_neg_of_mul_exp_le hg
    have e : -((a - e₁ * 1) * (T - t)) = -(a - e₁) * (T - t) := by ring
    rw [e] at hu
    have hs := hcone t ⟨ht₀.2, ht.2⟩
    rw [one_mul] at hs
    exact max_le (by linarith) (by linarith)
  · -- up to `t` the curve is in the stable cone, where `|s|` decays from time `0`
    push_neg at hex
    have hcone : ∀ τ ∈ Icc 0 t, ‖u τ‖ ≤ 1 * ‖s τ‖ := fun τ hτ => by
      rw [one_mul]; exact (hex τ hτ).le
    have hg := (h.mono (Icc_subset_Icc_right ht.2)).s_decay_Icc (L := 1) he₂ hcone ht.1
    have hs := le_mul_exp_neg_of_mul_exp_le hg
    have e : -((b - e₂ * 1) * (t - 0)) = -(b - e₂) * t := by ring
    rw [e] at hs
    have hu := (hex t (right_mem_Icc.mpr ht.1)).le
    exact max_le (by linarith) (by linarith)

end Cone

namespace PassageBVP

open Perron
open scoped BoundedContinuousFunction NNReal

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {A : X →L[ℝ] X} {D : Y →L[ℝ] Y} {Nu : X × Y → X} {Ns : X × Y → Y} {a b ℓ ρ : ℝ}

/-! ### The operator -/

/-- Clamping of the time to `[0, T]`. -/
def clamp (T t : ℝ) : ℝ := max 0 (min t T)

lemma continuous_clamp (T : ℝ) : Continuous (clamp T) :=
  continuous_const.max (continuous_id.min continuous_const)

lemma clamp_of_mem {T t : ℝ} (ht : t ∈ Icc 0 T) : clamp T t = t := by
  unfold clamp
  rw [min_eq_left ht.2, max_eq_right ht.1]

lemma clamp_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clamp T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

/-- The forcing terms of a curve, with the time clamped to `[0, T]`. -/
def fU (Nu : X × Y → X) (T : ℝ) (z : ℝ →ᵇ X × Y) (σ : ℝ) : X := Nu (z (clamp T σ))
def fS (Ns : X × Y → Y) (T : ℝ) (z : ℝ →ᵇ X × Y) (σ : ℝ) : Y := Ns (z (clamp T σ))

lemma continuous_fU (h : Hyp A D Nu Ns a b ℓ ρ) (T : ℝ) {z : ℝ →ᵇ X × Y}
    (hz : z ∈ Curves X Y ρ) : Continuous (fU Nu T z) :=
  h.continuousOn_Nu.comp_continuous (z.continuous.comp (continuous_clamp T)) fun τ => hz _

lemma continuous_fS (h : Hyp A D Nu Ns a b ℓ ρ) (T : ℝ) {z : ℝ →ᵇ X × Y}
    (hz : z ∈ Curves X Y ρ) : Continuous (fS Ns T z) :=
  h.continuousOn_Ns.comp_continuous (z.continuous.comp (continuous_clamp T)) fun τ => hz _

/-- The unstable component: the solution of `u' = A u + fU`, `u T = u₁`. -/
noncomputable def Ucomp (A : X →L[ℝ] X) (Nu : X × Y → X) (T : ℝ) (u₁ : X) (z : ℝ →ᵇ X × Y)
    (t : ℝ) : X :=
  Uop A u₁ (fun θ => fU Nu T z (θ + T)) (t - T)

/-- The stable component: the solution of `s' = D s + fS`, `s 0 = s₀`. -/
noncomputable def Scomp (D : Y →L[ℝ] Y) (Ns : X × Y → Y) (T : ℝ) (s₀ : Y) (z : ℝ →ᵇ X × Y)
    (t : ℝ) : Y :=
  Uop (-D) s₀ (fun θ => -fS Ns T z (-θ)) (-t)

lemma continuous_fU_shift (h : Hyp A D Nu Ns a b ℓ ρ) (T : ℝ) {z : ℝ →ᵇ X × Y}
    (hz : z ∈ Curves X Y ρ) : Continuous fun θ => fU Nu T z (θ + T) :=
  (continuous_fU h T hz).comp (continuous_id.add continuous_const)

lemma continuous_fS_rev (h : Hyp A D Nu Ns a b ℓ ρ) (T : ℝ) {z : ℝ →ᵇ X × Y}
    (hz : z ∈ Curves X Y ρ) : Continuous fun θ => -fS Ns T z (-θ) :=
  ((continuous_fS h T hz).comp continuous_neg).neg

lemma hasDerivAt_Ucomp (h : Hyp A D Nu Ns a b ℓ ρ) (T : ℝ) (u₁ : X) {z : ℝ →ᵇ X × Y}
    (hz : z ∈ Curves X Y ρ) (t : ℝ) :
    HasDerivAt (Ucomp A Nu T u₁ z) (A (Ucomp A Nu T u₁ z t) + fU Nu T z t) t := by
  have h1 := hasDerivAt_Uop A u₁ (continuous_fU_shift h T hz) (t - T)
  have h2 := h1.comp_sub_const t T
  simp only [sub_add_cancel] at h2
  exact h2

lemma hasDerivAt_Scomp (h : Hyp A D Nu Ns a b ℓ ρ) (T : ℝ) (s₀ : Y) {z : ℝ →ᵇ X × Y}
    (hz : z ∈ Curves X Y ρ) (t : ℝ) :
    HasDerivAt (Scomp D Ns T s₀ z) (D (Scomp D Ns T s₀ z t) + fS Ns T z t) t := by
  have h1 := hasDerivAt_Uop (-D) s₀ (continuous_fS_rev h T hz) (-t)
  have h2 := Cone.hasDerivAt_comp_neg h1
  convert h2 using 1
  all_goals try rfl
  simp only [Scomp, ContinuousLinearMap.neg_apply, neg_add, neg_neg]

lemma neg_D_coercive (h : Hyp A D Nu Ns a b ℓ ρ) : ∀ y, b * ‖y‖ ^ 2 ≤ ⟪y, (-D) y⟫ := by
  intro y
  have := h.hD y
  simp only [ContinuousLinearMap.neg_apply, inner_neg_right]
  linarith

lemma norm_Ucomp_le (h : Hyp A D Nu Ns a b ℓ ρ) {T : ℝ} {u₁ : X} {z : ℝ →ᵇ X × Y}
    (hz : z ∈ Curves X Y ρ) {t : ℝ} (ht : t ≤ T) :
    ‖Ucomp A Nu T u₁ z t‖ ≤ ‖u₁‖ + ℓ * ρ / a := by
  have ht' : t - T ≤ 0 := by linarith
  have h1 := norm_E_le_of_nonpos h.hA ht' u₁
  have h2 : Real.exp (a * (t - T)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos h.ha.le ht')
  have h3 := norm_duhamel_unstable_le h.ha h.hA (continuous_fU_shift h T hz) ht'
    (fun _ _ => h.norm_Nu_le (hz _))
  have h4 : Real.exp (a * (t - T)) * ‖u₁‖ ≤ ‖u₁‖ := by
    have := mul_le_mul_of_nonneg_right h2 (norm_nonneg u₁)
    linarith
  unfold Ucomp Uop
  rw [map_sub]
  refine le_trans (norm_sub_le _ _) ?_
  linarith

lemma norm_Scomp_le (h : Hyp A D Nu Ns a b ℓ ρ) {T : ℝ} {s₀ : Y} {z : ℝ →ᵇ X × Y}
    (hz : z ∈ Curves X Y ρ) {t : ℝ} (ht : 0 ≤ t) :
    ‖Scomp D Ns T s₀ z t‖ ≤ ‖s₀‖ + ℓ * ρ / b := by
  have ht' : -t ≤ 0 := by linarith
  have h1 := norm_E_le_of_nonpos (neg_D_coercive h) ht' s₀
  have h2 : Real.exp (b * -t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos h.hb.le ht')
  have h3 := norm_duhamel_unstable_le h.hb (neg_D_coercive h) (continuous_fS_rev h T hz) ht'
    (fun τ _ => by
      show ‖-fS Ns T z (-τ)‖ ≤ ℓ * ρ
      rw [norm_neg]
      exact h.norm_Ns_le (hz _))
  have h4 : Real.exp (b * -t) * ‖s₀‖ ≤ ‖s₀‖ := by
    have := mul_le_mul_of_nonneg_right h2 (norm_nonneg s₀)
    linarith
  unfold Scomp Uop
  rw [map_sub]
  refine le_trans (norm_sub_le _ _) ?_
  linarith

/-- The operator of the boundary value problem. -/
noncomputable def Pfun (A : X →L[ℝ] X) (D : Y →L[ℝ] Y) (Nu : X × Y → X) (Ns : X × Y → Y)
    (T : ℝ) (s₀ : Y) (u₁ : X) (z : ℝ →ᵇ X × Y) (t : ℝ) : X × Y :=
  (Ucomp A Nu T u₁ z (clamp T t), Scomp D Ns T s₀ z (clamp T t))

lemma continuous_Pfun (h : Hyp A D Nu Ns a b ℓ ρ) (T : ℝ) (s₀ : Y) (u₁ : X)
    {z : ℝ →ᵇ X × Y} (hz : z ∈ Curves X Y ρ) : Continuous (Pfun A D Nu Ns T s₀ u₁ z) := by
  have hU : Continuous (Ucomp A Nu T u₁ z) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_Ucomp h T u₁ hz t).continuousAt
  have hS : Continuous (Scomp D Ns T s₀ z) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_Scomp h T s₀ hz t).continuousAt
  exact (hU.comp (continuous_clamp T)).prodMk (hS.comp (continuous_clamp T))

lemma Pfun_mem (h : Hyp A D Nu Ns a b ℓ ρ) {T : ℝ} (hT : 0 ≤ T) {s₀ : Y} {u₁ : X}
    (hs₀ : ‖s₀‖ + ℓ * ρ / b ≤ ρ) (hu₁ : ‖u₁‖ + ℓ * ρ / a ≤ ρ) {z : ℝ →ᵇ X × Y}
    (hz : z ∈ Curves X Y ρ) (t : ℝ) :
    Pfun A D Nu Ns T s₀ u₁ z t ∈ Metric.closedBall (0 : X × Y) ρ := by
  have hc := clamp_mem hT t
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le (le_trans (norm_Ucomp_le h hz hc.2) hu₁) (le_trans (norm_Scomp_le h hz hc.1) hs₀)

lemma dist_Pfun_le (h : Hyp A D Nu Ns a b ℓ ρ) {T : ℝ} (hT : 0 ≤ T) (s₀ : Y) (u₁ : X)
    {z w : ℝ →ᵇ X × Y} (hz : z ∈ Curves X Y ρ) (hw : w ∈ Curves X Y ρ) (t : ℝ) :
    dist (Pfun A D Nu Ns T s₀ u₁ z t) (Pfun A D Nu Ns T s₀ u₁ w t) ≤ ℓ / min a b * dist z w := by
  have hd : ∀ τ, ‖z τ - w τ‖ ≤ dist z w := fun τ => by
    rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist τ
  have hfu : ∀ τ, ‖fU Nu T z τ - fU Nu T w τ‖ ≤ ℓ * dist z w := fun τ =>
    le_trans (h.hNu _ (hz _) _ (hw _)) (mul_le_mul_of_nonneg_left (hd _) h.hℓ)
  have hfs : ∀ τ, ‖fS Ns T z τ - fS Ns T w τ‖ ≤ ℓ * dist z w := fun τ =>
    le_trans (h.hNs _ (hz _) _ (hw _)) (mul_le_mul_of_nonneg_left (hd _) h.hℓ)
  have hc := clamp_mem hT t
  have hmin : 0 < min a b := lt_min h.ha h.hb
  have hK : ∀ c : ℝ, min a b ≤ c → ℓ * dist z w / c ≤ ℓ / min a b * dist z w := by
    intro c hc
    have hc0 : 0 < c := lt_of_lt_of_le hmin hc
    have hx : 0 ≤ ℓ * dist z w := mul_nonneg h.hℓ dist_nonneg
    rw [div_le_iff₀ hc0]
    have e : ℓ / min a b * dist z w * c = ℓ * dist z w * (c / min a b) := by
      field_simp
    rw [e]
    have h1 : 1 ≤ c / min a b := by rw [le_div_iff₀ hmin]; linarith
    nlinarith
  rw [dist_eq_norm, Prod.norm_def]
  refine max_le ?_ ?_
  · show ‖Ucomp A Nu T u₁ z (clamp T t) - Ucomp A Nu T u₁ w (clamp T t)‖ ≤ _
    unfold Ucomp
    rw [Uop_sub A u₁ (continuous_fU_shift h T hz) (continuous_fU_shift h T hw), norm_neg]
    have h2 := norm_duhamel_unstable_le h.ha h.hA
      ((continuous_fU_shift h T hz).sub (continuous_fU_shift h T hw))
      (by linarith [hc.2] : clamp T t - T ≤ 0) (fun τ _ => hfu (τ + T))
    exact le_trans h2 (hK a (min_le_left a b))
  · show ‖Scomp D Ns T s₀ z (clamp T t) - Scomp D Ns T s₀ w (clamp T t)‖ ≤ _
    unfold Scomp
    rw [Uop_sub (-D) s₀ (continuous_fS_rev h T hz) (continuous_fS_rev h T hw), norm_neg]
    have h2 := norm_duhamel_unstable_le h.hb (neg_D_coercive h)
      ((continuous_fS_rev h T hz).sub (continuous_fS_rev h T hw))
      (by linarith [hc.1] : -clamp T t ≤ 0) (fun τ _ => by
        show ‖-fS Ns T z (-τ) - -fS Ns T w (-τ)‖ ≤ ℓ * dist z w
        rw [neg_sub_neg, norm_sub_rev]
        exact hfs (-τ))
    exact le_trans h2 (hK b (min_le_right a b))

/-- The operator on the curves with values in the ball. -/
noncomputable def Pmap (h : Hyp A D Nu Ns a b ℓ ρ) {T : ℝ} (hT : 0 ≤ T) {s₀ : Y} {u₁ : X}
    (hs₀ : ‖s₀‖ + ℓ * ρ / b ≤ ρ) (hu₁ : ‖u₁‖ + ℓ * ρ / a ≤ ρ) :
    Curves X Y ρ → Curves X Y ρ := fun z =>
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (Pfun A D Nu Ns T s₀ u₁ z.1)
      (continuous_Pfun h T s₀ u₁ z.2) ρ
      (fun t => mem_closedBall_zero_iff.mp (Pfun_mem h hT hs₀ hu₁ z.2 t)),
    fun t => Pfun_mem h hT hs₀ hu₁ z.2 t⟩

/-- **Existence for the boundary value problem at a hyperbolic rest point.** -/
theorem exists_passage (h : Hyp A D Nu Ns a b ℓ ρ) {T : ℝ} (hT : 0 ≤ T) {s₀ : Y} {u₁ : X}
    (hs₀ : ‖s₀‖ + ℓ * ρ / b ≤ ρ) (hu₁ : ‖u₁‖ + ℓ * ρ / a ≤ ρ) :
    ∃ (u : ℝ → X) (s : ℝ → Y),
      (∀ t ∈ Icc 0 T, HasDerivAt u (A (u t) + Nu (u t, s t)) t) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt s (D (s t) + Ns (u t, s t)) t) ∧
      (∀ t ∈ Icc 0 T, (u t, s t) ∈ Metric.closedBall (0 : X × Y) ρ) ∧ s 0 = s₀ ∧ u T = u₁ := by
  haveI : CompleteSpace (Curves X Y ρ) := isClosed_curves.completeSpace_coe
  haveI : Nonempty (Curves X Y ρ) := ⟨⟨0, fun t => by simpa using h.zero_mem⟩⟩
  have hmin : 0 < min a b := lt_min h.ha h.hb
  have hK0 : 0 ≤ ℓ / min a b := div_nonneg h.hℓ hmin.le
  have hc : ContractingWith ⟨ℓ / min a b, hK0⟩ (Pmap h hT hs₀ hu₁) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
    · show (⟨ℓ / min a b, hK0⟩ : NNReal) < 1
      apply NNReal.coe_lt_coe.mp
      show ℓ / min a b < ((1 : NNReal) : ℝ)
      rw [NNReal.coe_one, div_lt_one hmin]
      exact lt_min h.hℓa h.hℓb
    · change dist (Pmap h hT hs₀ hu₁ z).1 (Pmap h hT hs₀ hu₁ w).1 ≤ (ℓ / min a b) * dist z.1 w.1
      rw [BoundedContinuousFunction.dist_le (mul_nonneg hK0 dist_nonneg)]
      intro t
      exact dist_Pfun_le h hT s₀ u₁ z.2 w.2 t
  obtain ⟨z, hz⟩ : ∃ z, Pmap h hT hs₀ hu₁ z = z := ⟨_, hc.fixedPoint_isFixedPt⟩
  have hzt : ∀ t, (z : ℝ →ᵇ X × Y) t = Pfun A D Nu Ns T s₀ u₁ z.1 t := by
    intro t
    have e : ((Pmap h hT hs₀ hu₁ z : Curves X Y ρ) : ℝ →ᵇ X × Y) t
        = Pfun A D Nu Ns T s₀ u₁ z.1 t := rfl
    rw [← e, hz]
  have key : ∀ t ∈ Icc 0 T, (z : ℝ →ᵇ X × Y) t
      = (Ucomp A Nu T u₁ z.1 t, Scomp D Ns T s₀ z.1 t) := by
    intro t ht
    rw [hzt t]
    simp only [Pfun, clamp_of_mem ht]
  refine ⟨Ucomp A Nu T u₁ z.1, Scomp D Ns T s₀ z.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have h1 := hasDerivAt_Ucomp h T u₁ z.2 t
    have e : fU Nu T z.1 t = Nu (Ucomp A Nu T u₁ z.1 t, Scomp D Ns T s₀ z.1 t) := by
      show Nu ((z : ℝ →ᵇ X × Y) (clamp T t)) = _
      rw [clamp_of_mem ht, key t ht]
    rw [e] at h1
    exact h1
  · intro t ht
    have h1 := hasDerivAt_Scomp h T s₀ z.2 t
    have e : fS Ns T z.1 t = Ns (Ucomp A Nu T u₁ z.1 t, Scomp D Ns T s₀ z.1 t) := by
      show Ns ((z : ℝ →ᵇ X × Y) (clamp T t)) = _
      rw [clamp_of_mem ht, key t ht]
    rw [e] at h1
    exact h1
  · intro t ht
    rw [← key t ht]
    exact z.2 t
  · show Uop (-D) s₀ _ (-0) = s₀
    rw [neg_zero]
    exact Uop_zero _ _ _
  · show Uop A u₁ _ (T - T) = u₁
    rw [sub_self]
    exact Uop_zero _ _ _

/-! ### Estimates -/

/-- The difference of two orbits in the ball satisfies the cone inequalities. -/
lemma curveCone_sub (h : Hyp A D Nu Ns a b ℓ ρ) {I : Set ℝ} {u₁ u₂ : ℝ → X} {s₁ s₂ : ℝ → Y}
    (hu₁ : ∀ t ∈ I, HasDerivAt u₁ (A (u₁ t) + Nu (u₁ t, s₁ t)) t)
    (hs₁ : ∀ t ∈ I, HasDerivAt s₁ (D (s₁ t) + Ns (u₁ t, s₁ t)) t)
    (hm₁ : ∀ t ∈ I, (u₁ t, s₁ t) ∈ Metric.closedBall (0 : X × Y) ρ)
    (hu₂ : ∀ t ∈ I, HasDerivAt u₂ (A (u₂ t) + Nu (u₂ t, s₂ t)) t)
    (hs₂ : ∀ t ∈ I, HasDerivAt s₂ (D (s₂ t) + Ns (u₂ t, s₂ t)) t)
    (hm₂ : ∀ t ∈ I, (u₂ t, s₂ t) ∈ Metric.closedBall (0 : X × Y) ρ) :
    Cone.CurveCone (fun t => u₁ t - u₂ t) (fun t => s₁ t - s₂ t)
      (fun t => (A (u₁ t) + Nu (u₁ t, s₁ t)) - (A (u₂ t) + Nu (u₂ t, s₂ t)))
      (fun t => (D (s₁ t) + Ns (u₁ t, s₁ t)) - (D (s₂ t) + Ns (u₂ t, s₂ t))) I
      (a - ℓ) (b - ℓ) ℓ ℓ := by
  have hc := h.coneField
  exact ⟨fun t ht => (hu₁ t ht).sub (hu₂ t ht), fun t ht => (hs₁ t ht).sub (hs₂ t ht),
    fun t ht => hc.hu _ (hm₁ t ht) _ (hm₂ t ht), fun t ht => hc.hs _ (hm₁ t ht) _ (hm₂ t ht)⟩

/-- **Two orbits in the ball on `[0, T]`** differ by at most the difference of their stable parts
at the entrance and of their unstable parts at the exit, with exponential weights. -/
theorem passage_diff_bound (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b) {T : ℝ}
    {u₁ u₂ : ℝ → X} {s₁ s₂ : ℝ → Y}
    (hu₁ : ∀ t ∈ Icc 0 T, HasDerivAt u₁ (A (u₁ t) + Nu (u₁ t, s₁ t)) t)
    (hs₁ : ∀ t ∈ Icc 0 T, HasDerivAt s₁ (D (s₁ t) + Ns (u₁ t, s₁ t)) t)
    (hm₁ : ∀ t ∈ Icc 0 T, (u₁ t, s₁ t) ∈ Metric.closedBall (0 : X × Y) ρ)
    (hu₂ : ∀ t ∈ Icc 0 T, HasDerivAt u₂ (A (u₂ t) + Nu (u₂ t, s₂ t)) t)
    (hs₂ : ∀ t ∈ Icc 0 T, HasDerivAt s₂ (D (s₂ t) + Ns (u₂ t, s₂ t)) t)
    (hm₂ : ∀ t ∈ Icc 0 T, (u₂ t, s₂ t) ∈ Metric.closedBall (0 : X × Y) ρ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    max ‖u₁ t - u₂ t‖ ‖s₁ t - s₂ t‖ ≤ ‖s₁ 0 - s₂ 0‖ * Real.exp (-(b - 2 * ℓ) * t)
      + ‖u₁ T - u₂ T‖ * Real.exp (-(a - 2 * ℓ) * (T - t)) := by
  have hcc := curveCone_sub h hu₁ hs₁ hm₁ hu₂ hs₂ hm₂
  have h1 := hcc.two_cone_bound h.hℓ h.hℓ (by linarith [h.hℓa, h.hℓb]) (by linarith) ht
  have e1 : -(b - ℓ - ℓ) * t = -(b - 2 * ℓ) * t := by ring
  have e2 : -(a - ℓ - ℓ) * (T - t) = -(a - 2 * ℓ) * (T - t) := by ring
  rw [e1, e2] at h1
  exact h1

/-- **Uniqueness for the boundary value problem.** -/
theorem passage_unique (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b) {T : ℝ}
    {u₁ u₂ : ℝ → X} {s₁ s₂ : ℝ → Y}
    (hu₁ : ∀ t ∈ Icc 0 T, HasDerivAt u₁ (A (u₁ t) + Nu (u₁ t, s₁ t)) t)
    (hs₁ : ∀ t ∈ Icc 0 T, HasDerivAt s₁ (D (s₁ t) + Ns (u₁ t, s₁ t)) t)
    (hm₁ : ∀ t ∈ Icc 0 T, (u₁ t, s₁ t) ∈ Metric.closedBall (0 : X × Y) ρ)
    (hu₂ : ∀ t ∈ Icc 0 T, HasDerivAt u₂ (A (u₂ t) + Nu (u₂ t, s₂ t)) t)
    (hs₂ : ∀ t ∈ Icc 0 T, HasDerivAt s₂ (D (s₂ t) + Ns (u₂ t, s₂ t)) t)
    (hm₂ : ∀ t ∈ Icc 0 T, (u₂ t, s₂ t) ∈ Metric.closedBall (0 : X × Y) ρ)
    (h0 : s₁ 0 = s₂ 0) (hT' : u₁ T = u₂ T) :
    ∀ t ∈ Icc 0 T, u₁ t = u₂ t ∧ s₁ t = s₂ t := by
  intro t ht
  have h1 := passage_diff_bound h hgap hu₁ hs₁ hm₁ hu₂ hs₂ hm₂ ht
  simp only [h0, hT', sub_self, norm_zero, zero_mul, add_zero] at h1
  have h2 : ‖u₁ t - u₂ t‖ ≤ 0 := le_trans (le_max_left _ _) h1
  have h3 : ‖s₁ t - s₂ t‖ ≤ 0 := le_trans (le_max_right _ _) h1
  exact ⟨sub_eq_zero.mp (norm_le_zero_iff.mp h2), sub_eq_zero.mp (norm_le_zero_iff.mp h3)⟩

/-- **The distance to the rest point during a passage.** -/
theorem passage_bound (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b) {T : ℝ}
    {u : ℝ → X} {s : ℝ → Y}
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (A (u t) + Nu (u t, s t)) t)
    (hs : ∀ t ∈ Icc 0 T, HasDerivAt s (D (s t) + Ns (u t, s t)) t)
    (hm : ∀ t ∈ Icc 0 T, (u t, s t) ∈ Metric.closedBall (0 : X × Y) ρ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖(u t, s t)‖ ≤ ‖s 0‖ * Real.exp (-(b - 2 * ℓ) * t)
      + ‖u T‖ * Real.exp (-(a - 2 * ℓ) * (T - t)) := by
  have hNu0 : Nu ((0 : X), (0 : Y)) = 0 := h.hNu0
  have hNs0 : Ns ((0 : X), (0 : Y)) = 0 := h.hNs0
  have h0u : ∀ τ ∈ Icc (0 : ℝ) T, HasDerivAt (fun _ : ℝ => (0 : X))
      (A ((fun _ : ℝ => (0 : X)) τ)
        + Nu ((fun _ : ℝ => (0 : X)) τ, (fun _ : ℝ => (0 : Y)) τ)) τ := by
    intro τ _
    simp only [map_zero, zero_add, hNu0]
    exact hasDerivAt_const τ 0
  have h0s : ∀ τ ∈ Icc (0 : ℝ) T, HasDerivAt (fun _ : ℝ => (0 : Y))
      (D ((fun _ : ℝ => (0 : Y)) τ)
        + Ns ((fun _ : ℝ => (0 : X)) τ, (fun _ : ℝ => (0 : Y)) τ)) τ := by
    intro τ _
    simp only [map_zero, zero_add, hNs0]
    exact hasDerivAt_const τ 0
  have h0m : ∀ τ ∈ Icc (0 : ℝ) T, ((fun _ : ℝ => (0 : X)) τ, (fun _ : ℝ => (0 : Y)) τ)
      ∈ Metric.closedBall (0 : X × Y) ρ := fun τ _ => h.zero_mem
  have h1 := passage_diff_bound h hgap hu hs hm h0u h0s h0m ht
  simp only [sub_zero] at h1
  rw [Prod.norm_def]
  exact h1

/-- An integral over `[0, T]` of a function bounded by `c₁ exp(-κ₁ t) + c₂ exp(-κ₂ (T - t))` is
bounded by `c₁ / κ₁ + c₂ / κ₂`, whatever `T`. -/
theorem abs_integral_le_of_two_exp {f : ℝ → ℝ} {T c₁ c₂ κ₁ κ₂ : ℝ} (hT : 0 ≤ T) (hκ₁ : 0 < κ₁)
    (hκ₂ : 0 < κ₂) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hf : ∀ t ∈ Icc 0 T, |f t| ≤ c₁ * Real.exp (-κ₁ * t) + c₂ * Real.exp (-κ₂ * (T - t))) :
    |∫ t in (0 : ℝ)..T, f t| ≤ c₁ / κ₁ + c₂ / κ₂ := by
  have hgc : Continuous fun t : ℝ =>
      c₁ * Real.exp (κ₁ * (0 - t)) * 1 + c₂ * Real.exp (-κ₂ * (T - t)) * 1 := by fun_prop
  have hfg : ∀ t ∈ Icc 0 T, |f t|
      ≤ c₁ * Real.exp (κ₁ * (0 - t)) * 1 + c₂ * Real.exp (-κ₂ * (T - t)) * 1 := by
    intro t ht
    have e : κ₁ * (0 - t) = -κ₁ * t := by ring
    rw [e, mul_one, mul_one]
    exact hf t ht
  have h1 : ‖∫ t in (0 : ℝ)..T, f t‖
      ≤ |∫ t in (0 : ℝ)..T,
          (c₁ * Real.exp (κ₁ * (0 - t)) * 1 + c₂ * Real.exp (-κ₂ * (T - t)) * 1)| :=
    (intervalIntegral.norm_integral_le_of_norm_le hT
      (Eventually.of_forall fun t ht => by
          rw [Real.norm_eq_abs]
          exact hfg t ⟨ht.1.le, ht.2⟩)
      (hgc.intervalIntegrable _ _)).trans (le_abs_self _)
  have k1 : -κ₁ * -(1 / κ₁) = 1 := by field_simp
  have k2 : -(-κ₂) * (1 / κ₂) = 1 := by field_simp
  have hW : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => c₁ * Real.exp (κ₁ * (0 - t)) * (-(1 / κ₁))
        + c₂ * Real.exp (-κ₂ * (T - t)) * (1 / κ₂))
      (c₁ * Real.exp (κ₁ * (0 - t)) * 1 + c₂ * Real.exp (-κ₂ * (T - t)) * 1) t := by
    intro t
    have ha := Perron.hasDerivAt_exp_affine κ₁ 0 c₁ (-(1 / κ₁)) t
    have hb := Perron.hasDerivAt_exp_affine (-κ₂) T c₂ (1 / κ₂) t
    rw [k1] at ha
    rw [k2] at hb
    exact ha.add hb
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hW τ)
    (hgc.intervalIntegrable 0 T)
  have z1 : Real.exp (κ₁ * (0 - 0)) = 1 := by simp
  have z2 : Real.exp (-κ₂ * (T - T)) = 1 := by simp
  have hE1 : 0 < Real.exp (κ₁ * (0 - T)) := Real.exp_pos _
  have hE1' : Real.exp (κ₁ * (0 - T)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hE2 : 0 < Real.exp (-κ₂ * (T - 0)) := Real.exp_pos _
  have hE2' : Real.exp (-κ₂ * (T - 0)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  simp only [z1, z2] at hval
  have hval' : ∫ t in (0 : ℝ)..T,
      (c₁ * Real.exp (κ₁ * (0 - t)) * 1 + c₂ * Real.exp (-κ₂ * (T - t)) * 1)
      = c₁ / κ₁ * (1 - Real.exp (κ₁ * (0 - T))) + c₂ / κ₂ * (1 - Real.exp (-κ₂ * (T - 0))) := by
    rw [hval]
    field_simp
    ring
  have hq1 : 0 ≤ c₁ / κ₁ := div_nonneg hc₁ hκ₁.le
  have hq2 : 0 ≤ c₂ / κ₂ := div_nonneg hc₂ hκ₂.le
  have hlo : 0 ≤ c₁ / κ₁ * (1 - Real.exp (κ₁ * (0 - T)))
      + c₂ / κ₂ * (1 - Real.exp (-κ₂ * (T - 0))) :=
    add_nonneg (mul_nonneg hq1 (by linarith)) (mul_nonneg hq2 (by linarith))
  have hhi : c₁ / κ₁ * (1 - Real.exp (κ₁ * (0 - T)))
      + c₂ / κ₂ * (1 - Real.exp (-κ₂ * (T - 0))) ≤ c₁ / κ₁ + c₂ / κ₂ := by
    nlinarith [mul_nonneg hq1 hE1.le, mul_nonneg hq2 hE2.le]
  rw [hval', abs_of_nonneg hlo] at h1
  rw [← Real.norm_eq_abs]
  exact le_trans h1 hhi

/-- **The integral of a function that vanishes at the rest point, along a passage,** is bounded
independently of the passage time. -/
theorem abs_integral_along_passage_le (h : Hyp A D Nu Ns a b ℓ ρ) (hgap : 4 * ℓ ≤ a + b)
    (ha2 : 2 * ℓ < a) (hb2 : 2 * ℓ < b) {T : ℝ} (hT : 0 ≤ T) {u : ℝ → X} {s : ℝ → Y}
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (A (u t) + Nu (u t, s t)) t)
    (hs : ∀ t ∈ Icc 0 T, HasDerivAt s (D (s t) + Ns (u t, s t)) t)
    (hm : ∀ t ∈ Icc 0 T, (u t, s t) ∈ Metric.closedBall (0 : X × Y) ρ)
    {g : X × Y → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hg : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, |g z| ≤ K * ‖z‖) :
    |∫ t in (0 : ℝ)..T, g (u t, s t)| ≤ K * ‖s 0‖ / (b - 2 * ℓ) + K * ‖u T‖ / (a - 2 * ℓ) := by
  refine abs_integral_le_of_two_exp hT (by linarith) (by linarith)
    (mul_nonneg hK (norm_nonneg _)) (mul_nonneg hK (norm_nonneg _)) (fun t ht => ?_)
  have h1 := passage_bound h hgap hu hs hm ht
  calc |g (u t, s t)| ≤ K * ‖(u t, s t)‖ := hg _ (hm t ht)
    _ ≤ K * (‖s 0‖ * Real.exp (-(b - 2 * ℓ) * t)
          + ‖u T‖ * Real.exp (-(a - 2 * ℓ) * (T - t))) := mul_le_mul_of_nonneg_left h1 hK
    _ = K * ‖s 0‖ * Real.exp (-(b - 2 * ℓ) * t)
          + K * ‖u T‖ * Real.exp (-(a - 2 * ℓ) * (T - t)) := by ring

end PassageBVP

end CollinearScattering
