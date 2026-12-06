import CollinearScattering.SymmetricBeam
import CollinearScattering.JacobiExistence
import CollinearScattering.CutSystem

/-!
# The beam at a later time

The beam with incoming velocities `a` is the family of solutions whose velocities tend to `a`
in the past. `HalfLine.lean`, `PastEstimates.lean`, `BeamDerivative.lean` and
`JacobiExistence.lean` control it on the far half-line `t ≤ 0` as a function of the configuration
`b` at time `0`. This file carries that control to a later time `Θ ≥ 0`, after the bodies have
come close to each other but before any collision.

General tools:

* `eq_of_past_of_lipschitz`, `eq_of_future_of_lipschitz`: uniqueness for a time-dependent
  equation with a Lipschitz field, backward and forward.
* `exists_global_solution_linear`: global existence for a time-dependent equation `x' = v t x`
  with `v t` uniformly Lipschitz and `v t 0 = 0` (a linear equation with bounded continuous
  coefficients is the case of interest).

Jacobi fields up to time `Θ`:

* `exists_jacobi_field_upto`: along a curve of configurations that is separated like
  `κ (R + |t|)` for `t ≤ 0` and by `r` on `[0, Θ]`, there is a Jacobi field on `t ≤ Θ` with
  prescribed value at time `0` and velocity tending to zero in the past.
* `jacobi_unique_upto`: it is unique. `exists_jacobi_map`: its state at time `Θ` is a linear
  function of its value at time `0`.

The first variation with a quadratic remainder:

* `variation_error_forward`: on `[0, Θ]`, the difference of two solutions minus a Jacobi field
  of the first is bounded by the initial error plus the Taylor remainder of the acceleration,
  times `exp (K Θ)`.
* `beam_taylor_upto`: `beam_taylor` continued to `[0, Θ]`.

The family:

* `exists_beam_family`: around a base solution `(q, p)` on `t ≤ Θ` of the beam there are
  `δ > 0` and a family `(Qf b, Pf b)`, `‖b - b₀‖ ≤ δ`, of solutions on `t ≤ Θ` of the beam with
  `Qf b 0 = b`, with Lipschitz dependence on `b` on `[0, Θ]`, with the same separation bounds
  for all members, and with a first variation given by the Jacobi fields, with one quadratic
  constant for all pairs of members.
-/

open Filter Topology Set
open scoped BoundedContinuousFunction NNReal

namespace CollinearScattering

section TimeDependent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Backward uniqueness for a time-dependent equation with a Lipschitz field. -/
theorem eq_of_past_of_lipschitz {v : ℝ → E → E} {K T : ℝ} (hK : 0 ≤ K)
    (hv : ∀ t, t ≤ T → ∀ x y, ‖v t x - v t y‖ ≤ K * ‖x - y‖) {X Y : ℝ → E}
    (hX : ∀ t, t ≤ T → HasDerivAt X (v t (X t)) t)
    (hY : ∀ t, t ≤ T → HasDerivAt Y (v t (Y t)) t) (h0 : X T = Y T) {t : ℝ} (ht : t ≤ T) :
    X t = Y t := by
  have hlip : ∀ s ∈ Ioc t T, LipschitzOnWith ⟨K, hK⟩ (v s) univ := fun s hs =>
    (LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm]
      exact hv s hs.2 x y).lipschitzOnWith
  have key := ODE_solution_unique_of_mem_Icc_left (v := v) (s := fun _ => univ) (f := X) (g := Y)
    hlip (fun s hs => (hX s hs.2).continuousAt.continuousWithinAt)
    (fun s hs => (hX s hs.2).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (fun s hs => (hY s hs.2).continuousAt.continuousWithinAt)
    (fun s hs => (hY s hs.2).hasDerivWithinAt) (fun _ _ => mem_univ _) h0
  exact key (left_mem_Icc.mpr ht)

/-- Forward uniqueness for a time-dependent equation with a Lipschitz field. -/
theorem eq_of_future_of_lipschitz {v : ℝ → E → E} {K a b : ℝ} (hK : 0 ≤ K)
    (hv : ∀ t ∈ Icc a b, ∀ x y, ‖v t x - v t y‖ ≤ K * ‖x - y‖) {X Y : ℝ → E}
    (hX : ∀ t ∈ Icc a b, HasDerivAt X (v t (X t)) t)
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y (v t (Y t)) t) (h0 : X a = Y a) :
    ∀ t ∈ Icc a b, X t = Y t := by
  have hlip : ∀ s ∈ Ico a b, LipschitzOnWith ⟨K, hK⟩ (v s) univ := fun s hs =>
    (LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm]
      exact hv s ⟨hs.1, hs.2.le⟩ x y).lipschitzOnWith
  have key := ODE_solution_unique_of_mem_Icc_right (v := v) (s := fun _ => univ) (f := X)
    (g := Y) hlip (fun s hs => (hX s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hX s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (fun s hs => (hY s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hY s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) (fun _ _ => mem_univ _) h0
  intro t ht
  exact key ht

variable [CompleteSpace E]

/-- **Global existence for a time-dependent equation** `x' = v t x`, `x 0 = x₀`, where every
`v t` is `K`-Lipschitz and vanishes at `0`, and `t ↦ v t (y t)` is continuous for continuous `y`.
(The proof is the weighted contraction of `exists_global_solution`.) -/
theorem exists_global_solution_linear {v : ℝ → E → E} {K : ℝ} (hK : 0 < K)
    (hv : ∀ t x y, ‖v t x - v t y‖ ≤ K * ‖x - y‖) (hv0 : ∀ t, v t 0 = 0)
    (hvc : ∀ y : ℝ → E, Continuous y → Continuous fun t => v t (y t)) (x₀ : E) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t, HasDerivAt x (v t (x t)) t := by
  have hucont : ∀ y : ℝ →ᵇ E, Continuous fun s => v s (bw K s • y s) := fun y =>
    hvc _ ((continuous_bw K).smul y.continuous)
  have hI : ∀ y : ℝ →ᵇ E, ∀ t, HasDerivAt (fun t => ∫ s in (0:ℝ)..t, v s (bw K s • y s))
      (v t (bw K t • y t)) t := fun y t => ((hucont y).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hdiff : ∀ (y y' : ℝ →ᵇ E) (t : ℝ),
      ‖(∫ s in (0:ℝ)..t, v s (bw K s • y s)) - ∫ s in (0:ℝ)..t, v s (bw K s • y' s)‖
        ≤ dist y y' * bw K t / 2 := by
    intro y y' t
    refine norm_primitive_le_bw (I := fun t => (∫ s in (0:ℝ)..t, v s (bw K s • y s))
      - ∫ s in (0:ℝ)..t, v s (bw K s • y' s)) hK dist_nonneg
      (fun t => (hI y t).sub (hI y' t)) (by simp) (fun s => ?_) t
    refine (hv _ _ _).trans ?_
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (bw_pos K s).le]
    have h1 : ‖y s - y' s‖ ≤ dist y y' := by
      rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist s
    have := mul_le_mul_of_nonneg_left h1 (bw_pos K s).le
    nlinarith [bw_pos K s]
  have hzero : ∀ t : ℝ, (∫ s in (0:ℝ)..t, v s (bw K s • (0 : ℝ →ᵇ E) s)) = 0 := by
    intro t
    simp [hv0]
  have hop : ∀ y : ℝ →ᵇ E, ∃ y' : ℝ →ᵇ E,
      ∀ t, y' t = (bw K t)⁻¹ • (x₀ + ∫ s in (0:ℝ)..t, v s (bw K s • y s)) := by
    intro y
    have hcont : Continuous fun t => (bw K t)⁻¹ • (x₀ + ∫ s in (0:ℝ)..t, v s (bw K s • y s)) :=
      ((continuous_bw K).inv₀ fun t => (bw_pos K t).ne').smul
        (continuous_const.add (continuous_iff_continuousAt.2 fun t => (hI y t).continuousAt))
    have hbound : ∀ t, ‖(bw K t)⁻¹ • (x₀ + ∫ s in (0:ℝ)..t, v s (bw K s • y s))‖
        ≤ ‖x₀‖ + ‖y‖ / 2 := by
      intro t
      have hw := bw_pos K t
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hw).le, inv_mul_le_iff₀ hw]
      have h1 := hdiff y 0 t
      rw [hzero t, sub_zero, dist_zero_right] at h1
      have h4 := one_le_bw hK.le t
      have h6 : ‖x₀‖ ≤ bw K t * ‖x₀‖ := by nlinarith [norm_nonneg x₀]
      calc ‖x₀ + ∫ s in (0:ℝ)..t, v s (bw K s • y s)‖
          ≤ ‖x₀‖ + ‖∫ s in (0:ℝ)..t, v s (bw K s • y s)‖ := norm_add_le _ _
        _ ≤ bw K t * (‖x₀‖ + ‖y‖ / 2) := by nlinarith
    exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hcont _ hbound, fun _ => rfl⟩
  choose Φ hΦ using hop
  have hcontr : ContractingWith (2⁻¹ : ℝ≥0) Φ := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; push_cast; norm_num,
      LipschitzWith.of_dist_le_mul fun y y' => ?_⟩
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_
    rw [hΦ, hΦ, dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr (bw_pos K t)).le, inv_mul_le_iff₀ (bw_pos K t)]
    have := hdiff y y' t
    push_cast
    linarith
  obtain ⟨y, hy⟩ : ∃ y, Φ y = y := ⟨_, hcontr.fixedPoint_isFixedPt⟩
  have hx : ∀ t, bw K t • y t = x₀ + ∫ s in (0:ℝ)..t, v s (bw K s • y s) := by
    intro t
    have := hΦ y t
    rw [hy] at this
    rw [this, smul_smul, mul_inv_cancel₀ (bw_pos K t).ne', one_smul]
  have hfun : (fun t => bw K t • y t) = fun t => x₀ + ∫ s in (0:ℝ)..t, v s (bw K s • y s) :=
    funext hx
  refine ⟨fun t => bw K t • y t, ?_, fun t => ?_⟩
  · show bw K 0 • y 0 = x₀
    rw [hx 0]; simp
  · show HasDerivAt (fun t => bw K t • y t) (v t (bw K t • y t)) t
    rw [hfun]
    exact (hI y t).const_add x₀

end TimeDependent

variable {n : ℕ} {G κ R : ℝ} {m : Fin n → ℝ}

/-! ## The linearized field on phase space -/

theorem accelD_zero (G : ℝ) (m : Fin n → ℝ) (x : Fin n → Pt) : accelD G m x 0 = 0 := by
  have h := accelD_sub G m x 0 0
  simpa using h

/-- The linearized field of the n-body problem on phase space, along the configuration `x`. -/
noncomputable def linField (G : ℝ) (m : Fin n → ℝ) (x : Fin n → Pt) (z : PS n) : PS n :=
  (z.2, accelD G m x z.1)

theorem linField_zero (G : ℝ) (m : Fin n → ℝ) (x : Fin n → Pt) : linField G m x 0 = 0 := by
  show ((0 : Fin n → Pt), accelD G m x (0 : Fin n → Pt)) = (0 : PS n)
  rw [accelD_zero]
  rfl

theorem linField_lipschitz (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) {ρ : ℝ} (hρ : 0 < ρ)
    {x : Fin n → Pt} (hsep : ∀ i j, i ≠ j → ρ ≤ ‖x j - x i‖) (z z' : PS n) :
    ‖linField G m x z - linField G m x z'‖ ≤ cutK G m ρ * ‖z - z'‖ := by
  have hM : 0 ≤ ∑ j, m j := Finset.sum_nonneg fun j _ => hm j
  have h1 : ‖z.1 - z'.1‖ ≤ ‖z - z'‖ := norm_fst_le (z - z')
  have h2 : ‖z.2 - z'.2‖ ≤ ‖z - z'‖ := norm_snd_le (z - z')
  have hzz := norm_nonneg (z - z')
  have hc : 0 ≤ G * (∑ j, m j) * (8 / ρ ^ 3) := by positivity
  unfold linField cutK
  rw [Prod.mk_sub_mk, Prod.norm_def]
  refine max_le ?_ ?_
  · show ‖z.2 - z'.2‖ ≤ (1 + G * (∑ j, m j) * (8 / ρ ^ 3)) * ‖z - z'‖
    nlinarith
  · show ‖accelD G m x z.1 - accelD G m x z'.1‖ ≤ (1 + G * (∑ j, m j) * (8 / ρ ^ 3)) * ‖z - z'‖
    rw [← accelD_sub]
    have h3 := norm_accelD_le (G := G) (m := m) (q := x) (h := z.1 - z'.1) hG hm hρ hsep
    calc ‖accelD G m x (z.1 - z'.1)‖ ≤ G * (∑ j, m j) * (8 * ‖z.1 - z'.1‖ / ρ ^ 3) := h3
      _ = G * (∑ j, m j) * (8 / ρ ^ 3) * ‖z.1 - z'.1‖ := by ring
      _ ≤ G * (∑ j, m j) * (8 / ρ ^ 3) * ‖z - z'‖ := mul_le_mul_of_nonneg_left h1 hc
      _ ≤ (1 + G * (∑ j, m j) * (8 / ρ ^ 3)) * ‖z - z'‖ := by nlinarith

theorem continuous_linField_comp {γ : ℝ → Fin n → Pt} {y : ℝ → PS n} (hγ : Continuous γ)
    (hy : Continuous y) (hd : ∀ u i j, i ≠ j → γ u j - γ u i ≠ 0) :
    Continuous fun u => linField G m (γ u) (y u) := by
  show Continuous fun u => (((y u).2, accelD G m (γ u) (y u).1) : PS n)
  exact (continuous_snd.comp hy).prodMk
    (continuous_accelD_comp (η := fun u => (y u).1) hγ (continuous_fst.comp hy) hd)

/-! ## Jacobi fields up to a later time -/

/-- **Existence of the Jacobi field up to time `Θ`**, with prescribed value at time `0` and
velocity tending to zero in the past, along a curve that is separated like `κ (R + |t|)` for
`t ≤ 0` and by `r` on `[0, Θ]`. -/
theorem exists_jacobi_field_upto {q : ℝ → Fin n → Pt} {Θ r : ℝ} (hG : 0 ≤ G)
    (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 1 ≤ R) (hr : 0 < r) (hΘ : 0 ≤ Θ)
    (hqc : ContinuousOn q (Iic Θ))
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hfree : ∀ t ∈ Icc 0 Θ, ∀ i j, i ≠ j → r ≤ ‖q t j - q t i‖)
    (hL : 4 * lipK G κ m ≤ R) (h : Fin n → Pt) :
    ∃ Y Y' : ℝ → Fin n → Pt,
      (∀ t, t ≤ Θ → HasDerivAt Y (Y' t) t ∧ HasDerivAt Y' (accelD G m (q t) (Y t)) t) ∧
      Y 0 = h ∧ Tendsto Y' atBot (𝓝 0) := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  obtain ⟨Y₁, Y₁', hY₁, hY₁', hY₁0, hY₁lim⟩ := exists_jacobi_field (G := G) (m := m) (q := q)
    hG hm hκ hR (hqc.mono (Iic_subset_Iic.mpr hΘ)) hsep hL h
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = min r (κ * R) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; exact lt_min hr (by positivity)
  have hρr : ρ ≤ r := by rw [hρdef]; exact min_le_left _ _
  have hρκ : ρ ≤ κ * R := by rw [hρdef]; exact min_le_right _ _
  -- the curve, frozen after time `Θ`
  obtain ⟨qh, hqh⟩ : ∃ qh : ℝ → Fin n → Pt, ∀ t, qh t = q (min t Θ) :=
    ⟨fun t => q (min t Θ), fun _ => rfl⟩
  have hqhc : Continuous qh := by
    have e : qh = fun t => q (min t Θ) := funext hqh
    rw [e]
    exact hqc.comp_continuous (continuous_id.min continuous_const) (fun t => min_le_right t Θ)
  have hqhsep : ∀ t i j, i ≠ j → ρ ≤ ‖qh t j - qh t i‖ := by
    intro t i j hij
    rw [hqh]
    rcases le_total (min t Θ) 0 with h0 | h0
    · have h1 := hsep (min t Θ) h0 i j hij
      have h2 : κ * R ≤ κ * (R + |min t Θ|) :=
        mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (min t Θ)]) hκ.le
      linarith
    · have h1 := hfree (min t Θ) ⟨h0, min_le_right _ _⟩ i j hij
      linarith
  have hqheq : ∀ t, t ≤ Θ → qh t = q t := fun t ht => by rw [hqh, min_eq_left ht]
  have hne : ∀ u i j, i ≠ j → qh u j - qh u i ≠ 0 := by
    intro u i j hij h0
    have h1 := hqhsep u i j hij
    rw [h0, norm_zero] at h1
    linarith
  have hlip : ∀ t (z z' : PS n), ‖linField G m (qh t) z - linField G m (qh t) z'‖
      ≤ cutK G m ρ * ‖z - z'‖ := fun t z z' => linField_lipschitz hG hm hρ (hqhsep t) z z'
  obtain ⟨W, hW0, hW⟩ := exists_global_solution_linear (v := fun t z => linField G m (qh t) z)
    (cutK_pos hG hm hρ) hlip (fun t => linField_zero G m (qh t))
    (fun y hy => continuous_linField_comp hqhc hy hne) ((h, Y₁' 0) : PS n)
  -- on the past half-line it is the Jacobi field of `exists_jacobi_field`
  have hpast : ∀ t, t ≤ 0 → ((Y₁ t, Y₁' t) : PS n) = W t := by
    intro t ht
    refine eq_of_past_of_lipschitz (v := fun t z => linField G m (qh t) z) (K := cutK G m ρ)
      (T := 0) (cutK_pos hG hm hρ).le (fun s _ z z' => hlip s z z')
      (X := fun s => ((Y₁ s, Y₁' s) : PS n)) (Y := W) (fun s hs => ?_) (fun s _ => hW s) ?_ ht
    · show HasDerivAt (fun s => ((Y₁ s, Y₁' s) : PS n))
        (Y₁' s, accelD G m (qh s) (Y₁ s)) s
      rw [hqheq s (hs.trans hΘ)]
      exact (hY₁ s hs).prodMk (hY₁' s hs)
    · show ((Y₁ 0, Y₁' 0) : PS n) = W 0
      rw [hW0, hY₁0]
  have hW01 : (W 0).1 = h := by rw [hW0]
  refine ⟨fun t => (W t).1, fun t => (W t).2, fun t ht => ⟨?_, ?_⟩, hW01, ?_⟩
  · exact (ContinuousLinearMap.fst ℝ (Fin n → Pt) (Fin n → Pt)).hasFDerivAt.comp_hasDerivAt t
      (hW t)
  · have h2 := (ContinuousLinearMap.snd ℝ (Fin n → Pt) (Fin n → Pt)).hasFDerivAt.comp_hasDerivAt t
      (hW t)
    rw [← hqheq t ht]
    exact h2
  · refine hY₁lim.congr' ?_
    filter_upwards [eventually_le_atBot 0] with t ht
    rw [← hpast t ht]

/-- **Uniqueness of the Jacobi field up to time `Θ`** with given value at time `0` and velocity
tending to zero in the past. -/
theorem jacobi_unique_upto {q Y Y' W W' : ℝ → Fin n → Pt} {Θ r : ℝ} (hG : 0 ≤ G)
    (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 1 ≤ R) (hr : 0 < r) (hΘ : 0 ≤ Θ)
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hfree : ∀ t ∈ Icc 0 Θ, ∀ i j, i ≠ j → r ≤ ‖q t j - q t i‖)
    (hL : 4 * lipK G κ m ≤ R)
    (hY : ∀ t, t ≤ Θ → HasDerivAt Y (Y' t) t ∧ HasDerivAt Y' (accelD G m (q t) (Y t)) t)
    (hlim : Tendsto Y' atBot (𝓝 0))
    (hW : ∀ t, t ≤ Θ → HasDerivAt W (W' t) t ∧ HasDerivAt W' (accelD G m (q t) (W t)) t)
    (hlimW : Tendsto W' atBot (𝓝 0)) (h0 : Y 0 = W 0) :
    ∀ t, t ≤ Θ → Y t = W t ∧ Y' t = W' t := by
  have hpast := jacobi_unique (G := G) (m := m) (q := q) (Y := Y) (Y' := Y') (W := W) (W' := W')
    hG hm hκ hR hsep hL
    (fun t ht => (hY t (ht.trans hΘ)).1) (fun t ht => (hY t (ht.trans hΘ)).2) hlim
    (fun t ht => (hW t (ht.trans hΘ)).1) (fun t ht => (hW t (ht.trans hΘ)).2) hlimW h0
  have hfut := eq_of_future_of_lipschitz (v := fun t z => linField G m (q t) z)
    (K := cutK G m r) (a := 0) (b := Θ) (cutK_pos hG hm hr).le
    (fun t ht z z' => linField_lipschitz hG hm hr (hfree t ht) z z')
    (X := fun t => ((Y t, Y' t) : PS n)) (Y := fun t => ((W t, W' t) : PS n))
    (fun t ht => (hY t ht.2).1.prodMk (hY t ht.2).2)
    (fun t ht => (hW t ht.2).1.prodMk (hW t ht.2).2)
    (by
      obtain ⟨h1, h2⟩ := hpast 0 le_rfl
      show ((Y 0, Y' 0) : PS n) = (W 0, W' 0)
      rw [h1, h2])
  intro t ht
  rcases le_total t 0 with h | h
  · exact hpast t h
  · have e := hfut t ⟨h, ht⟩
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

/-- **The Jacobi map up to time `Θ`.** The state at time `Θ` of the Jacobi field with velocity
tending to zero in the past is a linear function of its value at time `0`. -/
theorem exists_jacobi_map {q : ℝ → Fin n → Pt} {Θ r : ℝ} (hG : 0 ≤ G)
    (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 1 ≤ R) (hr : 0 < r) (hΘ : 0 ≤ Θ)
    (hqc : ContinuousOn q (Iic Θ))
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hfree : ∀ t ∈ Icc 0 Θ, ∀ i j, i ≠ j → r ≤ ‖q t j - q t i‖)
    (hL : 4 * lipK G κ m ≤ R) :
    ∃ D : (Fin n → Pt) →ₗ[ℝ] PS n, ∀ Y Y' : ℝ → Fin n → Pt,
      (∀ t, t ≤ Θ → HasDerivAt Y (Y' t) t ∧ HasDerivAt Y' (accelD G m (q t) (Y t)) t) →
      Tendsto Y' atBot (𝓝 0) → ((Y Θ, Y' Θ) : PS n) = D (Y 0) := by
  classical
  have hex := fun h => exists_jacobi_field_upto (G := G) (m := m) (q := q) hG hm hκ hR hr hΘ
    hqc hsep hfree hL h
  choose Yf Yf' hYf hYf0 hYflim using hex
  have huniq : ∀ (Y Y' : ℝ → Fin n → Pt),
      (∀ t, t ≤ Θ → HasDerivAt Y (Y' t) t ∧ HasDerivAt Y' (accelD G m (q t) (Y t)) t) →
      Tendsto Y' atBot (𝓝 0) → ((Y Θ, Y' Θ) : PS n) = (Yf (Y 0) Θ, Yf' (Y 0) Θ) := by
    intro Y Y' hY hYl
    obtain ⟨h1, h2⟩ := jacobi_unique_upto (q := q) (Y := Y) (Y' := Y') (W := Yf (Y 0))
      (W' := Yf' (Y 0)) hG hm hκ hR hr hΘ hsep hfree hL hY hYl (hYf (Y 0)) (hYflim (Y 0))
      (hYf0 (Y 0)).symm Θ le_rfl
    rw [h1, h2]
  let D : (Fin n → Pt) →ₗ[ℝ] PS n :=
    { toFun := fun h => (Yf h Θ, Yf' h Θ)
      map_add' := by
        intro h h'
        have key := huniq (fun t => Yf h t + Yf h' t) (fun t => Yf' h t + Yf' h' t)
          (fun t ht => ⟨((hYf h t ht).1).add ((hYf h' t ht).1), by
            have h1 := ((hYf h t ht).2).add ((hYf h' t ht).2)
            rwa [← accelD_add] at h1⟩)
          (by simpa using (hYflim h).add (hYflim h'))
        simp only [hYf0] at key
        exact key.symm
      map_smul' := by
        intro c h
        have key := huniq (fun t => c • Yf h t) (fun t => c • Yf' h t)
          (fun t ht => ⟨((hYf h t ht).1).const_smul c, by
            have h1 := ((hYf h t ht).2).const_smul c
            rwa [← accelD_smul] at h1⟩)
          (by simpa using (hYflim h).const_smul c)
        simp only [hYf0] at key
        exact key.symm }
  exact ⟨D, fun Y Y' hY hYl => huniq Y Y' hY hYl⟩

/-! ## The first variation on a finite interval -/

/-- **Error of the first variation on a finite interval.** Two solutions `(q, p)`, `(q', p')` on
`[0, Θ]`, the first with separations at least `2 ρ`, the second within `d ≤ ρ / 2` of the first,
and a Jacobi field `(Y, Y')` of the first: if the error `(q' - q - Y, p' - p - Y')` is at most
`e₀` at time `0`, it is at most `(e₀ + 96 G (∑ m) d² / ρ⁴) exp (K Θ)` on `[0, Θ]`, with
`K = cutK G m (2 ρ)`. -/
theorem variation_error_forward {q p q' p' Y Y' : ℝ → Fin n → Pt} {Θ ρ d e₀ : ℝ}
    (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hρ : 0 < ρ)
    (hq : ∀ t ∈ Icc 0 Θ, HasDerivAt q (p t) t)
    (hp : ∀ t ∈ Icc 0 Θ, HasDerivAt p (accel G m (q t)) t)
    (hq' : ∀ t ∈ Icc 0 Θ, HasDerivAt q' (p' t) t)
    (hp' : ∀ t ∈ Icc 0 Θ, HasDerivAt p' (accel G m (q' t)) t)
    (hY : ∀ t ∈ Icc 0 Θ, HasDerivAt Y (Y' t) t)
    (hY' : ∀ t ∈ Icc 0 Θ, HasDerivAt Y' (accelD G m (q t) (Y t)) t)
    (hfree : ∀ t ∈ Icc 0 Θ, ∀ i j, i ≠ j → 2 * ρ ≤ ‖q t j - q t i‖)
    (hclose : ∀ t ∈ Icc 0 Θ, ‖q' t - q t‖ ≤ d) (hd : 2 * d ≤ ρ)
    (h0q : ‖q' 0 - q 0 - Y 0‖ ≤ e₀) (h0p : ‖p' 0 - p 0 - Y' 0‖ ≤ e₀) :
    ∀ t ∈ Icc 0 Θ,
      ‖q' t - q t - Y t‖
        ≤ (e₀ + G * (∑ j, m j) * (96 * d ^ 2 / ρ ^ 4)) * Real.exp (cutK G m (2 * ρ) * Θ) ∧
      ‖p' t - p t - Y' t‖
        ≤ (e₀ + G * (∑ j, m j) * (96 * d ^ 2 / ρ ^ 4)) * Real.exp (cutK G m (2 * ρ) * Θ) := by
  have hM : 0 ≤ ∑ j, m j := Finset.sum_nonneg fun j _ => hm j
  obtain ⟨K, hKdef⟩ : ∃ K, K = cutK G m (2 * ρ) := ⟨_, rfl⟩
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = G * (∑ j, m j) * (96 * d ^ 2 / ρ ^ 4) := ⟨_, rfl⟩
  rw [← hKdef, ← hεdef]
  have hK1 : 1 ≤ K := by
    rw [hKdef]
    unfold cutK
    have : 0 ≤ G * (∑ j, m j) * (8 / (2 * ρ) ^ 3) := by positivity
    linarith
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK1
  have hε0 : 0 ≤ ε := by rw [hεdef]; positivity
  have he₀ : 0 ≤ e₀ := (norm_nonneg _).trans h0q
  have hder : ∀ t ∈ Icc 0 Θ,
      HasDerivAt (fun s => ((q' s - q s - Y s, p' s - p s - Y' s) : PS n))
        (p' t - p t - Y' t, accel G m (q' t) - accel G m (q t) - accelD G m (q t) (Y t)) t :=
    fun t ht => (((hq' t ht).sub (hq t ht)).sub (hY t ht)).prodMk
      (((hp' t ht).sub (hp t ht)).sub (hY' t ht))
  have hbound : ∀ t ∈ Icc 0 Θ,
      ‖((p' t - p t - Y' t,
          accel G m (q' t) - accel G m (q t) - accelD G m (q t) (Y t)) : PS n)‖
        ≤ K * ‖((q' t - q t - Y t, p' t - p t - Y' t) : PS n)‖ + ε := by
    intro t ht
    have esplit : accel G m (q' t) - accel G m (q t) - accelD G m (q t) (Y t)
        = (accel G m (q t + (q' t - q t)) - accel G m (q t)
            - accelD G m (q t) (q' t - q t))
          + accelD G m (q t) (q' t - q t - Y t) := by
      have e3 : q t + (q' t - q t) = q' t := by abel
      rw [accelD_sub G m (q t) (q' t - q t) (Y t), e3]
      abel
    have T1 := accel_taylor (G := G) (m := m) (q := q t) (h := q' t - q t) (r := ρ) hG hm hρ
      (hfree t ht) (by have := hclose t ht; linarith)
    have T2 := norm_accelD_le (G := G) (m := m) (q := q t) (h := q' t - q t - Y t)
      (r := 2 * ρ) hG hm (by positivity) (hfree t ht)
    have B1 : G * (∑ j, m j) * (96 * ‖q' t - q t‖ ^ 2 / ρ ^ 4) ≤ ε := by
      rw [hεdef]
      have := hclose t ht
      gcongr
    obtain ⟨u, hu⟩ : ∃ u, u = q' t - q t - Y t := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = p' t - p t - Y' t := ⟨_, rfl⟩
    rw [← hu] at esplit T2 ⊢
    rw [← hw]
    have hn : 0 ≤ ‖((u, w) : PS n)‖ := norm_nonneg _
    have hu1 : ‖u‖ ≤ ‖((u, w) : PS n)‖ := norm_fst_le ((u, w) : PS n)
    have hw1 : ‖w‖ ≤ ‖((u, w) : PS n)‖ := norm_snd_le ((u, w) : PS n)
    have hKN : 0 ≤ (K - 1) * ‖((u, w) : PS n)‖ := mul_nonneg (sub_nonneg.mpr hK1) hn
    have B2 : G * (∑ j, m j) * (8 * ‖u‖ / (2 * ρ) ^ 3) ≤ (K - 1) * ‖((u, w) : PS n)‖ := by
      have hc : 0 ≤ G * (∑ j, m j) * (8 / (2 * ρ) ^ 3) := by positivity
      have e1 : K - 1 = G * (∑ j, m j) * (8 / (2 * ρ) ^ 3) := by
        rw [hKdef]; unfold cutK; ring
      rw [e1]
      calc G * (∑ j, m j) * (8 * ‖u‖ / (2 * ρ) ^ 3)
          = G * (∑ j, m j) * (8 / (2 * ρ) ^ 3) * ‖u‖ := by ring
        _ ≤ G * (∑ j, m j) * (8 / (2 * ρ) ^ 3) * ‖((u, w) : PS n)‖ :=
            mul_le_mul_of_nonneg_left hu1 hc
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · show ‖w‖ ≤ K * ‖((u, w) : PS n)‖ + ε
      linarith
    · show ‖accel G m (q' t) - accel G m (q t) - accelD G m (q t) (Y t)‖
        ≤ K * ‖((u, w) : PS n)‖ + ε
      rw [esplit]
      calc ‖(accel G m (q t + (q' t - q t)) - accel G m (q t)
              - accelD G m (q t) (q' t - q t)) + accelD G m (q t) u‖
          ≤ ‖accel G m (q t + (q' t - q t)) - accel G m (q t)
              - accelD G m (q t) (q' t - q t)‖ + ‖accelD G m (q t) u‖ := norm_add_le _ _
        _ ≤ ε + (K - 1) * ‖((u, w) : PS n)‖ := add_le_add (T1.trans B1) (T2.trans B2)
        _ ≤ K * ‖((u, w) : PS n)‖ + ε := by linarith
  have hcont : ContinuousOn (fun s => ((q' s - q s - Y s, p' s - p s - Y' s) : PS n))
      (Icc 0 Θ) := fun t ht => (hder t ht).continuousAt.continuousWithinAt
  have h0 : ‖((q' 0 - q 0 - Y 0, p' 0 - p 0 - Y' 0) : PS n)‖ ≤ e₀ := by
    rw [Prod.norm_def]
    exact max_le h0q h0p
  have key := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun s => ((q' s - q s - Y s, p' s - p s - Y' s) : PS n))
    (f' := fun t => ((p' t - p t - Y' t,
      accel G m (q' t) - accel G m (q t) - accelD G m (q t) (Y t)) : PS n))
    (δ := e₀) (K := K) (ε := ε) (a := 0) (b := Θ) hcont
    (fun t ht => (hder t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) h0
    (fun t ht => hbound t ⟨ht.1, ht.2.le⟩)
  intro t ht
  have h1 := key t ht
  rw [gronwallBound_of_K_ne_0 hK0.ne'] at h1
  beta_reduce at h1
  rw [sub_zero] at h1
  have hexp : Real.exp (K * t) ≤ Real.exp (K * Θ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK0.le)
  have hexp1 : 1 ≤ Real.exp (K * t) := Real.one_le_exp (mul_nonneg hK0.le ht.1)
  have hεK : ε / K ≤ ε := div_le_self hε0 hK1
  have hεK0 : 0 ≤ ε / K := div_nonneg hε0 hK0.le
  have a1 : e₀ * Real.exp (K * t) ≤ e₀ * Real.exp (K * Θ) := mul_le_mul_of_nonneg_left hexp he₀
  have a2 : ε / K * (Real.exp (K * t) - 1) ≤ ε * Real.exp (K * Θ) :=
    mul_le_mul hεK (by linarith) (by linarith) hε0
  have hfin : ‖((q' t - q t - Y t, p' t - p t - Y' t) : PS n)‖
      ≤ (e₀ + ε) * Real.exp (K * Θ) := by
    calc ‖((q' t - q t - Y t, p' t - p t - Y' t) : PS n)‖
        ≤ e₀ * Real.exp (K * t) + ε / K * (Real.exp (K * t) - 1) := h1
      _ ≤ e₀ * Real.exp (K * Θ) + ε * Real.exp (K * Θ) := add_le_add a1 a2
      _ = (e₀ + ε) * Real.exp (K * Θ) := by ring
  exact ⟨(norm_fst_le ((q' t - q t - Y t, p' t - p t - Y' t) : PS n)).trans hfin,
    (norm_snd_le ((q' t - q t - Y t, p' t - p t - Y' t) : PS n)).trans hfin⟩

/-- **The first variation of the beam up to time `Θ`, with a quadratic remainder.** This is
`beam_taylor` continued over `[0, Θ]`: two solutions `(q, p)`, `(q', p')` on `t ≤ Θ` with the
same incoming velocities, separated like `κ (R + |t|)` for `t ≤ 0`, the first with separations
at least `2 ρ` on `[0, Θ]` and the second within `d ≤ ρ / 2` of it there, and a Jacobi field of
the first with `Y 0 = q' 0 - q 0` and velocity tending to zero in the past. -/
theorem beam_taylor_upto {q p q' p' Y Y' : ℝ → Fin n → Pt} {a : Fin n → Pt} {Θ ρ d : ℝ}
    (hq : ∀ t, t ≤ Θ → HasDerivAt q (p t) t)
    (hp : ∀ t, t ≤ Θ → HasDerivAt p (accel G m (q t)) t)
    (hq' : ∀ t, t ≤ Θ → HasDerivAt q' (p' t) t)
    (hp' : ∀ t, t ≤ Θ → HasDerivAt p' (accel G m (q' t)) t)
    (hY : ∀ t, t ≤ Θ → HasDerivAt Y (Y' t) t)
    (hY' : ∀ t, t ≤ Θ → HasDerivAt Y' (accelD G m (q t) (Y t)) t)
    (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 1 ≤ R) (hρ : 0 < ρ)
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hsep' : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q' t j - q' t i‖)
    (hfree : ∀ t ∈ Icc 0 Θ, ∀ i j, i ≠ j → 2 * ρ ≤ ‖q t j - q t i‖)
    (hclose : ∀ t ∈ Icc 0 Θ, ‖q' t - q t‖ ≤ d) (hd : 2 * d ≤ ρ)
    (hlim : Tendsto p atBot (𝓝 a)) (hlim' : Tendsto p' atBot (𝓝 a))
    (hYlim : Tendsto Y' atBot (𝓝 0)) (hY0 : Y 0 = q' 0 - q 0)
    (hL : 4 * lipK G κ m ≤ R) (hsmall : 8 * ‖q' 0 - q 0‖ ≤ κ) :
    ∀ t ∈ Icc 0 Θ,
      ‖q' t - q t - Y t‖ ≤ (2 * taylorK G κ m * ‖q' 0 - q 0‖ ^ 2 / R
          + G * (∑ j, m j) * (96 * d ^ 2 / ρ ^ 4)) * Real.exp (cutK G m (2 * ρ) * Θ) ∧
      ‖p' t - p t - Y' t‖ ≤ (2 * taylorK G κ m * ‖q' 0 - q 0‖ ^ 2 / R
          + G * (∑ j, m j) * (96 * d ^ 2 / ρ ^ 4)) * Real.exp (cutK G m (2 * ρ) * Θ) := by
  intro t ht
  have hΘ : 0 ≤ Θ := ht.1.trans ht.2
  have hT := beam_taylor (G := G) (κ := κ) (R := R) (m := m) (q := q) (p := p) (q' := q')
    (p' := p') (Y := Y) (Y' := Y') (a := a)
    (fun s hs => hq s (hs.trans hΘ)) (fun s hs => hp s (hs.trans hΘ))
    (fun s hs => hq' s (hs.trans hΘ)) (fun s hs => hp' s (hs.trans hΘ))
    (fun s hs => hY s (hs.trans hΘ)) (fun s hs => hY' s (hs.trans hΘ))
    hG hm hκ hR hsep hsep' hlim hlim' hYlim hY0 hL hsmall 0 le_rfl
  have hc0 : 0 ≤ 2 * taylorK G κ m * ‖q' 0 - q 0‖ ^ 2 / R := (norm_nonneg _).trans hT.2
  have h0q : ‖q' 0 - q 0 - Y 0‖ ≤ 2 * taylorK G κ m * ‖q' 0 - q 0‖ ^ 2 / R := by
    rw [hY0, sub_self, norm_zero]
    exact hc0
  exact variation_error_forward (q := q) (p := p) (q' := q') (p' := p') (Y := Y) (Y' := Y')
    (Θ := Θ) (ρ := ρ) (d := d) (e₀ := 2 * taylorK G κ m * ‖q' 0 - q 0‖ ^ 2 / R) hG hm hρ
    (fun s hs => hq s hs.2) (fun s hs => hp s hs.2)
    (fun s hs => hq' s hs.2) (fun s hs => hp' s hs.2) (fun s hs => hY s hs.2)
    (fun s hs => hY' s hs.2) hfree hclose hd h0q hT.2 t ht

/-! ## The family -/

/-- **The beam at a later time.** Let `(q, p)` be a solution on `t ≤ Θ` of the beam with incoming
velocities `a`, with `q 0 = b₀`, with the separation bound of `exists_past_solution` for `t ≤ 0`
and with separations at least `2 r` on `[0, Θ]`; let the hypotheses `SetupH` of the half-line
existence theorem hold for all configurations `b` with `‖b - b₀‖ ≤ δ₀`. Then there are `δ > 0`,
constants `C`, `C₂` and a family `(Qf b, Pf b)` such that:

1. `(Qf b₀, Pf b₀)` is the base solution on `t ≤ Θ`;
2. for `‖b - b₀‖ ≤ δ`, `(Qf b, Pf b)` is a solution on `t ≤ Θ` with `Qf b 0 = b`, incoming
   velocities `a`, separations at least `κ / 2 (R + |t|)` for `t ≤ 0` and at least `r` on
   `[0, Θ]`, and within `C ‖b - b₀‖` of the base solution on `[0, Θ]`;
3. the state on `[0, Θ]` is a Lipschitz function of `b`, with constant `C`;
4. (uniform first variation) for `b, b'` in the ball and a Jacobi field `(Y, Y')` of the
   `b`-solution on `t ≤ Θ` with `Y 0 = b' - b` and `Y' → 0` in the past, the solution of `b'`
   differs from the solution of `b` plus `(Y, Y')` by at most `C₂ ‖b' - b‖²` on `[0, Θ]`;
5. the same at the base solution, stated with `(q, p)`;
6. such Jacobi fields exist along every member, for every value at time `0`;
7. along every member there is a linear map `D` giving the state at time `Θ` of these Jacobi
   fields, and `(Qf b' Θ, Pf b' Θ) - (Qf b Θ, Pf b Θ) - D (b' - b)` is at most `C₂ ‖b' - b‖²`. -/
theorem exists_beam_family {b₀ a : Fin n → Pt} {q p : ℝ → Fin n → Pt} {δ₀ r Θ : ℝ}
    (hδ₀ : 0 < δ₀) (hr : 0 < r) (hΘ : 0 ≤ Θ)
    (hS : ∀ b, ‖b - b₀‖ ≤ δ₀ → SetupH G κ R m b a)
    (hq0 : q 0 = b₀)
    (hq : ∀ t, t ≤ Θ → HasDerivAt q (p t) t)
    (hp : ∀ t, t ≤ Θ → HasDerivAt p (accel G m (q t)) t)
    (hlim : Tendsto p atBot (𝓝 a))
    (hsep0 : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ / 2 * (R + |t|) ≤ ‖q t j - q t i‖)
    (hfree : ∀ t ∈ Icc 0 Θ, ∀ i j, i ≠ j → 2 * r ≤ ‖q t j - q t i‖) :
    ∃ δ C C₂ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ 0 ≤ C ∧ 0 ≤ C₂ ∧
    ∃ Qf Pf : (Fin n → Pt) → ℝ → Fin n → Pt,
      (∀ t, t ≤ Θ → Qf b₀ t = q t ∧ Pf b₀ t = p t) ∧
      (∀ b, ‖b - b₀‖ ≤ δ →
        Qf b 0 = b ∧
        (∀ t, t ≤ Θ → HasDerivAt (Qf b) (Pf b t) t ∧
          HasDerivAt (Pf b) (accel G m (Qf b t)) t) ∧
        Tendsto (Pf b) atBot (𝓝 a) ∧
        (∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ / 2 * (R + |t|) ≤ ‖Qf b t j - Qf b t i‖) ∧
        (∀ t, t ≤ 0 → ‖Pf b t - a‖ ≤ 2 * forceConst G (κ / 2) m / R) ∧
        (∀ t ∈ Icc 0 Θ, ∀ i j, i ≠ j → r ≤ ‖Qf b t j - Qf b t i‖) ∧
        (∀ t ∈ Icc 0 Θ, ‖Qf b t - q t‖ ≤ C * ‖b - b₀‖ ∧ ‖Pf b t - p t‖ ≤ C * ‖b - b₀‖)) ∧
      (∀ b b', ‖b - b₀‖ ≤ δ → ‖b' - b₀‖ ≤ δ → ∀ t ∈ Icc 0 Θ,
        ‖Qf b' t - Qf b t‖ + ‖Pf b' t - Pf b t‖ ≤ C * ‖b' - b‖) ∧
      (∀ b b', ‖b - b₀‖ ≤ δ → ‖b' - b₀‖ ≤ δ → ∀ Y Y' : ℝ → Fin n → Pt,
        (∀ t, t ≤ Θ → HasDerivAt Y (Y' t) t ∧
          HasDerivAt Y' (accelD G m (Qf b t) (Y t)) t) →
        Tendsto Y' atBot (𝓝 0) → Y 0 = b' - b →
        ∀ t ∈ Icc 0 Θ,
          ‖Qf b' t - Qf b t - Y t‖ + ‖Pf b' t - Pf b t - Y' t‖ ≤ C₂ * ‖b' - b‖ ^ 2) ∧
      (∀ b, ‖b - b₀‖ ≤ δ → ∀ Y Y' : ℝ → Fin n → Pt,
        (∀ t, t ≤ Θ → HasDerivAt Y (Y' t) t ∧ HasDerivAt Y' (accelD G m (q t) (Y t)) t) →
        Tendsto Y' atBot (𝓝 0) → Y 0 = b - b₀ →
        ∀ t ∈ Icc 0 Θ,
          ‖Qf b t - q t - Y t‖ + ‖Pf b t - p t - Y' t‖ ≤ C₂ * ‖b - b₀‖ ^ 2) ∧
      (∀ b, ‖b - b₀‖ ≤ δ → ∀ h : Fin n → Pt, ∃ Y Y' : ℝ → Fin n → Pt,
        (∀ t, t ≤ Θ → HasDerivAt Y (Y' t) t ∧
          HasDerivAt Y' (accelD G m (Qf b t) (Y t)) t) ∧
        Y 0 = h ∧ Tendsto Y' atBot (𝓝 0)) ∧
      (∀ b, ‖b - b₀‖ ≤ δ → ∃ D : (Fin n → Pt) →ₗ[ℝ] PS n,
        (∀ Y Y' : ℝ → Fin n → Pt,
          (∀ t, t ≤ Θ → HasDerivAt Y (Y' t) t ∧
            HasDerivAt Y' (accelD G m (Qf b t) (Y t)) t) →
          Tendsto Y' atBot (𝓝 0) → ((Y Θ, Y' Θ) : PS n) = D (Y 0)) ∧
        ∀ b', ‖b' - b₀‖ ≤ δ →
          ‖Qf b' Θ - Qf b Θ - (D (b' - b)).1‖ + ‖Pf b' Θ - Pf b Θ - (D (b' - b)).2‖
            ≤ C₂ * ‖b' - b‖ ^ 2) := by
  classical
  have hb₀ : ‖b₀ - b₀‖ ≤ δ₀ := by rw [sub_self, norm_zero]; exact hδ₀.le
  have S₀ : SetupH G κ R m b₀ a := hS b₀ hb₀
  have hG := S₀.hG
  have hm := S₀.hm
  have hκ := S₀.hκ
  have hR := S₀.hR
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hκ2 : 0 < κ / 2 := half_pos hκ
  have hM : 0 ≤ ∑ j, m j := Finset.sum_nonneg fun j _ => hm j
  have hL : 4 * lipK G (κ / 2) m ≤ R := by
    have h := S₀.hR2
    unfold lipConst at h
    unfold lipK
    exact h
  have hLk := lipK_nonneg (m := m) hG hm hκ2
  -- the cut-off radius
  obtain ⟨rc, hrcdef⟩ : ∃ rc, rc = min r (κ / 2 * R) := ⟨_, rfl⟩
  have hrc : 0 < rc := by rw [hrcdef]; exact lt_min hr (by positivity)
  have hrcr : rc ≤ r := by rw [hrcdef]; exact min_le_left _ _
  have hrcR : rc ≤ κ / 2 * R := by rw [hrcdef]; exact min_le_right _ _
  have hKc := cutK_pos (rc := rc) (m := m) hG hm hrc
  -- the family: the truncated solution through the end state of the past solution
  have hex : ∀ b : Fin n → Pt, ∃ X : ℝ → PS n, ‖b - b₀‖ ≤ δ₀ →
      IsCutSolution G m rc X ∧ (X 0).1 = b ∧
      (∀ i, Tendsto (fun t => (X t).2 i) atBot (𝓝 (a i))) ∧
      (∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ / 2 * (R + |t|) ≤ ‖(X t).1 j - (X t).1 i‖) ∧
      (∀ t, t ≤ 0 → ‖(X t).2 - a‖ ≤ 2 * forceConst G (κ / 2) m / R) := by
    intro b
    by_cases hb : ‖b - b₀‖ ≤ δ₀
    · obtain ⟨X, h1, h2, -, h4, h5, h6, -⟩ := exists_cut_of_setupH (hS b hb) hrc hrcR
      exact ⟨X, fun _ => ⟨h1, h2, h4, h5, h6⟩⟩
    · exact ⟨fun _ => 0, fun h => (hb h).elim⟩
  choose Xf hXf using hex
  have hXcut : ∀ b, ‖b - b₀‖ ≤ δ₀ → IsCutSolution G m rc (Xf b) := fun b hb => (hXf b hb).1
  have hX0 : ∀ b, ‖b - b₀‖ ≤ δ₀ → (Xf b 0).1 = b := fun b hb => (hXf b hb).2.1
  have hXlim : ∀ b, ‖b - b₀‖ ≤ δ₀ → Tendsto (fun t => (Xf b t).2) atBot (𝓝 a) :=
    fun b hb => tendsto_pi_nhds.2 (hXf b hb).2.2.1
  have hXsep : ∀ b, ‖b - b₀‖ ≤ δ₀ → ∀ t, t ≤ 0 → ∀ i j, i ≠ j →
      κ / 2 * (R + |t|) ≤ ‖(Xf b t).1 j - (Xf b t).1 i‖ := fun b hb => (hXf b hb).2.2.2.1
  have hXvel : ∀ b, ‖b - b₀‖ ≤ δ₀ → ∀ t, t ≤ 0 →
      ‖(Xf b t).2 - a‖ ≤ 2 * forceConst G (κ / 2) m / R := fun b hb => (hXf b hb).2.2.2.2
  have hXq : ∀ b, ‖b - b₀‖ ≤ δ₀ → ∀ t, HasDerivAt (fun s => (Xf b s).1) (Xf b t).2 t :=
    fun b hb t => (hXcut b hb).hasDerivAt_fst t
  have hXp_past : ∀ b, ‖b - b₀‖ ≤ δ₀ → ∀ t, t ≤ 0 →
      HasDerivAt (fun s => (Xf b s).2) (accel G m (Xf b t).1) t := by
    intro b hb t ht
    have h := (hXcut b hb).hasDerivAt_snd t
    have hs : ∀ i j, i ≠ j → rc ≤ ‖(Xf b t).1 j - (Xf b t).1 i‖ := by
      intro i j hij
      have h1 := hXsep b hb t ht i j hij
      have h2 : κ / 2 * R ≤ κ / 2 * (R + |t|) :=
        mul_le_mul_of_nonneg_left (by linarith [abs_nonneg t]) hκ2.le
      linarith
    rw [accelCut_eq hs] at h
    exact h
  have hXqc : ∀ b, ‖b - b₀‖ ≤ δ₀ → ContinuousOn (fun s => (Xf b s).1) (Iic Θ) :=
    fun b hb t _ => (hXq b hb t).continuousAt.continuousWithinAt
  -- Lipschitz dependence of the state at time 0
  have hpd : ∀ b b', ‖b - b₀‖ ≤ δ₀ → ‖b' - b₀‖ ≤ δ₀ →
      ‖(Xf b 0).2 - (Xf b' 0).2‖ ≤ 2 * lipK G (κ / 2) m * ‖b - b'‖ / R := by
    intro b b' hb hb'
    have h := past_diff (G := G) (κ := κ / 2) (R := R) (m := m)
      (q := fun s => (Xf b s).1) (p := fun s => (Xf b s).2)
      (q' := fun s => (Xf b' s).1) (p' := fun s => (Xf b' s).2) (a := a)
      (fun t _ => hXq b hb t) (hXp_past b hb) (fun t _ => hXq b' hb' t) (hXp_past b' hb')
      hG hm hκ2 hR (hXsep b hb) (hXsep b' hb') (hXlim b hb) (hXlim b' hb')
      (Vb := 2 * forceConst G (κ / 2) m / R) (hXvel b hb) (hXvel b' hb') hL
    have h' : ‖(Xf b 0).2 - (Xf b' 0).2‖
        ≤ 2 * lipK G (κ / 2) m * ‖(Xf b 0).1 - (Xf b' 0).1‖ / R := h
    rw [hX0 b hb, hX0 b' hb'] at h'
    exact h'
  obtain ⟨Lp, hLpdef⟩ : ∃ Lp, Lp = 2 * lipK G (κ / 2) m / R := ⟨_, rfl⟩
  have hLp0 : 0 ≤ Lp := by rw [hLpdef]; positivity
  have hd0 : ∀ b b', ‖b - b₀‖ ≤ δ₀ → ‖b' - b₀‖ ≤ δ₀ →
      ‖Xf b 0 - Xf b' 0‖ ≤ (1 + Lp) * ‖b - b'‖ := by
    intro b b' hb hb'
    have h1 := hpd b b' hb hb'
    have hn := norm_nonneg (b - b')
    have hLn : 0 ≤ Lp * ‖b - b'‖ := mul_nonneg hLp0 hn
    have e : 2 * lipK G (κ / 2) m * ‖b - b'‖ / R = Lp * ‖b - b'‖ := by rw [hLpdef]; ring
    rw [e] at h1
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · show ‖(Xf b 0).1 - (Xf b' 0).1‖ ≤ (1 + Lp) * ‖b - b'‖
      rw [hX0 b hb, hX0 b' hb']
      linarith
    · show ‖(Xf b 0).2 - (Xf b' 0).2‖ ≤ (1 + Lp) * ‖b - b'‖
      linarith
  -- Lipschitz dependence on `[0, Θ]`
  obtain ⟨C₁, hC₁def⟩ : ∃ C₁, C₁ = (1 + Lp) * Real.exp (cutK G m rc * Θ) := ⟨_, rfl⟩
  have hC₁pos : 0 < C₁ := by rw [hC₁def]; positivity
  have hdist : ∀ b b', ‖b - b₀‖ ≤ δ₀ → ‖b' - b₀‖ ≤ δ₀ → ∀ t ∈ Icc 0 Θ,
      ‖Xf b t - Xf b' t‖ ≤ C₁ * ‖b - b'‖ := by
    intro b b' hb hb' t ht
    have h1 := IsCutSolution.dist_le hG hm hrc (hXcut b hb) (hXcut b' hb') ht.1
    have h2 := hd0 b b' hb hb'
    have h3 : Real.exp (cutK G m rc * t) ≤ Real.exp (cutK G m rc * Θ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hKc.le)
    calc ‖Xf b t - Xf b' t‖ ≤ ‖Xf b 0 - Xf b' 0‖ * Real.exp (cutK G m rc * t) := h1
      _ ≤ ((1 + Lp) * ‖b - b'‖) * Real.exp (cutK G m rc * Θ) :=
          mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity)
      _ = C₁ * ‖b - b'‖ := by rw [hC₁def]; ring
  -- the base solution is the member of `b₀`
  obtain ⟨B, -, hB⟩ := exists_bound_Iic_of_tendsto (W := fun t => p t - a)
    (fun t ht => ((hp t (le_trans (mem_Iic.mp ht) hΘ)).sub_const a).continuousAt.continuousWithinAt)
    (by
      have h := hlim.sub_const a
      rwa [sub_self] at h)
  obtain ⟨Vb, hVbdef⟩ : ∃ Vb, Vb = max B (2 * forceConst G (κ / 2) m / R) := ⟨_, rfl⟩
  have hbase_past : ∀ t, t ≤ 0 → q t = (Xf b₀ t).1 ∧ p t = (Xf b₀ t).2 :=
    past_unique (G := G) (κ := κ / 2) (R := R) (m := m) (q := q) (p := p)
      (q' := fun s => (Xf b₀ s).1) (p' := fun s => (Xf b₀ s).2) (a := a)
      (fun t ht => hq t (ht.trans hΘ)) (fun t ht => hp t (ht.trans hΘ))
      (fun t _ => hXq b₀ hb₀ t) (hXp_past b₀ hb₀) hG hm hκ2 hR hsep0 (hXsep b₀ hb₀) hlim
      (hXlim b₀ hb₀) (Vb := Vb)
      (fun t ht => (hB t ht).trans (by rw [hVbdef]; exact le_max_left _ _))
      (fun t ht => (hXvel b₀ hb₀ t ht).trans (by rw [hVbdef]; exact le_max_right _ _)) hL
      (hq0.trans (hX0 b₀ hb₀).symm)
  have hbase_cut : ∀ t ∈ Icc 0 Θ,
      HasDerivAt (fun s => ((q s, p s) : PS n)) (cutField G m rc (q t, p t)) t := by
    intro t ht
    have h := (hq t ht.2).prodMk (hp t ht.2)
    have hs : ∀ i j, i ≠ j → rc ≤ ‖q t j - q t i‖ := fun i j hij => by
      have := hfree t ht i j hij
      linarith
    unfold cutField
    rw [accelCut_eq hs]
    exact h
  have hbase_fut : ∀ t ∈ Icc 0 Θ, ((q t, p t) : PS n) = Xf b₀ t := by
    have h0 : ((q 0, p 0) : PS n) = Xf b₀ 0 := by
      obtain ⟨h1, h2⟩ := hbase_past 0 le_rfl
      exact Prod.ext h1 h2
    exact eq_of_future_of_lipschitz (v := fun _ => cutField G m rc) (K := cutK G m rc)
      (a := 0) (b := Θ) hKc.le (fun _ _ x y => cutField_lipschitz hG hm hrc x y)
      (X := fun s => ((q s, p s) : PS n)) (Y := Xf b₀) hbase_cut
      (fun t _ => hXcut b₀ hb₀ t) h0
  have hbase : ∀ t, t ≤ Θ → (Xf b₀ t).1 = q t ∧ (Xf b₀ t).2 = p t := by
    intro t ht
    rcases le_total t 0 with h0 | h0
    · obtain ⟨h1, h2⟩ := hbase_past t h0
      exact ⟨h1.symm, h2.symm⟩
    · have h := hbase_fut t ⟨h0, ht⟩
      exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  -- the radius
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min δ₀ (min (r / (8 * C₁)) (κ / 32)) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    rw [hδdef]
    exact lt_min hδ₀ (lt_min (by positivity) (by positivity))
  have hδδ₀ : δ ≤ δ₀ := by rw [hδdef]; exact min_le_left _ _
  have hδr : 8 * C₁ * δ ≤ r := by
    have h1 : δ ≤ r / (8 * C₁) := by
      rw [hδdef]; exact (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hδκ : 32 * δ ≤ κ := by
    have h1 : δ ≤ κ / 32 := by
      rw [hδdef]; exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hCδ : 0 ≤ C₁ * δ := mul_nonneg hC₁pos.le hδpos.le
  have hbδ : ‖b₀ - b₀‖ ≤ δ := by rw [sub_self, norm_zero]; exact hδpos.le
  -- the members stay close to the base solution, hence separated
  have hclose : ∀ b, ‖b - b₀‖ ≤ δ → ∀ t ∈ Icc 0 Θ,
      ‖(Xf b t).1 - q t‖ ≤ C₁ * ‖b - b₀‖ ∧ ‖(Xf b t).2 - p t‖ ≤ C₁ * ‖b - b₀‖ := by
    intro b hb t ht
    have h := hdist b b₀ (hb.trans hδδ₀) hb₀ t ht
    obtain ⟨h1, h2⟩ := hbase t ht.2
    rw [← h1, ← h2]
    exact ⟨(norm_fst_le (Xf b t - Xf b₀ t)).trans h, (norm_snd_le (Xf b t - Xf b₀ t)).trans h⟩
  have hsepfut : ∀ b, ‖b - b₀‖ ≤ δ → ∀ t ∈ Icc 0 Θ, ∀ i j, i ≠ j →
      r ≤ ‖(Xf b t).1 j - (Xf b t).1 i‖ := by
    intro b hb t ht i j hij
    have h1 := (hclose b hb t ht).1
    have h2 := hfree t ht i j hij
    have h3 := norm_coord_sub_le ((Xf b t).1 - q t) i j
    have h4 : C₁ * ‖b - b₀‖ ≤ C₁ * δ := mul_le_mul_of_nonneg_left hb hC₁pos.le
    have h5 := norm_sub_le ((Xf b t).1 j - (Xf b t).1 i)
      (((Xf b t).1 - q t) j - ((Xf b t).1 - q t) i)
    have e : (Xf b t).1 j - (Xf b t).1 i - (((Xf b t).1 - q t) j - ((Xf b t).1 - q t) i)
        = q t j - q t i := by
      simp only [Pi.sub_apply]
      abel
    rw [e] at h5
    linarith
  have hXp : ∀ b, ‖b - b₀‖ ≤ δ → ∀ t, t ≤ Θ →
      HasDerivAt (fun s => (Xf b s).2) (accel G m (Xf b t).1) t := by
    intro b hb t ht
    rcases le_total t 0 with h0 | h0
    · exact hXp_past b (hb.trans hδδ₀) t h0
    · have h := (hXcut b (hb.trans hδδ₀)).hasDerivAt_snd t
      have hs : ∀ i j, i ≠ j → rc ≤ ‖(Xf b t).1 j - (Xf b t).1 i‖ :=
        fun i j hij => hrcr.trans (hsepfut b hb t ⟨h0, ht⟩ i j hij)
      rw [accelCut_eq hs] at h
      exact h
  -- the members
  have hmem : ∀ b, ‖b - b₀‖ ≤ δ →
      (Xf b 0).1 = b ∧
      (∀ t, t ≤ Θ → HasDerivAt (fun s => (Xf b s).1) (Xf b t).2 t ∧
        HasDerivAt (fun s => (Xf b s).2) (accel G m (Xf b t).1) t) ∧
      Tendsto (fun s => (Xf b s).2) atBot (𝓝 a) ∧
      (∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ / 2 * (R + |t|) ≤ ‖(Xf b t).1 j - (Xf b t).1 i‖) ∧
      (∀ t, t ≤ 0 → ‖(Xf b t).2 - a‖ ≤ 2 * forceConst G (κ / 2) m / R) ∧
      (∀ t ∈ Icc 0 Θ, ∀ i j, i ≠ j → r ≤ ‖(Xf b t).1 j - (Xf b t).1 i‖) ∧
      (∀ t ∈ Icc 0 Θ, ‖(Xf b t).1 - q t‖ ≤ 2 * C₁ * ‖b - b₀‖ ∧
        ‖(Xf b t).2 - p t‖ ≤ 2 * C₁ * ‖b - b₀‖) := by
    intro b hb
    have hb' := hb.trans hδδ₀
    refine ⟨hX0 b hb', fun t ht => ⟨hXq b hb' t, hXp b hb t ht⟩, hXlim b hb', hXsep b hb',
      hXvel b hb', hsepfut b hb, fun t ht => ?_⟩
    obtain ⟨h1, h2⟩ := hclose b hb t ht
    have h3 : 0 ≤ C₁ * ‖b - b₀‖ := mul_nonneg hC₁pos.le (norm_nonneg _)
    exact ⟨by linarith, by linarith⟩
  have hpair : ∀ b b', ‖b - b₀‖ ≤ δ → ‖b' - b₀‖ ≤ δ → ∀ t ∈ Icc 0 Θ,
      ‖(Xf b' t).1 - (Xf b t).1‖ + ‖(Xf b' t).2 - (Xf b t).2‖ ≤ 2 * C₁ * ‖b' - b‖ := by
    intro b b' hb hb' t ht
    have h := hdist b' b (hb'.trans hδδ₀) (hb.trans hδδ₀) t ht
    have h1 : ‖(Xf b' t).1 - (Xf b t).1‖ ≤ ‖Xf b' t - Xf b t‖ := norm_fst_le (Xf b' t - Xf b t)
    have h2 : ‖(Xf b' t).2 - (Xf b t).2‖ ≤ ‖Xf b' t - Xf b t‖ := norm_snd_le (Xf b' t - Xf b t)
    linarith
  -- the uniform first variation
  have hT0 : 0 ≤ taylorK G (κ / 2) m := by
    unfold taylorK
    positivity
  obtain ⟨Ch, hChdef⟩ : ∃ Ch, Ch = (2 * taylorK G (κ / 2) m / R
      + G * (∑ j, m j) * (96 * C₁ ^ 2 / (r / 2) ^ 4))
      * Real.exp (cutK G m (2 * (r / 2)) * Θ) := ⟨_, rfl⟩
  have hCh0 : 0 ≤ Ch := by rw [hChdef]; positivity
  have hH2u : ∀ b b', ‖b - b₀‖ ≤ δ → ‖b' - b₀‖ ≤ δ → ∀ Y Y' : ℝ → Fin n → Pt,
      (∀ t, t ≤ Θ → HasDerivAt Y (Y' t) t ∧
        HasDerivAt Y' (accelD G m (Xf b t).1 (Y t)) t) →
      Tendsto Y' atBot (𝓝 0) → Y 0 = b' - b →
      ∀ t ∈ Icc 0 Θ, ‖(Xf b' t).1 - (Xf b t).1 - Y t‖ + ‖(Xf b' t).2 - (Xf b t).2 - Y' t‖
        ≤ 2 * Ch * ‖b' - b‖ ^ 2 := by
    intro b b' hb hb' Y Y' hY hYlim hY0 t ht
    have hbδ₀ := hb.trans hδδ₀
    have hb'δ₀ := hb'.trans hδδ₀
    have hbb : ‖b' - b‖ ≤ 2 * δ := by
      have e : b' - b = (b' - b₀) - (b - b₀) := by abel
      rw [e]
      exact (norm_sub_le _ _).trans (by linarith)
    have hd : 2 * (C₁ * ‖b' - b‖) ≤ r / 2 := by
      have h1 : C₁ * ‖b' - b‖ ≤ C₁ * (2 * δ) := mul_le_mul_of_nonneg_left hbb hC₁pos.le
      linarith
    have e0 : (Xf b' 0).1 - (Xf b 0).1 = b' - b := by rw [hX0 b' hb'δ₀, hX0 b hbδ₀]
    have hsm : 8 * ‖(Xf b' 0).1 - (Xf b 0).1‖ ≤ κ / 2 := by
      rw [e0]
      linarith
    have key : ‖(Xf b' t).1 - (Xf b t).1 - Y t‖
          ≤ (2 * taylorK G (κ / 2) m * ‖(Xf b' 0).1 - (Xf b 0).1‖ ^ 2 / R
            + G * (∑ j, m j) * (96 * (C₁ * ‖b' - b‖) ^ 2 / (r / 2) ^ 4))
            * Real.exp (cutK G m (2 * (r / 2)) * Θ) ∧
        ‖(Xf b' t).2 - (Xf b t).2 - Y' t‖
          ≤ (2 * taylorK G (κ / 2) m * ‖(Xf b' 0).1 - (Xf b 0).1‖ ^ 2 / R
            + G * (∑ j, m j) * (96 * (C₁ * ‖b' - b‖) ^ 2 / (r / 2) ^ 4))
            * Real.exp (cutK G m (2 * (r / 2)) * Θ) :=
      beam_taylor_upto (G := G) (κ := κ / 2) (R := R) (m := m)
        (q := fun s => (Xf b s).1) (p := fun s => (Xf b s).2)
        (q' := fun s => (Xf b' s).1) (p' := fun s => (Xf b' s).2) (Y := Y) (Y' := Y') (a := a)
        (Θ := Θ) (ρ := r / 2) (d := C₁ * ‖b' - b‖)
        (fun s _ => hXq b hbδ₀ s) (hXp b hb) (fun s _ => hXq b' hb'δ₀ s) (hXp b' hb')
        (fun s hs => (hY s hs).1) (fun s hs => (hY s hs).2) hG hm hκ2 hR (half_pos hr)
        (hXsep b hbδ₀) (hXsep b' hb'δ₀)
        (fun s hs i j hij => by
          have := hsepfut b hb s hs i j hij
          linarith)
        (fun s hs => (norm_fst_le (Xf b' s - Xf b s)).trans (hdist b' b hb'δ₀ hbδ₀ s hs)) hd
        (hXlim b hbδ₀) (hXlim b' hb'δ₀) hYlim (hY0.trans e0.symm) hL hsm t ht
    have e : (2 * taylorK G (κ / 2) m * ‖(Xf b' 0).1 - (Xf b 0).1‖ ^ 2 / R
        + G * (∑ j, m j) * (96 * (C₁ * ‖b' - b‖) ^ 2 / (r / 2) ^ 4))
        * Real.exp (cutK G m (2 * (r / 2)) * Θ) = Ch * ‖b' - b‖ ^ 2 := by
      rw [e0, hChdef]
      ring
    rw [e] at key
    obtain ⟨k1, k2⟩ := key
    linarith
  -- the first variation at the base solution
  have hH2 : ∀ b, ‖b - b₀‖ ≤ δ → ∀ Y Y' : ℝ → Fin n → Pt,
      (∀ t, t ≤ Θ → HasDerivAt Y (Y' t) t ∧ HasDerivAt Y' (accelD G m (q t) (Y t)) t) →
      Tendsto Y' atBot (𝓝 0) → Y 0 = b - b₀ →
      ∀ t ∈ Icc 0 Θ, ‖(Xf b t).1 - q t - Y t‖ + ‖(Xf b t).2 - p t - Y' t‖
        ≤ 2 * Ch * ‖b - b₀‖ ^ 2 := by
    intro b hb Y Y' hY hYlim hY0 t ht
    have h := hH2u b₀ b hbδ hb Y Y'
      (fun s hs => ⟨(hY s hs).1, by rw [(hbase s hs).1]; exact (hY s hs).2⟩) hYlim hY0 t ht
    rw [(hbase t ht.2).1, (hbase t ht.2).2] at h
    exact h
  -- Jacobi fields along the members
  have hJex : ∀ b, ‖b - b₀‖ ≤ δ → ∀ h : Fin n → Pt, ∃ Y Y' : ℝ → Fin n → Pt,
      (∀ t, t ≤ Θ → HasDerivAt Y (Y' t) t ∧
        HasDerivAt Y' (accelD G m (Xf b t).1 (Y t)) t) ∧
      Y 0 = h ∧ Tendsto Y' atBot (𝓝 0) := fun b hb h =>
    exists_jacobi_field_upto (G := G) (κ := κ / 2) (R := R) (m := m)
      (q := fun s => (Xf b s).1) (Θ := Θ) (r := r) hG hm hκ2 hR hr hΘ
      (hXqc b (hb.trans hδδ₀)) (hXsep b (hb.trans hδδ₀)) (hsepfut b hb) hL h
  have hD : ∀ b, ‖b - b₀‖ ≤ δ → ∃ D : (Fin n → Pt) →ₗ[ℝ] PS n,
      (∀ Y Y' : ℝ → Fin n → Pt,
        (∀ t, t ≤ Θ → HasDerivAt Y (Y' t) t ∧
          HasDerivAt Y' (accelD G m (Xf b t).1 (Y t)) t) →
        Tendsto Y' atBot (𝓝 0) → ((Y Θ, Y' Θ) : PS n) = D (Y 0)) ∧
      ∀ b', ‖b' - b₀‖ ≤ δ →
        ‖(Xf b' Θ).1 - (Xf b Θ).1 - (D (b' - b)).1‖
          + ‖(Xf b' Θ).2 - (Xf b Θ).2 - (D (b' - b)).2‖ ≤ 2 * Ch * ‖b' - b‖ ^ 2 := by
    intro b hb
    obtain ⟨D, hDu⟩ := exists_jacobi_map (G := G) (κ := κ / 2) (R := R) (m := m)
      (q := fun s => (Xf b s).1) (Θ := Θ) (r := r) hG hm hκ2 hR hr hΘ
      (hXqc b (hb.trans hδδ₀)) (hXsep b (hb.trans hδδ₀)) (hsepfut b hb) hL
    refine ⟨D, hDu, fun b' hb' => ?_⟩
    obtain ⟨Y, Y', hY, hY0, hYlim⟩ := hJex b hb (b' - b)
    have h4 := hH2u b b' hb hb' Y Y' hY hYlim hY0 Θ ⟨hΘ, le_rfl⟩
    have h5 := hDu Y Y' hY hYlim
    rw [hY0] at h5
    rw [← h5]
    exact h4
  exact ⟨δ, 2 * C₁, 2 * Ch, hδpos, hδδ₀, by positivity, by positivity,
    fun b t => (Xf b t).1, fun b t => (Xf b t).2, hbase, hmem, hpair, hH2u, hH2, hJex, hD⟩

end CollinearScattering
