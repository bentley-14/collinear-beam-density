import CollinearScattering.MVBridge
import CollinearScattering.EulerExclusion
import CollinearScattering.CentralConfigs

/-!
# The limiting shape of the ejections of Maderna and Venturelli

`MVBridge.ejection_of_MV` gives, from Theorem 1.1 of Maderna and Venturelli, motions with every
field of `IsEjection` except the limiting configuration `shape`. This file supplies the limiting
configuration from one classical theorem on total collision, stated as a hypothesis
(`ClassicalShapeClustering`), and identifies it.

* `Ej`: the hypotheses on a motion (every field of `IsEjection` except `shape`, centre of mass and
  total momentum zero). (D1) to (D5) of `LagrangeEjection.lean` for such a motion: `Ej.newtonAt`,
  `Ej.v_nonneg`, `Ej.tendsto_reducedTime`, `Ej.G_nonneg`.
* `CCζ`: the values of `ζ = Z₂ / Z₁` at the central configurations of three equal masses:
  `0` (body `1` in the middle), `-√3` (body `0` in the middle), `√3` (body `2` in the middle),
  `-i` (`lagrange0`) and `i` (`lagrangeMirror`) (`zeta_lagrange0`, `zeta_lagrangeMirror`,
  `zeta_euler_mid1`, `zeta_euler_mid0`, `zeta_euler_mid2`; `zeta_central_mem`: every central
  configuration of unit size has `ζ ∈ CCζ`, from `CentralConfigs.central_classification`).
* `ClassicalShapeClustering`: the classical theorem on total collision, a hypothesis in this file,
  proved for pairwise distinct outgoing velocities in `ClusteringBridge.lean`
  (`classicalShapeClusteringDistinct`).
* (S1) `exists_tendsto_CC`: if `ζ` approaches the finite set `CCζ`, it converges to one of its
  points (the image of `(0, u]` is connected and the points of `CCζ` are `1` apart).
* (S2) `Ej.tendsto_Lplus`, `Ej.tendsto_Eplus`: with `ζ → -i` (resp. `ζ → 0`) the reduced state
  tends to `Lplus` (resp. `Eplus`).
* (S3) `Ej.dir_tendsto_lagrange`, `Ej.dir_tendsto_euler`: in both cases the direction of `Z₁`
  converges (finite spin).
* `Ej.shape_of_limits`: the limits of `ζ` and of the direction of `Z₁` give the limiting
  configuration. `Ej.map`, `Ej.perm`: reflections and relabellings of the bodies.
* (S4) `Ej.classification`, `shape_limit_classification`, `ejection_coverage_of_MV`.
-/

namespace CollinearScattering.ShapeLimit

open Set Filter Topology Reduced LagrangeEjection

noncomputable section

/-! ## The hypotheses on the motion -/

/-- A motion of three unit masses (`G = 1`) with every field of `IsEjection` except the limiting
configuration, and with centre of mass and total momentum zero for positive time (the output of
`MVBridge.ejection_of_MV`). -/
structure Ej (q p : ℝ → Fin 3 → Pt) (b : Fin 3 → Pt) : Prop where
  ns : MVBridge.IsEjectionNoShape 1 (fun _ => 1) q p b
  mom : ∀ t > 0, ∑ i, p t i = 0
  cm : ∀ t > 0, ∑ i, q t i = 0

namespace Ej

variable {q p : ℝ → Fin 3 → Pt} {b : Fin 3 → Pt}

theorem newtonAt (h : Ej q p b) {t : ℝ} (ht : 0 < t) : NewtonAt q p t := by
  have hQ := h.cm t ht
  rw [Fin.sum_univ_three] at hQ
  exact ⟨h.ns.collisionFree t ht, h.ns.velocity t ht, h.ns.newton t ht, hQ⟩

lemma tendsto_jacobi_zero (h : Ej q p b) :
    Tendsto (jacobiZ₁ q) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (jacobiZ₂ q) (𝓝[>] 0) (𝓝 0) := by
  have hc : ∀ i, Tendsto (fun t => toC (q t i)) (𝓝[>] 0) (𝓝 0) := by
    intro i
    have h1 := (toCL.continuous.tendsto 0).comp (h.ns.collision i)
    rw [map_zero] at h1
    exact h1
  constructor
  · have h1 : Tendsto (fun t => (b0 : ℂ) * (toC (q t 2) - toC (q t 0))) (𝓝[>] 0)
        (𝓝 ((b0 : ℂ) * (0 - 0))) := ((hc 2).sub (hc 0)).const_mul _
    rw [sub_zero, mul_zero] at h1
    exact h1
  · have h1 : Tendsto (fun t => (a0 : ℂ) * toC (q t 1)) (𝓝[>] 0) (𝓝 ((a0 : ℂ) * 0)) :=
      (hc 1).const_mul _
    rw [mul_zero] at h1
    exact h1

/-- (D2) for `Ej`. -/
theorem v_monotoneOn (h : Ej q p b)
    (hG : ∀ t > 0,
      0 ≤ (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).G) :
    MonotoneOn
      (fun t => (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).v)
      (Ioi 0) := by
  have hd : ∀ t, 0 < t → HasDerivAt
      (fun u => (toState (jacobiZ₁ q u) (jacobiZ₂ q u) (jacobiZ₁ p u) (jacobiZ₂ p u)).v)
      ((bigR (jacobiZ₁ q t) (jacobiZ₂ q t))⁻¹
        * rate (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t))) t :=
    fun t ht => (flowAt_of_newtonAt (h.newtonAt ht)).hasDerivAt_v
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' : 0 < t := interior_subset ht
    rw [(hd t ht').deriv]
    exact mul_nonneg (inv_nonneg.mpr (bigR_pos _ (h.newtonAt ht').Z₁_ne_zero).le)
      (rate_nonneg _ (hG t ht'))

/-- (D2) for `Ej`. -/
theorem v_nonneg (h : Ej q p b)
    (hG : ∀ t > 0,
      0 ≤ (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).G)
    {t : ℝ} (ht : 0 < t) :
    0 ≤ (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).v := by
  by_contra hneg
  push_neg at hneg
  have hN : ∀ s, 0 < s → NewtonAt q p s := fun s hs => h.newtonAt hs
  have hmono := h.v_monotoneOn hG
  have hsd : ∀ s ∈ Ioc 0 t, HasDerivAt (fun u => size (jacobiZ₁ q u) (jacobiZ₂ q u))
      ((toState (jacobiZ₁ q s) (jacobiZ₂ q s) (jacobiZ₁ p s) (jacobiZ₂ p s)).v
        * size (jacobiZ₁ q s) (jacobiZ₂ q s) / bigR (jacobiZ₁ q s) (jacobiZ₂ q s)) s :=
    fun s hs => hasDerivAt_size' (hN s hs.1).hasDerivAt_Z₁ (hN s hs.1).hasDerivAt_Z₂
      (hN s hs.1).Z₁_ne_zero
  have hanti : AntitoneOn (fun u => size (jacobiZ₁ q u) (jacobiZ₂ q u)) (Ioc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 t)
    · exact fun s hs => (hsd s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hsd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(hsd s hs').deriv]
      have h0 := (hN s hs'.1).Z₁_ne_zero
      have hv : (toState (jacobiZ₁ q s) (jacobiZ₂ q s) (jacobiZ₁ p s) (jacobiZ₂ p s)).v
          ≤ (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).v :=
        hmono (mem_Ioi.mpr hs'.1) (mem_Ioi.mpr ht) hs'.2
      have h1 := size_pos (jacobiZ₂ q s) h0
      have h2 := bigR_pos (jacobiZ₂ q s) h0
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) h1.le) h2.le
  have hlim := tendsto_size_zero h.tendsto_jacobi_zero.1 h.tendsto_jacobi_zero.2
  have hpos := size_pos (jacobiZ₂ q t) (hN t ht).Z₁_ne_zero
  have hge : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      size (jacobiZ₁ q t) (jacobiZ₂ q t) ≤ size (jacobiZ₁ q s) (jacobiZ₂ q s) := by
    filter_upwards [Ioc_mem_nhdsGT ht] with s hs
    exact hanti hs ⟨ht, le_rfl⟩ hs.2
  have hle := ge_of_tendsto hlim hge
  linarith

/-- (D3) for `Ej`. -/
theorem tendsto_reducedTime (h : Ej q p b)
    (hG : ∀ t > 0,
      0 ≤ (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).G)
    {θ : ℝ → ℝ}
    (hθ : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt θ (bigR (jacobiZ₁ q t) (jacobiZ₂ q t))⁻¹ t) :
    Tendsto θ (𝓝[>] 0) atBot := by
  have hN : ∀ s, 0 < s → NewtonAt q p s := fun s hs => h.newtonAt hs
  have hmono := h.v_monotoneOn hG
  obtain ⟨C, hC⟩ : ∃ C, C = 3 / 2
      * (toState (jacobiZ₁ q 1) (jacobiZ₂ q 1) (jacobiZ₁ p 1) (jacobiZ₂ p 1)).v + 1 := ⟨_, rfl⟩
  have hCpos : 0 < C := by
    have := h.v_nonneg hG one_pos
    linarith
  have hRd : ∀ s, 0 < s → HasDerivAt (fun u => bigR (jacobiZ₁ q u) (jacobiZ₂ q u))
      (3 / 2 * (toState (jacobiZ₁ q s) (jacobiZ₂ q s) (jacobiZ₁ p s) (jacobiZ₂ p s)).v) s :=
    fun s hs => hasDerivAt_bigR (hN s hs).hasDerivAt_Z₁ (hN s hs).hasDerivAt_Z₂
      (hN s hs).Z₁_ne_zero
  have hRlim : Tendsto (fun u => bigR (jacobiZ₁ q u) (jacobiZ₂ q u)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_bigR_zero h.tendsto_jacobi_zero.1 h.tendsto_jacobi_zero.2
  have hd1 : ∀ s ∈ Ioc (0 : ℝ) 1,
      HasDerivAt (fun u => C * u - bigR (jacobiZ₁ q u) (jacobiZ₂ q u))
        (C - 3 / 2
          * (toState (jacobiZ₁ q s) (jacobiZ₂ q s) (jacobiZ₁ p s) (jacobiZ₂ p s)).v) s :=
    fun s hs => (((hasDerivAt_id' s).const_mul C).sub (hRd s hs.1)).congr_deriv (by ring)
  have hmono1 : MonotoneOn (fun u => C * u - bigR (jacobiZ₁ q u) (jacobiZ₂ q u)) (Ioc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
    · exact fun s hs => (hd1 s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hd1 s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(hd1 s hs').deriv]
      have hv : (toState (jacobiZ₁ q s) (jacobiZ₂ q s) (jacobiZ₁ p s) (jacobiZ₂ p s)).v
          ≤ (toState (jacobiZ₁ q 1) (jacobiZ₂ q 1) (jacobiZ₁ p 1) (jacobiZ₂ p 1)).v :=
        hmono (mem_Ioi.mpr hs'.1) (mem_Ioi.mpr one_pos) hs'.2
      linarith
  have hRle : ∀ s ∈ Ioc (0 : ℝ) 1, bigR (jacobiZ₁ q s) (jacobiZ₂ q s) ≤ C * s := by
    intro s hs
    have hl : Tendsto (fun u => C * u - bigR (jacobiZ₁ q u) (jacobiZ₂ q u)) (𝓝[>] 0)
        (𝓝 (C * 0 - 0)) :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul C).sub hRlim
    have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), C * u - bigR (jacobiZ₁ q u) (jacobiZ₂ q u)
        ≤ C * s - bigR (jacobiZ₁ q s) (jacobiZ₂ q s) := by
      filter_upwards [Ioc_mem_nhdsGT hs.1] with u hu
      exact hmono1 ⟨hu.1, hu.2.trans hs.2⟩ hs hu.2
    have h1 := le_of_tendsto hl hev
    linarith
  have hd2 : ∀ s ∈ Ioc (0 : ℝ) 1, HasDerivAt (fun u => θ u - C⁻¹ * Real.log u)
      ((bigR (jacobiZ₁ q s) (jacobiZ₂ q s))⁻¹ - C⁻¹ * s⁻¹) s :=
    fun s hs => (hθ s (mem_Ioi.mpr hs.1)).sub ((Real.hasDerivAt_log hs.1.ne').const_mul C⁻¹)
  have hmono2 : MonotoneOn (fun u => θ u - C⁻¹ * Real.log u) (Ioc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
    · exact fun s hs => (hd2 s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hd2 s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(hd2 s hs').deriv]
      have hR := bigR_pos (jacobiZ₂ q s) (hN s hs'.1).Z₁_ne_zero
      have h1 : (C * s)⁻¹ ≤ (bigR (jacobiZ₁ q s) (jacobiZ₂ q s))⁻¹ := inv_anti₀ hR (hRle s hs')
      rw [mul_inv] at h1
      linarith
  have hup : ∀ s ∈ Ioc (0 : ℝ) 1, θ s ≤ θ 1 + C⁻¹ * Real.log s := by
    intro s hs
    have h1 : θ s - C⁻¹ * Real.log s ≤ θ 1 - C⁻¹ * Real.log 1 :=
      hmono2 hs ⟨one_pos, le_rfl⟩ hs.2
    rw [Real.log_one, mul_zero, sub_zero] at h1
    linarith
  have hlog : Tendsto (fun s => θ 1 + C⁻¹ * Real.log s) (𝓝[>] 0) atBot :=
    tendsto_atBot_add_const_left _ _
      (Real.tendsto_log_nhdsGT_zero.const_mul_atBot (inv_pos.mpr hCpos))
  refine tendsto_atBot_mono' _ ?_ hlog
  filter_upwards [Ioc_mem_nhdsGT one_pos] with s hs using hup s hs

/-- (D5) for `Ej`: the energy relation is nonnegative when the outgoing velocities are
distinct. -/
theorem G_nonneg (h : Ej q p b) (hdist : ∀ i j, i ≠ j → b i ≠ b j) {t : ℝ} (ht : 0 < t) :
    0 ≤ (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).G := by
  have hN : ∀ s, 0 < s → NewtonAt q p s := fun s hs => h.newtonAt hs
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
        / size (jacobiZ₁ q s) (jacobiZ₂ q s)
      = energy (jacobiZ₁ q s) (jacobiZ₂ q s) (jacobiZ₁ p s) (jacobiZ₂ p s) := by
    intro s hs
    have h0 := (hN s hs).Z₁_ne_zero
    rw [toState_G (V₁ := jacobiZ₁ p s) (V₂ := jacobiZ₂ p s) h0 (hN s hs).A_ne_zero
      (hN s hs).B_ne_zero, mul_assoc,
      mul_div_cancel_left₀ _ (State.N_pos _).ne',
      mul_div_cancel_left₀ _ (size_pos (jacobiZ₂ q s) h0).ne']
  have hlow : ∀ s, 0 < s →
      -(‖q s 2 - q s 0‖⁻¹ + ‖q s 1 - q s 0‖⁻¹ + ‖q s 1 - q s 2‖⁻¹)
        ≤ energy (jacobiZ₁ q s) (jacobiZ₂ q s) (jacobiZ₁ p s) (jacobiZ₂ p s) := by
    intro s hs
    have hA : ‖(a0 : ℂ) * jacobiZ₂ q s + b0 * jacobiZ₁ q s‖ = ‖q s 1 - q s 0‖ := by
      rw [(hN s hs).jacobi_A, ← map_sub toC, abs_toC]
    have hB : ‖(a0 : ℂ) * jacobiZ₂ q s - b0 * jacobiZ₁ q s‖ = ‖q s 1 - q s 2‖ := by
      rw [(hN s hs).jacobi_B, ← map_sub toC, abs_toC]
    have hZ : ‖jacobiZ₁ q s‖ = b0 * ‖q s 2 - q s 0‖ := by
      unfold jacobiZ₁
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos b0_pos, ← map_sub toC, abs_toC]
    have h1 : 0 ≤ Complex.normSq (jacobiZ₁ p s) + Complex.normSq (jacobiZ₂ p s) :=
      add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    have h2 : b0 / (b0 * ‖q s 2 - q s 0‖) = ‖q s 2 - q s 0‖⁻¹ := by
      rw [div_mul_eq_div_div, div_self b0_pos.ne', one_div]
    unfold energy
    rw [hA, hB, hZ, h2, one_div, one_div]
    linarith
  have hsep : ∀ i j, i ≠ j → Tendsto (fun s => ‖q s i - q s j‖⁻¹) atTop (𝓝 0) := by
    intro i j hij
    have h1 := tendsto_norm_atTop_of_tendsto_deriv (d := fun s => q s i - q s j)
      (d' := fun s => p s i - p s j) (w := b i - b j)
      (fun s hs => (h.ns.velocity s hs i).sub (h.ns.velocity s hs j))
      ((h.ns.outgoing i).sub (h.ns.outgoing j)) (sub_ne_zero.mpr (hdist i j hij))
    exact tendsto_inv_atTop_zero.comp h1
  have hU : Tendsto (fun s => -(‖q s 2 - q s 0‖⁻¹ + ‖q s 1 - q s 0‖⁻¹ + ‖q s 1 - q s 2‖⁻¹))
      atTop (𝓝 0) := by
    have h1 := (((hsep 2 0 (by decide)).add (hsep 1 0 (by decide))).add
      (hsep 1 2 (by decide))).neg
    rw [add_zero, add_zero, neg_zero] at h1
    exact h1
  have hE0 : 0 ≤ energy (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t) := by
    refine le_of_tendsto hU ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hts : (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).G
          / (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).N
          / size (jacobiZ₁ q t) (jacobiZ₂ q t)
        = (toState (jacobiZ₁ q s) (jacobiZ₂ q s) (jacobiZ₁ p s) (jacobiZ₂ p s)).G
          / (toState (jacobiZ₁ q s) (jacobiZ₂ q s) (jacobiZ₁ p s) (jacobiZ₂ p s)).N
          / size (jacobiZ₁ q s) (jacobiZ₂ q s) := eq_of_hasDerivAt_zero_pos hEd ht hs
    rw [← hE t ht, hts, hE s hs]
    exact hlow s hs
  have h0 := (hN t ht).Z₁_ne_zero
  rw [toState_G (V₁ := jacobiZ₁ p t) (V₂ := jacobiZ₂ p t) h0 (hN t ht).A_ne_zero
    (hN t ht).B_ne_zero]
  exact mul_nonneg (mul_nonneg (State.N_pos _).le (size_pos (jacobiZ₂ q t) h0).le) hE0

lemma tendsto_re_im {f : ℝ → ℂ} {c : ℂ} (hf : Tendsto f (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t => (f t).re) (𝓝[>] 0) (𝓝 c.re) ∧
      Tendsto (fun t => (f t).im) (𝓝[>] 0) (𝓝 c.im) :=
  ⟨(Complex.continuous_re.tendsto _).comp hf, (Complex.continuous_im.tendsto _).comp hf⟩

/-- **(S2), Lagrange.** If `ζ → -i`, the reduced state tends to the Lagrange ejection point. -/
theorem tendsto_Lplus (h : Ej q p b) (hdist : ∀ i j, i ≠ j → b i ≠ b j)
    (hζ : Tendsto (fun t => jacobiZ₂ q t / jacobiZ₁ q t) (𝓝[>] 0) (𝓝 (-Complex.I))) :
    TendstoState (fun t => toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t))
      (𝓝[>] 0) Lplus := by
  have hG := fun t (ht : t > 0) => h.G_nonneg hdist ht
  have hN : ∀ t ∈ Ioi (0 : ℝ), NewtonAt q p t := fun t ht => h.newtonAt ht
  obtain ⟨θ, y, ρ, -, -, hθd, -, -, -, -⟩ :=
    exists_reduced_time_on isOpen_Ioi (convex_Ioi 0) (mem_Ioi.mpr one_pos) hN
  have hθlim := h.tendsto_reducedTime hG hθd
  obtain ⟨hx, hy⟩ := tendsto_re_im hζ
  rw [Complex.neg_re, Complex.I_re, neg_zero] at hx
  rw [Complex.neg_im, Complex.I_im] at hy
  exact tendsto_Lplus_of_flow (k := fun t => (bigR (jacobiZ₁ q t) (jacobiZ₂ q t))⁻¹) (θ := θ)
    one_pos (fun t ht => flowAt_of_newtonAt (hN t ht.1))
    (fun t ht => inv_pos.mpr (bigR_pos _ (hN t ht.1).Z₁_ne_zero))
    (fun t ht => hθd t ht.1) hθlim (fun t ht => hG t ht.1)
    (fun t ht => h.v_nonneg hG ht.1) hx hy

/-- **(S2), Euler with body `1` in the middle.** If `ζ → 0`, the reduced state tends to the
Euler ejection point. -/
theorem tendsto_Eplus (h : Ej q p b) (hdist : ∀ i j, i ≠ j → b i ≠ b j)
    (hζ : Tendsto (fun t => jacobiZ₂ q t / jacobiZ₁ q t) (𝓝[>] 0) (𝓝 0)) :
    TendstoState (fun t => toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t))
      (𝓝[>] 0) Eplus := by
  have hG := fun t (ht : t > 0) => h.G_nonneg hdist ht
  have hN : ∀ t ∈ Ioi (0 : ℝ), NewtonAt q p t := fun t ht => h.newtonAt ht
  obtain ⟨θ, y, ρ, -, -, hθd, -, -, -, -⟩ :=
    exists_reduced_time_on isOpen_Ioi (convex_Ioi 0) (mem_Ioi.mpr one_pos) hN
  have hθlim := h.tendsto_reducedTime hG hθd
  obtain ⟨hx, hy⟩ := tendsto_re_im hζ
  rw [Complex.zero_re] at hx
  rw [Complex.zero_im] at hy
  exact EulerEjection.tendsto_Eplus_of_flow
    (k := fun t => (bigR (jacobiZ₁ q t) (jacobiZ₂ q t))⁻¹) (θ := θ)
    one_pos (fun t ht => flowAt_of_newtonAt (hN t ht.1))
    (fun t ht => inv_pos.mpr (bigR_pos _ (hN t ht.1).Z₁_ne_zero))
    (fun t ht => hθd t ht.1) hθlim (fun t ht => hG t ht.1)
    (fun t ht => h.v_nonneg hG ht.1) hx hy

/-- The shape coordinate is continuous for positive time. -/
lemma continuousOn_zeta (h : Ej q p b) :
    ContinuousOn (fun t => jacobiZ₂ q t / jacobiZ₁ q t) (Ioi 0) := fun _ ht =>
  ((h.newtonAt ht).hasDerivAt_Z₂.continuousAt.div (h.newtonAt ht).hasDerivAt_Z₁.continuousAt
    (h.newtonAt ht).Z₁_ne_zero).continuousWithinAt

end Ej

/-! ## (S1) Convergence of the shape to one central configuration -/

/-- The values of `ζ = Z₂ / Z₁` at the central configurations of three equal masses: `0` (Euler,
body `1` in the middle), `√3` (Euler, body `2` in the middle), `-√3` (Euler, body `0` in the
middle), `-i` (`lagrange0`), `i` (`lagrangeMirror`). -/
def CCζ : Set ℂ := {0, ((√3 : ℝ) : ℂ), -((√3 : ℝ) : ℂ), Complex.I, -Complex.I}

lemma one_le_dist_of_normSq {z w : ℂ} (h : 1 ≤ Complex.normSq (z - w)) : 1 ≤ dist z w := by
  rw [Complex.dist_eq, Complex.norm_def]
  calc (1 : ℝ) = √1 := Real.sqrt_one.symm
    _ ≤ _ := Real.sqrt_le_sqrt h

/-- Two distinct points of `CCζ` are at distance at least `1`. -/
lemma CCζ_sep {c c' : ℂ} (hc : c ∈ CCζ) (hc' : c' ∈ CCζ) (hne : c ≠ c') : 1 ≤ dist c c' := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3' := Real.sqrt_nonneg 3
  simp only [CCζ, mem_insert_iff, mem_singleton_iff] at hc hc'
  apply one_le_dist_of_normSq
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne
    | (simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.neg_re,
        Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.zero_re, Complex.zero_im]
       nlinarith)

/-- **(S1).** A function continuous on `(0, ∞)` whose distance to the finite set `CCζ` tends to
`0` at `0⁺` converges to one point of `CCζ`. (The points of `CCζ` are `1` apart; on `(0, u]` the
image is connected and lies within `1/3` of `CCζ`, so within `1/3` of one point.) -/
theorem exists_tendsto_CC {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0))
    (hcl : Tendsto (fun t => Metric.infDist (f t) CCζ) (𝓝[>] 0) (𝓝 0)) :
    ∃ c ∈ CCζ, Tendsto f (𝓝[>] 0) (𝓝 c) := by
  have hne : CCζ.Nonempty := ⟨0, by simp [CCζ]⟩
  have hev : ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ c ∈ CCζ, dist (f t) c < ε := by
    intro ε hε
    filter_upwards [hcl.eventually (gt_mem_nhds hε)] with t ht
    exact (Metric.infDist_lt_iff hne).mp ht
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hev (1 / 3) (by norm_num))
  have hu' : (0 : ℝ) < u := hu
  obtain ⟨c₀, hc₀, hd₀⟩ := hsub ⟨hu', le_rfl⟩
  have hS : IsPreconnected (f '' Ioc 0 u) :=
    isPreconnected_Ioc.image f (hf.mono fun t ht => ht.1)
  have hU : IsOpen (Metric.ball c₀ (1 / 3)) := Metric.isOpen_ball
  have hV : IsOpen {z : ℂ | 2 / 3 < dist z c₀} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hUV : Disjoint (Metric.ball c₀ (1 / 3)) {z : ℂ | 2 / 3 < dist z c₀} := by
    rw [Set.disjoint_left]
    intro z hz hz'
    have h1 : dist z c₀ < 1 / 3 := hz
    have h2 : 2 / 3 < dist z c₀ := hz'
    linarith
  have hcover : f '' Ioc 0 u ⊆ Metric.ball c₀ (1 / 3) ∪ {z : ℂ | 2 / 3 < dist z c₀} := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨c, hc, hd⟩ := hsub ht
    by_cases hcc : c = c₀
    · left
      rw [← hcc]
      exact hd
    · right
      have h1 := CCζ_sep hc hc₀ hcc
      have h2 := dist_triangle c (f t) c₀
      rw [dist_comm c (f t)] at h2
      show 2 / 3 < dist (f t) c₀
      linarith
  have hball : f '' Ioc 0 u ⊆ Metric.ball c₀ (1 / 3) :=
    hS.subset_left_of_subset_union hU hV hUV hcover ⟨f u, ⟨u, ⟨hu', le_rfl⟩, rfl⟩, hd₀⟩
  refine ⟨c₀, hc₀, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [hev (min ε (1 / 3)) (lt_min hε (by norm_num)), Ioc_mem_nhdsGT hu'] with t ht htu
  obtain ⟨c, hc, hd⟩ := ht
  have hb : dist (f t) c₀ < 1 / 3 := hball ⟨t, htu, rfl⟩
  have hm1 := min_le_left ε (1 / 3)
  have hm2 := min_le_right ε (1 / 3)
  by_cases hcc : c = c₀
  · rw [← hcc]
    linarith
  · exfalso
    have h1 := CCζ_sep hc hc₀ hcc
    have h2 := dist_triangle c (f t) c₀
    rw [dist_comm c (f t)] at h2
    linarith

/-! ## (S3) Finite spin: the direction of `Z₁` converges -/

section Spin

open GlobalGluing LagrangeSide

variable {q p : ℝ → Fin 3 → Pt} {b : Fin 3 → Pt}

/-- **(S3), Lagrange.** If `ζ → -i`, the direction of the first Jacobi vector converges at the
collision. In the rescaled time the reversed reduced orbit is a forward orbit in the box at
`Lminus` (the time reversal of `Lplus`), so its coordinate `b = Im β₁` decays exponentially and
is integrable; `dir Z₁` is transported by `exp (i ∫ b)` (`LagrangeSide.dir_transport`). -/
theorem Ej.dir_tendsto_lagrange (h : Ej q p b) (hdist : ∀ i j, i ≠ j → b i ≠ b j)
    (hζ : Tendsto (fun t => jacobiZ₂ q t / jacobiZ₁ q t) (𝓝[>] 0) (𝓝 (-Complex.I))) :
    ∃ w : ℂ, Tendsto (fun t => dir (jacobiZ₁ q t)) (𝓝[>] 0) (𝓝 w) := by
  have hG := fun t (ht : t > 0) => h.G_nonneg hdist ht
  have hN : ∀ t ∈ Ioi (0 : ℝ), NewtonAt q p t := fun t ht => h.newtonAt ht
  obtain ⟨θ, y, r, hmono, hθ1, hθd, hy, -, hyd, -⟩ :=
    exists_reduced_time_on isOpen_Ioi (convex_Ioi 0) (mem_Ioi.mpr (one_pos : (0 : ℝ) < 1)) hN
  have hbot : Tendsto θ (𝓝[>] 0) atBot := h.tendsto_reducedTime hG hθd
  have hθc : ContinuousOn θ (Ioi 0) := fun t ht => (hθd t ht).continuousAt.continuousWithinAt
  have hlim : Tendsto (fun t => y (θ t)) (𝓝[>] 0) (𝓝 Lplus.toVec) := by
    refine (OrbitsInBalls.tendsto_toVec (h.tendsto_Lplus hdist hζ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hy t ht]
  have hrevL : revLin Lplus.toVec = Lminus.toVec := by
    show revLin (Lminus.rev).toVec = Lminus.toVec
    rw [toVec_rev, revLin_revLin]
  -- the reversed orbit
  have hyL : ∀ τ ≥ 0, HasDerivAt (fun τ => revLin (y (-τ))) (fieldVec (revLin (y (-τ)))) τ := by
    intro τ hτ
    obtain ⟨t, ht, htτ⟩ := EjectionOrbitReduced.exists_time_eq hθc hbot one_pos (τ := -τ)
      (by rw [hθ1]; linarith)
    have h1 := hyd t ht.1
    rw [htτ] at h1
    have h2 : HasDerivAt (fun τ => y (-τ)) (-fieldVec (y (-τ))) τ := by
      have h3 := h1.scomp τ ((hasDerivAt_id τ).neg)
      simp [Function.comp_def] at h3
      exact h3
    have h4 := (revEquiv : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)).hasFDerivAt.comp_hasDerivAt τ h2
    have e : (revEquiv : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)) (-fieldVec (y (-τ)))
        = fieldVec (revLin (y (-τ))) := by
      rw [fieldVec_revLin, map_neg]
      rfl
    rw [e] at h4
    exact h4
  have hlimL : Tendsto (fun τ => revLin (y (-τ))) atTop (𝓝 Lminus.toVec) := by
    have hc : Tendsto (fun t => revLin (y (θ t))) (𝓝[>] 0) (𝓝 Lminus.toVec) := by
      have h5 := ((revEquiv : (Fin 6 → ℝ) ≃L[ℝ] (Fin 6 → ℝ)).continuous.tendsto _).comp hlim
      have e : revEquiv Lplus.toVec = Lminus.toVec := hrevL
      rw [e] at h5
      exact h5
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hc ε hε
    have ht₂ : 0 < min 1 (δ / 2) := lt_min one_pos (by positivity)
    refine ⟨-θ (min 1 (δ / 2)), fun τ hτ => ?_⟩
    obtain ⟨t, ht, htτ⟩ := EjectionOrbitReduced.exists_time_eq hθc hbot ht₂ (τ := -τ)
      (by linarith)
    have hd : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      have := ht.2.trans (min_le_right _ _)
      linarith
    have h6 := hball (mem_Ioi.mpr ht.1) hd
    rw [htτ] at h6
    exact h6
  -- the box at `Lminus`
  obtain ⟨ℓL, LL, -, -, -, ρL, hρL, H⟩ := ConnectingData.setup_Lminus (L₀ := 1) one_pos
  obtain ⟨-, ΦL, ΨL, hBL⟩ := H ρL hρL le_rfl
  have hbL : 0 < LagrangeFrame.bL := by
    have := LagrangeFrame.half_lt_bL
    have : 0 < √6 / 2 := by positivity
    linarith
  have hℓ := hBL.hℓ
  have hgap := hBL.gapb
  have hfrac : ℓL * ρL / LagrangeFrame.bL < ρL := by
    rw [div_lt_iff₀ hbL]
    have := mul_lt_mul_of_pos_right (show ℓL < LagrangeFrame.bL by linarith) hρL
    linarith
  obtain ⟨ρ', hρ'⟩ : ∃ ρ', ρ' = ρL - ℓL * ρL / LagrangeFrame.bL := ⟨_, rfl⟩
  have hρ'0 : 0 < ρ' := by rw [hρ']; linarith
  have hρ'L : ρ' ≤ ρL := by
    have : 0 ≤ ℓL * ρL / LagrangeFrame.bL := by positivity
    rw [hρ']; linarith
  obtain ⟨τ₁, hτ₁, ho⟩ := OrbitsInBalls.exists_forwardOrbit_of_tendsto LagrangeFrame.frame
    (y := fun τ => revLin (y (-τ))) (τ₀ := 0) hyL hlimL hρ'0
  obtain ⟨τs, hτsdef⟩ : ∃ τs, τs = max τ₁ 1 := ⟨_, rfl⟩
  have hτs1 : τ₁ ≤ τs := by rw [hτsdef]; exact le_max_left _ _
  have hτs3 : 1 ≤ τs := by rw [hτsdef]; exact le_max_right _ _
  obtain ⟨ts, hts, hθts⟩ := EjectionOrbitReduced.exists_time_eq hθc hbot one_pos (τ := -τs)
    (by rw [hθ1]; linarith)
  have hts0 : 0 < ts := hts.1
  have hmem' : ∀ τ ≥ τs, ‖LagrangeFrame.frame (revLin (y (-τ)) - Lminus.toVec)‖ ≤ ρ' := by
    intro τ hτ
    have hm := ho.mem (τ - τ₁) (by linarith)
    rw [mem_closedBall_zero_iff, sub_add_cancel] at hm
    exact hm
  have hfo := OrbitsInBalls.forwardOrbit_of_ball (F := fieldVec) (p := Lminus.toVec)
    LagrangeFrame.frame (y := fun τ => revLin (y (-τ))) (τ₁ := τs) (ρ := ρL)
    (fun τ hτ => hyL τ (by linarith)) (fun τ hτ => (hmem' τ hτ).trans hρ'L)
  set sL := (LagrangeFrame.frame (revLin (y (-(0 + τs))) - Lminus.toVec)).2 with hsL
  have hadm : ‖sL‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL := by
    have h1 := hmem' (0 + τs) (by linarith)
    have h2 := norm_snd_le (LagrangeFrame.frame (revLin (y (-(0 + τs))) - Lminus.toVec))
    rw [hρ'] at h1
    linarith
  set bL : ℝ → ℝ := fun τ => revLin (y (-(τ + τs))) 3 with hbLdef
  obtain ⟨-, hus, hsd⟩ := hBL.Ψuniq _ _ hfo hadm
  obtain ⟨c, hcdef⟩ : ∃ c, c = LagrangeFrame.bL - ℓL - ℓL * LL := ⟨_, rfl⟩
  have hc : 0 < c := by have := hBL.hLs2; rw [hcdef]; linarith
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
      (LagrangeFrame.frame.symm :
        LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ)).le_opNorm z
    have h3 : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
      rw [Prod.norm_def]
      exact max_le (by linarith [norm_nonneg z.2]) (by linarith [norm_nonneg z.1])
    have h4 : ‖z.1‖ ≤ LL * ‖z.2‖ := hus τ hτ
    have h5 : ‖z.2‖ ≤ ‖sL‖ * Real.exp (-c * τ) := by
      have := hsd τ hτ
      rw [hcdef]
      exact this
    have h6 : ‖z‖ ≤ (LL + 1) * (‖sL‖ * Real.exp (-c * τ)) := by
      have h7 := norm_nonneg z.2
      have h8 : LL * ‖z.2‖ ≤ LL * (‖sL‖ * Real.exp (-c * τ)) :=
        mul_le_mul_of_nonneg_left h5 hBL.hL.le
      linarith only [h3, h4, h5, h8]
    rw [e]
    calc ‖(LagrangeFrame.frame.symm z) 3‖
        ≤ ‖(LagrangeFrame.frame.symm :
          LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ))‖ * ‖z‖ := h1.trans h2
      _ ≤ ‖(LagrangeFrame.frame.symm :
          LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ))‖
            * ((LL + 1) * (‖sL‖ * Real.exp (-c * τ))) :=
          mul_le_mul_of_nonneg_left h6 (norm_nonneg _)
      _ = C * Real.exp (-c * τ) := by rw [hCdef]; ring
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
  have hint : MeasureTheory.IntegrableOn bL (Ioi 0) := by
    refine MeasureTheory.Integrable.mono'
      ((exp_neg_integrableOn_Ioi 0 hc).const_mul C) ?_ ?_
    · exact (ContinuousOn.aestronglyMeasurable
        (fun τ hτ => (hbLc τ (le_of_lt hτ)).continuousWithinAt) measurableSet_Ioi)
    · exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ =>
        hbound τ (le_of_lt hτ)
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
      (fun u hu => h.newtonAt (lt_of_lt_of_le ht.1 hu.1))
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
  have hB : Tendsto (fun t => -τs - θ t) (𝓝[>] 0) atTop := by
    have h1 := tendsto_neg_atBot_atTop.comp hbot
    exact tendsto_atTop_add_const_left _ (-τs) (by simpa [Function.comp_def] using h1)
  have hC := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint hB
  have hE : Tendsto (fun t => Complex.exp ((-(∫ τ in (0 : ℝ)..(-τs - θ t), bL τ) : ℝ)
      * Complex.I)) (𝓝[>] 0) (𝓝 (Complex.exp ((-(∫ τ in Ioi 0, bL τ) : ℝ) * Complex.I))) := by
    have h1 := (Complex.continuous_ofReal.tendsto _).comp hC.neg
    exact (Complex.continuous_exp.tendsto _).comp (h1.mul_const Complex.I)
  refine ⟨dir (jacobiZ₁ q ts) / Complex.exp ((-(∫ τ in Ioi 0, bL τ) : ℝ) * Complex.I), ?_⟩
  refine (tendsto_const_nhds.div hE (Complex.exp_ne_zero _)).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hts0] with t ht
  show dir (jacobiZ₁ q ts) / _ = _
  rw [hfin t ht, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]

/-- **(S3), Euler with body `1` in the middle.** If `ζ → 0`, the reduced orbit lies, near the
collision, on the local unstable manifold of `Eplus`, which is collinear
(`EulerExclusion.euler_backward_ybd_zero`), so `b = Im β₁ = 0` there and `dir Z₁` is constant
near the collision. -/
theorem Ej.dir_tendsto_euler (h : Ej q p b) (hdist : ∀ i j, i ≠ j → b i ≠ b j)
    (hζ : Tendsto (fun t => jacobiZ₂ q t / jacobiZ₁ q t) (𝓝[>] 0) (𝓝 0)) :
    ∃ w : ℂ, Tendsto (fun t => dir (jacobiZ₁ q t)) (𝓝[>] 0) (𝓝 w) := by
  have hG := fun t (ht : t > 0) => h.G_nonneg hdist ht
  have hN : ∀ t ∈ Ioi (0 : ℝ), NewtonAt q p t := fun t ht => h.newtonAt ht
  obtain ⟨θ, y, r, hmono, hθ1, hθd, hy, -, hyd, -⟩ :=
    exists_reduced_time_on isOpen_Ioi (convex_Ioi 0) (mem_Ioi.mpr (one_pos : (0 : ℝ) < 1)) hN
  have hbot : Tendsto θ (𝓝[>] 0) atBot := h.tendsto_reducedTime hG hθd
  have hθc : ContinuousOn θ (Ioi 0) := fun t ht => (hθd t ht).continuousAt.continuousWithinAt
  have hlim : Tendsto (fun t => y (θ t)) (𝓝[>] 0) (𝓝 Eplus.toVec) := by
    refine (OrbitsInBalls.tendsto_toVec (h.tendsto_Eplus hdist hζ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hy t ht]
  have hyd' : ∀ s, 0 < s → HasDerivAt y (fieldVec (y (θ s))) (θ s) := fun s hs => hyd s hs
  obtain ⟨ℓ, Lc, -, -, -, ρ₁, hρ₁, H⟩ := ConnectingData.setup_Eplus (L₀ := 1) one_pos
  obtain ⟨-, Φ, Ψ, hB⟩ := H ρ₁ hρ₁ le_rfl
  obtain ⟨s₁, hs₁, o⟩ := EjectionOrbitReduced.ejection_backwardOrbit hθc hbot hyd' hlim hρ₁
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
  obtain ⟨t₁, ht₁s, ht₁⟩ := ((hT.eventually (Metric.ball_mem_nhds 0 hε)).and
    (Ioo_mem_nhdsGT (lt_min hs₁ one_pos))).exists
  have ht₁0 : 0 < t₁ := ht₁.1
  have ht₁1 : t₁ < 1 := ht₁.2.trans_le (min_le_right _ _)
  have ht₁2 : t₁ < s₁ := ht₁.2.trans_le (min_le_left _ _)
  have hθ : θ t₁ < θ s₁ := hmono (mem_Ioi.mpr ht₁0) (mem_Ioi.mpr hs₁) ht₁2
  have hτ : θ t₁ - θ s₁ ≤ 0 := by linarith
  have o' := RotationLimit.backward_shift o hτ
  have e : ∀ τ, τ + (θ t₁ - θ s₁) + θ s₁ = τ + θ t₁ := fun τ => by ring
  simp only [e] at o'
  have hsmall : ‖EulerFrame.frame (y (θ t₁) - Eplus.toVec)‖ < ρ₁ - ℓ * ρ₁ / vE := by
    have := mem_ball_zero_iff.mp ht₁s
    exact this
  have hu : ‖(EulerFrame.frame (y (0 + θ t₁) - Eplus.toVec)).1‖ + ℓ * ρ₁ / vE ≤ ρ₁ := by
    rw [zero_add]
    have := norm_fst_le (EulerFrame.frame (y (θ t₁) - Eplus.toVec))
    linarith
  have hzero : ∀ σ ≤ θ t₁, y σ 3 = 0 := by
    intro σ hσ
    obtain ⟨-, h1, -⟩ := EulerExclusion.euler_backward_ybd_zero hB o' hu (σ - θ t₁) (by linarith)
    simp only [sub_add_cancel, Prod.mk.eta] at h1
    have hw : Eplus.toVec + EulerFrame.frame.symm (EulerFrame.frame (y σ - Eplus.toVec)) = y σ :=
      EulerExclusion.ptE_frame _
    rw [hw] at h1
    exact h1
  have hyc : ∀ σ ∈ Iio (θ 1), ContinuousAt y σ := by
    intro σ hσ
    obtain ⟨s, hs, hsσ⟩ := EjectionOrbitReduced.exists_time_eq hθc hbot one_pos (le_of_lt hσ)
    have h1 := hyd s hs.1
    rw [hsσ] at h1
    exact h1.continuousAt
  refine ⟨dir (jacobiZ₁ q t₁), tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Ioc_mem_nhdsGT ht₁0] with t ht
  have hθI : ∀ u ∈ Icc t t₁, θ u ∈ Icc (θ t) (θ t₁) := fun u hu =>
    ⟨hmono.monotoneOn ht.1 (lt_of_lt_of_le ht.1 hu.1) hu.1,
      hmono.monotoneOn (lt_of_lt_of_le ht.1 hu.1) ht₁0 hu.2⟩
  have hθ1' : θ t₁ < θ 1 := hmono (mem_Ioi.mpr ht₁0) (mem_Ioi.mpr one_pos) ht₁1
  have hIS : Icc (θ t) (θ t₁) ⊆ Iio (θ 1) := fun σ hσ => lt_of_le_of_lt hσ.2 hθ1'
  have hdt := dir_transport (t := t) (t' := t₁) ht.2
    (fun u hu => h.newtonAt (lt_of_lt_of_le ht.1 hu.1))
    (fun u hu => hθd u (lt_of_lt_of_le ht.1 hu.1))
    (fun u hu => hy u (lt_of_lt_of_le ht.1 hu.1)) hθI isOpen_Iio hIS hyc
  have hle : θ t ≤ θ t₁ := (hθI t₁ ⟨ht.2, le_rfl⟩).1
  have hI : (∫ σ in θ t..θ t₁, y σ 3) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun σ hσ => by
      rw [uIcc_of_le hle] at hσ
      exact hzero σ hσ.2)]
    simp
  rw [hI] at hdt
  rw [hdt]
  simp

end Spin

/-! ## The limiting configuration from the limits of `ζ` and of the direction of `Z₁` -/

section Shape

open GlobalGluing LagrangeSide

variable {q p : ℝ → Fin 3 → Pt} {b : Fin 3 → Pt}

lemma toC_smul' (c : ℝ) (v : Pt) : toC (c • v) = (c : ℂ) * toC v := by
  rw [map_smul, Complex.real_smul]

lemma smul_bodies (c : ℝ) (z₁ z₂ : ℂ) (i : Fin 3) :
    c • bodies z₁ z₂ i = bodies ((c : ℂ) * z₁) ((c : ℂ) * z₂) i := by
  apply toC_injective
  rw [toC_smul', toC_bodies, toC_bodies]
  ring

lemma tendsto_bodies {l : Filter ℝ} {f g : ℝ → ℂ} {a c : ℂ} (hf : Tendsto f l (𝓝 a))
    (hg : Tendsto g l (𝓝 c)) (i : Fin 3) :
    Tendsto (fun t => bodies (f t) (g t) i) l (𝓝 (bodies a c i)) :=
  (ofCL.continuous.tendsto _).comp ((hf.const_mul _).add (hg.const_mul _))

lemma normSq_real_comb (r s : ℝ) (z w : ℂ) :
    Complex.normSq ((r : ℂ) * z + (s : ℂ) * w)
      = r ^ 2 * Complex.normSq z + s ^ 2 * Complex.normSq w
        + 2 * (r * s) * (z * (starRingEnd ℂ) w).re := by
  have e : (r : ℂ) * z * (starRingEnd ℂ) ((s : ℂ) * w)
      = ((r * s : ℝ) : ℂ) * (z * (starRingEnd ℂ) w) := by
    rw [map_mul, Complex.conj_ofReal]
    push_cast
    ring
  rw [Complex.normSq_add, e, Complex.re_ofReal_mul, Complex.normSq_mul, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_ofReal]
  ring

lemma sq_norm_eq_normSq (v : Pt) : ‖v‖ ^ 2 = Complex.normSq (toC v) := by
  rw [← abs_toC, Complex.sq_norm]

/-- The size of the configuration with Jacobi vectors `z₁, z₂` is `√(|z₁|² + |z₂|²)`. -/
lemma configSize_bodies (z₁ z₂ : ℂ) :
    configSize (bodies z₁ z₂) = √(Complex.normSq z₁ + Complex.normSq z₂) := by
  unfold configSize
  congr 1
  rw [Fin.sum_univ_three, sq_norm_eq_normSq, sq_norm_eq_normSq, sq_norm_eq_normSq,
    toC_bodies, toC_bodies, toC_bodies]
  have c10 : bodyCoef₁ 0 = ((-(b0⁻¹ / 2) : ℝ) : ℂ) := by
    show -(1 / (2 * (b0 : ℂ))) = _
    push_cast
    ring
  have c11 : bodyCoef₁ 1 = ((0 : ℝ) : ℂ) := by
    show (0 : ℂ) = _
    push_cast
    ring
  have c12 : bodyCoef₁ 2 = ((b0⁻¹ / 2 : ℝ) : ℂ) := by
    show 1 / (2 * (b0 : ℂ)) = _
    push_cast
    ring
  have c20 : bodyCoef₂ 0 = ((-(a0⁻¹ / 2) : ℝ) : ℂ) := by
    show -(1 / (2 * (a0 : ℂ))) = _
    push_cast
    ring
  have c21 : bodyCoef₂ 1 = ((a0⁻¹ : ℝ) : ℂ) := by
    show 1 / (a0 : ℂ) = _
    push_cast
    ring
  have c22 : bodyCoef₂ 2 = ((-(a0⁻¹ / 2) : ℝ) : ℂ) := by
    show -(1 / (2 * (a0 : ℂ))) = _
    push_cast
    ring
  rw [c10, c11, c12, c20, c21, c22, normSq_real_comb, normSq_real_comb, normSq_real_comb]
  have hb : b0⁻¹ ^ 2 = 2 := by
    rw [inv_pow]
    unfold b0
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have ha : a0⁻¹ ^ 2 = 2 / 3 := by
    rw [inv_pow]
    unfold a0
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  linear_combination (Complex.normSq z₁ / 2) * hb + (3 * Complex.normSq z₂ / 2) * ha

/-- **The limiting configuration.** If `ζ → ζs` and `dir Z₁ → w` at the collision, the
normalized configuration tends to the configuration with Jacobi vectors `u` and `ζs u`,
`u = w / √(1 + |ζs|²)`. -/
theorem Ej.shape_of_limits (h : Ej q p b) {ζs w : ℂ}
    (hζ : Tendsto (fun t => jacobiZ₂ q t / jacobiZ₁ q t) (𝓝[>] 0) (𝓝 ζs))
    (hw : Tendsto (fun t => dir (jacobiZ₁ q t)) (𝓝[>] 0) (𝓝 w)) (i : Fin 3) :
    Tendsto (fun t => (configSize (q t))⁻¹ • q t i) (𝓝[>] 0)
      (𝓝 (bodies (w / ((√(1 + Complex.normSq ζs) : ℝ) : ℂ))
        (ζs * (w / ((√(1 + Complex.normSq ζs) : ℝ) : ℂ))) i)) := by
  set k : ℝ → ℂ := fun t => dir (jacobiZ₁ q t)
    / ((√(1 + Complex.normSq (jacobiZ₂ q t / jacobiZ₁ q t)) : ℝ) : ℂ) with hkdef
  have hk : Tendsto k (𝓝[>] 0) (𝓝 (w / ((√(1 + Complex.normSq ζs) : ℝ) : ℂ))) := by
    have h1 : Tendsto (fun t => ((√(1 + Complex.normSq (jacobiZ₂ q t / jacobiZ₁ q t)) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 ((√(1 + Complex.normSq ζs) : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp
        ((((Complex.continuous_normSq.tendsto _).comp hζ).const_add 1).sqrt)
    have hne : ((√(1 + Complex.normSq ζs) : ℝ) : ℂ) ≠ 0 := by
      have : 0 < √(1 + Complex.normSq ζs) :=
        Real.sqrt_pos.mpr (by have := Complex.normSq_nonneg ζs; linarith)
      exact_mod_cast this.ne'
    exact hw.div h1 hne
  refine (tendsto_bodies hk (hζ.mul hk) i).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hN := h.newtonAt ht
  have h0 := hN.Z₁_ne_zero
  have hq : bodies (jacobiZ₁ q t) (jacobiZ₂ q t) = q t := GlobalGluing.bodies_jacobi (q t) hN.cm
  have hn0 : Complex.normSq (jacobiZ₁ q t) ≠ 0 := (Complex.normSq_pos.mpr h0).ne'
  have e1 : Complex.normSq (jacobiZ₁ q t) + Complex.normSq (jacobiZ₂ q t)
      = Complex.normSq (jacobiZ₁ q t) * (1 + Complex.normSq (jacobiZ₂ q t / jacobiZ₁ q t)) := by
    rw [Complex.normSq_div]
    field_simp
  have hcs : configSize (q t) = ‖jacobiZ₁ q t‖
      * √(1 + Complex.normSq (jacobiZ₂ q t / jacobiZ₁ q t)) := by
    rw [← hq, configSize_bodies, e1, Real.sqrt_mul (Complex.normSq_nonneg _), ← Complex.norm_def]
  have hsq : 0 < √(1 + Complex.normSq (jacobiZ₂ q t / jacobiZ₁ q t)) :=
    Real.sqrt_pos.mpr (by have := Complex.normSq_nonneg (jacobiZ₂ q t / jacobiZ₁ q t); linarith)
  have habs : 0 < ‖jacobiZ₁ q t‖ := norm_pos_iff.mpr h0
  have hsqc : ((√(1 + Complex.normSq (jacobiZ₂ q t / jacobiZ₁ q t)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hsq.ne'
  have habsc : ((‖jacobiZ₁ q t‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast habs.ne'
  show bodies (k t) (jacobiZ₂ q t / jacobiZ₁ q t * k t) i = (configSize (q t))⁻¹ • q t i
  rw [hcs, ← hq, smul_bodies]
  rw [hkdef]
  simp only [dir]
  push_cast
  field_simp

/-- The limit of the direction of `Z₁` has modulus `1`. -/
lemma abs_of_dir_tendsto (h : Ej q p b) {w : ℂ}
    (hw : Tendsto (fun t => dir (jacobiZ₁ q t)) (𝓝[>] 0) (𝓝 w)) : ‖w‖ = 1 := by
  have h1 : Tendsto (fun t => ‖dir (jacobiZ₁ q t)‖) (𝓝[>] 0) (𝓝 ‖w‖) :=
    (continuous_norm.tendsto _).comp hw
  have h2 : Tendsto (fun t => ‖dir (jacobiZ₁ q t)‖) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (abs_dir (h.newtonAt ht).Z₁_ne_zero).symm
  exact tendsto_nhds_unique h1 h2

lemma exp_arg_of_abs_one {w : ℂ} (hw : ‖w‖ = 1) :
    Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w := by
  have := Complex.norm_mul_exp_arg_mul_I w
  rw [hw, Complex.ofReal_one, one_mul] at this
  exact this

/-- Multiplying both Jacobi vectors by `exp (i ψ)` rotates the configuration by `ψ`. -/
lemma bodies_exp_mul (ψ : ℝ) (z₁ z₂ : ℂ) (i : Fin 3) :
    bodies (Complex.exp (ψ * Complex.I) * z₁) (Complex.exp (ψ * Complex.I) * z₂) i
      = rot ψ (bodies z₁ z₂ i) := by
  apply toC_injective
  rw [LagrangeSide.toC_rot, toC_bodies, toC_bodies]
  ring

lemma lagrange0_cm : lagrange0 0 + lagrange0 1 + lagrange0 2 = 0 := by
  apply toC_injective
  rw [map_add, map_add, toC_lagrange0_zero, toC_lagrange0_one, toC_lagrange0_two, map_zero]
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  apply Complex.ext
  · simp
  · simp only [Complex.add_im, Complex.zero_im]
    field_simp
    try ring

lemma lagrange0_Z₂ : (a0 : ℂ) * toC (lagrange0 1) = -((b0 : ℂ) * Complex.I) := by
  have h3 : √3 * (1 / √3) = 1 := mul_one_div_cancel (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [toC_lagrange0_one]
  apply Complex.ext
  · simp
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.neg_im]
    rw [a0_eq_sqrt_three_mul]
    linear_combination (-b0) * h3

/-- `lagrange0` is the configuration with Jacobi vectors `b0` and `-i b0` (`ζ = -i`). -/
lemma lagrange0_eq_bodies (i : Fin 3) :
    lagrange0 i = bodies (b0 : ℂ) (-((b0 : ℂ) * Complex.I)) i := by
  have h := GlobalGluing.bodies_jacobi lagrange0 lagrange0_cm
  rw [LagrangeSide.lagrange0_Z₁, lagrange0_Z₂] at h
  rw [h]

lemma toC_lagrangeMirror (i : Fin 3) :
    toC (CentralConfigs.lagrangeMirror i) = (starRingEnd ℂ) (toC (lagrange0 i)) :=
  Complex.ext (by rw [Complex.conj_re]; rfl) (by rw [Complex.conj_im]; rfl)

/-- `lagrangeMirror` is the configuration with Jacobi vectors `b0` and `i b0` (`ζ = i`). -/
lemma lagrangeMirror_eq_bodies (i : Fin 3) :
    CentralConfigs.lagrangeMirror i = bodies (b0 : ℂ) ((b0 : ℂ) * Complex.I) i := by
  have hcm : CentralConfigs.lagrangeMirror 0 + CentralConfigs.lagrangeMirror 1
      + CentralConfigs.lagrangeMirror 2 = 0 := by
    apply toC_injective
    rw [map_add, map_add, toC_lagrangeMirror, toC_lagrangeMirror, toC_lagrangeMirror, ← map_add,
      ← map_add, ← map_add, ← map_add, lagrange0_cm, map_zero, map_zero]
  have h := GlobalGluing.bodies_jacobi CentralConfigs.lagrangeMirror hcm
  have e1 : (b0 : ℂ) * (toC (CentralConfigs.lagrangeMirror 2)
      - toC (CentralConfigs.lagrangeMirror 0)) = (b0 : ℂ) := by
    rw [toC_lagrangeMirror, toC_lagrangeMirror, ← map_sub, ← Complex.conj_ofReal, ← map_mul,
      LagrangeSide.lagrange0_Z₁, Complex.conj_ofReal]
  have e2 : (a0 : ℂ) * toC (CentralConfigs.lagrangeMirror 1) = (b0 : ℂ) * Complex.I := by
    rw [toC_lagrangeMirror, ← Complex.conj_ofReal, ← map_mul, lagrange0_Z₂, map_neg, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [e1, e2] at h
  rw [h]

/-- `euler0` is the configuration with Jacobi vectors `1` and `0` (`ζ = 0`). -/
lemma euler0_eq_bodies (i : Fin 3) : EulerEjection.euler0 i = bodies 1 0 i := by
  have h := GlobalGluing.bodies_jacobi EulerEjection.euler0 EulerEjection.sum_euler0
  have e1 : (b0 : ℂ) * (toC (EulerEjection.euler0 2) - toC (EulerEjection.euler0 0)) = 1 := by
    rw [EulerEjection.toC_euler0_two, EulerEjection.toC_euler0_zero, b0_eq]
    have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    have h2' : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re]
      field_simp
      linarith
    · simp
  have e2 : (a0 : ℂ) * toC (EulerEjection.euler0 1) = 0 := by
    rw [EulerEjection.toC_euler0_one]
    apply Complex.ext <;> simp
  rw [e1, e2] at h
  rw [h]

end Shape

/-! ## Symmetries: isometries of the plane and relabelling of the bodies -/

section Symm

open GlobalGluing LagrangeSide

variable {q p : ℝ → Fin 3 → Pt} {b : Fin 3 → Pt}

/-- The total outgoing momentum is zero. -/
lemma Ej.sum_b (h : Ej q p b) : ∑ i, b i = 0 := by
  have h1 : Tendsto (fun u => ∑ i, p u i) atTop (𝓝 (∑ i, b i)) :=
    tendsto_finsetSum _ fun i _ => h.ns.outgoing i
  have h2 : Tendsto (fun u => ∑ i, p u i) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact (h.mom u hu).symm
  exact tendsto_nhds_unique h1 h2

/-- A linear isometry of the plane maps such motions to such motions. -/
theorem Ej.map (h : Ej q p b) (M : Pt →L[ℝ] Pt) (hM : ∀ x, ‖M x‖ = ‖x‖) :
    Ej (fun t i => M (q t i)) (fun t i => M (p t i)) (fun i => M (b i)) := by
  have hinj : Function.Injective M := fun x y hxy => by
    have h1 : ‖M (x - y)‖ = 0 := by rw [map_sub, hxy, sub_self, norm_zero]
    rw [hM, norm_eq_zero, sub_eq_zero] at h1
    exact h1
  refine ⟨⟨fun t ht i j hij he => h.ns.collisionFree t ht i j hij (hinj he),
    fun t ht i => M.hasFDerivAt.comp_hasDerivAt t (h.ns.velocity t ht i),
    fun t ht i => ?_, fun i => ?_, fun i => ?_⟩, fun t ht => ?_, fun t ht => ?_⟩
  · show HasDerivAt (fun s => M (p s i)) (accel 1 (fun _ => 1) (fun j => M (q t j)) i) t
    rw [accel_map M hM]
    exact M.hasFDerivAt.comp_hasDerivAt t (h.ns.newton t ht i)
  · have h1 := (M.continuous.tendsto 0).comp (h.ns.collision i)
    rw [map_zero] at h1
    exact h1
  · exact (M.continuous.tendsto _).comp (h.ns.outgoing i)
  · show ∑ i, M (p t i) = 0
    rw [← map_sum, h.mom t ht, map_zero]
  · show ∑ i, M (q t i) = 0
    rw [← map_sum, h.cm t ht, map_zero]

/-- The reflection `(x, y) ↦ (x, -y)` of the plane. -/
def mirrorCLM : Pt →L[ℝ] Pt :=
  ofCL.comp ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp toCL)

lemma toC_mirrorCLM (v : Pt) : toC (mirrorCLM v) = (starRingEnd ℂ) (toC v) := toC_ofCL _

lemma norm_mirrorCLM (v : Pt) : ‖mirrorCLM v‖ = ‖v‖ := by
  rw [← abs_toC, ← abs_toC, toC_mirrorCLM, Complex.norm_conj]

lemma mirrorCLM_mirrorCLM (v : Pt) : mirrorCLM (mirrorCLM v) = v := by
  apply toC_injective
  rw [toC_mirrorCLM, toC_mirrorCLM, Complex.conj_conj]

lemma jacobiZ₁_mirror (q : ℝ → Fin 3 → Pt) (t : ℝ) :
    jacobiZ₁ (fun t i => mirrorCLM (q t i)) t = (starRingEnd ℂ) (jacobiZ₁ q t) := by
  unfold jacobiZ₁
  rw [toC_mirrorCLM, toC_mirrorCLM, map_mul, map_sub, Complex.conj_ofReal]

lemma jacobiZ₂_mirror (q : ℝ → Fin 3 → Pt) (t : ℝ) :
    jacobiZ₂ (fun t i => mirrorCLM (q t i)) t = (starRingEnd ℂ) (jacobiZ₂ q t) := by
  unfold jacobiZ₂
  rw [toC_mirrorCLM, map_mul, Complex.conj_ofReal]

lemma dir_conj (z : ℂ) : dir ((starRingEnd ℂ) z) = (starRingEnd ℂ) (dir z) := by
  unfold dir
  rw [map_div₀, Complex.norm_conj, Complex.conj_ofReal]

/-- Relabelling the bodies of three equal masses commutes with the accelerations. -/
lemma accel_perm (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → Pt) (i : Fin 3) :
    accel 1 (fun _ => 1) (fun j => x (σ j)) i = accel 1 (fun _ => 1) x (σ i) := by
  unfold accel
  congr 1
  conv_rhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [σ.injective.eq_iff]

/-- Relabelling the bodies maps such motions to such motions (equal masses). -/
theorem Ej.perm (h : Ej q p b) (σ : Equiv.Perm (Fin 3)) :
    Ej (fun t i => q t (σ i)) (fun t i => p t (σ i)) (fun i => b (σ i)) := by
  refine ⟨⟨fun t ht i j hij => h.ns.collisionFree t ht (σ i) (σ j) (σ.injective.ne hij),
    fun t ht i => h.ns.velocity t ht (σ i), fun t ht i => ?_, fun i => h.ns.collision (σ i),
    fun i => h.ns.outgoing (σ i)⟩, fun t ht => ?_, fun t ht => ?_⟩
  · show HasDerivAt (fun s => p s (σ i)) (accel 1 (fun _ => 1) (fun j => q t (σ j)) i) t
    rw [accel_perm]
    exact h.ns.newton t ht (σ i)
  · show ∑ i, p t (σ i) = 0
    rw [Equiv.sum_comp σ (fun i => p t i), h.mom t ht]
  · show ∑ i, q t (σ i) = 0
    rw [Equiv.sum_comp σ (fun i => q t i), h.cm t ht]

lemma configSize_perm (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → Pt) :
    configSize (fun i => x (σ i)) = configSize x := by
  unfold configSize
  rw [Equiv.sum_comp σ (fun i => ‖x i‖ ^ 2)]

/-- The positions in terms of `Z₁` and `ζ`. -/
lemma Ej.toC_q (h : Ej q p b) {t : ℝ} (ht : 0 < t) (i : Fin 3) :
    toC (q t i) = jacobiZ₁ q t
      * (bodyCoef₁ i + bodyCoef₂ i * (jacobiZ₂ q t / jacobiZ₁ q t)) := by
  have hN := h.newtonAt ht
  have h0 := hN.Z₁_ne_zero
  have hq : bodies (jacobiZ₁ q t) (jacobiZ₂ q t) = q t := GlobalGluing.bodies_jacobi (q t) hN.cm
  rw [← hq, toC_bodies]
  field_simp

/-- `ζ` of the relabelled motion as a function of `ζ`. -/
lemma Ej.zeta_perm (h : Ej q p b) (σ : Equiv.Perm (Fin 3)) {t : ℝ} (ht : 0 < t) :
    jacobiZ₂ (fun t i => q t (σ i)) t / jacobiZ₁ (fun t i => q t (σ i)) t
      = (a0 : ℂ) * (bodyCoef₁ (σ 1) + bodyCoef₂ (σ 1) * (jacobiZ₂ q t / jacobiZ₁ q t))
        / ((b0 : ℂ) * ((bodyCoef₁ (σ 2) + bodyCoef₂ (σ 2) * (jacobiZ₂ q t / jacobiZ₁ q t))
          - (bodyCoef₁ (σ 0) + bodyCoef₂ (σ 0) * (jacobiZ₂ q t / jacobiZ₁ q t)))) := by
  have h0 := (h.newtonAt ht).Z₁_ne_zero
  show (a0 : ℂ) * toC (q t (σ 1)) / ((b0 : ℂ) * (toC (q t (σ 2)) - toC (q t (σ 0)))) = _
  rw [h.toC_q ht, h.toC_q ht, h.toC_q ht]
  set ζ := jacobiZ₂ q t / jacobiZ₁ q t
  rw [show (a0 : ℂ) * (jacobiZ₁ q t * (bodyCoef₁ (σ 1) + bodyCoef₂ (σ 1) * ζ))
      = jacobiZ₁ q t * ((a0 : ℂ) * (bodyCoef₁ (σ 1) + bodyCoef₂ (σ 1) * ζ)) by ring,
    show (b0 : ℂ) * (jacobiZ₁ q t * (bodyCoef₁ (σ 2) + bodyCoef₂ (σ 2) * ζ)
        - jacobiZ₁ q t * (bodyCoef₁ (σ 0) + bodyCoef₂ (σ 0) * ζ))
      = jacobiZ₁ q t * ((b0 : ℂ) * ((bodyCoef₁ (σ 2) + bodyCoef₂ (σ 2) * ζ)
        - (bodyCoef₁ (σ 0) + bodyCoef₂ (σ 0) * ζ))) by ring,
    mul_div_mul_left _ _ h0]

lemma inner_perp_eq (u v : Pt) : (inner ℝ (perp u) v : ℝ) = u 0 * v 1 - u 1 * v 0 := by
  simp [perp, PiLp.inner_apply, Fin.sum_univ_two]
  ring

lemma nonCollinear_swap01 {b : Fin 3 → Pt} (h : NonCollinear b) :
    NonCollinear (fun i => b (Equiv.swap 0 1 i)) := by
  unfold NonCollinear at *
  rw [inner_perp_eq] at *
  have e0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have e1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have e2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  simp only [e0, e1, e2, PiLp.sub_apply]
  simp only [PiLp.sub_apply] at h
  intro h'
  apply h
  linear_combination -h'

lemma nonCollinear_swap12 {b : Fin 3 → Pt} (h : NonCollinear b) :
    NonCollinear (fun i => b (Equiv.swap 1 2 i)) := by
  unfold NonCollinear at *
  rw [inner_perp_eq] at *
  have e0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have e1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have e2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  simp only [e0, e1, e2, PiLp.sub_apply]
  simp only [PiLp.sub_apply] at h
  intro h'
  apply h
  linear_combination -h'

end Symm

/-! ## (S4) The limiting configuration in each case -/

section Cases

open GlobalGluing LagrangeSide

variable {q p : ℝ → Fin 3 → Pt} {b : Fin 3 → Pt}

lemma inv_sqrt_two_eq_b0 : (√2)⁻¹ = b0 := by
  have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hpos := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)
  rw [b0_eq, eq_div_iff two_ne_zero, inv_mul_eq_iff_eq_mul₀ hpos.ne']
  linarith

lemma div_sqrt_I (w : ℂ) {z : ℂ} (hz : Complex.normSq z = 1) :
    w / ((√(1 + Complex.normSq z) : ℝ) : ℂ) = w * (b0 : ℂ) := by
  rw [hz, show (1 : ℝ) + 1 = 2 by norm_num, div_eq_mul_inv, ← Complex.ofReal_inv,
    inv_sqrt_two_eq_b0]

/-- **(S4), `ζ → -i`.** The motion is an ejection with limiting configuration a rotation of
`lagrange0`. -/
theorem Ej.isEjection_lagrange (h : Ej q p b) (hdist : ∀ i j, i ≠ j → b i ≠ b j)
    (hζ : Tendsto (fun t => jacobiZ₂ q t / jacobiZ₁ q t) (𝓝[>] 0) (𝓝 (-Complex.I))) :
    ∃ ψ : ℝ, IsEjection 1 (fun _ => 1) q p (fun i => rot ψ (lagrange0 i)) b := by
  obtain ⟨w, hw⟩ := h.dir_tendsto_lagrange hdist hζ
  have habs := abs_of_dir_tendsto h hw
  refine ⟨Complex.arg w, h.ns.isEjection fun i => ?_⟩
  have h1 := h.shape_of_limits hζ hw i
  have e : rot (Complex.arg w) (lagrange0 i)
      = bodies (w / ((√(1 + Complex.normSq (-Complex.I)) : ℝ) : ℂ))
        (-Complex.I * (w / ((√(1 + Complex.normSq (-Complex.I)) : ℝ) : ℂ))) i := by
    rw [lagrange0_eq_bodies, ← bodies_exp_mul, exp_arg_of_abs_one habs,
      div_sqrt_I w (by simp)]
    ring_nf
  rw [e]
  exact h1

/-- **(S4), `ζ → i`.** The motion is an ejection with limiting configuration a rotation of
`lagrangeMirror` (by the reflection `mirrorCLM`, which maps it to a motion with `ζ → -i`). -/
theorem Ej.isEjection_mirror (h : Ej q p b) (hdist : ∀ i j, i ≠ j → b i ≠ b j)
    (hζ : Tendsto (fun t => jacobiZ₂ q t / jacobiZ₁ q t) (𝓝[>] 0) (𝓝 Complex.I)) :
    ∃ ψ : ℝ, IsEjection 1 (fun _ => 1) q p
      (fun i => rot ψ (CentralConfigs.lagrangeMirror i)) b := by
  have hM := h.map mirrorCLM norm_mirrorCLM
  have hdistM : ∀ i j, i ≠ j → mirrorCLM (b i) ≠ mirrorCLM (b j) := fun i j hij he =>
    hdist i j hij (by
      have h1 := congrArg mirrorCLM he
      rwa [mirrorCLM_mirrorCLM, mirrorCLM_mirrorCLM] at h1)
  have hζM : Tendsto (fun t => jacobiZ₂ (fun t i => mirrorCLM (q t i)) t
      / jacobiZ₁ (fun t i => mirrorCLM (q t i)) t) (𝓝[>] 0) (𝓝 (-Complex.I)) := by
    have h1 := (Complex.continuous_conj.tendsto _).comp hζ
    rw [Complex.conj_I] at h1
    refine h1.congr fun t => ?_
    simp only [Function.comp, jacobiZ₁_mirror, jacobiZ₂_mirror, map_div₀]
  obtain ⟨w', hw'⟩ := hM.dir_tendsto_lagrange hdistM hζM
  have hw : Tendsto (fun t => dir (jacobiZ₁ q t)) (𝓝[>] 0) (𝓝 ((starRingEnd ℂ) w')) := by
    have h1 := (Complex.continuous_conj.tendsto _).comp hw'
    refine h1.congr fun t => ?_
    simp only [Function.comp, jacobiZ₁_mirror, dir_conj, Complex.conj_conj]
  set w := (starRingEnd ℂ) w'
  have habs := abs_of_dir_tendsto h hw
  refine ⟨Complex.arg w, h.ns.isEjection fun i => ?_⟩
  have h1 := h.shape_of_limits hζ hw i
  have e : rot (Complex.arg w) (CentralConfigs.lagrangeMirror i)
      = bodies (w / ((√(1 + Complex.normSq Complex.I) : ℝ) : ℂ))
        (Complex.I * (w / ((√(1 + Complex.normSq Complex.I) : ℝ) : ℂ))) i := by
    rw [lagrangeMirror_eq_bodies, ← bodies_exp_mul, exp_arg_of_abs_one habs,
      div_sqrt_I w (by simp)]
    ring_nf
  rw [e]
  exact h1

/-- **(S4), `ζ → 0`.** The motion is an ejection with limiting configuration a rotation of
`euler0` (body `1` in the middle). -/
theorem Ej.isEjection_euler (h : Ej q p b) (hdist : ∀ i j, i ≠ j → b i ≠ b j)
    (hζ : Tendsto (fun t => jacobiZ₂ q t / jacobiZ₁ q t) (𝓝[>] 0) (𝓝 0)) :
    ∃ ψ : ℝ, IsEjection 1 (fun _ => 1) q p (fun i => rot ψ (EulerEjection.euler0 i)) b := by
  obtain ⟨w, hw⟩ := h.dir_tendsto_euler hdist hζ
  have habs := abs_of_dir_tendsto h hw
  refine ⟨Complex.arg w, h.ns.isEjection fun i => ?_⟩
  have h1 := h.shape_of_limits hζ hw i
  have e : rot (Complex.arg w) (EulerEjection.euler0 i)
      = bodies (w / ((√(1 + Complex.normSq 0) : ℝ) : ℂ))
        (0 * (w / ((√(1 + Complex.normSq 0) : ℝ) : ℂ))) i := by
    rw [euler0_eq_bodies, ← bodies_exp_mul, exp_arg_of_abs_one habs]
    simp
  rw [e]
  exact h1

/-- `ζ` of the relabelled motion converges when the denominator of the Möbius map is not
zero at the limit. -/
lemma Ej.tendsto_zeta_perm (h : Ej q p b) (σ : Equiv.Perm (Fin 3)) {ζs : ℂ}
    (hζ : Tendsto (fun t => jacobiZ₂ q t / jacobiZ₁ q t) (𝓝[>] 0) (𝓝 ζs))
    (hden : (b0 : ℂ) * ((bodyCoef₁ (σ 2) + bodyCoef₂ (σ 2) * ζs)
      - (bodyCoef₁ (σ 0) + bodyCoef₂ (σ 0) * ζs)) ≠ 0) :
    Tendsto (fun t => jacobiZ₂ (fun t i => q t (σ i)) t / jacobiZ₁ (fun t i => q t (σ i)) t)
      (𝓝[>] 0) (𝓝 ((a0 : ℂ) * (bodyCoef₁ (σ 1) + bodyCoef₂ (σ 1) * ζs)
        / ((b0 : ℂ) * ((bodyCoef₁ (σ 2) + bodyCoef₂ (σ 2) * ζs)
          - (bodyCoef₁ (σ 0) + bodyCoef₂ (σ 0) * ζs))))) := by
  have hG := (((hζ.const_mul (bodyCoef₂ (σ 1))).const_add (bodyCoef₁ (σ 1))).const_mul
    (a0 : ℂ)).div ((((hζ.const_mul (bodyCoef₂ (σ 2))).const_add (bodyCoef₁ (σ 2))).sub
      ((hζ.const_mul (bodyCoef₂ (σ 0))).const_add (bodyCoef₁ (σ 0)))).const_mul (b0 : ℂ)) hden
  refine hG.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (h.zeta_perm σ ht).symm

/-- **(S4), Euler after relabelling.** If the relabelled motion has `ζ → 0`, the motion is an
ejection with limiting configuration `rot ψ (euler0 ∘ σ)`, and its outgoing velocities are not
`NonCollinear` (`EulerExclusion`). -/
theorem Ej.isEjection_euler_perm (h : Ej q p b) (hdist : ∀ i j, i ≠ j → b i ≠ b j)
    (σ : Equiv.Perm (Fin 3)) (hσ : ∀ i, σ (σ i) = i)
    (hζ : Tendsto (fun t => jacobiZ₂ (fun t i => q t (σ i)) t
      / jacobiZ₁ (fun t i => q t (σ i)) t) (𝓝[>] 0) (𝓝 0)) :
    (∃ ψ : ℝ, IsEjection 1 (fun _ => 1) q p (fun i => rot ψ (EulerEjection.euler0 (σ i))) b) ∧
      ¬ NonCollinear (fun i => b (σ i)) := by
  have h' := h.perm σ
  have hdist' : ∀ i j, i ≠ j → b (σ i) ≠ b (σ j) := fun i j hij =>
    hdist (σ i) (σ j) (σ.injective.ne hij)
  obtain ⟨ψ, hE'⟩ := h'.isEjection_euler hdist' hζ
  refine ⟨⟨ψ, h.ns.isEjection fun i => ?_⟩,
    EulerExclusion.rot_euler_ejection_not_nonCollinear hE' h'.sum_b hdist'⟩
  refine (hE'.shape (σ i)).congr fun t => ?_
  show (configSize (fun j => q t (σ j)))⁻¹ • q t (σ (σ i)) = (configSize (q t))⁻¹ • q t i
  rw [configSize_perm, hσ]

end Cases

/-! ## The values of `ζ` at the central configurations -/

section Values

/-- The shape coordinate `ζ = Z₂ / Z₁` of a configuration. -/
def zetaOf (x : Fin 3 → Pt) : ℂ := (a0 : ℂ) * toC (x 1) / ((b0 : ℂ) * (toC (x 2) - toC (x 0)))

lemma zetaOf_rot (ψ : ℝ) (x : Fin 3 → Pt) : zetaOf (fun i => rot ψ (x i)) = zetaOf x := by
  unfold zetaOf
  rw [LagrangeSide.toC_rot, LagrangeSide.toC_rot, LagrangeSide.toC_rot,
    show (a0 : ℂ) * (Complex.exp (ψ * Complex.I) * toC (x 1))
      = Complex.exp (ψ * Complex.I) * ((a0 : ℂ) * toC (x 1)) by ring,
    show (b0 : ℂ) * (Complex.exp (ψ * Complex.I) * toC (x 2)
        - Complex.exp (ψ * Complex.I) * toC (x 0))
      = Complex.exp (ψ * Complex.I) * ((b0 : ℂ) * (toC (x 2) - toC (x 0))) by ring,
    mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

lemma zetaOf_bodies (z₁ z₂ : ℂ) : zetaOf (bodies z₁ z₂) = z₂ / z₁ := by
  unfold zetaOf
  rw [bodies_Z₁, bodies_Z₂]

/-- `ζ = -i` at `lagrange0`. -/
theorem zeta_lagrange0 : zetaOf lagrange0 = -Complex.I := by
  rw [show lagrange0 = bodies (b0 : ℂ) (-((b0 : ℂ) * Complex.I)) from
    funext lagrange0_eq_bodies, zetaOf_bodies]
  have hb : (b0 : ℂ) ≠ 0 := by exact_mod_cast b0_pos.ne'
  field_simp [b0_ne_c, hb]
  try ring

/-- `ζ = i` at `lagrangeMirror`. -/
theorem zeta_lagrangeMirror : zetaOf CentralConfigs.lagrangeMirror = Complex.I := by
  rw [show CentralConfigs.lagrangeMirror = bodies (b0 : ℂ) ((b0 : ℂ) * Complex.I) from
    funext lagrangeMirror_eq_bodies, zetaOf_bodies]
  have hb : (b0 : ℂ) ≠ 0 := by exact_mod_cast b0_pos.ne'
  field_simp [b0_ne_c, hb]

/-- `ζ = 0` at `euler0` (body `1` in the middle). -/
theorem zeta_euler_mid1 : zetaOf EulerEjection.euler0 = 0 := by
  rw [show EulerEjection.euler0 = bodies 1 0 from funext euler0_eq_bodies, zetaOf_bodies,
    zero_div]

end Values

/-! ## (S4) Conclusion -/

/-- **The classical statement on total collision** (proved for pairwise distinct outgoing velocities as
`classicalShapeClusteringDistinct` in `ClusteringBridge.lean`). Along a motion of three
unit masses (`G = 1`) that has every field of an ejection except the limiting configuration,
with centre of mass and total momentum zero, the shape coordinate `ζ = Z₂ / Z₁` approaches the set
`CCζ` of the values of `ζ` at the central configurations as `t → 0⁺`.

This is the classical theorem on total collision: near a total collapse the normalized
configuration approaches the set of central configurations (Sundman; Wintner, *The Analytical
Foundations of Celestial Mechanics*; Siegel and Moser, *Lectures on Celestial Mechanics*, the
sections on total collision).

Why this formulation: `ζ` is invariant under rotations and scalings of the configuration, so it
is a function of the normalized configuration modulo rotation (the shape), continuous where
bodies `0` and `2` do not collide; the classical statement is exactly about this quotient, since
the configuration itself may rotate (only the shape is claimed to converge to the set). The
values of `ζ` at the central configurations are `0`, `±√3` (Euler, with body `1`, `2` or `0` in
the middle) and `∓i` (`lagrange0`, `lagrangeMirror`); see `zeta_lagrange0`,
`zeta_lagrangeMirror`, `zeta_euler_mid1`, `zeta_euler_mid0`, `zeta_euler_mid2`. Approaching a
finite set of shapes is the weakest form of the classical result (it does not assume that the
shape converges, nor anything on the spin). -/
def ClassicalShapeClustering : Prop :=
  ∀ (q p : ℝ → Fin 3 → Pt) (b : Fin 3 → Pt), MVBridge.IsEjectionNoShape 1 (fun _ => 1) q p b →
    (∀ t > 0, ∑ i, p t i = 0) → (∀ t > 0, ∑ i, q t i = 0) →
    Tendsto (fun t => Metric.infDist (jacobiZ₂ q t / jacobiZ₁ q t) CCζ) (𝓝[>] 0) (𝓝 0)

section Final

variable {q p : ℝ → Fin 3 → Pt} {b : Fin 3 → Pt}

lemma swap01_0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
lemma swap01_1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
lemma swap01_2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
lemma swap12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
lemma swap12_1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
lemma swap12_2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide

lemma sqrt3_ne : ((√3 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)).ne'

/-- The Möbius map of the relabelling `0 ↔ 1` at `ζ = -√3`: numerator `0`. -/
lemma num01 : bodyCoef₁ 0 + bodyCoef₂ 0 * (-((√3 : ℝ) : ℂ)) = 0 := by
  show -(1 / (2 * (b0 : ℂ))) + -(1 / (2 * (a0 : ℂ))) * (-((√3 : ℝ) : ℂ)) = 0
  rw [a0_eq_sqrt_three_mul]
  have := b0_ne_c
  have := sqrt3_ne
  push_cast
  field_simp
  try ring

lemma den01 : (b0 : ℂ) * ((bodyCoef₁ 2 + bodyCoef₂ 2 * (-((√3 : ℝ) : ℂ)))
    - (bodyCoef₁ 1 + bodyCoef₂ 1 * (-((√3 : ℝ) : ℂ)))) = 2 := by
  show (b0 : ℂ) * ((1 / (2 * (b0 : ℂ)) + -(1 / (2 * (a0 : ℂ))) * (-((√3 : ℝ) : ℂ)))
    - (0 + 1 / (a0 : ℂ) * (-((√3 : ℝ) : ℂ)))) = 2
  rw [a0_eq_sqrt_three_mul]
  have := b0_ne_c
  have := sqrt3_ne
  push_cast
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
  ring_nf
  field_simp
  norm_num

/-- The Möbius map of the relabelling `1 ↔ 2` at `ζ = √3`: numerator `0`. -/
lemma num12 : bodyCoef₁ 2 + bodyCoef₂ 2 * ((√3 : ℝ) : ℂ) = 0 := by
  show 1 / (2 * (b0 : ℂ)) + -(1 / (2 * (a0 : ℂ))) * ((√3 : ℝ) : ℂ) = 0
  rw [a0_eq_sqrt_three_mul]
  have := b0_ne_c
  have := sqrt3_ne
  push_cast
  field_simp
  try ring

lemma den12 : (b0 : ℂ) * ((bodyCoef₁ 1 + bodyCoef₂ 1 * ((√3 : ℝ) : ℂ))
    - (bodyCoef₁ 0 + bodyCoef₂ 0 * ((√3 : ℝ) : ℂ))) = 2 := by
  show (b0 : ℂ) * ((0 + 1 / (a0 : ℂ) * ((√3 : ℝ) : ℂ))
    - (-(1 / (2 * (b0 : ℂ))) + -(1 / (2 * (a0 : ℂ))) * ((√3 : ℝ) : ℂ))) = 2
  rw [a0_eq_sqrt_three_mul]
  have := b0_ne_c
  have := sqrt3_ne
  push_cast
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
  ring_nf
  field_simp
  norm_num

/-- **(S4) Classification of the limiting configuration.** Under the classical clustering
property of `ζ` at the collision, a motion with every field of an ejection except the limiting
configuration (centre of mass and momentum zero, pairwise distinct outgoing velocities) is an
ejection whose limiting configuration is a rotation of `lagrange0`, a rotation of
`lagrangeMirror`, or a rotation of a relabelling of `euler0` (one body at the origin); in the last
case the outgoing velocities are not `NonCollinear`. -/
theorem Ej.classification (h : Ej q p b) (hdist : ∀ i j, i ≠ j → b i ≠ b j)
    (hcl : Tendsto (fun t => Metric.infDist (jacobiZ₂ q t / jacobiZ₁ q t) CCζ) (𝓝[>] 0) (𝓝 0)) :
    (∃ ψ : ℝ, IsEjection 1 (fun _ => 1) q p (fun i => rot ψ (lagrange0 i)) b) ∨
    (∃ ψ : ℝ, IsEjection 1 (fun _ => 1) q p
      (fun i => rot ψ (CentralConfigs.lagrangeMirror i)) b) ∨
    ((∃ (ψ : ℝ) (σ : Equiv.Perm (Fin 3)),
      IsEjection 1 (fun _ => 1) q p (fun i => rot ψ (EulerEjection.euler0 (σ i))) b) ∧
      ¬ NonCollinear b) := by
  obtain ⟨c, hc, hζ⟩ := exists_tendsto_CC h.continuousOn_zeta hcl
  simp only [CCζ, mem_insert_iff, mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · -- `ζ → 0`: Euler, body `1` in the middle
    right; right
    obtain ⟨ψ, hE⟩ := h.isEjection_euler hdist hζ
    exact ⟨⟨ψ, 1, hE⟩,
      EulerExclusion.rot_euler_ejection_not_nonCollinear hE h.sum_b hdist⟩
  · -- `ζ → √3`: Euler, body `2` in the middle; relabel `1 ↔ 2`
    right; right
    have hden := den12
    have hζ' := h.tendsto_zeta_perm (Equiv.swap 1 2) hζ (by
      rw [swap12_0, swap12_2, hden]; exact two_ne_zero)
    rw [swap12_1, num12, mul_zero, zero_div] at hζ'
    obtain ⟨⟨ψ, hE⟩, hnc⟩ := h.isEjection_euler_perm hdist (Equiv.swap 1 2)
      (fun i => Equiv.swap_apply_self _ _ _) hζ'
    exact ⟨⟨ψ, _, hE⟩, fun hb => hnc (nonCollinear_swap12 hb)⟩
  · -- `ζ → -√3`: Euler, body `0` in the middle; relabel `0 ↔ 1`
    right; right
    have hden := den01
    have hζ' := h.tendsto_zeta_perm (Equiv.swap 0 1) hζ (by
      rw [swap01_0, swap01_2, hden]; exact two_ne_zero)
    rw [swap01_1, num01, mul_zero, zero_div] at hζ'
    obtain ⟨⟨ψ, hE⟩, hnc⟩ := h.isEjection_euler_perm hdist (Equiv.swap 0 1)
      (fun i => Equiv.swap_apply_self _ _ _) hζ'
    exact ⟨⟨ψ, _, hE⟩, fun hb => hnc (nonCollinear_swap01 hb)⟩
  · -- `ζ → i`: the mirror image of Lagrange
    right; left
    exact h.isEjection_mirror hdist hζ
  · -- `ζ → -i`: Lagrange
    left
    exact h.isEjection_lagrange hdist hζ

/-- **(S4) Every ejection of Maderna and Venturelli has a limiting configuration**, under the
classical clustering hypothesis: a rotation of `lagrange0`, of `lagrangeMirror`, or of a
relabelling of `euler0`. -/
theorem shape_limit_classification (hMV : MVBridge.MVTheorem11) (hC : ClassicalShapeClustering)
    (b : Fin 3 → Pt) (hb : ∑ i, b i = 0) (hdist : ∀ i j, i ≠ j → b i ≠ b j) :
    ∃ q p : ℝ → Fin 3 → Pt,
      (∃ ψ : ℝ, IsEjection 1 (fun _ => 1) q p (fun i => rot ψ (lagrange0 i)) b) ∨
      (∃ ψ : ℝ, IsEjection 1 (fun _ => 1) q p
        (fun i => rot ψ (CentralConfigs.lagrangeMirror i)) b) ∨
      ((∃ (ψ : ℝ) (σ : Equiv.Perm (Fin 3)),
        IsEjection 1 (fun _ => 1) q p (fun i => rot ψ (EulerEjection.euler0 (σ i))) b) ∧
        ¬ NonCollinear b) := by
  obtain ⟨q, p, hns, hmom, hcm⟩ := MVBridge.ejection_of_MV hMV b hb hdist
  have h : Ej q p b := ⟨hns, hmom, hcm⟩
  exact ⟨q, p, h.classification hdist (hC q p b hns hmom hcm)⟩

/-- **(S4) Ejection coverage from Maderna and Venturelli and the classical clustering
property.** For every non-collinear `b` with `Σ b = 0` and pairwise distinct entries there is a
hyperbolic ejection with outgoing velocities `b` whose limiting configuration is a rotation of
`lagrange0` or of `lagrangeMirror`. -/
theorem ejection_coverage_of_MV (hMV : MVBridge.MVTheorem11) (hC : ClassicalShapeClustering)
    (b : Fin 3 → Pt) (hb : ∑ i, b i = 0) (hdist : ∀ i j, i ≠ j → b i ≠ b j)
    (hnc : NonCollinear b) :
    ∃ (q p : ℝ → Fin 3 → Pt) (L : Fin 3 → Pt) (ψ : ℝ), IsEjection 1 (fun _ => 1) q p L b ∧
      (L = (fun i => rot ψ (lagrange0 i)) ∨
        L = fun i => rot ψ (CentralConfigs.lagrangeMirror i)) := by
  obtain ⟨q, p, H⟩ := shape_limit_classification hMV hC b hb hdist
  rcases H with ⟨ψ, hE⟩ | ⟨ψ, hE⟩ | ⟨-, hnc'⟩
  · exact ⟨q, p, _, ψ, hE, Or.inl rfl⟩
  · exact ⟨q, p, _, ψ, hE, Or.inr rfl⟩
  · exact absurd hnc hnc'

/-! ## The values of `ζ` at the Euler configurations and at all central configurations -/

lemma zeta_mid1 {x : Fin 3 → Pt} (h1 : x 1 = 0) : zetaOf x = 0 := by
  unfold zetaOf
  rw [h1, map_zero, mul_zero, zero_div]

lemma zeta_mid0 {x : Fin 3 → Pt} (h0 : x 0 = 0) (h21 : x 2 = -x 1) (h1 : toC (x 1) ≠ 0) :
    zetaOf x = -((√3 : ℝ) : ℂ) := by
  unfold zetaOf
  rw [h0, h21, map_neg, map_zero, sub_zero, a0_eq_sqrt_three_mul]
  have := b0_ne_c
  push_cast
  field_simp
  try ring

lemma zeta_mid2 {x : Fin 3 → Pt} (h2 : x 2 = 0) (h01 : x 0 = -x 1) (h1 : toC (x 1) ≠ 0) :
    zetaOf x = ((√3 : ℝ) : ℂ) := by
  unfold zetaOf
  rw [h2, h01, map_neg, map_zero, zero_sub, neg_neg, a0_eq_sqrt_three_mul]
  have := b0_ne_c
  push_cast
  field_simp
  try ring

/-- `ζ = -√3` at `euler0` relabelled `0 ↔ 1` (body `0` in the middle). -/
theorem zeta_euler_mid0 :
    zetaOf (fun i => EulerEjection.euler0 (Equiv.swap 0 1 i)) = -((√3 : ℝ) : ℂ) := by
  refine zeta_mid0 ?_ ?_ ?_
  · simp only [swap01_0]
    apply toC_injective
    rw [EulerEjection.toC_euler0_one, map_zero]
    rfl
  · simp only [swap01_1, swap01_2]
    apply toC_injective
    rw [map_neg, EulerEjection.toC_euler0_zero, EulerEjection.toC_euler0_two]
    apply Complex.ext <;> simp
  · simp only [swap01_1]
    rw [EulerEjection.toC_euler0_zero]
    intro h0
    have h1 := congrArg Complex.re h0
    simp only [Complex.zero_re] at h1
    have : (0 : ℝ) < 1 / √2 := by positivity
    linarith

/-- `ζ = √3` at `euler0` relabelled `1 ↔ 2` (body `2` in the middle). -/
theorem zeta_euler_mid2 :
    zetaOf (fun i => EulerEjection.euler0 (Equiv.swap 1 2 i)) = ((√3 : ℝ) : ℂ) := by
  refine zeta_mid2 ?_ ?_ ?_
  · simp only [swap12_2]
    apply toC_injective
    rw [EulerEjection.toC_euler0_one, map_zero]
    rfl
  · simp only [swap12_0, swap12_1]
    apply toC_injective
    rw [map_neg, EulerEjection.toC_euler0_zero, EulerEjection.toC_euler0_two]
    apply Complex.ext <;> simp
  · simp only [swap12_1]
    rw [EulerEjection.toC_euler0_two]
    intro h0
    have h1 := congrArg Complex.re h0
    simp only [Complex.zero_re] at h1
    have : (0 : ℝ) < 1 / √2 := by positivity
    linarith

lemma toC_ne_of_norm {v : Pt} (h : ‖v‖ = 1 / √2) : toC v ≠ 0 := by
  intro h0
  have h1 := abs_toC v
  rw [h0, norm_zero, h] at h1
  have : (0 : ℝ) < 1 / √2 := by positivity
  linarith

/-- **`CCζ` is the set of values of `ζ` at the central configurations:** every central
configuration of unit size (`CentralConfigs.IsCentral`) has `ζ ∈ CCζ`. -/
theorem zeta_central_mem {x : Fin 3 → Pt} (hx : CentralConfigs.IsCentral x)
    (hsz : configSize x = 1) : zetaOf x ∈ CCζ := by
  rcases CentralConfigs.central_classification hx hsz with ⟨ψ, rfl | rfl⟩ |
    ⟨k, i, j, hij, hki, hkj, hk, hji, hn⟩
  · rw [zetaOf_rot, zeta_lagrange0]
    simp [CCζ]
  · rw [zetaOf_rot, zeta_lagrangeMirror]
    simp [CCζ]
  · have hi := toC_ne_of_norm hn
    have hj : toC (x j) ≠ 0 := by rw [hji, map_neg]; exact neg_ne_zero.mpr hi
    have hij' : x i = -x j := by rw [hji, neg_neg]
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd rfl hki
      | exact absurd rfl hkj
      | (rw [zeta_mid1 hk]; simp [CCζ])
      | (rw [zeta_mid0 hk hji hi]; simp [CCζ])
      | (rw [zeta_mid0 hk hij' hj]; simp [CCζ])
      | (rw [zeta_mid2 hk hji hi]; simp [CCζ])
      | (rw [zeta_mid2 hk hij' hj]; simp [CCζ])

end Final

end

end CollinearScattering.ShapeLimit
