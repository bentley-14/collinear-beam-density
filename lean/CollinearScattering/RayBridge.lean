import CollinearScattering.MVBridge
import CollinearScattering.MinimizingHyperbolicRay
import CollinearScattering.FullImageSpine

/-!
# The minimizing ray in the physical coordinates of the project

`Submission.NBody.exists_minimizing_hyperbolic_ray` gives, for prescribed asymptotic velocities,
a hyperbolic motion from a prescribed configuration whose restriction to every `[0, T]` is an
`h`-minimizer. Here it is specialized as in `MVBridge.specialize`: three unit masses in the
plane, initial configuration `0`, energy `h = (Σ ‖b i‖²) / 2` and direction
`a = b / √(Σ ‖b i‖²)`, so that `√(2h) • a = b`. On the same witness `G`:

* `G 0 = 0` (total collision at time `0`);
* for every `T > 0`, `G` is an `h`-minimizer on `[0, T]` (vendored `IsHMinimizer`), absolutely
  continuous there, with finite action; hence (`isHMinimizer_of_le`) an `h`-minimizer on every
  `[c, d]` with `0 ≤ c < d`;
* positions `posOf G` and velocities `velOf G` satisfy every field of
  `MVBridge.IsEjectionNoShape 1 1 _ _ b` (no collisions for `t > 0`, Newton's equation for
  `t > 0`, total collision at `0⁺`, velocities tending to `b`);
* zero total momentum and centre of mass at the origin for `t > 0`;
* `G` is `C²` on `(0, ∞)`.

`isGoodEjection_of_ray` assembles `FullImage.IsGoodEjection 1 1 (posOf G) (velOf G) L b`, the
conclusion of `FullImage.GoodEjectionStatement`, from this export and three further facts about
the ray: the limiting shape `L` (`RayShape.lean`), zero angular momentum
(`RayAngularMomentum.lean`) and a non-degenerate triangle (`RayReflection.lean`,
`RayNotOnLine.lean`).
-/

open Filter Topology Set Real Asymptotics MeasureTheory
open scoped ENNReal

namespace CollinearScattering.RayBridge

local notation "F3" => PiLp 2 (fun _ : Fin 3 => Pt)

/-- The energy `h = (Σ ‖b i‖²) / 2` of a motion with asymptotic velocities `b`. -/
noncomputable def rayEnergy (b : Fin 3 → Pt) : ℝ := (∑ i, ‖b i‖ ^ 2) / 2

/-- Positions in the coordinates of `IsEjection`. -/
noncomputable def posOf (G : ℝ → F3) : ℝ → Fin 3 → Pt :=
  fun t => WithLp.equiv 2 (∀ _ : Fin 3, Pt) (G t)

/-- Velocities in the coordinates of `IsEjection`. -/
noncomputable def velOf (G : ℝ → F3) : ℝ → Fin 3 → Pt :=
  fun t => WithLp.equiv 2 (∀ _ : Fin 3, Pt) (deriv G t)

/-- The minimizing property of the ray on every initial interval, in the vendored form, with
absolute continuity and finite action (the hypotheses of `IsHMinimizer.sub`). -/
def MinimizingFrom0 (h : ℝ) (G : ℝ → F3) : Prop :=
  ∀ T > 0, Submission.NBody.IsHMinimizer (E := Pt) (N := 3) (fun _ => (1 : ℝ)) h G 0 T ∧
    AbsolutelyContinuousOnInterval G 0 T ∧
    Submission.NBody.actionOn (E := Pt) (N := 3) (fun _ => (1 : ℝ)) h G 0 T < ⊤

/-- Every subinterval `[c, d]` with `0 ≤ c < d` of a ray minimizing from `0` is minimizing. -/
theorem isHMinimizer_of_le {h : ℝ} {G : ℝ → F3} (hG : MinimizingFrom0 h G) {c d : ℝ}
    (hc : 0 ≤ c) (hcd : c < d) :
    Submission.NBody.IsHMinimizer (E := Pt) (N := 3) (fun _ => (1 : ℝ)) h G c d := by
  rcases hc.eq_or_lt with h0 | h0
  · subst h0
    exact (hG d hcd).1
  · obtain ⟨h1, h2, h3⟩ := hG (d + 1) (by linarith)
    exact Submission.NBody.IsHMinimizer.sub h2 h1 h3 h0 hcd (by linarith)

/-- **The minimizing ray**, three unit masses in the plane, prescribed pairwise distinct
asymptotic velocities `b` with `Σ b = 0`. One witness `G` carries the minimizing property and
every field of `IsEjectionNoShape` except the shape at collision. -/
theorem exists_minimizing_ray (b : Fin 3 → Pt) (hb : ∑ i, b i = 0)
    (hdist : ∀ i j, i ≠ j → b i ≠ b j) :
    ∃ G : ℝ → F3, G 0 = 0 ∧ MinimizingFrom0 (rayEnergy b) G ∧
      MVBridge.IsEjectionNoShape 1 (fun _ => 1) (posOf G) (velOf G) b ∧
      (∀ t > 0, ∑ i, velOf G t i = 0) ∧ (∀ t > 0, ∑ i, posOf G t i = 0) ∧
      ContDiffOn ℝ 2 G (Ioi 0) := by
  -- the data of `MVBridge.specialize`
  set S := ∑ i, ‖b i‖ ^ 2 with hSdef
  have hS : 0 < S := by
    have h01 : b 0 ≠ 0 ∨ b 1 ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hdist 0 1 (by decide) (hc.1.trans hc.2.symm)
    have q0 := sq_nonneg ‖b 0‖
    have q1 := sq_nonneg ‖b 1‖
    have q2 := sq_nonneg ‖b 2‖
    have hS3 : S = ‖b 0‖ ^ 2 + ‖b 1‖ ^ 2 + ‖b 2‖ ^ 2 := by rw [hSdef, Fin.sum_univ_three]
    rcases h01 with h | h
    · have := pow_pos (norm_pos_iff.2 h) 2
      linarith only [this, q1, q2, hS3]
    · have := pow_pos (norm_pos_iff.2 h) 2
      linarith only [this, q0, q2, hS3]
  set c := √S with hcdef
  have hc : 0 < c := Real.sqrt_pos.2 hS
  have hc2 : c ^ 2 = S := Real.sq_sqrt hS.le
  let a : F3 := (WithLp.equiv 2 (∀ _ : Fin 3, Pt)).symm (fun i => c⁻¹ • b i)
  have ha_nc : ViscositySolutions.WithoutCollisions (E := Pt) (N := 3) a := by
    intro i j hij
    show dist (c⁻¹ • b i) (c⁻¹ • b j) ≠ 0
    rw [dist_ne_zero]
    exact (smul_right_injective Pt (inv_ne_zero hc.ne')).ne (hdist i j hij)
  have ha_norm : ViscositySolutions.weightedNorm (E := Pt) (N := 3) (fun _ => (1:ℝ)) a = 1 := by
    show √(∑ i, 1 * ‖c⁻¹ • b i‖ ^ 2) = 1
    simp_rw [one_mul, norm_smul, mul_pow]
    rw [← Finset.mul_sum, ← hSdef, norm_inv, Real.norm_of_nonneg hc.le, inv_pow, hc2,
      inv_mul_cancel₀ hS.ne', Real.sqrt_one]
  have hEn : 2 ≤ Module.finrank ℝ Pt := by rw [finrank_euclideanSpace_fin]
  have hh : rayEnergy b = S / 2 := rfl
  obtain ⟨G, hG0, hmin, hsol, hnc, hasym⟩ :=
    Submission.NBody.exists_minimizing_hyperbolic_ray (E := Pt) (N := 3) hEn (by norm_num)
      (fun _ => 1) (fun _ => one_pos) 0 a ha_nc ha_norm (S / 2) (by positivity)
  -- finiteness of the action
  obtain ⟨α, β, -, -, hest⟩ := Submission.NBody.actionPot_le_holder (E := Pt) (N := 3)
    (m := fun _ => (1 : ℝ)) (by norm_num) (fun _ => one_pos) (h := S / 2) (by positivity)
  have hminG : MinimizingFrom0 (rayEnergy b) G := by
    intro T hT
    obtain ⟨h1, h2⟩ := hmin T hT
    refine ⟨h1, h2, ?_⟩
    rw [hh, show Submission.NBody.actionOn (E := Pt) (N := 3) (fun _ => (1 : ℝ)) (S / 2) G 0 T
      = _ from h1]
    exact lt_of_le_of_lt (hest _ _) ENNReal.ofReal_lt_top
  -- the extended solution, in the transcription of `MVBridge`
  set x := Submission.NBody.extendLeft G with hxdef
  have hsol' : MVBridge.IsNBodySolution (fun _ => (1:ℝ)) x :=
    ⟨hsol.contDiff, hsol.continuousAt_zero, hsol.eq⟩
  have hxG : ∀ t > 0, x t = G t := fun t ht => Submission.NBody.extendLeft_of_pos ht
  have hnc' : ∀ t > 0, MVBridge.WithoutCollisions (x t) := by
    intro t ht i j hij
    rw [hxG t ht]
    exact hnc t ht i j hij
  obtain ⟨hv, hn⟩ := MVBridge.newton_of_isNBodySolution hsol' hnc'
  have hevx : ∀ t > 0, x =ᶠ[𝓝 t] G := fun t ht => by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hxG s hs
  have hdx : ∀ t > 0, deriv x t = deriv G t := fun t ht => (hevx t ht).deriv_eq
  -- velocity and Newton for `G`
  have hvG : ∀ t > 0, ∀ i, HasDerivAt (fun s => posOf G s i) (velOf G t i) t := by
    intro t ht i
    have h1 := hv t ht i
    rw [hdx t ht] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    show G s i = x s i
    rw [hxG s hs]
  have hnG : ∀ t > 0, ∀ i, HasDerivAt (fun s => velOf G s i)
      (accel 1 (fun _ => 1) (posOf G t) i) t := by
    intro t ht i
    have h1 := hn t ht i
    rw [hxG t ht] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    show deriv G s i = deriv x s i
    rw [hdx s hs]
  -- linear growth
  have hasymG : ∀ i, (fun t => posOf G t i - t • b i) =o[atTop] (fun t => t) := by
    intro i
    refine (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => Pt) i).isBigO_comp _ atTop).trans_isLittleO
      hasym).congr_left (fun t => ?_)
    show G t i - (√(2 * (S / 2)) * t) • (c⁻¹ • b i) = G t i - t • b i
    rw [show 2 * (S / 2) = S by ring, ← hcdef, smul_smul, show c * t * c⁻¹ = t by field_simp]
  have hout := MVBridge.outgoing_of_linear_growth zero_le_one (fun _ => zero_le_one) hvG hnG
    hasymG hdist
  have hcoll : ∀ i, Tendsto (fun t => posOf G t i) (𝓝[>] 0) (𝓝 0) := by
    intro i
    have hx0 : x 0 = 0 := by
      rw [hxdef, Submission.NBody.extendLeft_of_nonpos le_rfl, hG0]
    refine (MVBridge.collision_of_isNBodySolution hsol' hx0 i).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    show x s i = G s i
    rw [hxG s hs]
  have hcf : ∀ t > 0, ∀ i j, i ≠ j → posOf G t i ≠ posOf G t j := by
    intro t ht i j hij he
    exact hnc t ht i j hij (by show dist (G t i) (G t j) = 0; rw [show G t i = G t j from he,
      dist_self])
  -- momentum and centre of mass, as in `MVBridge.ejection_of_MV`
  have hmom : ∀ t > 0, ∑ i, velOf G t i = 0 := by
    intro t ht
    have hPd : ∀ s, 0 < s → HasDerivAt (fun u => ∑ i, velOf G u i) 0 s := by
      intro s hs
      have h1 := HasDerivAt.sum (u := Finset.univ) (A := fun i u => velOf G u i)
        (A' := fun i => accel 1 (fun _ => 1) (posOf G s) i) (fun i _ => hnG s hs i)
      rwa [LagrangeEjection.sum_accel_unit] at h1
    have h1 : Tendsto (fun u => ∑ i, velOf G u i) atTop (𝓝 (∑ i, b i)) :=
      tendsto_finsetSum _ fun i _ => hout i
    have h2 : Tendsto (fun u => ∑ i, velOf G u i) atTop (𝓝 (∑ i, velOf G t i)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      exact LagrangeEjection.eq_of_hasDerivAt_zero_pos hPd ht hu
    rw [tendsto_nhds_unique h2 h1, hb]
  have hcm : ∀ t > 0, ∑ i, posOf G t i = 0 := by
    intro t ht
    have hQd : ∀ s, 0 < s → HasDerivAt (fun u => ∑ i, posOf G u i) 0 s := by
      intro s hs
      have h1 := HasDerivAt.sum (u := Finset.univ) (A := fun i u => posOf G u i)
        (A' := fun i => velOf G s i) (fun i _ => hvG s hs i)
      rwa [hmom s hs] at h1
    have h1 : Tendsto (fun u => ∑ i, posOf G u i) (𝓝[>] 0) (𝓝 (∑ _i : Fin 3, (0 : Pt))) :=
      tendsto_finsetSum _ fun i _ => hcoll i
    rw [Finset.sum_const_zero] at h1
    have h2 : Tendsto (fun u => ∑ i, posOf G u i) (𝓝[>] 0) (𝓝 (∑ i, posOf G t i)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact LagrangeEjection.eq_of_hasDerivAt_zero_pos hQd ht hu
    exact tendsto_nhds_unique h2 h1
  have hC2 : ContDiffOn ℝ 2 G (Ioi 0) :=
    hsol'.contDiff.congr fun t ht => (hxG t ht).symm
  exact ⟨G, hG0, hminG, ⟨hcf, hvG, hnG, hcoll, hout⟩, hmom, hcm, hC2⟩

/-- **Feeding `GoodEjectionStatement`.** The exported ray, together with its limiting shape,
zero angular momentum and a non-degenerate triangle for `t > 0`, is a good ejection in the sense
of `FullImageSpine`, with the conventions of `MVBridge.ejection_of_MV`. -/
theorem isGoodEjection_of_ray {G : ℝ → F3} {b L : Fin 3 → Pt}
    (hej : MVBridge.IsEjectionNoShape 1 (fun _ => 1) (posOf G) (velOf G) b)
    (hcm : ∀ t > 0, ∑ i, posOf G t i = 0)
    (hshape : ∀ i, Tendsto (fun t => (configSize (posOf G t))⁻¹ • posOf G t i) (𝓝[>] 0)
      (𝓝 (L i)))
    (hang : ∀ t > 0, FullImage.angMom (fun _ => 1) (posOf G t) (velOf G t) = 0)
    (htri : ∀ t > 0, NonCollinear (posOf G t)) :
    FullImage.IsGoodEjection 1 (fun _ => 1) (posOf G) (velOf G) L b :=
  ⟨hej.isEjection hshape, fun t ht => by simpa only [one_smul] using hcm t ht, hang, htri⟩

end CollinearScattering.RayBridge
