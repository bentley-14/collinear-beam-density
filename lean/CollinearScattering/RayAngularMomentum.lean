import CollinearScattering.RaySpine

/-!
# E1: a minimizing ray from total collision has zero angular momentum

`FullImage.rayAngMom : FullImage.RayAngMomStatement`.

Proof. Angular momentum `c` is conserved for `t > 0` (central forces). Rotate the ray by the
angle `ε θ(t)`, where `θ = 1` on `[0, 1]` and `θ = 0` on `[2, ∞)` (a smooth transition). The
rotated curve starts at `0` (rotations fix the total collision) and ends at `G 3`, so it competes
with `G` on `[0, 3]`, and it is absolutely continuous there. The potential is rotation invariant
and the kinetic energy changes by `ε θ' c + ε² θ'² I / 2`. On `(0, 1/2]` nothing changes; on
`(1/2, 3]` all integrands are continuous, so the comparison of actions becomes
`0 ≤ ε c ∫ θ' + ε² J = -ε c + ε² J` for every `ε`, whence `c = 0`.
-/

open Filter Topology Set MeasureTheory
open scoped ENNReal

namespace CollinearScattering.RayAngularMomentum

open CollinearScattering.RayBridge CollinearScattering.FullImage

local notation "F3" => PiLp 2 (fun _ : Fin 3 => Pt)

/-- Shortcut: instance search for this goes through a long path and times out. -/
local instance : ContinuousSMul ℝ F3 := IsBoundedSMul.continuousSMul

/-! ## Plane algebra -/

lemma pt_norm_sq (z : Pt) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma pt_inner (u v : Pt) : (inner ℝ u v : ℝ) = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

lemma perp_zero_apply (z : Pt) : perp z 0 = -z 1 := by simp [perp]
lemma perp_one_apply (z : Pt) : perp z 1 = z 0 := by simp [perp]

/-- The rotated velocity: `‖R(v + d perp g)‖² = ‖v‖² + 2 d ⟨perp g, v⟩ + d² ‖g‖²`. -/
lemma rot_vel_norm_sq (g v : Pt) (φ d : ℝ) :
    ‖(Real.cos φ • v + (-Real.sin φ * d) • g) +
        (Real.sin φ • perp v + (Real.cos φ * d) • perp g)‖ ^ 2
      = ‖v‖ ^ 2 + 2 * d * inner ℝ (perp g) v + d ^ 2 * ‖g‖ ^ 2 := by
  rw [pt_norm_sq, pt_norm_sq, pt_norm_sq, pt_inner]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perp_zero_apply, perp_one_apply]
  linear_combination ((v 0 - d * g 1) ^ 2 + (v 1 + d * g 0) ^ 2) * Real.sin_sq_add_cos_sq φ

/-- Central forces exert no torque. -/
lemma sum_cross_accel (q : Fin 3 → Pt) :
    ∑ i, (inner ℝ (perp (q i)) (accel 1 (fun _ => 1) q i) : ℝ) = 0 := by
  simp only [accel, Fin.sum_univ_three, one_smul]
  simp only [Fin.isValue, Fin.reduceEq, if_true, if_false, inner_add_right, inner_smul_right,
    inner_sub_right, zero_add, add_zero]
  rw [norm_sub_rev (q 0) (q 1), norm_sub_rev (q 0) (q 2), norm_sub_rev (q 1) (q 2)]
  simp only [pt_inner, perp_zero_apply, perp_one_apply]
  ring

/-! ## The quarter turn on configurations -/

noncomputable def perpLin : F3 →ₗ[ℝ] F3 where
  toFun x := (WithLp.equiv 2 (Fin 3 → Pt)).symm (fun i => perp (x i))
  map_add' x y := PiLp.ext fun i => by
    show perp ((x + y) i) = perp (x i) + perp (y i)
    rw [PiLp.add_apply]
    exact perp_add _ _
  map_smul' a x := PiLp.ext fun i => by
    show perp ((a • x) i) = a • perp (x i)
    rw [PiLp.smul_apply]
    exact perp_smul a (x i)

lemma perpLin_apply (x : F3) (i : Fin 3) : perpLin x i = perp (x i) := rfl

lemma norm_perpLin (x : F3) : ‖perpLin x‖ = ‖x‖ := by
  rw [PiLp.norm_eq_of_L2 (perpLin x), PiLp.norm_eq_of_L2 x]
  simp only [perpLin_apply, norm_perp]

noncomputable def perpCL : F3 →L[ℝ] F3 :=
  perpLin.mkContinuous 1 fun x => by rw [norm_perpLin, one_mul]

lemma perpCL_apply (x : F3) (i : Fin 3) : perpCL x i = perp (x i) := rfl

lemma norm_perpCL (x : F3) : ‖perpCL x‖ = ‖x‖ := norm_perpLin x

lemma dist_perpCL (x y : F3) : dist (perpCL x) (perpCL y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_perpCL]

lemma ac_perpCL {G : ℝ → F3} {a b : ℝ} (h : AbsolutelyContinuousOnInterval G a b) :
    AbsolutelyContinuousOnInterval (fun t => perpCL (G t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, hE⟩ := h ε hε
  exact ⟨δ, hδ, fun E hE1 hE2 => by simpa only [dist_perpCL] using hE E hE1 hE2⟩

/-! ## The cutoff -/

/-- `θ = 1` on `(-∞, 1]`, `θ = 0` on `[2, ∞)`. -/
noncomputable def θ (t : ℝ) : ℝ := Real.smoothTransition (2 - t)

lemma contDiff_θ : ContDiff ℝ 2 θ :=
  (Real.smoothTransition.contDiff (n := 2)).comp (contDiff_const.sub contDiff_id)

lemma hasDerivAt_θ (t : ℝ) : HasDerivAt θ (deriv θ t) t :=
  ((contDiff_θ.differentiable (by norm_num)) t).hasDerivAt

lemma continuous_dθ : Continuous (deriv θ) := contDiff_θ.continuous_deriv (by norm_num)

lemma θ_of_le {t : ℝ} (ht : t ≤ 1) : θ t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma θ_of_ge {t : ℝ} (ht : 2 ≤ t) : θ t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma dθ_of_lt {t : ℝ} (ht : t < 1) : deriv θ t = 0 := by
  have hev : θ =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact θ_of_le (le_of_lt hs)
  exact ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev).deriv

lemma integral_dθ : ∫ t in (1 / 2 : ℝ)..3, deriv θ t = -1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_θ t)
    (continuous_dθ.intervalIntegrable _ _), θ_of_ge (by norm_num), θ_of_le (by norm_num)]
  norm_num

/-! ## The rotated curve -/

/-- `G` rotated by the angle `ε θ(t)`. -/
noncomputable def var (G : ℝ → F3) (ε t : ℝ) : F3 :=
  Real.cos (ε * θ t) • G t + Real.sin (ε * θ t) • perpCL (G t)

/-- Its velocity. -/
noncomputable def varVel (G : ℝ → F3) (ε t : ℝ) : F3 :=
  (Real.cos (ε * θ t) • deriv G t + (-Real.sin (ε * θ t) * (ε * deriv θ t)) • G t) +
    (Real.sin (ε * θ t) • perpCL (deriv G t) +
      (Real.cos (ε * θ t) * (ε * deriv θ t)) • perpCL (G t))

lemma var_apply (G : ℝ → F3) (ε t : ℝ) (i : Fin 3) :
    var G ε t i = rot (ε * θ t) (G t i) := rfl

lemma hasDerivAt_var {G : ℝ → F3} {t : ℝ} (hG : HasDerivAt G (deriv G t) t) (ε : ℝ) :
    HasDerivAt (var G ε) (varVel G ε t) t := by
  have hφ : HasDerivAt (fun s => ε * θ s) (ε * deriv θ t) t := (hasDerivAt_θ t).const_mul ε
  have hP : HasDerivAt (fun s => perpCL (G s)) (perpCL (deriv G t)) t :=
    perpCL.hasFDerivAt.comp_hasDerivAt t hG
  have h1 : HasDerivAt (fun s => Real.cos (ε * θ s) • G s)
      (Real.cos (ε * θ t) • deriv G t + (-Real.sin (ε * θ t) * (ε * deriv θ t)) • G t) t :=
    hφ.cos.smul hG
  have h2 : HasDerivAt (fun s => Real.sin (ε * θ s) • perpCL (G s))
      (Real.sin (ε * θ t) • perpCL (deriv G t) +
        (Real.cos (ε * θ t) * (ε * deriv θ t)) • perpCL (G t)) t :=
    hφ.sin.smul hP
  exact h1.add h2

lemma varVel_norm_sq (G : ℝ → F3) (ε t : ℝ) (i : Fin 3) :
    ‖varVel G ε t i‖ ^ 2 = ‖deriv G t i‖ ^ 2 +
      2 * (ε * deriv θ t) * inner ℝ (perp (G t i)) (deriv G t i) +
      (ε * deriv θ t) ^ 2 * ‖G t i‖ ^ 2 :=
  rot_vel_norm_sq (G t i) (deriv G t i) _ _

lemma r_var (G : ℝ → F3) (ε t : ℝ) (i j : Fin 3) :
    ViscositySolutions.r (var G ε t) i j = ViscositySolutions.r (G t) i j := by
  show dist (var G ε t i) (var G ε t j) = dist (G t i) (G t j)
  rw [var_apply, var_apply, dist_eq_norm, dist_eq_norm, ← rot_sub, norm_rot]

lemma U_var (G : ℝ → F3) (ε t : ℝ) :
    ViscositySolutions.U (fun _ => (1 : ℝ)) (var G ε t) =
      ViscositySolutions.U (fun _ => (1 : ℝ)) (G t) := by
  simp only [ViscositySolutions.U, r_var]

/-! ## The Lagrangian -/

/-- The finite value of the Lagrangian with unit masses. -/
noncomputable def lagR (h : ℝ) (x v : F3) : ℝ :=
  1 / 2 * (∑ i, (1 : ℝ) * ‖v i‖ ^ 2) + ViscositySolutions.U (fun _ => (1 : ℝ)) x + h

lemma lagrangian_eq {h : ℝ} {x v : F3} (hx : ViscositySolutions.WithoutCollisions x) :
    Submission.NBody.lagrangian (E := Pt) (N := 3) (fun _ => (1 : ℝ)) h x v =
      ENNReal.ofReal (lagR h x v) := by
  unfold Submission.NBody.lagrangian
  rw [if_pos hx]
  rfl

lemma U_nonneg (x : F3) : 0 ≤ ViscositySolutions.U (fun _ => (1 : ℝ)) x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by norm_num) (inv_nonneg.2 dist_nonneg)

lemma lagR_nonneg {h : ℝ} (hh : 0 ≤ h) (x v : F3) : 0 ≤ lagR h x v := by
  unfold lagR
  have := U_nonneg x
  have : 0 ≤ ∑ i, (1 : ℝ) * ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  positivity

lemma lagR_var (h : ℝ) (G : ℝ → F3) (ε t : ℝ) :
    lagR h (var G ε t) (varVel G ε t) = lagR h (G t) (deriv G t) +
      ε * deriv θ t * (∑ i, (inner ℝ (perp (G t i)) (deriv G t i) : ℝ)) +
      ε ^ 2 * (1 / 2 * (deriv θ t ^ 2 * ∑ i, ‖G t i‖ ^ 2)) := by
  unfold lagR
  rw [U_var]
  simp only [one_mul, varVel_norm_sq, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- If `ε c ≤ ε² J` for every `ε`, then `c = 0`. -/
lemma eq_zero_of_quadratic {c J : ℝ} (h : ∀ ε : ℝ, ε * c ≤ ε ^ 2 * J) : c = 0 := by
  have hJ : 0 < |J| + 1 := by positivity
  have h1 := h (c / (|J| + 1))
  have h2 : J ≤ |J| := le_abs_self J
  have h3 : c ^ 2 * (|J| + 1) ≤ c ^ 2 * J := by
    have e1 : c / (|J| + 1) * c = c ^ 2 * (|J| + 1) / (|J| + 1) ^ 2 := by
      field_simp
    have e2 : (c / (|J| + 1)) ^ 2 * J = c ^ 2 * J / (|J| + 1) ^ 2 := by
      field_simp
    rw [e1, e2] at h1
    exact (div_le_div_iff_of_pos_right (by positivity)).1 h1
  nlinarith [sq_nonneg c, mul_le_mul_of_nonneg_left h2 (sq_nonneg c)]

/-! ## The variation argument -/

theorem angMom_eq_zero {b : Fin 3 → Pt} {G : ℝ → F3} (hray : IsMinRay b G) :
    ∀ t > 0, angMom (fun _ => 1) (posOf G t) (velOf G t) = 0 := by
  set h := rayEnergy b with hhdef
  have hh : 0 ≤ h := by
    show 0 ≤ (∑ i, ‖b i‖ ^ 2) / 2
    positivity
  have hdiff : ∀ t > 0, HasDerivAt G (deriv G t) t := fun t ht =>
    ((hray.smooth.differentiableOn (by norm_num)).differentiableAt
      (Ioi_mem_nhds ht)).hasDerivAt
  have hwc : ∀ t > 0, ViscositySolutions.WithoutCollisions (G t) := fun t ht i j hij =>
    dist_ne_zero.2 (hray.ejection.collisionFree t ht i j hij)
  have hwcv : ∀ ε, ∀ t > 0, ViscositySolutions.WithoutCollisions (var G ε t) :=
    fun ε t ht i j hij => by rw [r_var]; exact hwc t ht i j hij
  -- conservation of angular momentum
  set c : ℝ → ℝ := fun t => ∑ i, (inner ℝ (perp (G t i)) (deriv G t i) : ℝ) with hcdef
  have hc_deriv : ∀ t, 0 < t → HasDerivAt c 0 t := by
    intro t ht
    have hi : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        HasDerivAt (fun s => (inner ℝ (perp (G s i)) (deriv G s i) : ℝ))
          ((inner ℝ (perp (G t i)) (accel 1 (fun _ => 1) (posOf G t) i) : ℝ) +
            inner ℝ (perpL (deriv G t i)) (deriv G t i)) t := by
      intro i _
      have hv : HasDerivAt (fun s => G s i) (deriv G t i) t := hray.ejection.velocity t ht i
      have hn : HasDerivAt (fun s => deriv G s i) (accel 1 (fun _ => 1) (posOf G t) i) t :=
        hray.ejection.newton t ht i
      exact HasDerivAt.inner ℝ (perpL.hasFDerivAt.comp_hasDerivAt t hv) hn
    have hs : HasDerivAt c (∑ i, ((inner ℝ (perp (G t i)) (accel 1 (fun _ => 1) (posOf G t) i)
        : ℝ) + inner ℝ (perpL (deriv G t i)) (deriv G t i))) t := HasDerivAt.fun_sum hi
    refine hs.congr_deriv ?_
    rw [Finset.sum_add_distrib]
    have h2 : ∑ i, (inner ℝ (perpL (deriv G t i)) (deriv G t i) : ℝ) = 0 :=
      Finset.sum_eq_zero fun i _ => inner_perp_self _
    rw [h2, add_zero]
    exact sum_cross_accel (posOf G t)
  have hcconst : ∀ t, 0 < t → c t = c 1 := fun t ht =>
    LagrangeEjection.eq_of_hasDerivAt_zero_pos hc_deriv ht one_pos
  have hang : ∀ t > 0, angMom (fun _ => 1) (posOf G t) (velOf G t) = c t := by
    intro t _
    simp only [angMom, cross, one_mul]
    rfl
  suffices hc1 : c 1 = 0 by
    intro t ht
    rw [hang t ht, hcconst t ht, hc1]
  -- continuity on `(0, ∞)`
  have hGc : ContinuousOn G (Ioi 0) := hray.smooth.continuousOn
  have hG'c : ContinuousOn (deriv G) (Ioi 0) :=
    hray.smooth.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hGi : ∀ i, ContinuousOn (fun t => G t i) (Ioi 0) := fun i =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => Pt) i).continuous.comp_continuousOn hGc
  have hG'i : ∀ i, ContinuousOn (fun t => deriv G t i) (Ioi 0) := fun i =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => Pt) i).continuous.comp_continuousOn hG'c
  have hUc : ContinuousOn (fun t => ViscositySolutions.U (fun _ => (1 : ℝ)) (G t)) (Ioi 0) := by
    refine continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun i hi => ?_
    refine continuousOn_const.mul (ContinuousOn.inv₀
      (continuous_dist.comp_continuousOn ((hGi i).prodMk (hGi j))) fun t ht => ?_)
    exact hwc t ht i j (Finset.mem_Iio.1 hi).ne
  have hf0c : ContinuousOn (fun t => lagR h (G t) (deriv G t)) (Ioi 0) := by
    unfold lagR
    exact ((continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
      continuousOn_const.mul ((hG'i i).norm.pow 2))).add hUc).add continuousOn_const
  have hIc : ContinuousOn (fun t => ∑ i, ‖G t i‖ ^ 2) (Ioi 0) :=
    continuousOn_finsetSum _ fun i _ => (hGi i).norm.pow 2
  have hsub : uIcc (1 / 2 : ℝ) 3 ⊆ Ioi 0 := by
    rw [uIcc_of_le (by norm_num)]
    intro t ht
    exact lt_of_lt_of_le (by norm_num) ht.1
  have hA : IntervalIntegrable (fun t => lagR h (G t) (deriv G t)) volume (1 / 2) 3 :=
    (hf0c.mono hsub).intervalIntegrable
  have hB : IntervalIntegrable (fun t => deriv θ t) volume (1 / 2) 3 :=
    continuous_dθ.intervalIntegrable _ _
  have hC : IntervalIntegrable (fun t => 1 / 2 * (deriv θ t ^ 2 * ∑ i, ‖G t i‖ ^ 2)) volume
      (1 / 2) 3 :=
    (continuousOn_const.mul ((continuous_dθ.pow 2).continuousOn.mul (hIc.mono hsub)))
      |>.intervalIntegrable
  set J := ∫ t in (1 / 2 : ℝ)..3, 1 / 2 * (deriv θ t ^ 2 * ∑ i, ‖G t i‖ ^ 2) with hJdef
  -- the minimality on `[0, 3]`
  obtain ⟨hmin3, hac3, hfin3⟩ := hray.minimizing 3 (by norm_num)
  have hmin3' : Submission.NBody.actionOn (E := Pt) (N := 3) (fun _ => (1 : ℝ)) h G 0 3 =
      Submission.NBody.actionPot (E := Pt) (N := 3) (fun _ => (1 : ℝ)) h (G 0) (G 3) := hmin3
  apply eq_zero_of_quadratic (J := J)
  intro ε
  -- the competitor
  have hcos : AbsolutelyContinuousOnInterval (fun t => Real.cos (ε * θ t)) 0 3 :=
    ContDiffOn.absolutelyContinuousOnInterval
      ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_θ)).of_le (by norm_num)).contDiffOn
  have hsin : AbsolutelyContinuousOnInterval (fun t => Real.sin (ε * θ t)) 0 3 :=
    ContDiffOn.absolutelyContinuousOnInterval
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_θ)).of_le (by norm_num)).contDiffOn
  have hvac : AbsolutelyContinuousOnInterval (var G ε) 0 3 := by
    have hsum := (hcos.smul hac3).add (hsin.smul (ac_perpCL hac3))
    have hfun : var G ε = (fun t => Real.cos (ε * θ t)) • G +
        (fun t => Real.sin (ε * θ t)) • (fun t => perpCL (G t)) := by
      funext t
      simp only [var, Pi.add_apply, Pi.smul_apply']
    rw [hfun]
    exact hsum
  have hv0 : var G ε 0 = G 0 := by
    unfold var
    rw [hray.start, map_zero, smul_zero, smul_zero, add_zero]
  have hv3 : var G ε 3 = G 3 := by
    unfold var
    rw [θ_of_ge (by norm_num), mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
      add_zero]
  have hpot := Submission.NBody.actionPot_le_of_interval (E := Pt) (N := 3)
    (m := fun _ => (1 : ℝ)) (h := h) (x := G 0) (y := G 3) (by norm_num : (0 : ℝ) < 3) hv0 hv3
    hvac
  rw [← hmin3',
    Submission.NBody.actionOn_add (E := Pt) (N := 3) (m := fun _ => (1 : ℝ)) (h := h) G
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 3),
    Submission.NBody.actionOn_add (E := Pt) (N := 3) (m := fun _ => (1 : ℝ)) (h := h) (var G ε)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 3)] at hpot
  -- the first pieces agree
  have hfirst : Submission.NBody.actionOn (E := Pt) (N := 3) (fun _ => (1 : ℝ)) h (var G ε) 0
      (1 / 2) = Submission.NBody.actionOn (E := Pt) (N := 3) (fun _ => (1 : ℝ)) h G 0 (1 / 2) := by
    unfold Submission.NBody.actionOn
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := by linarith [ht.2]
    rw [(hasDerivAt_var (hdiff t ht0) ε).deriv, lagrangian_eq (hwcv ε t ht0),
      lagrangian_eq (hwc t ht0), lagR_var, dθ_of_lt ht1]
    simp
  have hfinA : Submission.NBody.actionOn (E := Pt) (N := 3) (fun _ => (1 : ℝ)) h G 0 (1 / 2)
      ≠ ⊤ := by
    have := hfin3
    rw [Submission.NBody.actionOn_add (E := Pt) (N := 3) (m := fun _ => (1 : ℝ)) (h := h) G
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 3)] at this
    exact (ENNReal.add_lt_top.1 this).1.ne
  rw [hfirst] at hpot
  have hle := (ENNReal.add_le_add_iff_left hfinA).1 hpot
  -- the second pieces as real integrals
  set fε : ℝ → ℝ := fun t => lagR h (var G ε t) (varVel G ε t) with hfεdef
  have hfε_eq : EqOn fε (fun t => lagR h (G t) (deriv G t) + (ε * c 1) * deriv θ t +
      ε ^ 2 * (1 / 2 * (deriv θ t ^ 2 * ∑ i, ‖G t i‖ ^ 2))) (Ioi 0) := by
    intro t ht
    simp only [hfεdef]
    rw [lagR_var, ← hcconst t ht]
    ring
  have hgc : ContinuousOn (fun t => lagR h (G t) (deriv G t) + (ε * c 1) * deriv θ t +
      ε ^ 2 * (1 / 2 * (deriv θ t ^ 2 * ∑ i, ‖G t i‖ ^ 2))) (Ioi 0) :=
    (hf0c.add (continuousOn_const.mul continuous_dθ.continuousOn)).add
      (continuousOn_const.mul (continuousOn_const.mul ((continuous_dθ.pow 2).continuousOn.mul hIc)))
  have hfεc : ContinuousOn fε (Ioi 0) := hgc.congr hfε_eq
  have hIcc : Icc (1 / 2 : ℝ) 3 ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le (by norm_num) ht.1
  have hsecond : ∀ (γ : ℝ → F3) (f : ℝ → ℝ), (∀ t ∈ Ioc (1 / 2 : ℝ) 3,
      Submission.NBody.lagrangian (E := Pt) (N := 3) (fun _ => (1 : ℝ)) h (γ t) (deriv γ t) =
        ENNReal.ofReal (f t)) → ContinuousOn f (Ioi 0) → (∀ t > 0, 0 ≤ f t) →
      Submission.NBody.actionOn (E := Pt) (N := 3) (fun _ => (1 : ℝ)) h γ (1 / 2) 3 =
        ENNReal.ofReal (∫ t in (1 / 2 : ℝ)..3, f t) := by
    intro γ f hγ hfc hf0
    unfold Submission.NBody.actionOn
    rw [setLIntegral_congr_fun measurableSet_Ioc hγ,
      intervalIntegral.integral_of_le (by norm_num), ofReal_integral_eq_lintegral_ofReal]
    · exact ((hfc.mono hIcc).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht =>
        hf0 t (lt_trans (by norm_num) ht.1))
  have h2G := hsecond G (fun t => lagR h (G t) (deriv G t))
    (fun t ht => lagrangian_eq (hwc t (lt_trans (by norm_num) ht.1))) hf0c
    (fun t _ => lagR_nonneg hh _ _)
  have h2v := hsecond (var G ε) fε (fun t ht => by
      have ht0 : 0 < t := lt_trans (by norm_num) ht.1
      rw [(hasDerivAt_var (hdiff t ht0) ε).deriv]
      exact lagrangian_eq (hwcv ε t ht0)) hfεc (fun t _ => lagR_nonneg hh _ _)
  rw [h2G, h2v] at hle
  have hnn : 0 ≤ ∫ t in (1 / 2 : ℝ)..3, fε t :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t _ => lagR_nonneg hh _ _)
  rw [ENNReal.ofReal_le_ofReal_iff hnn] at hle
  have hint : ∫ t in (1 / 2 : ℝ)..3, fε t =
      (∫ t in (1 / 2 : ℝ)..3, lagR h (G t) (deriv G t)) + (ε * c 1) * (-1) + ε ^ 2 * J := by
    rw [intervalIntegral.integral_congr (fun t ht => hfε_eq (hsub ht)),
      intervalIntegral.integral_add (hA.add (hB.const_mul _)) (hC.const_mul _),
      intervalIntegral.integral_add hA (hB.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_dθ]
  rw [hint] at hle
  linarith

end CollinearScattering.RayAngularMomentum

namespace CollinearScattering.FullImage

/-- **E1.** A minimizing ray from total collision has zero angular momentum. -/
theorem rayAngMom : RayAngMomStatement := fun _ _ hray =>
  RayAngularMomentum.angMom_eq_zero hray

end CollinearScattering.FullImage
