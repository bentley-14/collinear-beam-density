/-
The n-body equation with the kernel truncated inside radius `rc`.
* It is globally Lipschitz, so it has a solution for all time through every state.
* A solution of Newton's equations on the past half-line with separations at least `rc`
  coincides there with the truncated solution through its state at time 0 (uniqueness).
* Hence: a truncated solution that starts from the end state of a past half-line solution has
  incoming velocities exactly `a`; if it also stays separated in the future and its velocities
  converge, it is a scattering solution.
-/
import CollinearScattering.HalfLine
import CollinearScattering.TwoBody

open Filter Topology Set
open scoped NNReal

namespace CollinearScattering

variable {n : ℕ} {G rc : ℝ} {m : Fin n → ℝ}

/-- Acceleration with the truncated kernel. -/
noncomputable def accelCut (G : ℝ) (m : Fin n → ℝ) (rc : ℝ) (x : Fin n → Pt) (i : Fin n) : Pt :=
  G • ∑ j, if j = i then 0 else m j • gcut rc (x j - x i)

theorem accelCut_eq {x : Fin n → Pt} (hsep : ∀ i j, i ≠ j → rc ≤ ‖x j - x i‖) :
    accelCut G m rc x = accel G m x := by
  funext i
  rw [accel_eq]
  unfold accelCut
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · simp [h]
  · rw [if_neg h, if_neg h, gcut_eq (hsep i j (Ne.symm h))]

theorem accelCut_lipschitz (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hrc : 0 < rc) (x y : Fin n → Pt) :
    ‖accelCut G m rc x - accelCut G m rc y‖ ≤ G * (∑ j, m j) * (8 / rc ^ 3) * ‖x - y‖ := by
  have hM : 0 ≤ ∑ j, m j := Finset.sum_nonneg fun j _ => hm j
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  simp only [Pi.sub_apply, accelCut]
  rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg hG, mul_assoc,
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hG
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  by_cases hj : j = i
  · simp only [if_pos hj, sub_self, norm_zero]
    have := hm j
    positivity
  · simp only [if_neg hj]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hm j)]
    apply mul_le_mul_of_nonneg_left _ (hm j)
    have h1 := gcut_lipschitz hrc (x j - x i) (y j - y i)
    have e : (x j - x i) - (y j - y i) = (x - y) j - (x - y) i := by
      simp only [Pi.sub_apply]; abel
    rw [e] at h1
    have h2 := norm_coord_sub_le (x - y) i j
    have hc : 0 ≤ 4 / rc ^ 3 := by positivity
    calc ‖gcut rc (x j - x i) - gcut rc (y j - y i)‖
        ≤ 4 / rc ^ 3 * ‖(x - y) j - (x - y) i‖ := h1
      _ ≤ 4 / rc ^ 3 * (2 * ‖x - y‖) := mul_le_mul_of_nonneg_left h2 hc
      _ = 8 / rc ^ 3 * ‖x - y‖ := by ring

/-- Phase space of positions and velocities. -/
abbrev PS (n : ℕ) := (Fin n → Pt) × (Fin n → Pt)

/-- The truncated vector field on phase space. -/
noncomputable def cutField (G : ℝ) (m : Fin n → ℝ) (rc : ℝ) (x : PS n) : PS n :=
  (x.2, accelCut G m rc x.1)

/-- Lipschitz constant of the truncated field. -/
noncomputable def cutK (G : ℝ) (m : Fin n → ℝ) (rc : ℝ) : ℝ := 1 + G * (∑ j, m j) * (8 / rc ^ 3)

theorem cutK_pos (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hrc : 0 < rc) : 0 < cutK G m rc := by
  have hM : 0 ≤ ∑ j, m j := Finset.sum_nonneg fun j _ => hm j
  unfold cutK; positivity

theorem cutField_lipschitz (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hrc : 0 < rc) (x y : PS n) :
    ‖cutField G m rc x - cutField G m rc y‖ ≤ cutK G m rc * ‖x - y‖ := by
  have hM : 0 ≤ ∑ j, m j := Finset.sum_nonneg fun j _ => hm j
  have h1 : ‖x.1 - y.1‖ ≤ ‖x - y‖ := norm_fst_le (x - y)
  have h2 : ‖x.2 - y.2‖ ≤ ‖x - y‖ := norm_snd_le (x - y)
  have hxy := norm_nonneg (x - y)
  have hc : 0 ≤ G * (∑ j, m j) * (8 / rc ^ 3) := by positivity
  unfold cutField cutK
  rw [Prod.mk_sub_mk, Prod.norm_def]
  refine max_le (by nlinarith) ?_
  have h3 := accelCut_lipschitz (G := G) (m := m) hG hm hrc x.1 y.1
  calc ‖accelCut G m rc x.1 - accelCut G m rc y.1‖
      ≤ G * (∑ j, m j) * (8 / rc ^ 3) * ‖x.1 - y.1‖ := h3
    _ ≤ G * (∑ j, m j) * (8 / rc ^ 3) * ‖x - y‖ := mul_le_mul_of_nonneg_left h1 hc
    _ ≤ (1 + G * (∑ j, m j) * (8 / rc ^ 3)) * ‖x - y‖ := by nlinarith

/-- `X` solves the truncated equation for all time. -/
def IsCutSolution (G : ℝ) (m : Fin n → ℝ) (rc : ℝ) (X : ℝ → PS n) : Prop :=
  ∀ t, HasDerivAt X (cutField G m rc (X t)) t

theorem exists_cutSolution (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hrc : 0 < rc) (x₀ : PS n) :
    ∃ X : ℝ → PS n, X 0 = x₀ ∧ IsCutSolution G m rc X :=
  exists_global_solution (cutK_pos hG hm hrc) (cutField_lipschitz hG hm hrc) x₀

theorem IsCutSolution.hasDerivAt_fst {X : ℝ → PS n} (h : IsCutSolution G m rc X) (t : ℝ) :
    HasDerivAt (fun s => (X s).1) (X t).2 t :=
  (ContinuousLinearMap.fst ℝ (Fin n → Pt) (Fin n → Pt)).hasFDerivAt.comp_hasDerivAt t (h t)

theorem IsCutSolution.hasDerivAt_snd {X : ℝ → PS n} (h : IsCutSolution G m rc X) (t : ℝ) :
    HasDerivAt (fun s => (X s).2) (accelCut G m rc (X t).1) t :=
  (ContinuousLinearMap.snd ℝ (Fin n → Pt) (Fin n → Pt)).hasFDerivAt.comp_hasDerivAt t (h t)

/-- Backward uniqueness: a curve that solves the truncated equation at all times `t ≤ 0` and
agrees with a truncated solution at time 0 agrees with it on the past half-line. -/
theorem IsCutSolution.eq_of_past (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hrc : 0 < rc)
    {X Y : ℝ → PS n} (hX : IsCutSolution G m rc X)
    (hY : ∀ t, t ≤ 0 → HasDerivAt Y (cutField G m rc (Y t)) t) (h0 : Y 0 = X 0)
    {t : ℝ} (ht : t ≤ 0) : Y t = X t := by
  have hlip : ∀ s ∈ Ioc t 0, LipschitzOnWith ⟨cutK G m rc, (cutK_pos hG hm hrc).le⟩
      (cutField G m rc) univ := fun s _ =>
    (LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm]
      exact cutField_lipschitz hG hm hrc x y).lipschitzOnWith
  have key := ODE_solution_unique_of_mem_Icc_left (v := fun _ => cutField G m rc)
    (s := fun _ => univ) (f := Y) (g := X) hlip
    (fun s hs => (hY s hs.2).continuousAt.continuousWithinAt)
    (fun s hs => (hY s hs.2).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (fun s _ => (hX s).continuousAt.continuousWithinAt)
    (fun s _ => (hX s).hasDerivWithinAt) (fun _ _ => mem_univ _) h0
  exact key (left_mem_Icc.mpr ht)

/-- **From a past half-line solution to a scattering solution.** -/
theorem scatters_of_cut (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hrc : 0 < rc)
    {q p : ℝ → Fin n → Pt} {a c : Fin n → Pt}
    (hpastsol : ∀ t, t ≤ 0 → HasDerivAt q (p t) t ∧ HasDerivAt p (accel G m (q t)) t)
    (hpastlim : ∀ i, Tendsto (fun t => p t i) atBot (𝓝 (a i)))
    (hpastsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → rc ≤ ‖q t j - q t i‖)
    {X : ℝ → PS n} (hX : IsCutSolution G m rc X) (hX0 : X 0 = (q 0, p 0))
    (hfutsep : ∀ t, 0 ≤ t → ∀ i j, i ≠ j → rc ≤ ‖(X t).1 j - (X t).1 i‖)
    (hfutlim : ∀ i, Tendsto (fun t => (X t).2 i) atTop (𝓝 (c i))) :
    Scatters G m a c := by
  have hY : ∀ t, t ≤ 0 → HasDerivAt (fun s => ((q s, p s) : PS n))
      (cutField G m rc (q t, p t)) t := by
    intro t ht
    obtain ⟨h1, h2⟩ := hpastsol t ht
    have := h1.prodMk h2
    unfold cutField
    rwa [accelCut_eq (hpastsep t ht)]
  have heq : ∀ t, t ≤ 0 → ((q t, p t) : PS n) = X t := fun t ht =>
    hX.eq_of_past hG hm hrc (Y := fun s => (q s, p s)) hY hX0.symm ht
  have hsep : ∀ t i j, i ≠ j → rc ≤ ‖(X t).1 j - (X t).1 i‖ := by
    intro t i j hij
    rcases le_total 0 t with ht | ht
    · exact hfutsep t ht i j hij
    · rw [← heq t ht]; exact hpastsep t ht i j hij
  refine ⟨fun t => (X t).1, fun t => (X t).2, ⟨fun t i j hij h => ?_, fun t i => ?_, fun t i => ?_⟩,
    fun i => ?_, hfutlim⟩
  · have := hsep t i j hij
    rw [h, sub_self, norm_zero] at this
    linarith
  · exact hasDerivAt_pi.1 (hX.hasDerivAt_fst t) i
  · have := hasDerivAt_pi.1 (hX.hasDerivAt_snd t) i
    rwa [accelCut_eq (hsep t)] at this
  · refine (hpastlim i).congr' ?_
    filter_upwards [eventually_le_atBot 0] with t ht
    rw [← heq t ht]

/-- **Global solutions with exact incoming velocities.** Through every pre-encounter
configuration `b` (in the sense of `SetupH`) there is a solution of the truncated equation for
all time whose incoming velocities are exactly `a`. It is a scattering solution as soon as it
stays separated in the future and its velocities converge. -/
theorem exists_cut_of_setupH {κ R : ℝ} {b a : Fin n → Pt} (S : SetupH G κ R m b a)
    (hrc : 0 < rc) (hrcR : rc ≤ κ / 2 * R) :
    ∃ X : ℝ → PS n, IsCutSolution G m rc X ∧ (X 0).1 = b ∧
      ‖(X 0).2 - a‖ ≤ 2 * forceConst G (κ / 2) m / R ∧
      (∀ i, Tendsto (fun t => (X t).2 i) atBot (𝓝 (a i))) ∧
      (∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ / 2 * (R + |t|) ≤ ‖(X t).1 j - (X t).1 i‖) ∧
      (∀ t, t ≤ 0 → ‖(X t).2 - a‖ ≤ 2 * forceConst G (κ / 2) m / R) ∧
      ∀ c : Fin n → Pt, (∀ t, 0 ≤ t → ∀ i j, i ≠ j → rc ≤ ‖(X t).1 j - (X t).1 i‖) →
        (∀ i, Tendsto (fun t => (X t).2 i) atTop (𝓝 (c i))) → Scatters G m a c := by
  obtain ⟨q, p, hq0, hsol, hlim, hsep, hvel⟩ := exists_past_solution S
  obtain ⟨X, hX0, hX⟩ := exists_cutSolution (n := n) S.hG S.hm hrc (q 0, p 0)
  have hκ := S.hκ
  have hR := S.hR
  have hsep' : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → rc ≤ ‖q t j - q t i‖ := by
    intro t ht i j hij
    have h1 := hsep t ht i j hij
    have h2 : κ / 2 * R ≤ κ / 2 * (R + |t|) := by
      have := abs_nonneg t
      nlinarith
    linarith
  have hY : ∀ t, t ≤ 0 → HasDerivAt (fun s => ((q s, p s) : PS n))
      (cutField G m rc (q t, p t)) t := by
    intro t ht
    obtain ⟨h1, h2⟩ := hsol t ht
    have := h1.prodMk h2
    unfold cutField
    rwa [accelCut_eq (hsep' t ht)]
  have heq : ∀ t, t ≤ 0 → ((q t, p t) : PS n) = X t := fun t ht =>
    hX.eq_of_past S.hG S.hm hrc (Y := fun s => (q s, p s)) hY hX0.symm ht
  refine ⟨X, hX, by rw [hX0]; exact hq0, by rw [hX0]; exact hvel 0, fun i => ?_,
    fun t ht i j hij => ?_, fun t ht => ?_, fun c hfs hfl => ?_⟩
  · refine (hlim i).congr' ?_
    filter_upwards [eventually_le_atBot 0] with t ht
    rw [← heq t ht]
  · rw [← heq t ht]; exact hsep t ht i j hij
  · rw [← heq t ht]; exact hvel t
  · exact scatters_of_cut S.hG S.hm hrc hsol hlim hsep' hX hX0 hfs hfl

/-- Continuous dependence of truncated solutions on the state at time 0, forward in time. -/
theorem IsCutSolution.dist_le (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hrc : 0 < rc)
    {X Y : ℝ → PS n} (hX : IsCutSolution G m rc X) (hY : IsCutSolution G m rc Y)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖X t - Y t‖ ≤ ‖X 0 - Y 0‖ * Real.exp (cutK G m rc * t) := by
  have hlip : ∀ s : ℝ, LipschitzWith ⟨cutK G m rc, (cutK_pos hG hm hrc).le⟩
      (cutField G m rc) := fun _ =>
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm]
      exact cutField_lipschitz hG hm hrc x y
  have key := dist_le_of_trajectories_ODE (v := fun _ => cutField G m rc) (f := X) (g := Y)
    (a := 0) (b := t) (δ := ‖X 0 - Y 0‖) hlip
    (fun s _ => (hX s).continuousAt.continuousWithinAt)
    (fun s _ => (hX s).hasDerivWithinAt)
    (fun s _ => (hY s).continuousAt.continuousWithinAt)
    (fun s _ => (hY s).hasDerivWithinAt) (by rw [dist_eq_norm]) t (right_mem_Icc.mpr ht)
  rw [dist_eq_norm] at key
  rw [sub_zero] at key
  exact key

/-- Position deviation from the free line in the past, from a velocity bound. -/
theorem past_pos_dev {X : ℝ → PS n} (hX : IsCutSolution G m rc X) {a : Fin n → Pt} {εv : ℝ}
    (hv : ∀ t, t ≤ 0 → ‖(X t).2 - a‖ ≤ εv) {t : ℝ} (ht : t ≤ 0) :
    ‖(X t).1 - ((X 0).1 + t • a)‖ ≤ εv * |t| := by
  have hd : ∀ s, HasDerivAt (fun s => (X s).1 - ((X 0).1 + s • a)) ((X s).2 - a) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => (X 0).1 + s • a) a s := by
      simpa using ((hasDerivAt_id s).smul_const a).const_add (X 0).1
    exact (hX.hasDerivAt_fst s).sub h1
  have hB : ∀ x : ℝ, HasDerivAt (fun y : ℝ => εv * y) εv x := fun x => by
    simpa using (hasDerivAt_id x).const_mul εv
  have key := norm_sub_le_of_norm_deriv_le (f := fun s => (X s).1 - ((X 0).1 + s • a))
    (f' := fun s => (X s).2 - a) (B := fun y => εv * y) (B' := fun _ => εv) ht
    (fun s _ => hd s) (fun s _ => hB s) (fun s hs => hv s hs.2)
  beta_reduce at key
  have e0 : (X 0).1 - ((X 0).1 + (0:ℝ) • a) = 0 := by simp
  rw [e0, zero_sub, norm_neg] at key
  rw [abs_of_nonpos ht]
  linarith

end CollinearScattering
