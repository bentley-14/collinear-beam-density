import CollinearScattering.RayAngularMomentum
import CollinearScattering.RayEulerTrial
import CollinearScattering.ShapeLimit

/-!
# E3, auxiliary facts

Elementary ingredients of `RayNotOnLine.lean`.

* `inv_le_taylor`: `1 / y ≤ 1 / r - (y² - r²) / (2 r³) + 3 (y² - r²)² / (8 r⁵)` for `0 < r ≤ y`.
* `U_add_le`, `kin_add`, `lagR_add_le`: the Lagrangian of a configuration displaced by
  `c • (w i • n)`, with `n` a unit vector normal to all positions and velocities.
* `ac_beta`: the Hardy trial `beta s0` of `RayEulerTrial` is absolutely continuous.
* `euler_pot`, `euler_K`, `sum_ω_sq`, `eu_ne`: the constants of a relabelled `euler0`.
* `nonCollinear_rot_lagrange0`, `nonCollinear_rot_lagrangeMirror`.
-/

open Filter Topology Set MeasureTheory

namespace CollinearScattering.RayNotOnLine

open CollinearScattering.RayEulerTrial CollinearScattering.RayAngularMomentum

local notation "F3" => PiLp 2 (fun _ : Fin 3 => Pt)

/-- Shortcut: instance search for this goes through a long path and times out. -/
local instance : ContinuousSMul ℝ F3 := IsBoundedSMul.continuousSMul

/-! ## Elementary inequalities -/

lemma inv_le_taylor {r y : ℝ} (hr : 0 < r) (hry : r ≤ y) :
    y⁻¹ ≤ r⁻¹ - (y ^ 2 - r ^ 2) / (2 * r ^ 3) + 3 * (y ^ 2 - r ^ 2) ^ 2 / (8 * r ^ 5) := by
  have hy : 0 < y := hr.trans_le hry
  have key : r⁻¹ - (y ^ 2 - r ^ 2) / (2 * r ^ 3) + 3 * (y ^ 2 - r ^ 2) ^ 2 / (8 * r ^ 5) - y⁻¹
      = (y - r) ^ 3 * (3 * y ^ 2 + 9 * y * r + 8 * r ^ 2) / (8 * r ^ 5 * y) := by
    field_simp
    ring
  have h0 : 0 ≤ (y - r) ^ 3 * (3 * y ^ 2 + 9 * y * r + 8 * r ^ 2) / (8 * r ^ 5 * y) :=
    div_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.2 hry) 3) (by positivity)) (by positivity)
  linarith

lemma norm_add_smul_sq {x n : Pt} (hxn : (inner ℝ x n : ℝ) = 0) (hn : ‖n‖ = 1) (c : ℝ) :
    ‖x + c • n‖ ^ 2 = ‖x‖ ^ 2 + c ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, hxn, norm_smul, hn, Real.norm_eq_abs, mul_one, sq_abs]
  ring

/-- One pair of the potential under a normal displacement. -/
lemma pair_inv_le {x y n : Pt} (hxy : x ≠ y) (hxn : (inner ℝ (x - y) n : ℝ) = 0) (hn : ‖n‖ = 1)
    (c a b : ℝ) :
    (dist (x + c • (a • n)) (y + c • (b • n)))⁻¹ ≤ (dist x y)⁻¹
      - c ^ 2 / 2 * ((a - b) ^ 2 / dist x y ^ 3)
      + c ^ 4 * (3 * (a - b) ^ 4 / (8 * dist x y ^ 5)) := by
  have he : x + c • (a • n) - (y + c • (b • n)) = (x - y) + (c * (a - b)) • n := by
    rw [smul_smul, smul_smul, mul_sub, sub_smul]
    abel
  have hsq : dist (x + c • (a • n)) (y + c • (b • n)) ^ 2 = dist x y ^ 2 + (c * (a - b)) ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, he, norm_add_smul_sq hxn hn]
  have hr : 0 < dist x y := dist_pos.2 hxy
  have hle : dist x y ≤ dist (x + c • (a • n)) (y + c • (b • n)) := by
    refine (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
    rw [hsq]
    nlinarith [sq_nonneg (c * (a - b))]
  have key := inv_le_taylor hr hle
  rw [hsq] at key
  exact key.trans_eq (by ring)

/-! ## Sums over the pairs of three bodies -/

lemma pair_sum (f : Fin 3 → Fin 3 → ℝ) :
    ∑ j, ∑ i ∈ Finset.Iio j, f i j = f 0 1 + f 0 2 + f 1 2 := by
  rw [Fin.sum_univ_three, show Finset.Iio (0 : Fin 3) = ∅ by decide,
    show Finset.Iio (1 : Fin 3) = {0} by decide, show Finset.Iio (2 : Fin 3) = {0, 1} by decide,
    Finset.sum_empty, Finset.sum_singleton, Finset.sum_pair (by decide)]
  ring

lemma U_eq (x : F3) : ViscositySolutions.U (fun _ => (1 : ℝ)) x =
    (dist (x 0) (x 1))⁻¹ + (dist (x 0) (x 2))⁻¹ + (dist (x 1) (x 2))⁻¹ := by
  unfold ViscositySolutions.U ViscositySolutions.r
  rw [pair_sum (fun i j => (1 : ℝ) * 1 * (dist (x i) (x j))⁻¹)]
  simp only [one_mul]

/-- `Σ_{i<j} (w i - w j)² / r_ij³`. -/
noncomputable def Kp (w : Fin 3 → ℝ) (x : F3) : ℝ :=
  ∑ j, ∑ i ∈ Finset.Iio j, (w i - w j) ^ 2 / dist (x i) (x j) ^ 3

/-- `Σ_{i<j} 3 (w i - w j)⁴ / (8 r_ij⁵)`. -/
noncomputable def R4 (w : Fin 3 → ℝ) (x : F3) : ℝ :=
  ∑ j, ∑ i ∈ Finset.Iio j, 3 * (w i - w j) ^ 4 / (8 * dist (x i) (x j) ^ 5)

/-! ## The displaced configuration -/

/-- The configuration `i ↦ w i • n`. -/
noncomputable def Wof (w : Fin 3 → ℝ) (n : Pt) : F3 :=
  (WithLp.equiv 2 (Fin 3 → Pt)).symm (fun i => w i • n)

lemma Wof_apply (w : Fin 3 → ℝ) (n : Pt) (i : Fin 3) : Wof w n i = w i • n := rfl

lemma add_smul_Wof_apply (x : F3) (c : ℝ) (w : Fin 3 → ℝ) (n : Pt) (i : Fin 3) :
    (x + c • Wof w n) i = x i + c • (w i • n) := by
  rw [PiLp.add_apply, PiLp.smul_apply, Wof_apply]

lemma U_add_le {x : F3} {n : Pt} (hn : ‖n‖ = 1) (hx : ∀ i, (inner ℝ (x i) n : ℝ) = 0)
    (hwc : ∀ i j, i ≠ j → x i ≠ x j) (w : Fin 3 → ℝ) (c : ℝ) :
    ViscositySolutions.U (fun _ => (1 : ℝ)) (x + c • Wof w n) ≤
      ViscositySolutions.U (fun _ => (1 : ℝ)) x - c ^ 2 / 2 * Kp w x + c ^ 4 * R4 w x := by
  have hxn : ∀ i j, (inner ℝ (x i - x j) n : ℝ) = 0 := fun i j => by
    rw [inner_sub_left, hx, hx, sub_zero]
  rw [U_eq, U_eq, Kp, R4, pair_sum (fun i j => (w i - w j) ^ 2 / dist (x i) (x j) ^ 3),
    pair_sum (fun i j => 3 * (w i - w j) ^ 4 / (8 * dist (x i) (x j) ^ 5))]
  simp only [add_smul_Wof_apply]
  have p01 := pair_inv_le (hwc 0 1 (by decide)) (hxn 0 1) hn c (w 0) (w 1)
  have p02 := pair_inv_le (hwc 0 2 (by decide)) (hxn 0 2) hn c (w 0) (w 2)
  have p12 := pair_inv_le (hwc 1 2 (by decide)) (hxn 1 2) hn c (w 1) (w 2)
  exact (add_le_add (add_le_add p01 p02) p12).trans_eq (by ring)

lemma kin_add {v : F3} {n : Pt} (hn : ‖n‖ = 1) (hv : ∀ i, (inner ℝ (v i) n : ℝ) = 0)
    (w : Fin 3 → ℝ) (c : ℝ) :
    ∑ i, (1 : ℝ) * ‖(v + c • Wof w n) i‖ ^ 2 =
      ∑ i, (1 : ℝ) * ‖v i‖ ^ 2 + c ^ 2 * ∑ i, w i ^ 2 := by
  simp only [Fin.sum_univ_three, add_smul_Wof_apply, smul_smul]
  rw [norm_add_smul_sq (hv 0) hn, norm_add_smul_sq (hv 1) hn, norm_add_smul_sq (hv 2) hn]
  ring

/-- The Lagrangian along the displaced configuration. -/
lemma lagR_add_le (h : ℝ) {x v : F3} {n : Pt} (hn : ‖n‖ = 1)
    (hx : ∀ i, (inner ℝ (x i) n : ℝ) = 0) (hv : ∀ i, (inner ℝ (v i) n : ℝ) = 0)
    (hwc : ∀ i j, i ≠ j → x i ≠ x j) (w : Fin 3 → ℝ) (hw : ∑ i, w i ^ 2 = 6)
    (ε β βD : ℝ) :
    lagR h (x + (ε * β) • Wof w n) (v + (ε * βD) • Wof w n) ≤
      lagR h x v + 3 * ε ^ 2 * (βD ^ 2 - Kp w x / 6 * β ^ 2) + ε ^ 4 * (β ^ 4 * R4 w x) := by
  have hU := U_add_le hn hx hwc w (ε * β)
  unfold lagR
  rw [kin_add hn hv, hw]
  have e1 : (ε * β) ^ 2 / 2 * Kp w x = ε ^ 2 * β ^ 2 * Kp w x / 2 := by ring
  have e2 : (ε * β) ^ 4 * R4 w x = ε ^ 4 * (β ^ 4 * R4 w x) := by ring
  rw [e1, e2] at hU
  nlinarith [hU]

/-- The exact Lagrangian along the displaced configuration. -/
lemma lagR_add_eq (h : ℝ) {x v : F3} {n : Pt} (hn : ‖n‖ = 1)
    (hv : ∀ i, (inner ℝ (v i) n : ℝ) = 0) (w : Fin 3 → ℝ) (hw : ∑ i, w i ^ 2 = 6)
    (c c' : ℝ) :
    lagR h (x + c • Wof w n) (v + c' • Wof w n) = lagR h x v + 3 * c' ^ 2 +
      (ViscositySolutions.U (fun _ => (1 : ℝ)) (x + c • Wof w n) -
        ViscositySolutions.U (fun _ => (1 : ℝ)) x) := by
  unfold lagR
  rw [kin_add hn hv, hw]
  ring

/-! ## Continuity -/

lemma continuousOn_comp_apply {γ : ℝ → F3} {S : Set ℝ} (hγ : ContinuousOn γ S) (i : Fin 3) :
    ContinuousOn (fun t => γ t i) S :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => Pt) i).continuous.comp_continuousOn hγ

lemma continuousOn_dist_apply {γ : ℝ → F3} {S : Set ℝ} (hγ : ContinuousOn γ S) (i j : Fin 3) :
    ContinuousOn (fun t => dist (γ t i) (γ t j)) S :=
  continuous_dist.comp_continuousOn
    ((continuousOn_comp_apply hγ i).prodMk (continuousOn_comp_apply hγ j))

lemma continuousOn_U {γ : ℝ → F3} {S : Set ℝ} (hγ : ContinuousOn γ S)
    (hwc : ∀ t ∈ S, ∀ i j, i ≠ j → γ t i ≠ γ t j) :
    ContinuousOn (fun t => ViscositySolutions.U (fun _ => (1 : ℝ)) (γ t)) S := by
  have hd := continuousOn_dist_apply hγ
  have hne : ∀ i j, i ≠ j → ∀ t ∈ S, dist (γ t i) (γ t j) ≠ 0 := fun i j hij t ht =>
    dist_ne_zero.2 (hwc t ht i j hij)
  simp only [U_eq]
  exact (((hd 0 1).inv₀ (hne 0 1 (by decide))).add ((hd 0 2).inv₀ (hne 0 2 (by decide)))).add
    ((hd 1 2).inv₀ (hne 1 2 (by decide)))

lemma continuousOn_Kp {γ : ℝ → F3} {S : Set ℝ} (hγ : ContinuousOn γ S)
    (hwc : ∀ t ∈ S, ∀ i j, i ≠ j → γ t i ≠ γ t j) (w : Fin 3 → ℝ) :
    ContinuousOn (fun t => Kp w (γ t)) S := by
  have hd := continuousOn_dist_apply hγ
  have hne : ∀ i j, i ≠ j → ∀ t ∈ S, dist (γ t i) (γ t j) ^ 3 ≠ 0 := fun i j hij t ht =>
    pow_ne_zero _ (dist_ne_zero.2 (hwc t ht i j hij))
  rw [show (fun t => Kp w (γ t)) = fun t => (w 0 - w 1) ^ 2 / dist (γ t 0) (γ t 1) ^ 3 +
      (w 0 - w 2) ^ 2 / dist (γ t 0) (γ t 2) ^ 3 + (w 1 - w 2) ^ 2 / dist (γ t 1) (γ t 2) ^ 3 from
    funext fun t => pair_sum (fun i j => (w i - w j) ^ 2 / dist (γ t i) (γ t j) ^ 3)]
  exact ((continuousOn_const.div ((hd 0 1).pow 3) (hne 0 1 (by decide))).add
    (continuousOn_const.div ((hd 0 2).pow 3) (hne 0 2 (by decide)))).add
    (continuousOn_const.div ((hd 1 2).pow 3) (hne 1 2 (by decide)))

lemma continuousOn_R4 {γ : ℝ → F3} {S : Set ℝ} (hγ : ContinuousOn γ S)
    (hwc : ∀ t ∈ S, ∀ i j, i ≠ j → γ t i ≠ γ t j) (w : Fin 3 → ℝ) :
    ContinuousOn (fun t => R4 w (γ t)) S := by
  have hd := continuousOn_dist_apply hγ
  have hne : ∀ i j, i ≠ j → ∀ t ∈ S, 8 * dist (γ t i) (γ t j) ^ 5 ≠ 0 := fun i j hij t ht =>
    mul_ne_zero (by norm_num) (pow_ne_zero _ (dist_ne_zero.2 (hwc t ht i j hij)))
  rw [show (fun t => R4 w (γ t)) = fun t =>
      3 * (w 0 - w 1) ^ 4 / (8 * dist (γ t 0) (γ t 1) ^ 5) +
      3 * (w 0 - w 2) ^ 4 / (8 * dist (γ t 0) (γ t 2) ^ 5) +
      3 * (w 1 - w 2) ^ 4 / (8 * dist (γ t 1) (γ t 2) ^ 5) from
    funext fun t => pair_sum (fun i j => 3 * (w i - w j) ^ 4 / (8 * dist (γ t i) (γ t j) ^ 5))]
  exact ((continuousOn_const.div (continuousOn_const.mul ((hd 0 1).pow 5)) (hne 0 1 (by decide))).add
    (continuousOn_const.div (continuousOn_const.mul ((hd 0 2).pow 5)) (hne 0 2 (by decide)))).add
    (continuousOn_const.div (continuousOn_const.mul ((hd 1 2).pow 5)) (hne 1 2 (by decide)))

lemma R4_nonneg (w : Fin 3 → ℝ) (x : F3) : 0 ≤ R4 w x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

/-! ## Absolute continuity of the trial -/

lemma ac_congr {f g : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (h : EqOn f g (uIcc a b)) : AbsolutelyContinuousOnInterval g a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hf ε hε
  refine ⟨δ, hδ, fun E hE hs => ?_⟩
  have h2 := H E hE hs
  rwa [Finset.sum_congr rfl fun i hi => by rw [h (hE.1 i hi).1, h (hE.1 i hi).2]] at h2

lemma ac_zero_piece {s0 a b : ℝ} (hab : a ≤ b)
    (h : ∀ u ∈ Icc a b, u ∉ Ioo (lo s0) (hi s0)) :
    AbsolutelyContinuousOnInterval (beta s0) a b := by
  refine ac_congr (f := fun _ => (0 : ℝ))
    ((contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => (0 : ℝ)) (uIcc a b)).absolutelyContinuousOnInterval)
    fun u hu => ?_
  rw [uIcc_of_le hab] at hu
  exact (beta_eq_zero (h u hu)).symm

lemma contDiffOn_model {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContDiffOn ℝ 1 (fun v => Real.sqrt v * (c + d * Real.log v)) (uIcc a b) := by
  intro v hv
  rw [uIcc_of_le hab] at hv
  have hv0 : v ≠ 0 := (ha.trans_le hv.1).ne'
  exact ((Real.contDiffAt_sqrt hv0).mul (contDiffAt_const.add
    (contDiffAt_const.mul (Real.contDiffAt_log.2 hv0)))).contDiffWithinAt

/-- The Hardy trial is absolutely continuous on `[0, T]` once its support ends before `T`. -/
lemma ac_beta (s0 : ℝ) {T : ℝ} (hT : hi s0 ≤ T) :
    AbsolutelyContinuousOnInterval (beta s0) 0 T := by
  have hlo := lo_pos s0
  have h1 := lo_lt_mid s0
  have h2 := mid_lt_hi s0
  have z1 : AbsolutelyContinuousOnInterval (beta s0) 0 (lo s0) :=
    ac_zero_piece hlo.le fun u hu h => by linarith [hu.2, h.1]
  have z2 : AbsolutelyContinuousOnInterval (beta s0) (hi s0) T :=
    ac_zero_piece hT fun u hu h => by linarith [hu.1, h.2]
  have p1 : AbsolutelyContinuousOnInterval (beta s0) (lo s0) (mid s0) :=
    ac_congr (contDiffOn_model (c := 1 - s0 / 4) (d := 1 / 4) hlo h1.le).absolutelyContinuousOnInterval
      fun u hu => by
        rw [uIcc_of_le h1.le] at hu
        exact (beta_piece1 hu).symm
  have p2 : AbsolutelyContinuousOnInterval (beta s0) (mid s0) (hi s0) :=
    ac_congr (contDiffOn_model (c := 1 + s0 / 4) (d := -1 / 4) (mid_pos s0) h2.le).absolutelyContinuousOnInterval
      fun u hu => by
        rw [uIcc_of_le h2.le] at hu
        exact (beta_piece2 hu).symm
  have c1 := Commons.MeasureTheory.Integral.absolutelyContinuousOnInterval_concat hlo.le h1.le
    rfl z1 p1
  have c2 := Commons.MeasureTheory.Integral.absolutelyContinuousOnInterval_concat h2.le hT
    rfl p2 z2
  simp only [ite_self] at c1 c2
  have c3 := Commons.MeasureTheory.Integral.absolutelyContinuousOnInterval_concat
    (mid_pos s0).le (h2.le.trans hT) rfl c1 c2
  simpa only [ite_self] using c3

/-! ## The Euler configuration -/

open EulerEjection in
lemma euler0_apply_zero (a : Fin 3) : euler0 a 0 = (((a : ℕ) : ℝ) - 1) / √2 := by
  fin_cases a <;> simp [euler0] <;> ring

lemma norm_of_sq {z : Pt} {c : ℝ} (hc : 0 ≤ c) (h : z 0 ^ 2 + z 1 ^ 2 = c ^ 2) : ‖z‖ = c := by
  rw [← pt_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) hc two_ne_zero).1 h

open EulerEjection in
lemma eu01 : ‖euler0 0 - euler0 1‖ = 1 / √2 :=
  norm_of_sq (by positivity) (by simp [euler0]; try ring)

open EulerEjection in
lemma eu12 : ‖euler0 1 - euler0 2‖ = 1 / √2 :=
  norm_of_sq (by positivity) (by simp [euler0]; try ring)

open EulerEjection in
lemma eu02 : ‖euler0 0 - euler0 2‖ = 2 / √2 :=
  norm_of_sq (by positivity) (by
    simp [euler0]
    rw [show -(√2)⁻¹ - (√2)⁻¹ = -(2 * (√2)⁻¹) by ring, neg_sq, mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num)

open EulerEjection in
lemma eu10 : ‖euler0 1 - euler0 0‖ = 1 / √2 := by rw [norm_sub_rev, eu01]

open EulerEjection in
lemma eu21 : ‖euler0 2 - euler0 1‖ = 1 / √2 := by rw [norm_sub_rev, eu12]

open EulerEjection in
lemma eu20 : ‖euler0 2 - euler0 0‖ = 2 / √2 := by rw [norm_sub_rev, eu02]

open EulerEjection in
lemma eu_ne {a b : Fin 3} (hab : a ≠ b) : ‖euler0 a - euler0 b‖ ≠ 0 := by
  intro h0
  rw [norm_eq_zero, sub_eq_zero] at h0
  have h1 := congrArg (fun z : Pt => z 0) h0
  simp only [euler0_apply_zero] at h1
  have h2 : (((a : ℕ) : ℝ)) = ((b : ℕ) : ℝ) := by
    have hs : (√2 : ℝ) ≠ 0 := by positivity
    have := (div_left_inj' hs).1 h1
    linarith
  exact hab (Fin.ext (by exact_mod_cast h2))

lemma sum_perm2 (σ : Equiv.Perm (Fin 3)) (F : Fin 3 → Fin 3 → ℝ) :
    ∑ i, ∑ j, F (σ i) (σ j) = ∑ a, ∑ b, F a b :=
  (Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (F (σ i))).trans
    (Equiv.sum_comp σ (fun a => ∑ b, F a b))

/-- The weights: `-2` on the middle body of `euler0`. -/
def ω : Fin 3 → ℝ := ![1, -2, 1]

lemma sum_ω_sq (σ : Equiv.Perm (Fin 3)) : ∑ i, ω (σ i) ^ 2 = 6 := by
  rw [Equiv.sum_comp σ (fun a => ω a ^ 2)]
  simp [Fin.sum_univ_three, ω]
  norm_num

open EulerEjection in
lemma euler_pot (σ : Equiv.Perm (Fin 3)) :
    ∑ i, ∑ j, ‖euler0 (σ j) - euler0 (σ i)‖⁻¹ = 5 * √2 := by
  refine (sum_perm2 σ (fun a b => ‖euler0 b - euler0 a‖⁻¹)).trans ?_
  simp only [Fin.sum_univ_three, sub_self, norm_zero, inv_zero, eu01, eu12, eu02, eu10, eu21,
    eu20, one_div, inv_inv, inv_div]
  ring

open EulerEjection in
lemma euler_K (σ : Equiv.Perm (Fin 3)) :
    ∑ i, ∑ j, (ω (σ i) - ω (σ j)) ^ 2 / ‖euler0 (σ i) - euler0 (σ j)‖ ^ 3 = 72 * √2 := by
  refine (sum_perm2 σ (fun a b => (ω a - ω b) ^ 2 / ‖euler0 a - euler0 b‖ ^ 3)).trans ?_
  simp only [Fin.sum_univ_three, sub_self, norm_zero, eu01, eu12, eu02, eu10, eu21, eu20]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : (0 : ℝ) < √2 := by positivity
  simp only [ω, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  linear_combination (288 * √2) * h2

/-! ## The Lagrange configurations are not collinear -/

lemma cross_rot (ψ : ℝ) (u v : Pt) :
    (inner ℝ (perp (rot ψ u)) (rot ψ v) : ℝ) = inner ℝ (perp u) v := by
  simp only [ShapeLimit.inner_perp_eq, rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    perp_zero_apply, perp_one_apply]
  linear_combination (u 0 * v 1 - u 1 * v 0) * Real.sin_sq_add_cos_sq ψ

lemma nonCollinear_rot {L : Fin 3 → Pt} (h : NonCollinear L) (ψ : ℝ) :
    NonCollinear (fun i => rot ψ (L i)) := by
  unfold NonCollinear at *
  rw [← rot_sub, ← rot_sub, cross_rot]
  exact h

lemma lagrange0_cross :
    (lagrange0 1 - lagrange0 0) 0 * (lagrange0 2 - lagrange0 0) 1 -
      (lagrange0 1 - lagrange0 0) 1 * (lagrange0 2 - lagrange0 0) 0 =
      1 / √3 + 1 / (2 * √3) := by
  simp [lagrange0]
  ring

lemma nonCollinear_rot_lagrange0 (ψ : ℝ) : NonCollinear (fun i => rot ψ (lagrange0 i)) := by
  refine nonCollinear_rot ?_ ψ
  unfold NonCollinear
  rw [ShapeLimit.inner_perp_eq, lagrange0_cross]
  positivity

lemma nonCollinear_rot_lagrangeMirror (ψ : ℝ) :
    NonCollinear (fun i => rot ψ (CentralConfigs.lagrangeMirror i)) := by
  refine nonCollinear_rot ?_ ψ
  unfold NonCollinear
  rw [ShapeLimit.inner_perp_eq]
  simp only [PiLp.sub_apply, CentralConfigs.lagM0, CentralConfigs.lagM1]
  have h := lagrange0_cross
  simp only [PiLp.sub_apply] at h
  have hp : 0 < 1 / √3 + 1 / (2 * √3) := by positivity
  intro h0
  linarith

end CollinearScattering.RayNotOnLine
