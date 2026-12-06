import CollinearScattering.CollisionAsymptotics
import CollinearScattering.DirichletShooting

/-!
# The Dirichlet problem for the gap equations between two barriers

The two gaps `g 0, g 1` of three bodies on a line satisfy `(g i)'' = F_i(g i, g (rev i))` with
`F_i = gapForce (p i) (q i)`. The force is singular at collisions. Between a lower barrier
`l i ≥ σ > 0` and an upper barrier `u i` it is bounded and Lipschitz, and the truncation

  `Φ t g i = F_i(cl (g i), cl (g (rev i))) + clamp1 (g i - cl (g i))`,

where `cl` clamps a gap to `[l i t, u i t]` and `clamp1` clamps to `[-1, 1]`, is a force in the
sense of `DirichletShooting.Force` on all of the plane (`truncForce_force`).

`exists_between`: if the barriers satisfy `F_i(l i, l (rev i)) ≤ (l i)''` and
`(u i)'' ≤ F_i(u i, u (rev i))`, the Dirichlet problem for the gap equations with boundary values
between the barriers has a solution between the barriers. (Solve the truncated problem by
`DirichletShooting.exists_dirichlet`; by the maximum principle the solution does not leave the
barriers, because outside them the penalty term has the sign that excludes an extremum, and the
force on a gap decreases in the other gap; so the truncation is not active.)
-/

open Set Filter Topology
open scoped NNReal

namespace CollinearScattering.GapDirichlet

open CollisionAsymptotics DirichletShooting

/-! ## Clamps -/

/-- Clamp to `[-1, 1]`. -/
def clamp1 (z : ℝ) : ℝ := max (-1) (min z 1)

lemma abs_clamp1_le (z : ℝ) : |clamp1 z| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

lemma clamp1_pos {z : ℝ} (h : 0 < z) : 0 < clamp1 z :=
  lt_of_lt_of_le (lt_min h one_pos) (le_max_right _ _)

lemma clamp1_neg {z : ℝ} (h : z < 0) : clamp1 z < 0 :=
  max_lt (by norm_num) (lt_of_le_of_lt (min_le_left _ _) h)

lemma clamp1_zero : clamp1 0 = 0 := by
  unfold clamp1
  rw [min_eq_left zero_le_one, max_eq_right (by norm_num)]

lemma abs_clamp1_sub_le (z w : ℝ) : |clamp1 z - clamp1 w| ≤ |z - w| := by
  have h : LipschitzWith 1 clamp1 := (LipschitzWith.id.min_const 1).const_max (-1)
  have h2 := h.dist_le_mul z w
  rwa [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h2

/-- Clamp to `[lo, hi]`. -/
def cl (lo hi s : ℝ) : ℝ := max lo (min s hi)

lemma le_cl (lo hi s : ℝ) : lo ≤ cl lo hi s := le_max_left _ _

lemma cl_le {lo hi : ℝ} (h : lo ≤ hi) (s : ℝ) : cl lo hi s ≤ hi := max_le h (min_le_right _ _)

lemma cl_eq_self {lo hi s : ℝ} (h1 : lo ≤ s) (h2 : s ≤ hi) : cl lo hi s = s := by
  unfold cl
  rw [min_eq_left h2, max_eq_right h1]

lemma cl_of_ge {lo hi s : ℝ} (h : lo ≤ hi) (hs : hi ≤ s) : cl lo hi s = hi := by
  unfold cl
  rw [min_eq_right hs, max_eq_right h]

lemma cl_of_le {lo hi s : ℝ} (h : lo ≤ hi) (hs : s ≤ lo) : cl lo hi s = lo := by
  unfold cl
  rw [min_eq_left (hs.trans h), max_eq_left hs]

lemma abs_cl_sub_le (lo hi s s' : ℝ) : |cl lo hi s - cl lo hi s'| ≤ |s - s'| := by
  have h : LipschitzWith 1 fun x : ℝ => max lo (min x hi) :=
    (LipschitzWith.id.min_const hi).const_max lo
  have h2 := h.dist_le_mul s s'
  rwa [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h2

lemma continuousOn_cl {l u : ℝ → ℝ} {D : Set ℝ} (hl : ContinuousOn l D) (hu : ContinuousOn u D)
    (s : ℝ) : ContinuousOn (fun t => cl (l t) (u t) s) D :=
  fun t ht => Filter.Tendsto.max (hl t ht) (Filter.Tendsto.min tendsto_const_nhds (hu t ht))

/-! ## The force away from collisions -/

lemma abs_gapForce_le {p q s y σ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hσ : 0 < σ) (hs : σ ≤ s)
    (hy : σ ≤ y) : |gapForce p q s y| ≤ (p + q) / σ ^ 2 := by
  have hs0 : 0 < s := hσ.trans_le hs
  have hy0 : 0 < y := hσ.trans_le hy
  have h1 : 1 / s ^ 2 ≤ 1 / σ ^ 2 :=
    one_div_le_one_div_of_le (pow_pos hσ 2) (pow_le_pow_left₀ hσ.le hs 2)
  have h2 : 1 / y ^ 2 ≤ 1 / σ ^ 2 :=
    one_div_le_one_div_of_le (pow_pos hσ 2) (pow_le_pow_left₀ hσ.le hy 2)
  have h3 : 1 / (s + y) ^ 2 ≤ 1 / y ^ 2 :=
    one_div_le_one_div_of_le (pow_pos hy0 2) (pow_le_pow_left₀ hy0.le (by linarith) 2)
  have h4 : 0 ≤ 1 / (s + y) ^ 2 := by positivity
  have h5 : 0 ≤ 1 / s ^ 2 := by positivity
  have e : gapForce p q s y = -(p * (1 / s ^ 2)) + q * (1 / y ^ 2 - 1 / (s + y) ^ 2) := by
    unfold gapForce
    ring
  have e2 : (p + q) / σ ^ 2 = p * (1 / σ ^ 2) + q * (1 / σ ^ 2) := by ring
  rw [e, e2, abs_le]
  have a1 := mul_le_mul_of_nonneg_left h1 hp
  have a2 := mul_nonneg hp h5
  have a3 : q * (1 / y ^ 2 - 1 / (s + y) ^ 2) ≤ q * (1 / σ ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hq
  have a4 : 0 ≤ q * (1 / y ^ 2 - 1 / (s + y) ^ 2) := mul_nonneg hq (by linarith)
  have a5 : 0 ≤ q * (1 / σ ^ 2) := mul_nonneg hq (by positivity)
  have a6 : 0 ≤ p * (1 / σ ^ 2) := mul_nonneg hp (by positivity)
  constructor <;> linarith

lemma continuousOn_gapForce {A B : ℝ → ℝ} {D : Set ℝ} (p q : ℝ) (hA : ContinuousOn A D)
    (hB : ContinuousOn B D) (hA0 : ∀ t ∈ D, 0 < A t) (hB0 : ∀ t ∈ D, 0 < B t) :
    ContinuousOn (fun t => gapForce p q (A t) (B t)) D := by
  unfold gapForce
  refine (continuousOn_const.div (hA.pow 2) fun t ht => (pow_pos (hA0 t ht) 2).ne').add
    (continuousOn_const.mul
      ((continuousOn_const.div (hB.pow 2) fun t ht => (pow_pos (hB0 t ht) 2).ne').sub
        (continuousOn_const.div ((hA.add hB).pow 2)
          fun t ht => (pow_pos (add_pos (hA0 t ht) (hB0 t ht)) 2).ne')))

/-! ## The truncated force -/

/-- The gap force truncated between the barriers `l i ≤ u i`, with a penalty outside them. -/
noncomputable def truncForce (p q : Fin 2 → ℝ) (l u : Fin 2 → ℝ → ℝ) (t : ℝ) (g : V2) : V2 :=
  fun i => gapForce (p i) (q i) (cl (l i t) (u i t) (g i))
      (cl (l (Fin.rev i) t) (u (Fin.rev i) t) (g (Fin.rev i)))
    + clamp1 (g i - cl (l i t) (u i t) (g i))

variable {p q : Fin 2 → ℝ} {l u : Fin 2 → ℝ → ℝ} {a b σ : ℝ}

/-- The truncated force is bounded, Lipschitz in the gaps and continuous in the time. -/
theorem truncForce_force (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hσ : 0 < σ)
    (lc : ∀ i, ContinuousOn (l i) (Icc a b)) (uc : ∀ i, ContinuousOn (u i) (Icc a b))
    (lσ : ∀ i, ∀ t ∈ Icc a b, σ ≤ l i t) :
    Force (truncForce p q l u) a b ((∑ j, p j + ∑ j, q j) / σ ^ 2 + 1)
      (Real.toNNReal ((2 * ∑ j, p j + 4 * ∑ j, q j) / σ ^ 3 * 2 + 2)) := by
  have hP : 0 ≤ ∑ j, p j := Finset.sum_nonneg fun j _ => hp j
  have hQ : 0 ≤ ∑ j, q j := Finset.sum_nonneg fun j _ => hq j
  have hpi : ∀ i, p i ≤ ∑ j, p j := fun i =>
    Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
  have hqi : ∀ i, q i ≤ ∑ j, q j := fun i =>
    Finset.single_le_sum (fun j _ => hq j) (Finset.mem_univ i)
  have hcl : ∀ i, ∀ t ∈ Icc a b, ∀ s, σ ≤ cl (l i t) (u i t) s := fun i t ht s =>
    (lσ i t ht).trans (le_cl _ _ _)
  refine ⟨fun t ht g => ?_, fun t ht => ?_, fun g => ?_⟩
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h1 := abs_gapForce_le (hp i) (hq i) hσ (hcl i t ht (g i))
      (hcl (Fin.rev i) t ht (g (Fin.rev i)))
    have h2 := abs_clamp1_le (g i - cl (l i t) (u i t) (g i))
    have h3 : (p i + q i) / σ ^ 2 ≤ (∑ j, p j + ∑ j, q j) / σ ^ 2 :=
      div_le_div_of_nonneg_right (add_le_add (hpi i) (hqi i)) (sq_nonneg σ)
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by linarith)
  · refine LipschitzWith.of_dist_le' fun g g' => ?_
    have hK : 0 ≤ (2 * ∑ j, p j + 4 * ∑ j, q j) / σ ^ 3 * 2 + 2 := by positivity
    rw [dist_pi_le_iff (mul_nonneg hK dist_nonneg)]
    intro i
    rw [Real.dist_eq]
    have hF := abs_gapForce_sub_le (hp i) (hq i) hσ (hcl i t ht (g i)) (hcl i t ht (g' i))
      (hcl (Fin.rev i) t ht (g (Fin.rev i))) (hcl (Fin.rev i) t ht (g' (Fin.rev i)))
    have c1 := abs_cl_sub_le (l i t) (u i t) (g i) (g' i)
    have c2 := abs_cl_sub_le (l (Fin.rev i) t) (u (Fin.rev i) t) (g (Fin.rev i)) (g' (Fin.rev i))
    have d1 : |g i - g' i| ≤ dist g g' := by
      rw [← Real.dist_eq]; exact dist_le_pi_dist g g' i
    have d2 : |g (Fin.rev i) - g' (Fin.rev i)| ≤ dist g g' := by
      rw [← Real.dist_eq]; exact dist_le_pi_dist g g' (Fin.rev i)
    have hpen := abs_clamp1_sub_le (g i - cl (l i t) (u i t) (g i))
      (g' i - cl (l i t) (u i t) (g' i))
    have hpen2 : |(g i - cl (l i t) (u i t) (g i)) - (g' i - cl (l i t) (u i t) (g' i))|
        ≤ |g i - g' i| + |cl (l i t) (u i t) (g i) - cl (l i t) (u i t) (g' i)| := by
      have e : (g i - cl (l i t) (u i t) (g i)) - (g' i - cl (l i t) (u i t) (g' i))
          = (g i - g' i) - (cl (l i t) (u i t) (g i) - cl (l i t) (u i t) (g' i)) := by ring
      rw [e]
      exact abs_sub _ _
    have hcoef : (2 * p i + 4 * q i) / σ ^ 3 ≤ (2 * ∑ j, p j + 4 * ∑ j, q j) / σ ^ 3 :=
      div_le_div_of_nonneg_right (by linarith [hpi i, hqi i]) (pow_nonneg hσ.le 3)
    have hd0 : 0 ≤ dist g g' := dist_nonneg
    have hF2 : (2 * p i + 4 * q i) / σ ^ 3
        * (|cl (l i t) (u i t) (g i) - cl (l i t) (u i t) (g' i)|
          + |cl (l (Fin.rev i) t) (u (Fin.rev i) t) (g (Fin.rev i))
            - cl (l (Fin.rev i) t) (u (Fin.rev i) t) (g' (Fin.rev i))|)
        ≤ (2 * ∑ j, p j + 4 * ∑ j, q j) / σ ^ 3 * (2 * dist g g') :=
      mul_le_mul hcoef (by linarith) (by positivity) (by positivity)
    have e : truncForce p q l u t g i - truncForce p q l u t g' i
        = (gapForce (p i) (q i) (cl (l i t) (u i t) (g i))
            (cl (l (Fin.rev i) t) (u (Fin.rev i) t) (g (Fin.rev i)))
          - gapForce (p i) (q i) (cl (l i t) (u i t) (g' i))
            (cl (l (Fin.rev i) t) (u (Fin.rev i) t) (g' (Fin.rev i))))
          + (clamp1 (g i - cl (l i t) (u i t) (g i))
            - clamp1 (g' i - cl (l i t) (u i t) (g' i))) := by
      unfold truncForce
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have e2 : ((2 * ∑ j, p j + 4 * ∑ j, q j) / σ ^ 3 * 2 + 2) * dist g g'
        = (2 * ∑ j, p j + 4 * ∑ j, q j) / σ ^ 3 * (2 * dist g g') + 2 * dist g g' := by ring
    rw [e2]
    linarith
  · refine continuousOn_pi.mpr fun i => ?_
    have hc1 : Continuous clamp1 := ((LipschitzWith.id.min_const 1).const_max (-1)).continuous
    exact (continuousOn_gapForce (p i) (q i) (continuousOn_cl (lc i) (uc i) (g i))
      (continuousOn_cl (lc (Fin.rev i)) (uc (Fin.rev i)) (g (Fin.rev i)))
      (fun t ht => hσ.trans_le (hcl i t ht _))
      (fun t ht => hσ.trans_le (hcl (Fin.rev i) t ht _))).add
      (hc1.comp_continuousOn (continuousOn_const.sub (continuousOn_cl (lc i) (uc i) (g i))))

/-! ## The maximum principle -/

/-- A function on `[a, b]` that is nonpositive at the end points and has positive second
derivative wherever it is positive is nonpositive. -/
lemma nonpos_of_boundary {w w' w'' : ℝ → ℝ} (hab : a ≤ b) (hc : ContinuousOn w (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt w (w' t) t) (hdd : ∀ t ∈ Ioo a b, HasDerivAt w' (w'' t) t)
    (hpos : ∀ t ∈ Ioo a b, 0 < w t → 0 < w'' t) (ha : w a ≤ 0) (hb : w b ≤ 0) :
    ∀ t ∈ Icc a b, w t ≤ 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨t₀, ht₀, hw₀⟩ := hcon
  obtain ⟨ts, hts, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀, ht₀⟩ hc
  have hmax' := isMaxOn_iff.mp hmax
  have hwts : 0 < w ts := hw₀.trans_le (hmax' t₀ ht₀)
  have h1 : ts ≠ a := by rintro rfl; linarith
  have h2 : ts ≠ b := by rintro rfl; linarith
  have hint : ts ∈ Ioo a b := ⟨lt_of_le_of_ne hts.1 (Ne.symm h1), lt_of_le_of_ne hts.2 h2⟩
  have hnhds : Ioo a b ∈ 𝓝 ts := Ioo_mem_nhds hint.1 hint.2
  have hlocal : IsLocalMax w ts := by
    filter_upwards [hnhds] with s hs
    exact hmax' s ⟨hs.1.le, hs.2.le⟩
  have h0 : w' ts = 0 := hlocal.hasDerivAt_eq_zero (hd ts hint)
  have hw : ∀ᶠ s in 𝓝 ts, HasDerivAt w (w' s) s := by
    filter_upwards [hnhds] with s hs
    exact hd s hs
  exact not_isLocalMax_of_second_pos hw (hdd ts hint) h0 (hpos ts hint hwts) hlocal

/-! ## Existence between barriers -/

/-- A lower barrier `l` (a subsolution) and an upper barrier `u` (a supersolution) for the gap
equations on `[a, b]`, with `l ≥ σ > 0`. -/
structure Barriers (p q : Fin 2 → ℝ) (l l' l'' u u' u'' : Fin 2 → ℝ → ℝ) (a b σ : ℝ) : Prop where
  σpos : 0 < σ
  lc : ∀ i, ContinuousOn (l i) (Icc a b)
  uc : ∀ i, ContinuousOn (u i) (Icc a b)
  lσ : ∀ i, ∀ t ∈ Icc a b, σ ≤ l i t
  lu : ∀ i, ∀ t ∈ Icc a b, l i t ≤ u i t
  ld : ∀ i, ∀ t ∈ Ioo a b, HasDerivAt (l i) (l' i t) t
  ldd : ∀ i, ∀ t ∈ Ioo a b, HasDerivAt (l' i) (l'' i t) t
  ud : ∀ i, ∀ t ∈ Ioo a b, HasDerivAt (u i) (u' i t) t
  udd : ∀ i, ∀ t ∈ Ioo a b, HasDerivAt (u' i) (u'' i t) t
  sub : ∀ i, ∀ t ∈ Ioo a b, gapForce (p i) (q i) (l i t) (l (Fin.rev i) t) ≤ l'' i t
  sup : ∀ i, ∀ t ∈ Ioo a b, u'' i t ≤ gapForce (p i) (q i) (u i t) (u (Fin.rev i) t)

/-- **The Dirichlet problem for the gap equations between two barriers.** -/
theorem exists_between {l' l'' u' u'' : Fin 2 → ℝ → ℝ}
    (hB : Barriers p q l l' l'' u u' u'' a b σ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hab : a < b) {α β : V2} (hα : ∀ i, l i a ≤ α i ∧ α i ≤ u i a)
    (hβ : ∀ i, l i b ≤ β i ∧ β i ≤ u i b) :
    ∃ g v : ℝ → V2, g a = α ∧ g b = β ∧
      (∀ t ∈ Icc a b, ∀ i, l i t ≤ g t i ∧ g t i ≤ u i t) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt g (v t) (Icc a b) t ∧
        HasDerivWithinAt v (fun i => gapForce (p i) (q i) (g t i) (g t (Fin.rev i)))
          (Icc a b) t := by
  obtain ⟨g, v, hga, hgb, hgv⟩ :=
    exists_dirichlet (truncForce_force hp hq hB.σpos hB.lc hB.uc hB.lσ) hab α β
  have hgc : ∀ i, ContinuousOn (fun t => g t i) (Icc a b) := fun i t ht =>
    (continuous_apply i).continuousAt.comp_continuousWithinAt (hgv t ht).1.continuousWithinAt
  have hgd : ∀ i, ∀ t ∈ Ioo a b, HasDerivAt (fun s => g s i) (v t i) t := fun i t ht =>
    (hasDerivAt_pi.mp ((hgv t ⟨ht.1.le, ht.2.le⟩).1.hasDerivAt (Icc_mem_nhds ht.1 ht.2))) i
  have hvd : ∀ i, ∀ t ∈ Ioo a b,
      HasDerivAt (fun s => v s i) (truncForce p q l u t (g t) i) t := fun i t ht =>
    (hasDerivAt_pi.mp ((hgv t ⟨ht.1.le, ht.2.le⟩).2.hasDerivAt (Icc_mem_nhds ht.1 ht.2))) i
  have hclpos : ∀ i, ∀ t ∈ Icc a b, 0 < cl (l i t) (u i t) (g t i) := fun i t ht =>
    hB.σpos.trans_le ((hB.lσ i t ht).trans (le_cl _ _ _))
  -- the solution does not cross the upper barrier
  have hup : ∀ i, ∀ t ∈ Icc a b, g t i - u i t ≤ 0 := by
    intro i
    refine nonpos_of_boundary (w := fun t => g t i - u i t) (w' := fun t => v t i - u' i t)
      (w'' := fun t => truncForce p q l u t (g t) i - u'' i t) hab.le
      ((hgc i).sub (hB.uc i)) (fun t ht => (hgd i t ht).sub (hB.ud i t ht))
      (fun t ht => (hvd i t ht).sub (hB.udd i t ht)) (fun t ht hw => ?_) ?_ ?_
    · have htI : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
      have hw' : 0 < g t i - u i t := hw
      have hlu := hB.lu i t htI
      have hcl : cl (l i t) (u i t) (g t i) = u i t := cl_of_ge hlu (by linarith)
      have hu0 : 0 < u i t := hB.σpos.trans_le ((hB.lσ i t htI).trans hlu)
      have hanti := gapForce_antitone (p := p i) (hq i) hu0 (hclpos (Fin.rev i) t htI)
        (cl_le (hB.lu (Fin.rev i) t htI) (g t (Fin.rev i)))
      have hpen : 0 < clamp1 (g t i - u i t) := clamp1_pos hw'
      have hsup := hB.sup i t ht
      show 0 < truncForce p q l u t (g t) i - u'' i t
      simp only [truncForce]
      rw [hcl]
      linarith
    · show g a i - u i a ≤ 0
      rw [hga]; linarith [(hα i).2]
    · show g b i - u i b ≤ 0
      rw [hgb]; linarith [(hβ i).2]
  -- nor the lower barrier
  have hlo : ∀ i, ∀ t ∈ Icc a b, l i t - g t i ≤ 0 := by
    intro i
    refine nonpos_of_boundary (w := fun t => l i t - g t i) (w' := fun t => l' i t - v t i)
      (w'' := fun t => l'' i t - truncForce p q l u t (g t) i) hab.le
      ((hB.lc i).sub (hgc i)) (fun t ht => (hB.ld i t ht).sub (hgd i t ht))
      (fun t ht => (hB.ldd i t ht).sub (hvd i t ht)) (fun t ht hw => ?_) ?_ ?_
    · have htI : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
      have hw' : 0 < l i t - g t i := hw
      have hlu := hB.lu i t htI
      have hcl : cl (l i t) (u i t) (g t i) = l i t := cl_of_le hlu (by linarith)
      have hl0 : 0 < l i t := hB.σpos.trans_le (hB.lσ i t htI)
      have hl0' : 0 < l (Fin.rev i) t := hB.σpos.trans_le (hB.lσ (Fin.rev i) t htI)
      have hanti := gapForce_antitone (p := p i) (hq i) hl0 hl0'
        (le_cl (l (Fin.rev i) t) (u (Fin.rev i) t) (g t (Fin.rev i)))
      have hpen : clamp1 (g t i - l i t) < 0 := clamp1_neg (by linarith)
      have hsub := hB.sub i t ht
      show 0 < l'' i t - truncForce p q l u t (g t) i
      simp only [truncForce]
      rw [hcl]
      linarith
    · show l i a - g a i ≤ 0
      rw [hga]; linarith [(hα i).1]
    · show l i b - g b i ≤ 0
      rw [hgb]; linarith [(hβ i).1]
  have hbd : ∀ t ∈ Icc a b, ∀ i, l i t ≤ g t i ∧ g t i ≤ u i t := fun t ht i =>
    ⟨by linarith [hlo i t ht], by linarith [hup i t ht]⟩
  refine ⟨g, v, hga, hgb, hbd, fun t ht => ⟨(hgv t ht).1, ?_⟩⟩
  have e : truncForce p q l u t (g t)
      = fun i => gapForce (p i) (q i) (g t i) (g t (Fin.rev i)) := by
    funext i
    simp only [truncForce]
    rw [cl_eq_self (hbd t ht i).1 (hbd t ht i).2,
      cl_eq_self (hbd t ht (Fin.rev i)).1 (hbd t ht (Fin.rev i)).2, sub_self, clamp1_zero,
      add_zero]
  have h := (hgv t ht).2
  rwa [e] at h

end CollinearScattering.GapDirichlet
