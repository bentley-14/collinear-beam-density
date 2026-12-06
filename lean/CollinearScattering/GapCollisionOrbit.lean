import CollinearScattering.GapDirichlet
import CollinearScattering.CollisionReduced

/-!
# The collision orbit with prescribed asymptotic velocities

For the gap equations `(g i)'' = F_i(g i, g (rev i))` of three bodies on a line, with Euler ray
`e` and constant `k` (`F_i(e i, e (rev i)) = -k e i`), and for speeds `w i` with
`0 ≤ w i ≤ e i B`, there is a solution on `(0, ∞)` with

* `e i R ≤ g i ≤ e i (R + B t)`, `R = scaleR k` (so both gaps vanish at `t = 0`: an ejection from
  triple collision), and
* `|g i' - w i| ≤ C R / t`, so the velocities of the gaps tend to `w i` at infinity.

This is `exists_collision_orbit`. In time reversed form it is the orbit of the beam with incoming
gap velocities `w` that ends in triple collision.

Proof. For every `n` solve the Dirichlet problem on `[1/(n+2), n+2]` between the barriers
`e i R` and `e i (R + B t)` with boundary values `e i R + w i t` (`GapDirichlet.exists_between`).
The force is at most `c / R²` above the lower barrier, and `1/R²` has the primitive
`-(2/(3k)) R / t`; so the velocity at time `t` differs from every later velocity, and hence from
the secant to the right end point, by at most `C R(t) / t`, uniformly in `n` (`vel_osc`, `secant`).
In particular the data at `t = 1` are bounded. Take a convergent subsequence of them. On a compact
interval `[c, d]` the solutions with large index solve one globally Lipschitz system (the
truncated, clamped one), so by Grönwall's inequality in both time directions they converge to the
solution of that system through the limit data (`limit_on`); the limit lies between the barriers,
so it solves the gap equations. The limits on different intervals agree, being limits of the same
sequence. The secant estimate passes to the limit and gives the asymptotic velocities.

* `exists_gapSolution`: the same in the notation of `CollisionAsymptotics` (`EulerRay`,
  `GapSolution`).
* `exists_unit_collision_orbit`: for three unit masses, with the convergence of the reduced state
  to the Euler ejection point `E⁺` as `t → 0⁺` (`tendsto_Eplus_of_gapSolution`).

The passage from the gaps to the positions of three bodies solving Newton's equations is in
`CollisionOrbitBodies.lean` (`bodies_of_gaps`).
-/

open Set Filter Topology
open scoped NNReal

namespace CollinearScattering.GapCollisionOrbit

open CollisionAsymptotics DirichletShooting GapDirichlet Reduced

/-! ## Three general facts -/

lemma truncForce_eq {p q : Fin 2 → ℝ} {l u : Fin 2 → ℝ → ℝ} {t : ℝ} {g : V2}
    (h : ∀ i, l i t ≤ g i ∧ g i ≤ u i t) :
    truncForce p q l u t g = fun i => gapForce (p i) (q i) (g i) (g (Fin.rev i)) := by
  funext i
  simp only [truncForce]
  rw [cl_eq_self (h i).1 (h i).2, cl_eq_self (h (Fin.rev i)).1 (h (Fin.rev i)).2, sub_self,
    clamp1_zero, add_zero]

/-- A solution of the clamped first-order system through given data at an interior time. -/
lemma exists_solution_at {Φ : ℝ → V2 → V2} {a b M : ℝ} {Λ : ℝ≥0} (hΦ : Force Φ a b M Λ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) {m : ℝ} (hm : 0 ≤ m) (x₀ : V2 × V2) :
    ∃ f : ℝ → V2 × V2, f t₀ = x₀ ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt f (field Φ m t (f t)) (Icc a b) t := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hΦ.bound t₀ ht₀ 0)
  have hT0 : 0 ≤ max (b - t₀) (t₀ - a) := le_max_of_le_left (sub_nonneg.mpr ht₀.2)
  have hmM0 : 0 ≤ max m M := le_max_of_le_left hm
  have hpl : IsPicardLindelof (field Φ m) (⟨t₀, ht₀⟩ : Icc a b) x₀
      (Real.toNNReal (max m M * max (b - t₀) (t₀ - a))) 0 (Real.toNNReal (max m M))
      (max 1 Λ) :=
    { lipschitzOnWith := fun t ht => (lipschitzWith_field hΦ m ht).lipschitzOnWith
      continuousOn := fun X _ => continuousOn_const.prodMk (hΦ.cont X.1)
      norm_le := fun t ht X _ => by
        rw [Real.coe_toNNReal _ hmM0, Prod.norm_def]
        exact max_le_max (clampV_norm_le hm _) (hΦ.bound t ht _)
      mul_max_le := by
        rw [Real.coe_toNNReal _ hmM0, NNReal.coe_zero, sub_zero,
          Real.coe_toNNReal _ (mul_nonneg hmM0 hT0)] }
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- Grönwall's inequality in both time directions. -/
lemma dist_le_two_sided {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E → E}
    {K : ℝ≥0} {c d t₀ : ℝ} (hF : ∀ t ∈ Icc c d, LipschitzWith K (F t)) {f g : ℝ → E}
    (hf : ∀ t ∈ Icc c d, HasDerivWithinAt f (F t (f t)) (Icc c d) t)
    (hg : ∀ t ∈ Icc c d, HasDerivWithinAt g (F t (g t)) (Icc c d) t) (ht₀ : t₀ ∈ Icc c d) :
    ∀ t ∈ Icc c d, dist (f t) (g t) ≤ dist (f t₀) (g t₀) * Real.exp (K * (d - c)) := by
  intro t ht
  have hexp : ∀ x : ℝ, x ≤ d - c → dist (f t₀) (g t₀) * Real.exp (K * x)
      ≤ dist (f t₀) (g t₀) * Real.exp (K * (d - c)) := fun x hx =>
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx K.coe_nonneg)) dist_nonneg
  rcases le_total t₀ t with h | h
  · have key := dist_le_of_trajectories_ODE_of_mem (v := F) (s := fun _ => univ) (K := K)
      (f := f) (g := g) (a := t₀) (b := d) (δ := dist (f t₀) (g t₀))
      (fun s hs => (hF s ⟨ht₀.1.trans hs.1, hs.2.le⟩).lipschitzOnWith)
      (fun s hs => ((hf s ⟨ht₀.1.trans hs.1, hs.2⟩).continuousWithinAt).mono
        (Icc_subset_Icc_left ht₀.1))
      (fun s hs => (hf s ⟨ht₀.1.trans hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht₀.1.trans hs.1, hs.2⟩))
      (fun _ _ => mem_univ _)
      (fun s hs => ((hg s ⟨ht₀.1.trans hs.1, hs.2⟩).continuousWithinAt).mono
        (Icc_subset_Icc_left ht₀.1))
      (fun s hs => (hg s ⟨ht₀.1.trans hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht₀.1.trans hs.1, hs.2⟩))
      (fun _ _ => mem_univ _) le_rfl
    exact (key t ⟨h, ht.2⟩).trans (hexp _ (by linarith [ht.2, ht₀.1]))
  · -- reverse the time
    have hneg : ∀ s ∈ Icc (-t₀) (-c), -s ∈ Icc c d := fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩
    have hrev : ∀ {φ : ℝ → E}, (∀ t ∈ Icc c d, HasDerivWithinAt φ (F t (φ t)) (Icc c d) t) →
        ∀ s ∈ Icc (-t₀) (-c),
          HasDerivWithinAt (fun s => φ (-s)) (-F (-s) (φ (-s))) (Icc (-t₀) (-c)) s := by
      intro φ hφ s hs
      have h1 := hφ (-s) (hneg s hs)
      have h2 : HasDerivWithinAt (fun s : ℝ => -s) (-1) (Icc (-t₀) (-c)) s :=
        (hasDerivWithinAt_id s _).neg
      have h3 : HasDerivWithinAt (fun s => φ (-s)) ((-1 : ℝ) • F (-s) (φ (-s)))
          (Icc (-t₀) (-c)) s := h1.scomp s h2 (fun x hx => hneg x hx)
      rwa [neg_one_smul] at h3
    have key := dist_le_of_trajectories_ODE_of_mem (v := fun s x => -F (-s) x)
      (s := fun _ => univ) (K := K) (f := fun s => f (-s)) (g := fun s => g (-s))
      (a := -t₀) (b := -c) (δ := dist (f t₀) (g t₀))
      (fun s hs => (LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_neg_neg]
        exact (hF (-s) (hneg s ⟨hs.1, hs.2.le⟩)).dist_le_mul x y).lipschitzOnWith)
      (fun s hs => (hrev hf s hs).continuousWithinAt)
      (fun s hs => (hrev hf s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (fun _ _ => mem_univ _)
      (fun s hs => (hrev hg s hs).continuousWithinAt)
      (fun s hs => (hrev hg s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (fun _ _ => mem_univ _) (by simp)
    have h5 := key (-t) ⟨by linarith, by linarith [ht.1]⟩
    simp only [neg_neg] at h5
    exact h5.trans (hexp _ (by linarith [ht.1, ht₀.2]))

/-! ## The Euler ray and its barriers -/

/-- The Euler ray, in indexed form. -/
structure Ray (p q e : Fin 2 → ℝ) (k : ℝ) : Prop where
  he : ∀ i, 0 < e i
  hk : 0 < k
  hp : ∀ i, 0 ≤ p i
  hq : ∀ i, 0 ≤ q i
  rel : ∀ i, gapForce (p i) (q i) (e i) (e (Fin.rev i)) = -k * e i

lemma emin_le (e : Fin 2 → ℝ) (i : Fin 2) : min (e 0) (e 1) ≤ e i := by
  fin_cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

lemma le_esum {e : Fin 2 → ℝ} (he : ∀ i, 0 ≤ e i) (i : Fin 2) : e i ≤ e 0 + e 1 := by
  fin_cases i
  · show e 0 ≤ e 0 + e 1
    linarith [he 1]
  · show e 1 ≤ e 0 + e 1
    linarith [he 0]

/-- The lower barrier. -/
noncomputable def lo (e : Fin 2 → ℝ) (k : ℝ) (i : Fin 2) (t : ℝ) : ℝ := scaleR k t * e i

/-- The upper barrier. -/
noncomputable def up (e : Fin 2 → ℝ) (k B : ℝ) (i : Fin 2) (t : ℝ) : ℝ :=
  (scaleR k t + B * t) * e i

variable {p q e w : Fin 2 → ℝ} {k B : ℝ}

lemma barriers (hR : Ray p q e k) (hB : 0 ≤ B) {a b : ℝ} (ha : 0 < a) :
    Barriers p q (lo e k) (fun i t => 2 / 3 * scaleR k t / t * e i)
      (fun i t => -(2 / 9) * scaleR k t / t ^ 2 * e i) (up e k B)
      (fun i t => (2 / 3 * scaleR k t / t + B) * e i)
      (fun i t => -(2 / 9) * scaleR k t / t ^ 2 * e i) a b (scaleR k a * min (e 0) (e 1)) := by
  have hk := hR.hk
  have h0 : ∀ t ∈ Icc a b, 0 < t := fun t ht => ha.trans_le ht.1
  have h0' : ∀ t ∈ Ioo a b, 0 < t := fun t ht => ha.trans ht.1
  refine
    { σpos := mul_pos (scaleR_pos hk ha) (lt_min (hR.he 0) (hR.he 1))
      lc := fun i t ht =>
        ((hasDerivAt_scaleR hk (h0 t ht)).mul_const (e i)).continuousAt.continuousWithinAt
      uc := fun i t ht => (((hasDerivAt_scaleR hk (h0 t ht)).add
        ((hasDerivAt_id t).const_mul B)).mul_const (e i)).continuousAt.continuousWithinAt
      lσ := fun i t ht => mul_le_mul (scaleR_mono hk ha ht.1) (emin_le e i)
        (le_min (hR.he 0).le (hR.he 1).le) (scaleR_pos hk (h0 t ht)).le
      lu := fun i t ht => mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg hB (h0 t ht).le)) (hR.he i).le
      ld := fun i t ht => (hasDerivAt_scaleR hk (h0' t ht)).mul_const (e i)
      ldd := fun i t ht => (hasDerivAt_scaleR' hk (h0' t ht)).mul_const (e i)
      ud := fun i t ht => ?_
      udd := fun i t ht => ((hasDerivAt_scaleR' hk (h0' t ht)).add_const B).mul_const (e i)
      sub := fun i t ht => ?_
      sup := fun i t ht => ?_ }
  · have h := ((hasDerivAt_scaleR hk (h0' t ht)).add
      ((hasDerivAt_id t).const_mul B)).mul_const (e i)
    exact h.congr_deriv (by rw [mul_one])
  · have ht0 := h0' t ht
    have hRp := scaleR_pos hk ht0
    show gapForce (p i) (q i) (scaleR k t * e i) (scaleR k t * e (Fin.rev i))
      ≤ -(2 / 9) * scaleR k t / t ^ 2 * e i
    rw [gapForce_scale hRp.ne' _ _ _ _ (hR.he i).ne' (hR.he _).ne'
      (add_pos (hR.he i) (hR.he _)).ne', hR.rel i, scaleR_ode hk ht0]
    exact le_of_eq (by ring)
  · have ht0 := h0' t ht
    have hRp := scaleR_pos hk ht0
    have hBt := mul_nonneg hB ht0.le
    have hS : 0 < scaleR k t + B * t := by linarith
    show -(2 / 9) * scaleR k t / t ^ 2 * e i
      ≤ gapForce (p i) (q i) ((scaleR k t + B * t) * e i) ((scaleR k t + B * t) * e (Fin.rev i))
    rw [gapForce_scale hS.ne' _ _ _ _ (hR.he i).ne' (hR.he _).ne'
      (add_pos (hR.he i) (hR.he _)).ne', hR.rel i, scaleR_ode hk ht0]
    have h1 : 1 / (scaleR k t + B * t) ^ 2 ≤ 1 / scaleR k t ^ 2 :=
      one_div_le_one_div_of_le (pow_pos hRp 2) (pow_le_pow_left₀ hRp.le (by linarith) 2)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hk.le (hR.he i).le)
    calc -k / scaleR k t ^ 2 * e i = -(k * e i * (1 / scaleR k t ^ 2)) := by ring
      _ ≤ -(k * e i * (1 / (scaleR k t + B * t) ^ 2)) := by linarith
      _ = -k * e i / (scaleR k t + B * t) ^ 2 := by ring

/-! ## Solutions on a compact interval and their velocities -/

/-- The bound for the force: `|F_i| ≤ cF / R²` above the lower barrier. -/
noncomputable def cF (p q e : Fin 2 → ℝ) (i : Fin 2) : ℝ := (p i + q i) / min (e 0) (e 1) ^ 2

/-- The constant of the velocity estimates. -/
noncomputable def cV (p q e : Fin 2 → ℝ) (k : ℝ) (i : Fin 2) : ℝ := cF p q e i * (2 / (3 * k))

lemma cF_nonneg (hR : Ray p q e k) (i : Fin 2) : 0 ≤ cF p q e i :=
  div_nonneg (add_nonneg (hR.hp i) (hR.hq i)) (sq_nonneg _)

lemma cV_nonneg (hR : Ray p q e k) (i : Fin 2) : 0 ≤ cV p q e k i :=
  mul_nonneg (cF_nonneg hR i) (div_nonneg (by norm_num) (mul_nonneg (by norm_num) hR.hk.le))

/-- A solution of the gap equations on `[a, b]` between the barriers with the value
`e i R + w i t` at the right end point. -/
structure Approx (p q e : Fin 2 → ℝ) (k B : ℝ) (w : Fin 2 → ℝ) (g v : ℝ → V2) (a b : ℝ) :
    Prop where
  dg : ∀ t ∈ Icc a b, HasDerivWithinAt g (v t) (Icc a b) t
  dv : ∀ t ∈ Icc a b, HasDerivWithinAt v
    (fun i => gapForce (p i) (q i) (g t i) (g t (Fin.rev i))) (Icc a b) t
  low : ∀ t ∈ Icc a b, ∀ i, lo e k i t ≤ g t i
  upb : ∀ t ∈ Icc a b, ∀ i, g t i ≤ up e k B i t
  gb : ∀ i, g b i = scaleR k b * e i + w i * b

lemma B_nonneg (hR : Ray p q e k) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ e i * B) : 0 ≤ B := by
  by_contra h
  push_neg at h
  have := mul_pos (hR.he 0) (neg_pos.mpr h)
  nlinarith [(hw 0).1, (hw 0).2]

lemma exists_approx (hR : Ray p q e k) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ e i * B) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) : ∃ g v : ℝ → V2, Approx p q e k B w g v a b := by
  have hB := B_nonneg hR hw
  have hb : 0 < b := ha.trans hab
  have hend : ∀ t : ℝ, 0 < t → ∀ i, lo e k i t ≤ scaleR k t * e i + w i * t ∧
      scaleR k t * e i + w i * t ≤ up e k B i t := by
    intro t ht i
    constructor
    · show scaleR k t * e i ≤ scaleR k t * e i + w i * t
      linarith [mul_nonneg (hw i).1 ht.le]
    · show scaleR k t * e i + w i * t ≤ (scaleR k t + B * t) * e i
      nlinarith [mul_le_mul_of_nonneg_right (hw i).2 ht.le]
  obtain ⟨g, v, -, hgb, hbd, hd⟩ := exists_between (barriers hR hB ha (b := b)) hR.hp hR.hq hab
    (α := fun i => scaleR k a * e i + w i * a) (β := fun i => scaleR k b * e i + w i * b)
    (hend a ha) (hend b hb)
  exact ⟨g, v, fun t ht => (hd t ht).1, fun t ht => (hd t ht).2, fun t ht i => (hbd t ht i).1,
    fun t ht i => (hbd t ht i).2, fun i => congrFun hgb i⟩

lemma force_bound (hR : Ray p q e k) {g v : ℝ → V2} {a b : ℝ} (ha : 0 < a)
    (hA : Approx p q e k B w g v a b) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc a b) :
    |gapForce (p i) (q i) (g t i) (g t (Fin.rev i))| ≤ cF p q e i / scaleR k t ^ 2 := by
  have ht0 := ha.trans_le ht.1
  have hRt := scaleR_pos hR.hk ht0
  have hm : 0 < min (e 0) (e 1) := lt_min (hR.he 0) (hR.he 1)
  have hσ : 0 < scaleR k t * min (e 0) (e 1) := mul_pos hRt hm
  have hlow : ∀ j, scaleR k t * min (e 0) (e 1) ≤ g t j := fun j =>
    (mul_le_mul_of_nonneg_left (emin_le e j) hRt.le).trans (hA.low t ht j)
  have h := abs_gapForce_le (hR.hp i) (hR.hq i) hσ (hlow i) (hlow (Fin.rev i))
  have e1 : (p i + q i) / (scaleR k t * min (e 0) (e 1)) ^ 2 = cF p q e i / scaleR k t ^ 2 := by
    unfold cF
    rw [mul_pow, div_div, mul_comm (scaleR k t ^ 2)]
  rwa [e1] at h

/-- The velocity at a later time differs from the velocity at `t` by at most `cV R(t) / t`. -/
lemma vel_osc (hR : Ray p q e k) {g v : ℝ → V2} {a b : ℝ} (ha : 0 < a)
    (hA : Approx p q e k B w g v a b) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc a b) {s : ℝ}
    (hs : s ∈ Icc t b) :
    |v s i - v t i| ≤ cV p q e k i * (scaleR k t / t - scaleR k s / s) := by
  have hk := hR.hk
  have h0 : ∀ x ∈ Icc t b, 0 < x := fun x hx => ha.trans_le (ht.1.trans hx.1)
  have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
  have hBd : ∀ x ∈ Icc t b,
      HasDerivAt (fun y => cV p q e k i * (scaleR k t / t - scaleR k y / y))
        (cF p q e i / scaleR k x ^ 2) x := by
    intro x hx
    have hx0 := h0 x hx
    have hRx := scaleR_pos hk hx0
    have hc := scaleR_cube hk hx0
    have h2 := (((hasDerivAt_scaleR hk hx0).div (hasDerivAt_id x) hx0.ne').const_sub
      (scaleR k t / t)).const_mul (cV p q e k i)
    refine h2.congr_deriv ?_
    have e1 : 2 / 3 * scaleR k x / x * x - scaleR k x * 1 = -(1 / 3) * scaleR k x := by
      rw [div_mul_cancel₀ _ hx0.ne']
      ring
    show cV p q e k i * -((2 / 3 * scaleR k x / x * x - scaleR k x * 1) / x ^ 2)
      = cF p q e i / scaleR k x ^ 2
    rw [e1, eq_div_iff (pow_ne_zero 2 hRx.ne')]
    have e3 : 2 / (9 * k * x ^ 2) * (9 * k / 2 * x ^ 2) = 1 := by
      have h9 : 9 * k * x ^ 2 ≠ 0 := by positivity
      rw [div_mul_eq_mul_div, div_eq_one_iff_eq h9]
      ring
    calc cV p q e k i * -(-(1 / 3) * scaleR k x / x ^ 2) * scaleR k x ^ 2
        = cF p q e i * (2 / (9 * k * x ^ 2) * scaleR k x ^ 3) := by unfold cV; ring
      _ = cF p q e i * (2 / (9 * k * x ^ 2) * (9 * k / 2 * x ^ 2)) := by rw [hc]
      _ = cF p q e i := by rw [e3, mul_one]
  have hfc : ContinuousOn (fun y => v y i - v t i) (Icc t b) := fun x hx =>
    (((continuous_apply i).continuousAt.comp_continuousWithinAt
      (hA.dv x (hsub hx)).continuousWithinAt).mono hsub).sub continuousWithinAt_const
  have hfd : ∀ x ∈ Ico t b, HasDerivWithinAt (fun y => v y i - v t i)
      (gapForce (p i) (q i) (g x i) (g x (Fin.rev i))) (Ici x) x := by
    intro x hx
    have hxI : x ∈ Icc a b := ⟨ht.1.trans hx.1, hx.2.le⟩
    have h1 := (hasDerivWithinAt_pi.mp (hA.dv x hxI) i).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨hxI.1, hx.2⟩)
    exact h1.sub_const (v t i)
  have hbound : ∀ x ∈ Ico t b, ‖gapForce (p i) (q i) (g x i) (g x (Fin.rev i))‖
      ≤ cF p q e i / scaleR k x ^ 2 := fun x hx => by
    rw [Real.norm_eq_abs]
    exact force_bound hR ha hA i ⟨ht.1.trans hx.1, hx.2.le⟩
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun y => v y i - v t i)
    (f' := fun x => gapForce (p i) (q i) (g x i) (g x (Fin.rev i)))
    (B := fun y => cV p q e k i * (scaleR k t / t - scaleR k y / y))
    (B' := fun x => cF p q e i / scaleR k x ^ 2) hfc hfd (by simp)
    (fun x hx => (hBd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hBd x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt) hbound hs
  rwa [Real.norm_eq_abs] at key

/-- The secant to the right end point differs from the velocity at `t` by at most
`cV R(t) / t`. -/
lemma secant (hR : Ray p q e k) {g v : ℝ → V2} {a b : ℝ} (ha : 0 < a)
    (hA : Approx p q e k B w g v a b) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc a b) :
    |g b i - g t i - v t i * (b - t)| ≤ cV p q e k i * (scaleR k t / t) * (b - t) := by
  have hk := hR.hk
  have ht0 : 0 < t := ha.trans_le ht.1
  have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
  have hd : ∀ x ∈ Icc t b, HasDerivWithinAt (fun y => g y i - v t i * (y - t))
      (v x i - v t i * 1) (Icc t b) x := by
    intro x hx
    have h1 := hasDerivWithinAt_pi.mp ((hA.dg x (hsub hx)).mono hsub) i
    have h2 : HasDerivWithinAt (fun y : ℝ => v t i * (y - t)) (v t i * 1) (Icc t b) x :=
      ((hasDerivWithinAt_id x _).sub_const t).const_mul (v t i)
    exact h1.sub h2
  have hbd : ∀ x ∈ Ico t b, ‖v x i - v t i * 1‖ ≤ cV p q e k i * (scaleR k t / t) := by
    intro x hx
    have hx0 : 0 < x := ht0.trans_le hx.1
    have h1 := vel_osc hR ha hA i ht ⟨hx.1, hx.2.le⟩
    have h2 : 0 ≤ scaleR k x / x := div_nonneg (scaleR_pos hk hx0).le hx0.le
    rw [mul_one, Real.norm_eq_abs]
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (cV_nonneg hR i))
  have h : ‖(g b i - v t i * (b - t)) - (g t i - v t i * (t - t))‖
      ≤ cV p q e k i * (scaleR k t / t) * (b - t) :=
    norm_image_sub_le_of_norm_deriv_le_segment' hd hbd b ⟨ht.2, le_rfl⟩
  rw [sub_self, mul_zero, sub_zero, Real.norm_eq_abs] at h
  have e1 : g b i - v t i * (b - t) - g t i = g b i - g t i - v t i * (b - t) := by ring
  rwa [e1] at h

lemma scaleR_le_mul (hk : 0 < k) {η x : ℝ} (hη : 0 < η) (hx0 : 0 < x)
    (hx : 9 * k / 2 / η ^ 3 ≤ x) : scaleR k x ≤ η * x := by
  have h1 : 9 * k / 2 ≤ x * η ^ 3 := (div_le_iff₀ (by positivity)).mp hx
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
  rw [scaleR_cube hk hx0, mul_pow]
  calc 9 * k / 2 * x ^ 2 ≤ x * η ^ 3 * x ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg x)
    _ = η ^ 3 * x ^ 3 := by ring

lemma scaleR_le_linear (hk : 0 < k) {x : ℝ} (hx : 1 ≤ x) : scaleR k x ≤ scaleR k 1 * x := by
  have hx0 : 0 < x := by linarith
  have h1 := scaleR_pos hk one_pos
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (mul_nonneg h1.le hx0.le) ?_
  rw [scaleR_cube hk hx0, mul_pow, scaleR_cube hk one_pos]
  have h2 : x ^ 2 ≤ x ^ 3 := by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)]
  calc 9 * k / 2 * x ^ 2 ≤ 9 * k / 2 * x ^ 3 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 9 * k / 2 * 1 ^ 2 * x ^ 3 := by ring

/-- The bound for the velocities on `[c, d]`. -/
noncomputable def mB (p q e : Fin 2 → ℝ) (k B c d : ℝ) : ℝ :=
  (cV p q e k 0 + cV p q e k 1) * (scaleR k d / c) + 2 * (scaleR k 1 + B) * (e 0 + e 1)

lemma mB_nonneg (hR : Ray p q e k) (hB : 0 ≤ B) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    0 ≤ mB p q e k B c d := by
  have h1 := scaleR_pos hR.hk hd
  have h2 := scaleR_pos hR.hk one_pos
  have h3 := cV_nonneg hR 0
  have h4 := cV_nonneg hR 1
  have h5 := hR.he 0
  have h6 := hR.he 1
  unfold mB
  positivity

lemma vel_bound (hR : Ray p q e k) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ e i * B) {g v : ℝ → V2}
    {a b : ℝ} (ha : 0 < a) (hA : Approx p q e k B w g v a b) {c d t : ℝ} (hc : 0 < c)
    (ht : t ∈ Icc a b) (hct : c ≤ t) (htd : t ≤ d) (hdb : 2 * d ≤ b) (hb1 : 1 ≤ b) (i : Fin 2) :
    |v t i| ≤ mB p q e k B c d := by
  have hB := B_nonneg hR hw
  have hk := hR.hk
  have ht0 : 0 < t := hc.trans_le hct
  have hbt : 0 < b - t := by linarith
  have hb0 : 0 < b := by linarith
  have hsec := secant hR ha hA i ht
  have hRb := scaleR_pos hk hb0
  have hRt := scaleR_pos hk ht0
  have hgt0 : 0 ≤ g t i := (mul_nonneg hRt.le (hR.he i).le).trans (hA.low t ht i)
  have hgtu : g t i ≤ (scaleR k b + B * b) * e i :=
    (hA.upb t ht i).trans (mul_le_mul_of_nonneg_right
      (add_le_add (scaleR_mono hk ht0 ht.2) (mul_le_mul_of_nonneg_left ht.2 hB)) (hR.he i).le)
  have hgb0 : 0 ≤ g b i := by
    rw [hA.gb i]
    exact add_nonneg (mul_nonneg hRb.le (hR.he i).le) (mul_nonneg (hw i).1 hb0.le)
  have hgbu : g b i ≤ (scaleR k b + B * b) * e i := by
    rw [hA.gb i]
    nlinarith [mul_le_mul_of_nonneg_right (hw i).2 hb0.le]
  have hdiff : |g b i - g t i| ≤ (scaleR k b + B * b) * e i :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hlin := scaleR_le_linear hk hb1
  have h2 : scaleR k b + B * b ≤ 2 * (scaleR k 1 + B) * (b - t) := by
    have hb2 : b ≤ 2 * (b - t) := by linarith
    have hpos : 0 ≤ scaleR k 1 + B := add_nonneg (scaleR_pos hk one_pos).le hB
    nlinarith [mul_le_mul_of_nonneg_left hb2 hpos]
  have h3 : |v t i| * (b - t)
      ≤ (cV p q e k i * (scaleR k t / t) + 2 * (scaleR k 1 + B) * e i) * (b - t) := by
    have e1 : |v t i| * (b - t) = |v t i * (b - t)| := by rw [abs_mul, abs_of_pos hbt]
    have e2 : v t i * (b - t) = (g b i - g t i) - (g b i - g t i - v t i * (b - t)) := by ring
    have h4 := abs_sub (g b i - g t i) (g b i - g t i - v t i * (b - t))
    have h5 : (scaleR k b + B * b) * e i ≤ 2 * (scaleR k 1 + B) * (b - t) * e i :=
      mul_le_mul_of_nonneg_right h2 (hR.he i).le
    rw [e1, e2]
    nlinarith [hsec, hdiff, h4, h5]
  have h6 := le_of_mul_le_mul_right h3 hbt
  have hρ : scaleR k t / t ≤ scaleR k d / c := by
    rw [div_le_div_iff₀ ht0 hc]
    calc scaleR k t * c ≤ scaleR k t * t := mul_le_mul_of_nonneg_left hct hRt.le
      _ ≤ scaleR k d * t := mul_le_mul_of_nonneg_right (scaleR_mono hk ht0 htd) ht0.le
  have h7 : cV p q e k i * (scaleR k t / t) ≤ (cV p q e k 0 + cV p q e k 1) * (scaleR k d / c) :=
    mul_le_mul (le_esum (cV_nonneg hR) i) hρ (div_nonneg hRt.le ht0.le)
      (add_nonneg (cV_nonneg hR 0) (cV_nonneg hR 1))
  have h8 : 2 * (scaleR k 1 + B) * e i ≤ 2 * (scaleR k 1 + B) * (e 0 + e 1) :=
    mul_le_mul_of_nonneg_left (le_esum (fun j => (hR.he j).le) i)
      (mul_nonneg (by norm_num) (add_nonneg (scaleR_pos hk one_pos).le hB))
  unfold mB
  linarith

/-! ## The intervals `[1/(n+2), n+2]` -/

/-- The left end point of the `n`-th interval. -/
noncomputable def aN (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

/-- The right end point of the `n`-th interval. -/
noncomputable def bN (n : ℕ) : ℝ := (n : ℝ) + 2

lemma two_le_bN (n : ℕ) : 2 ≤ bN n := by
  unfold bN
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

lemma bN_pos (n : ℕ) : 0 < bN n := by linarith [two_le_bN n]

lemma aN_pos (n : ℕ) : 0 < aN n := one_div_pos.mpr (bN_pos n)

lemma aN_le {t : ℝ} (ht : 0 < t) {n : ℕ} (h : 1 / t ≤ bN n) : aN n ≤ t := by
  have h1 : 1 ≤ bN n * t := (div_le_iff₀ ht).mp h
  show 1 / bN n ≤ t
  rw [div_le_iff₀ (bN_pos n)]
  linarith [mul_comm (bN n) t]

lemma aN_lt_bN (n : ℕ) : aN n < bN n := by
  have h1 : aN n ≤ 1 := aN_le one_pos (by rw [div_one]; linarith [two_le_bN n])
  linarith [two_le_bN n]

lemma one_mem (n : ℕ) : (1 : ℝ) ∈ Icc (aN n) (bN n) :=
  ⟨aN_le one_pos (by rw [div_one]; linarith [two_le_bN n]), by linarith [two_le_bN n]⟩

/-! ## The limit on a compact interval -/

lemma limit_on (hR : Ray p q e k) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ e i * B) {G V : ℕ → ℝ → V2}
    (hA : ∀ n, Approx p q e k B w (G n) (V n) (aN n) (bN n)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {x : V2 × V2} (hx : Tendsto (fun n => (G (φ n) 1, V (φ n) 1)) atTop (𝓝 x)) {c d : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hd1 : 1 ≤ d) :
    ∃ Y : ℝ → V2 × V2,
      (∀ t ∈ Icc c d, Tendsto (fun n => (G (φ n) t, V (φ n) t)) atTop (𝓝 (Y t))) ∧
      (∀ t ∈ Icc c d, HasDerivWithinAt Y
        ((Y t).2, fun i => gapForce (p i) (q i) ((Y t).1 i) ((Y t).1 (Fin.rev i)))
        (Icc c d) t) ∧
      (∀ t ∈ Icc c d, ∀ i, lo e k i t ≤ (Y t).1 i ∧ (Y t).1 i ≤ up e k B i t) := by
  have hB := B_nonneg hR hw
  have hd0 : 0 < d := by linarith
  have hBar := barriers hR hB hc (b := d)
  obtain ⟨M, Λ, hF⟩ : ∃ M Λ, Force (truncForce p q (lo e k) (up e k B)) c d M Λ :=
    ⟨_, _, truncForce_force hR.hp hR.hq hBar.σpos hBar.lc hBar.uc hBar.lσ⟩
  obtain ⟨m, hmd⟩ : ∃ m : ℝ, m = mB p q e k B c d := ⟨_, rfl⟩
  have hm : 0 ≤ m := by rw [hmd]; exact mB_nonneg hR hB hc hd0
  obtain ⟨Y, hY1, hY⟩ := exists_solution_at hF ⟨hc1, hd1⟩ hm x
  -- for large `n` the `n`-th interval contains `[c, 2 d]`
  obtain ⟨N, hN⟩ := exists_nat_ge (max (1 / c) (2 * d))
  have hbig : ∀ n, N ≤ n → Icc c d ⊆ Icc (aN (φ n)) (bN (φ n)) ∧ 2 * d ≤ bN (φ n) := by
    intro n hn
    have h1 : (N : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hn.trans hφ.le_apply
    have h2 : (φ n : ℝ) ≤ bN (φ n) := by unfold bN; linarith
    have h3 : 1 / c ≤ bN (φ n) := by linarith [le_max_left (1 / c) (2 * d)]
    have h4 : 2 * d ≤ bN (φ n) := by linarith [le_max_right (1 / c) (2 * d)]
    exact ⟨fun t ht => ⟨(aN_le hc h3).trans ht.1, by linarith [ht.2]⟩, h4⟩
  have hvel : ∀ n, N ≤ n → ∀ t ∈ Icc c d, ∀ i, |V (φ n) t i| ≤ m := by
    intro n hn t ht i
    obtain ⟨hsub, h4⟩ := hbig n hn
    rw [hmd]
    exact vel_bound hR hw (aN_pos _) (hA (φ n)) hc (hsub ht) ht.1 ht.2 h4
      (by linarith [two_le_bN (φ n)]) i
  have hsol : ∀ n, N ≤ n → ∀ t ∈ Icc c d,
      HasDerivWithinAt (fun s => (G (φ n) s, V (φ n) s))
        (field (truncForce p q (lo e k) (up e k B)) m t (G (φ n) t, V (φ n) t)) (Icc c d) t := by
    intro n hn t ht
    obtain ⟨hsub, -⟩ := hbig n hn
    have htI := hsub ht
    have hd := (((hA (φ n)).dg t htI).mono hsub).prodMk (((hA (φ n)).dv t htI).mono hsub)
    have hv : clampV m (V (φ n) t) = V (φ n) t := by
      apply clampV_eq_self
      rw [pi_norm_le_iff_of_nonneg hm]
      intro i
      rw [Real.norm_eq_abs]
      exact hvel n hn t ht i
    have hf : truncForce p q (lo e k) (up e k B) t (G (φ n) t)
        = fun i => gapForce (p i) (q i) (G (φ n) t i) (G (φ n) t (Fin.rev i)) :=
      truncForce_eq fun i => ⟨(hA (φ n)).low t htI i, (hA (φ n)).upb t htI i⟩
    show HasDerivWithinAt _
      (clampV m (V (φ n) t), truncForce p q (lo e k) (up e k B) t (G (φ n) t)) (Icc c d) t
    rw [hv, hf]
    exact hd
  have htend : ∀ t ∈ Icc c d, Tendsto (fun n => (G (φ n) t, V (φ n) t)) atTop (𝓝 (Y t)) := by
    intro t ht
    rw [tendsto_iff_dist_tendsto_zero]
    have h0 : Tendsto (fun n => dist (G (φ n) 1, V (φ n) 1) x
        * Real.exp (((max 1 Λ : ℝ≥0) : ℝ) * (d - c))) atTop (𝓝 0) := by
      have h := (tendsto_iff_dist_tendsto_zero.mp hx).mul_const
        (Real.exp (((max 1 Λ : ℝ≥0) : ℝ) * (d - c)))
      rwa [zero_mul] at h
    refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_ h0
    filter_upwards [eventually_ge_atTop N] with n hn
    have h := dist_le_two_sided (F := field (truncForce p q (lo e k) (up e k B)) m)
      (f := fun s => (G (φ n) s, V (φ n) s)) (g := Y)
      (fun s hs => lipschitzWith_field hF m hs) (hsol n hn) hY ⟨hc1, hd1⟩ t ht
    rwa [hY1] at h
  have hbd : ∀ t ∈ Icc c d, ∀ i, lo e k i t ≤ (Y t).1 i ∧ (Y t).1 i ≤ up e k B i t := by
    intro t ht i
    have hT : Tendsto (fun n => G (φ n) t i) atTop (𝓝 ((Y t).1 i)) :=
      ((continuous_apply i).comp continuous_fst).continuousAt.tendsto.comp (htend t ht)
    have hev : ∀ᶠ n in atTop, lo e k i t ≤ G (φ n) t i ∧ G (φ n) t i ≤ up e k B i t := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have htI := (hbig n hn).1 ht
      exact ⟨(hA (φ n)).low t htI i, (hA (φ n)).upb t htI i⟩
    exact ⟨ge_of_tendsto hT (hev.mono fun n h => h.1), le_of_tendsto hT (hev.mono fun n h => h.2)⟩
  have hvb : ∀ t ∈ Icc c d, ‖(Y t).2‖ ≤ m := by
    intro t ht
    rw [pi_norm_le_iff_of_nonneg hm]
    intro i
    have hT : Tendsto (fun n => |V (φ n) t i|) atTop (𝓝 |(Y t).2 i|) :=
      (((continuous_apply i).comp continuous_snd).continuousAt.tendsto.comp (htend t ht)).abs
    rw [Real.norm_eq_abs]
    refine le_of_tendsto hT ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hvel n hn t ht i
  refine ⟨Y, htend, fun t ht => ?_, hbd⟩
  have h := hY t ht
  have e1 : field (truncForce p q (lo e k) (up e k B)) m t (Y t)
      = ((Y t).2, fun i => gapForce (p i) (q i) ((Y t).1 i) ((Y t).1 (Fin.rev i))) := by
    show (clampV m (Y t).2, truncForce p q (lo e k) (up e k B) t (Y t).1) = _
    rw [clampV_eq_self (hvb t ht), truncForce_eq (hbd t ht)]
  rwa [e1] at h

/-! ## The tail of the secant -/

lemma tail_small (hk : 0 < k) {E c₀ t ε : ℝ} (hE : 0 ≤ E) (hε : 0 < ε) :
    ∀ᶠ x in atTop, 0 < x - t ∧ (scaleR k x * E + c₀) / (x - t) ≤ ε := by
  obtain ⟨η, hηd⟩ : ∃ η : ℝ, η = ε / (4 * (E + 1)) := ⟨_, rfl⟩
  have hE1 : 0 < E + 1 := by linarith
  have hη : 0 < η := by rw [hηd]; positivity
  have hηE : η * (E + 1) = ε / 4 := by
    rw [hηd]
    field_simp
  filter_upwards [eventually_ge_atTop (max (max (2 * t) 1) (max (9 * k / 2 / η ^ 3) (4 * c₀ / ε)))]
    with x hx
  have h1 : 2 * t ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have h2 : 1 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have h3 : 9 * k / 2 / η ^ 3 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have h4 : 4 * c₀ / ε ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx0 : 0 < x := by linarith
  have hxt : 0 < x - t := by linarith
  have hRx := scaleR_le_mul hk hη hx0 h3
  have h5 : scaleR k x * E ≤ ε / 4 * x := by
    have h6 : scaleR k x * E ≤ η * x * E := mul_le_mul_of_nonneg_right hRx hE
    have h7 : η * x * E ≤ η * (E + 1) * x := by nlinarith [mul_pos hη hx0]
    rw [hηE] at h7
    linarith
  have h8 : c₀ ≤ ε / 4 * x := by
    have := (div_le_iff₀ hε).mp h4
    linarith
  refine ⟨hxt, ?_⟩
  rw [div_le_iff₀ hxt]
  have h9 : 0 ≤ ε * (x / 2 - t) := mul_nonneg hε.le (by linarith)
  have e3 : ε * (x - t) = ε / 2 * x + ε * (x / 2 - t) := by ring
  rw [e3]
  linarith

lemma tendsto_scaleR_div (hk : 0 < k) : Tendsto (fun t => scaleR k t / t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (9 * k / 2 / (ε / 2) ^ 3), fun t ht => ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 < t := by linarith
  have h := scaleR_le_mul hk (half_pos hε) ht0 ((le_max_right _ _).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (scaleR_pos hk ht0).le ht0.le)]
  calc scaleR k t / t ≤ ε / 2 := by rw [div_le_iff₀ ht0]; exact h
    _ < ε := half_lt_self hε

lemma tendsto_of_bound (hk : 0 < k) {f : ℝ → ℝ} {w C : ℝ}
    (h : ∀ t, 0 < t → |f t - w| ≤ C * (scaleR k t / t)) : Tendsto f atTop (𝓝 w) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h0 : Tendsto (fun t => C * (scaleR k t / t)) atTop (𝓝 0) := by
    have h1 := (tendsto_scaleR_div hk).const_mul C
    rwa [mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun t => dist_nonneg) ?_ h0
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Real.dist_eq]
  exact h t ht

/-! ## The collision orbit -/

/-- **The ejection orbit with prescribed gap velocities at infinity.** -/
theorem exists_collision_orbit (hR : Ray p q e k) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ e i * B) :
    ∃ g v : Fin 2 → ℝ → ℝ,
      (∀ i t, 0 < t → HasDerivAt (g i) (v i t) t ∧
        HasDerivAt (v i) (gapForce (p i) (q i) (g i t) (g (Fin.rev i) t)) t) ∧
      (∀ i t, 0 < t → scaleR k t * e i ≤ g i t ∧ g i t ≤ (scaleR k t + B * t) * e i) ∧
      (∀ i t, 0 < t → |v i t - w i| ≤ cV p q e k i * (scaleR k t / t)) := by
  have hB := B_nonneg hR hw
  have hk := hR.hk
  choose G V hA using fun n : ℕ => exists_approx hR hw (aN_pos n) (aN_lt_bN n)
  -- the data at `t = 1` are bounded
  obtain ⟨r, hr⟩ : ∃ r : ℝ, ∀ n, (G n 1, V n 1) ∈ Metric.closedBall (0 : V2 × V2) r := by
    have hR1 := scaleR_pos hk one_pos
    have hes : 0 ≤ e 0 + e 1 := add_nonneg (hR.he 0).le (hR.he 1).le
    refine ⟨max ((scaleR k 1 + B) * (e 0 + e 1)) (mB p q e k B 1 1), fun n => ?_⟩
    have h1I := one_mem n
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le_max ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (mul_nonneg (add_nonneg hR1.le hB) hes)]
      intro i
      have h1 : scaleR k 1 * e i ≤ G n 1 i := (hA n).low 1 h1I i
      have h2 : G n 1 i ≤ (scaleR k 1 + B * 1) * e i := (hA n).upb 1 h1I i
      have h3 : (scaleR k 1 + B) * e i ≤ (scaleR k 1 + B) * (e 0 + e 1) :=
        mul_le_mul_of_nonneg_left (le_esum (fun j => (hR.he j).le) i) (add_nonneg hR1.le hB)
      have h4 := mul_nonneg hR1.le (hR.he i).le
      rw [mul_one] at h2
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [mul_nonneg (add_nonneg hR1.le hB) hes], by linarith⟩
    · rw [pi_norm_le_iff_of_nonneg (mB_nonneg hR hB one_pos one_pos)]
      intro i
      rw [Real.norm_eq_abs]
      exact vel_bound hR hw (aN_pos n) (hA n) one_pos h1I le_rfl le_rfl
        (by linarith [two_le_bN n]) (by linarith [two_le_bN n]) i
  obtain ⟨x, -, φ, hφ, hx⟩ := (isCompact_closedBall (0 : V2 × V2) r).tendsto_subseq hr
  have hlim := fun (c d : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (hd1 : 1 ≤ d) =>
    limit_on hR hw hA hφ hx hc hc1 hd1
  have hloc : ∀ t : ℝ, 0 < t → ∃ c d : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ d ∧ c < t ∧ t < d := fun t ht =>
    ⟨min t 1 / 2, max t 1 + 1, half_pos (lt_min ht one_pos),
      by linarith [min_le_right t 1], by linarith [le_max_right t 1],
      by linarith [min_le_left t 1], by linarith [le_max_left t 1]⟩
  -- the pointwise limit
  have hex : ∀ t : ℝ, ∃ y : V2 × V2, 0 < t →
      Tendsto (fun n => (G (φ n) t, V (φ n) t)) atTop (𝓝 y) := by
    intro t
    by_cases ht : 0 < t
    · obtain ⟨c, d, hc, hc1, hd1, hct, htd⟩ := hloc t ht
      obtain ⟨Y, hY, -, -⟩ := hlim c d hc hc1 hd1
      exact ⟨Y t, fun _ => hY t ⟨hct.le, htd.le⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose L hL using hex
  have hder : ∀ t, 0 < t →
      HasDerivAt L ((L t).2, fun i => gapForce (p i) (q i) ((L t).1 i) ((L t).1 (Fin.rev i))) t ∧
        ∀ i, lo e k i t ≤ (L t).1 i ∧ (L t).1 i ≤ up e k B i t := by
    intro t ht
    obtain ⟨c, d, hc, hc1, hd1, hct, htd⟩ := hloc t ht
    obtain ⟨Y, hY, hYd, hYb⟩ := hlim c d hc hc1 hd1
    have heq : ∀ s ∈ Icc c d, Y s = L s := fun s hs =>
      tendsto_nhds_unique (hY s hs) (hL s (hc.trans_le hs.1))
    have htI : t ∈ Icc c d := ⟨hct.le, htd.le⟩
    have h1 := (hYd t htI).hasDerivAt (Icc_mem_nhds hct htd)
    rw [heq t htI] at h1
    have h2 : L =ᶠ[𝓝 t] Y := by
      filter_upwards [Icc_mem_nhds hct htd] with s hs
      exact (heq s hs).symm
    refine ⟨h1.congr_of_eventuallyEq h2, fun i => ?_⟩
    have h3 := hYb t htI i
    rwa [heq t htI] at h3
  refine ⟨fun i t => (L t).1 i, fun i t => (L t).2 i, fun i t ht => ?_, fun i t ht => ?_,
    fun i t ht => ?_⟩
  · obtain ⟨h, -⟩ := hder t ht
    have hf : HasDerivAt (fun s => (L s).1) (L t).2 t :=
      (ContinuousLinearMap.fst ℝ V2 V2).hasFDerivAt.comp_hasDerivAt t h
    have hs : HasDerivAt (fun s => (L s).2)
        (fun i => gapForce (p i) (q i) ((L t).1 i) ((L t).1 (Fin.rev i))) t :=
      (ContinuousLinearMap.snd ℝ V2 V2).hasFDerivAt.comp_hasDerivAt t h
    exact ⟨hasDerivAt_pi.mp hf i, hasDerivAt_pi.mp hs i⟩
  · exact (hder t ht).2 i
  · -- the asymptotic velocity: pass to the limit in the secant estimate
    have hRt := scaleR_pos hk ht
    have hup0 : 0 ≤ up e k B i t :=
      mul_nonneg (add_nonneg hRt.le (mul_nonneg hB ht.le)) (hR.he i).le
    have hT : Tendsto (fun n => |w i - V (φ n) t i|) atTop (𝓝 |w i - (L t).2 i|) :=
      ((((continuous_apply i).comp continuous_snd).continuousAt.tendsto.comp
        (hL t ht)).const_sub (w i)).abs
    have hmain : ∀ ε, 0 < ε → |w i - (L t).2 i| ≤ cV p q e k i * (scaleR k t / t) + ε := by
      intro ε hε
      refine le_of_tendsto hT ?_
      have hxb : Tendsto (fun n : ℕ => bN (φ n)) atTop atTop :=
        tendsto_atTop_add_const_right atTop (2 : ℝ)
          (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
      have htail := hxb.eventually (tail_small hk (E := e i) (c₀ := w i * t + up e k B i t)
        (t := t) (hR.he i).le hε)
      have hlarge := hxb.eventually (eventually_ge_atTop (1 / t))
      filter_upwards [htail, hlarge] with n hn hn1
      obtain ⟨hpos, hsmall⟩ := hn
      have htI : t ∈ Icc (aN (φ n)) (bN (φ n)) := ⟨aN_le ht hn1, by linarith⟩
      have hsec := secant hR (aN_pos _) (hA (φ n)) i htI
      have hRb := scaleR_pos hk (bN_pos (φ n))
      have hg0 : 0 ≤ G (φ n) t i :=
        (mul_nonneg hRt.le (hR.he i).le).trans ((hA (φ n)).low t htI i)
      have hgu := (hA (φ n)).upb t htI i
      have e4 : G (φ n) (bN (φ n)) i - G (φ n) t i - V (φ n) t i * (bN (φ n) - t)
          = (w i - V (φ n) t i) * (bN (φ n) - t)
            + (scaleR k (bN (φ n)) * e i + w i * t - G (φ n) t i) := by
        rw [(hA (φ n)).gb i]
        ring
      rw [e4] at hsec
      obtain ⟨hs1, hs2⟩ := abs_le.mp hsec
      have hS := (div_le_iff₀ hpos).mp hsmall
      have h5 := mul_nonneg hRb.le (hR.he i).le
      have h6 := mul_nonneg (hw i).1 ht.le
      rw [abs_le]
      constructor
      · refine le_of_mul_le_mul_right ?_ hpos
        nlinarith
      · refine le_of_mul_le_mul_right ?_ hpos
        nlinarith
    have h := le_of_forall_pos_le_add hmain
    rwa [abs_sub_comm] at h

/-! ## In the notation of `CollisionAsymptotics` -/

/-- **The ejection orbit with prescribed gap velocities at infinity**, for an Euler ray. -/
theorem exists_gapSolution {p₀ q₀ p₁ q₁ e₀ e₁ k w₀ w₁ B : ℝ} (E : EulerRay p₀ q₀ p₁ q₁ e₀ e₁ k)
    (hw₀ : 0 ≤ w₀) (hw₀' : w₀ ≤ e₀ * B) (hw₁ : 0 ≤ w₁) (hw₁' : w₁ ≤ e₁ * B) :
    ∃ g₀ g₁ v₀ v₁ : ℝ → ℝ, (∀ T, 0 < T → GapSolution p₀ q₀ p₁ q₁ g₀ g₁ v₀ v₁ T) ∧
      (∀ t, 0 < t → (e₀ * scaleR k t ≤ g₀ t ∧ g₀ t ≤ e₀ * (scaleR k t + B * t)) ∧
        (e₁ * scaleR k t ≤ g₁ t ∧ g₁ t ≤ e₁ * (scaleR k t + B * t))) ∧
      Tendsto v₀ atTop (𝓝 w₀) ∧ Tendsto v₁ atTop (𝓝 w₁) := by
  have hR : Ray ![p₀, p₁] ![q₀, q₁] ![e₀, e₁] k :=
    { he := fun i => by fin_cases i; exacts [E.he₀, E.he₁]
      hk := E.hk
      hp := fun i => by fin_cases i; exacts [E.hp₀, E.hp₁]
      hq := fun i => by fin_cases i; exacts [E.hq₀, E.hq₁]
      rel := fun i => by fin_cases i; exacts [E.rel₀, E.rel₁] }
  have hw : ∀ i : Fin 2, 0 ≤ ![w₀, w₁] i ∧ ![w₀, w₁] i ≤ ![e₀, e₁] i * B := fun i => by
    fin_cases i
    exacts [⟨hw₀, hw₀'⟩, ⟨hw₁, hw₁'⟩]
  obtain ⟨g, v, hd, hb, hv⟩ := exists_collision_orbit hR hw
  have hd0 : ∀ t, 0 < t → HasDerivAt (v 0) (gapForce p₀ q₀ (g 0 t) (g 1 t)) t :=
    fun t ht => (hd 0 t ht).2
  have hd1 : ∀ t, 0 < t → HasDerivAt (v 1) (gapForce p₁ q₁ (g 1 t) (g 0 t)) t :=
    fun t ht => (hd 1 t ht).2
  have hb0 : ∀ t, 0 < t → scaleR k t * e₀ ≤ g 0 t ∧ g 0 t ≤ (scaleR k t + B * t) * e₀ :=
    fun t ht => hb 0 t ht
  have hb1 : ∀ t, 0 < t → scaleR k t * e₁ ≤ g 1 t ∧ g 1 t ≤ (scaleR k t + B * t) * e₁ :=
    fun t ht => hb 1 t ht
  have hv0 : ∀ t, 0 < t → |v 0 t - w₀| ≤ cV ![p₀, p₁] ![q₀, q₁] ![e₀, e₁] k 0 * (scaleR k t / t) :=
    fun t ht => hv 0 t ht
  have hv1 : ∀ t, 0 < t → |v 1 t - w₁| ≤ cV ![p₀, p₁] ![q₀, q₁] ![e₀, e₁] k 1 * (scaleR k t / t) :=
    fun t ht => hv 1 t ht
  refine ⟨g 0, g 1, v 0, v 1, fun T hT => ⟨fun t ht => (hd 0 t ht.1).1,
    fun t ht => (hd 1 t ht.1).1, fun t ht => hd0 t ht.1, fun t ht => hd1 t ht.1⟩,
    fun t ht => ⟨⟨by linarith [(hb0 t ht).1], by linarith [(hb0 t ht).2]⟩,
      ⟨by linarith [(hb1 t ht).1], by linarith [(hb1 t ht).2]⟩⟩,
    tendsto_of_bound E.hk hv0, tendsto_of_bound E.hk hv1⟩

/-- **Three unit masses: the ejection orbit with prescribed gap velocities at infinity starts at
the Euler ejection point `E⁺` of the reduced flow.** -/
theorem exists_unit_collision_orbit {w₀ w₁ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) :
    ∃ g₀ g₁ v₀ v₁ : ℝ → ℝ, (∀ T, 0 < T → GapSolution 2 1 2 1 g₀ g₁ v₀ v₁ T) ∧
      (∀ t, 0 < t → 0 < g₀ t ∧ 0 < g₁ t) ∧
      Tendsto v₀ atTop (𝓝 w₀) ∧ Tendsto v₁ atTop (𝓝 w₁) ∧
      TendstoState (fun t => toState ((b0 * (g₀ t + g₁ t) : ℝ) : ℂ)
        ((a0 / 3 * (g₀ t - g₁ t) : ℝ) : ℂ) ((b0 * (v₀ t + v₁ t) : ℝ) : ℂ)
        ((a0 / 3 * (v₀ t - v₁ t) : ℝ) : ℂ)) (𝓝[>] 0) Eplus := by
  obtain ⟨B, hBd⟩ : ∃ B : ℝ, B = 2 * (w₀ + w₁) + 1 := ⟨_, rfl⟩
  have hB : 0 < B := by rw [hBd]; linarith
  obtain ⟨g₀, g₁, v₀, v₁, hsol, hbd, hv₀, hv₁⟩ :=
    exists_gapSolution unitMass_eulerRay (B := B) hw₀ (by rw [hBd]; linarith) hw₁
      (by rw [hBd]; linarith)
  refine ⟨g₀, g₁, v₀, v₁, hsol, fun t ht => ?_, hv₀, hv₁, ?_⟩
  · have hRt := scaleR_pos (k := 10) (by norm_num) ht
    obtain ⟨⟨h1, -⟩, ⟨h2, -⟩⟩ := hbd t ht
    exact ⟨by linarith, by linarith⟩
  · exact tendsto_Eplus_of_gapSolution (hsol 1 one_pos) hB one_pos
      (fun t ht => ⟨(hbd t ht.1).1.1, (hbd t ht.1).2.1⟩)
      (fun t ht => ⟨(hbd t ht.1).1.2, (hbd t ht.1).2.2⟩)

end CollinearScattering.GapCollisionOrbit
