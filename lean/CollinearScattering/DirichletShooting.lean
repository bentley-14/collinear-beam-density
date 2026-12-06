import CollinearScattering.PoincareMiranda
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.ExistUnique

/-!
# The Dirichlet problem for a bounded Lipschitz second-order system in the plane

`exists_dirichlet`: let `Φ t g` be a force on `[a, b]`, bounded by `M`, Lipschitz in `g` and
continuous in `t`. Then for any `α, β` in the plane there are `g, v` with `g a = α`, `g b = β`,
`g' = v` and `v' = Φ t (g t)` on `[a, b]`.

Proof: shooting on the initial velocity `p`. The first-order system with the velocity clamped
at a large value is globally Lipschitz and bounded, so it has a solution on `[a, b]` for every
`p` (Picard and Lindelöf), depending continuously on `p` (Grönwall). The clamp is not reached.
The end point is `α + p (b - a)` up to `M (b - a)²`, so on a large box of velocities the map
`p ↦ g_p(b) - β` has the signs that the Poincaré-Miranda theorem asks for.

This is the existence step for orbits between barriers: the gap equations are singular, but a
truncation of the force between two barriers has this form.
-/

open Set Filter Topology Metric
open scoped NNReal

namespace CollinearScattering.DirichletShooting

/-- The plane, with coordinates indexed by `Fin 2`. -/
abbrev V2 := Fin 2 → ℝ

/-- Clamp each coordinate to `[-m, m]`. -/
def clampV (m : ℝ) (w : V2) : V2 := fun i => max (-m) (min (w i) m)

lemma clampV_norm_le {m : ℝ} (hm : 0 ≤ m) (w : V2) : ‖clampV m w‖ ≤ m := by
  rw [pi_norm_le_iff_of_nonneg hm]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

lemma clampV_eq_self {m : ℝ} {w : V2} (h : ‖w‖ ≤ m) : clampV m w = w := by
  funext i
  have hi : |w i| ≤ m := (norm_le_pi_norm w i).trans h
  obtain ⟨h1, h2⟩ := abs_le.mp hi
  show max (-m) (min (w i) m) = w i
  rw [min_eq_left h2, max_eq_right h1]

lemma lipschitzWith_clampV (m : ℝ) : LipschitzWith 1 (clampV m) := by
  refine LipschitzWith.of_dist_le_mul fun w w' => ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  have h : LipschitzWith 1 fun x : ℝ => max (-m) (min x m) :=
    (LipschitzWith.id.min_const m).const_max (-m)
  have h2 := h.dist_le_mul (w i) (w' i)
  rw [NNReal.coe_one, one_mul] at h2
  exact h2.trans (dist_le_pi_dist w w' i)

/-- The first-order field of `g'' = Φ t g` with the velocity clamped at `m`. -/
def field (Φ : ℝ → V2 → V2) (m : ℝ) (t : ℝ) (X : V2 × V2) : V2 × V2 := (clampV m X.2, Φ t X.1)

/-- A force that is bounded, Lipschitz in the position and continuous in the time on `[a, b]`. -/
structure Force (Φ : ℝ → V2 → V2) (a b M : ℝ) (Λ : ℝ≥0) : Prop where
  bound : ∀ t ∈ Icc a b, ∀ g, ‖Φ t g‖ ≤ M
  lip : ∀ t ∈ Icc a b, LipschitzWith Λ (Φ t)
  cont : ∀ g, ContinuousOn (fun t => Φ t g) (Icc a b)

variable {Φ : ℝ → V2 → V2} {a b M : ℝ} {Λ : ℝ≥0}

lemma lipschitzWith_field (hΦ : Force Φ a b M Λ) (m : ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
    LipschitzWith (max 1 Λ) (field Φ m t) := by
  have h1 : LipschitzWith 1 fun X : V2 × V2 => clampV m X.2 := by
    simpa [Function.comp_def] using (lipschitzWith_clampV m).comp LipschitzWith.prod_snd
  have h2 : LipschitzWith Λ fun X : V2 × V2 => Φ t X.1 := by
    simpa [Function.comp_def] using (hΦ.lip t ht).comp LipschitzWith.prod_fst
  exact h1.prodMk h2

lemma exists_solution (hΦ : Force Φ a b M Λ) (hab : a ≤ b) {m : ℝ} (hm : 0 ≤ m) (x₀ : V2 × V2) :
    ∃ f : ℝ → V2 × V2, f a = x₀ ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt f (field Φ m t (f t)) (Icc a b) t := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hΦ.bound a ⟨le_rfl, hab⟩ 0)
  have hpl : IsPicardLindelof (field Φ m) (⟨a, le_rfl, hab⟩ : Icc a b) x₀
      (Real.toNNReal (max m M) * Real.toNNReal (b - a)) 0 (Real.toNNReal (max m M)) (max 1 Λ) :=
    { lipschitzOnWith := fun t ht => (lipschitzWith_field hΦ m ht).lipschitzOnWith
      continuousOn := fun X _ => continuousOn_const.prodMk (hΦ.cont X.1)
      norm_le := fun t ht X _ => by
        rw [Prod.norm_def, Real.coe_toNNReal _ (le_max_of_le_left hm)]
        exact max_le_max (clampV_norm_le hm _) (hΦ.bound t ht _)
      mul_max_le := by
        rw [sub_self, max_eq_left (sub_nonneg.mpr hab), NNReal.coe_mul, NNReal.coe_zero, sub_zero,
          Real.coe_toNNReal _ (le_max_of_le_left hm), Real.coe_toNNReal _ (sub_nonneg.mpr hab)] }
  obtain ⟨f, hf0, hf⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨f, hf0, hf⟩

/-- **The Dirichlet problem for a bounded Lipschitz force in the plane.** -/
theorem exists_dirichlet (hΦ : Force Φ a b M Λ) (hab : a < b) (α β : V2) :
    ∃ g v : ℝ → V2, g a = α ∧ g b = β ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt g (v t) (Icc a b) t ∧
        HasDerivWithinAt v (Φ t (g t)) (Icc a b) t := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hΦ.bound a ⟨le_rfl, hab.le⟩ 0)
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = b - a := ⟨_, rfl⟩
  have hL : 0 < L := by rw [hLd]; exact sub_pos.mpr hab
  obtain ⟨P, hPd⟩ : ∃ P : ℝ, P = (‖β - α‖ + M * L ^ 2) / L + 1 := ⟨_, rfl⟩
  have hP : 0 < P := by rw [hPd]; positivity
  have hPL : ‖β - α‖ + M * L ^ 2 ≤ P * L := by
    rw [hPd, add_mul, div_mul_cancel₀ _ hL.ne']
    linarith
  obtain ⟨m, hmd⟩ : ∃ m : ℝ, m = P + M * L := ⟨_, rfl⟩
  have hm : 0 ≤ m := by rw [hmd]; positivity
  -- a solution for every initial velocity
  have hex : ∀ p : V2, ∃ f : ℝ → V2 × V2, f a = (α, p) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt f (field Φ m t (f t)) (Icc a b) t :=
    fun p => exists_solution hΦ hab.le hm (α, p)
  choose X hX0 hX using hex
  have hXa1 : ∀ p : V2, (X p a).1 = α := fun p => by rw [hX0 p]
  have hXa2 : ∀ p : V2, (X p a).2 = p := fun p => by rw [hX0 p]
  -- the velocity stays within `M (t - a)` of `p`
  have hvel : ∀ p : V2, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => (X p s).2) (Φ t (X p t).1) (Icc a b) t := fun p t ht =>
    (ContinuousLinearMap.snd ℝ V2 V2).hasFDerivAt.comp_hasDerivWithinAt t (hX p t ht)
  have hvb : ∀ p : V2, ∀ t ∈ Icc a b, ‖(X p t).2 - p‖ ≤ M * (t - a) := by
    intro p t ht
    have h : ‖(X p t).2 - (X p a).2‖ ≤ M * (t - a) :=
      norm_image_sub_le_of_norm_deriv_le_segment' (hvel p)
        (fun s hs => hΦ.bound s ⟨hs.1, hs.2.le⟩ _) t ht
    rwa [hXa2 p] at h
  have hML : ∀ t ∈ Icc a b, M * (t - a) ≤ M * L := fun t ht => by
    rw [hLd]
    exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hM
  -- so the clamp is not reached
  have hclamp : ∀ p : V2, ‖p‖ ≤ P → ∀ t ∈ Icc a b, clampV m (X p t).2 = (X p t).2 := by
    intro p hp t ht
    apply clampV_eq_self
    have h1 := hvb p t ht
    have h2 : ‖(X p t).2‖ ≤ ‖p‖ + ‖(X p t).2 - p‖ := by
      have h := norm_add_le p ((X p t).2 - p)
      rwa [add_sub_cancel] at h
    have h3 := hML t ht
    rw [hmd]
    linarith
  have hpos : ∀ p : V2, ‖p‖ ≤ P → ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => (X p s).1) (X p t).2 (Icc a b) t := by
    intro p hp t ht
    have h : HasDerivWithinAt (fun s => (X p s).1) (field Φ m t (X p t)).1 (Icc a b) t :=
      (ContinuousLinearMap.fst ℝ V2 V2).hasFDerivAt.comp_hasDerivWithinAt t (hX p t ht)
    have e : (field Φ m t (X p t)).1 = (X p t).2 := hclamp p hp t ht
    rwa [e] at h
  -- the end point is within `M L²` of `α + p L`
  have hend : ∀ p : V2, ‖p‖ ≤ P → ∀ i, |(X p b).1 i - α i - p i * L| ≤ M * L * L := by
    intro p hp i
    have hd : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => (X p s).1 i - p i * (s - a))
        ((X p t).2 i - p i * 1) (Icc a b) t := by
      intro t ht
      have h1 := hasDerivWithinAt_pi.mp (hpos p hp t ht) i
      have h2 : HasDerivWithinAt (fun s : ℝ => p i * (s - a)) (p i * 1) (Icc a b) t :=
        ((hasDerivWithinAt_id t _).sub_const a).const_mul (p i)
      exact h1.sub h2
    have hbd : ∀ t ∈ Ico a b, ‖(X p t).2 i - p i * 1‖ ≤ M * L := by
      intro t ht
      have h1 := hvb p t ⟨ht.1, ht.2.le⟩
      have h2 : ‖((X p t).2 - p) i‖ ≤ ‖(X p t).2 - p‖ := norm_le_pi_norm _ i
      have h3 := hML t ⟨ht.1, ht.2.le⟩
      rw [mul_one]
      exact (h2.trans h1).trans h3
    have h : ‖((X p b).1 i - p i * (b - a)) - ((X p a).1 i - p i * (a - a))‖ ≤ M * L * (b - a) :=
      norm_image_sub_le_of_norm_deriv_le_segment' hd hbd b ⟨hab.le, le_rfl⟩
    rw [hXa1 p, sub_self, mul_zero, sub_zero, Real.norm_eq_abs, ← hLd] at h
    have e : (X p b).1 i - p i * L - α i = (X p b).1 i - α i - p i * L := by ring
    rwa [e] at h
  -- the end point depends continuously on `p`
  have hcont : Continuous fun p : V2 => (X p b).1 := by
    have hK : ∀ p q : V2,
        dist (X p b) (X q b) ≤ dist p q * Real.exp (((max 1 Λ : ℝ≥0) : ℝ) * (b - a)) := by
      intro p q
      have h := dist_le_of_trajectories_ODE_of_mem (v := field Φ m) (s := fun _ => univ)
        (K := max 1 Λ) (f := X p) (g := X q) (a := a) (b := b) (δ := dist p q)
        (fun t ht => (lipschitzWith_field hΦ m ⟨ht.1, ht.2.le⟩).lipschitzOnWith)
        (fun t ht => (hX p t ht).continuousWithinAt)
        (fun t ht => (hX p t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
        (fun _ _ => mem_univ _)
        (fun t ht => (hX q t ht).continuousWithinAt)
        (fun t ht => (hX q t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
        (fun _ _ => mem_univ _)
        (by rw [hX0 p, hX0 q, Prod.dist_eq, dist_self]; exact max_le dist_nonneg le_rfl)
      exact h b ⟨hab.le, le_rfl⟩
    have hlip : LipschitzWith (Real.toNNReal (Real.exp (((max 1 Λ : ℝ≥0) : ℝ) * (b - a))))
        fun p : V2 => (X p b).1 := by
      refine LipschitzWith.of_dist_le' fun p q => ?_
      calc dist (X p b).1 (X q b).1 ≤ dist (X p b) (X q b) := by
            rw [Prod.dist_eq]; exact le_max_left _ _
        _ ≤ dist p q * Real.exp (((max 1 Λ : ℝ≥0) : ℝ) * (b - a)) := hK p q
        _ = Real.exp (((max 1 Λ : ℝ≥0) : ℝ) * (b - a)) * dist p q := mul_comm _ _
    exact hlip.continuous
  -- Poincaré-Miranda on the box of velocities
  have hbox : ∀ p : V2, p ∈ Icc (fun _ : Fin 2 => -P) (fun _ => P) → ‖p‖ ≤ P := by
    intro p hp
    rw [pi_norm_le_iff_of_nonneg hP.le]
    intro j
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨hp.1 j, hp.2 j⟩
  have hdiff : ∀ i, |β i - α i| ≤ ‖β - α‖ := fun i => by
    have h := norm_le_pi_norm (β - α) i
    rwa [Real.norm_eq_abs] at h
  obtain ⟨p, hp, hzero⟩ := Brouwer.poincare_miranda_box (a := fun _ : Fin 2 => -P)
    (b := fun _ => P) (fun _ => by show -P < P; linarith) (F := fun p => (X p b).1 - β)
    ((hcont.sub continuous_const).continuousOn)
    (fun p hp i hpi => by
      have h := (abs_le.mp (hend p (hbox p hp) i)).2
      have h2 := (abs_le.mp (hdiff i)).1
      show (X p b).1 i - β i ≤ 0
      rw [hpi] at h
      have e : M * L * L = M * L ^ 2 := by ring
      rw [e] at h
      have e2 : -P * L = -(P * L) := by ring
      rw [e2] at h
      linarith)
    (fun p hp i hpi => by
      have h := (abs_le.mp (hend p (hbox p hp) i)).1
      have h2 := (abs_le.mp (hdiff i)).2
      show 0 ≤ (X p b).1 i - β i
      rw [hpi] at h
      have e : M * L * L = M * L ^ 2 := by ring
      rw [e] at h
      linarith)
  have hnp := hbox p hp
  have hb : (X p b).1 = β := sub_eq_zero.mp hzero
  exact ⟨fun t => (X p t).1, fun t => (X p t).2, hXa1 p, hb,
    fun t ht => ⟨hpos p hnp t ht, hvel p t ht⟩⟩

end CollinearScattering.DirichletShooting
