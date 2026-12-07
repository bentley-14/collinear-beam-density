/-
Checks on the definitions of `Statement.lean` and on the target
`CollinearDensityEqualMasses` of `DensityTarget.lean`.

Each theorem is short and states one property of the definitions:

* non-vacuity: the beam lies in its own energy sphere, the hypotheses on the beam are
  satisfiable, and the scattering image of a collinear beam contains a nonempty relatively open
  subset of the energy sphere (Theorem A, `collinearOpenImage`);
* definition checks: `accel` is the inverse-square attraction (a general two-body formula and a
  numerical instance), it is translation invariant and equivariant under linear isometries,
  momentum is conserved along `IsSolution`, gravity switched off gives straight-line motion and
  no scattering, the energy sphere and the scattering relation are invariant under linear
  isometries (rotations and reflections), and the closure in the conclusion is the closure in
  the product topology on outgoing velocities;
* negative checks: a configuration with a collision is not a solution, a stationary pair of
  bodies is not a solution, a beam with two equal velocities is not `Collinear`, a velocity
  vector with two equal entries is not in the energy sphere, and a velocity vector with nonzero
  total momentum is not in the closure of the scattering image (so the density conclusion is not
  the trivial statement that the closure is everything).
-/
import CollinearScattering.OpenImage
import CollinearScattering.Conservation
import CollinearScattering.Symmetry
import CollinearScattering.InputReductions
import CollinearScattering.NearCollisionDensity
import CollinearScattering.DensityTarget

open Filter Topology Set

namespace CollinearScattering

namespace StatementChecks

variable {n : ℕ}

/-! ### Non-vacuity -/

/-- A centred collinear beam lies in its own energy sphere, so the sphere in the conclusion of
`CollinearDensityEqualMasses` is nonempty. -/
theorem beam_mem_energySphere (m : Fin n → ℝ) (a : Fin n → Pt) (h0 : ∑ i, m i • a i = 0)
    (hc : Collinear a) : a ∈ EnergySphere m a := by
  obtain ⟨e, v, he, hv, ha⟩ := hc
  refine ⟨h0, rfl, fun i j hij h => hij (hv ?_)⟩
  rw [ha i, ha j] at h
  exact smul_left_injective ℝ he h

/-- The unit vector `(1, 0)` of the plane. -/
noncomputable abbrev e₁ : Pt := EuclideanSpace.single 0 1

/-- The explicit beam with velocities `-e₁, 0, e₁`. -/
noncomputable def beam3 : Fin 3 → Pt := fun i => (![-1, 0, 1] : Fin 3 → ℝ) i • e₁

/-- The hypotheses the main theorem puts on the beam are satisfiable: `beam3` is centred for
any common mass `μ` and is collinear with pairwise distinct velocities. -/
theorem beam3_hyps (μ : ℝ) :
    ∑ i, (fun _ : Fin 3 => μ) i • beam3 i = 0 ∧ Collinear beam3 := by
  refine ⟨?_, e₁, ![-1, 0, 1], ?_, ?_, fun i => rfl⟩
  · simp [beam3, Fin.sum_univ_three]
  · intro h
    have := congrArg (fun x : Pt => x 0) h
    simp at this
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> norm_num at h

/-- **Theorem A, restated.** For `n ≥ 3` positive masses and a centred collinear beam, the
scattering image contains a nonempty relatively open subset of the energy sphere. -/
theorem image_contains_open (hn : 3 ≤ n) {G : ℝ} {m : Fin n → ℝ} {a : Fin n → Pt}
    (hG : 0 < G) (hm : ∀ i, 0 < m i) (h0 : ∑ i, m i • a i = 0) (hc : Collinear a) :
    ∃ U : Set (Fin n → Pt), IsOpen U ∧ (U ∩ EnergySphere m a).Nonempty ∧
      U ∩ EnergySphere m a ⊆ {b | Scatters G m a b} :=
  collinearOpenImage n hn G m a hG hm h0 hc

/-- The scattering image of a centred collinear beam is nonempty, and meets the energy sphere. -/
theorem image_nonempty (hn : 3 ≤ n) {G : ℝ} {m : Fin n → ℝ} {a : Fin n → Pt}
    (hG : 0 < G) (hm : ∀ i, 0 < m i) (h0 : ∑ i, m i • a i = 0) (hc : Collinear a) :
    ∃ b ∈ EnergySphere m a, Scatters G m a b := by
  obtain ⟨U, -, ⟨b, hb⟩, hsub⟩ := image_contains_open hn hG hm h0 hc
  exact ⟨b, hb.2, hsub hb⟩

/-- A fully explicit instance: with `G = 1` and three unit masses, the beam `-e₁, 0, e₁`
scatters to some outgoing velocity vector in its energy sphere. -/
theorem beam3_scatters :
    ∃ b ∈ EnergySphere (fun _ => 1) beam3, Scatters 1 (fun _ : Fin 3 => 1) beam3 b :=
  image_nonempty le_rfl one_pos (fun _ => one_pos) (beam3_hyps 1).1 (beam3_hyps 1).2

/-! ### The force -/

/-- For two bodies, `accel` is `G m₁ / r³` times the separation vector, i.e. Newton's law. -/
theorem accel_two (G : ℝ) (m : Fin 2 → ℝ) (q : Fin 2 → Pt) :
    accel G m q 0 = (G * m 1 / ‖q 1 - q 0‖ ^ 3) • (q 1 - q 0) := by
  simp [accel, Fin.sum_univ_two, smul_smul, mul_div_assoc]

/-- For two distinct bodies the magnitude of the acceleration is `G m₁ / r²` (inverse square). -/
theorem norm_accel_two {G : ℝ} {m : Fin 2 → ℝ} {q : Fin 2 → Pt} (hG : 0 ≤ G) (hm : 0 ≤ m 1)
    (hq : q 0 ≠ q 1) : ‖accel G m q 0‖ = G * m 1 / ‖q 1 - q 0‖ ^ 2 := by
  have hr : 0 < ‖q 1 - q 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq.symm)
  rw [accel_two, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp

/-- The force is attractive: body `0` is accelerated towards body `1`. -/
theorem accel_two_attractive {G : ℝ} {m : Fin 2 → ℝ} {q : Fin 2 → Pt} (hG : 0 < G)
    (hm : 0 < m 1) (hq : q 0 ≠ q 1) : 0 < (inner ℝ (accel G m q 0) (q 1 - q 0) : ℝ) := by
  have hr : 0 < ‖q 1 - q 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq.symm)
  rw [accel_two, real_inner_smul_left, real_inner_self_eq_norm_sq]
  positivity

/-- A numerical instance: with `G = 1`, unit masses, body `0` at the origin and body `1` at
`2 e₁`, the acceleration of body `0` is `(1/4) e₁`, i.e. `1 / 2²` towards body `1`. -/
theorem accel_numeric :
    accel 1 (fun _ => 1) ![(0 : Pt), (2 : ℝ) • e₁] 0 = (1 / 4 : ℝ) • e₁ := by
  rw [accel_two]
  have h2 : ‖(2 : ℝ) • e₁‖ = 2 := by
    rw [norm_smul, EuclideanSpace.norm_single]; norm_num
  simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero, sub_zero, h2,
    smul_smul]
  norm_num

/-- The force is translation invariant: shifting every body by `c` does not change it. -/
theorem accel_translate (G : ℝ) (m : Fin n → ℝ) (q : Fin n → Pt) (c : Pt) (i : Fin n) :
    accel G m (fun j => q j + c) i = accel G m q i := by
  simp only [accel, add_sub_add_right_eq_sub]

/-- The force is equivariant under every linear isometry of the plane (rotations and
reflections); this is the project lemma `accel_map`. -/
theorem accel_isometry (G : ℝ) (m : Fin n → ℝ) (L : Pt →L[ℝ] Pt) (hL : ∀ x, ‖L x‖ = ‖x‖)
    (q : Fin n → Pt) (i : Fin n) :
    accel G m (fun j => L (q j)) i = L (accel G m q i) :=
  accel_map L hL q i

/-! ### Solutions -/

/-- Total momentum is constant along every solution (proved here directly from the
pairwise cancellation `sum_inner_accel_eq_zero`). -/
theorem momentum_const {G : ℝ} {m : Fin n → ℝ} {q p : ℝ → Fin n → Pt}
    (hsol : IsSolution G m q p) (t : ℝ) : ∑ i, m i • p t i = ∑ i, m i • p 0 i := by
  have hacc : ∀ x : Fin n → Pt, ∑ i, m i • accel G m x i = 0 := fun x =>
    ext_inner_left ℝ fun c => by
      rw [inner_sum, inner_zero_right]
      simp only [inner_smul_right]
      exact sum_inner_accel_eq_zero c x
  have hd : ∀ s, HasDerivAt (fun s => ∑ i, m i • p s i) 0 s := by
    intro s
    have h := HasDerivAt.fun_sum (u := Finset.univ) (A := fun i s => m i • p s i)
      (A' := fun i => m i • accel G m (q s) i) fun i _ => (hsol.newton s i).const_smul (m i)
    rw [hacc] at h
    exact h
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- Scattering conserves momentum: outgoing and incoming velocities have the same mass-weighted
sum (project lemma `momentum_conserved`). -/
theorem scatters_momentum {G : ℝ} {m : Fin n → ℝ} {a b : Fin n → Pt} (h : Scatters G m a b) :
    ∑ i, m i • b i = ∑ i, m i • a i := by
  obtain ⟨q, p, hsol, hpast, hfut⟩ := h
  exact momentum_conserved hsol hpast hfut

/-- With gravity switched off every velocity is constant (straight-line motion). -/
theorem velocity_const_of_G_zero {m : Fin n → ℝ} {q p : ℝ → Fin n → Pt}
    (hsol : IsSolution 0 m q p) (t : ℝ) (i : Fin n) : p t i = p 0 i := by
  have hd : ∀ s, HasDerivAt (fun s => p s i) 0 s := fun s => by
    have h := hsol.newton s i
    simpa [accel] using h
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- `Scatters` determines the limits: with gravity switched off, `a` scatters only to
`a` itself (the past and future limits of the same constant velocities). -/
theorem scatters_G_zero {m : Fin n → ℝ} {a b : Fin n → Pt} (h : Scatters 0 m a b) : b = a := by
  obtain ⟨q, p, hsol, hpast, hfut⟩ := h
  funext i
  have hc : (fun t => p t i) = fun _ => p 0 i := funext fun t => velocity_const_of_G_zero hsol t i
  have h1 := hpast i
  have h2 := hfut i
  rw [hc] at h1 h2
  exact (tendsto_const_nhds_iff.mp h2).symm.trans (tendsto_const_nhds_iff.mp h1)

/-- Collision states are excluded: along a solution distinct bodies never coincide. -/
theorem isSolution_no_collision {G : ℝ} {m : Fin n → ℝ} {q p : ℝ → Fin n → Pt}
    (hsol : IsSolution G m q p) (t : ℝ) {i j : Fin n} (hij : i ≠ j) : q t i ≠ q t j :=
  hsol.collisionFree t i j hij

/-- Negative check: a motion with a collision at some time is not a solution. -/
theorem not_isSolution_of_collision {G : ℝ} {m : Fin n → ℝ} {q p : ℝ → Fin n → Pt} {t : ℝ}
    {i j : Fin n} (hij : i ≠ j) (h : q t i = q t j) : ¬ IsSolution G m q p :=
  fun hsol => hsol.collisionFree t i j hij h

/-- Negative check: two separated bodies at rest do not stay at rest (`newton` has content, and
`accel` is not identically zero). -/
theorem not_isSolution_rest {G : ℝ} {m : Fin 2 → ℝ} {x : Fin 2 → Pt} (hG : 0 < G)
    (hm : 0 < m 1) (hx : x 0 ≠ x 1) : ¬ IsSolution G m (fun _ => x) (fun _ => 0) := by
  intro hsol
  have h0 : accel G m x 0 = 0 := (hsol.newton 0 0).unique (hasDerivAt_const 0 (0 : Pt))
  have h1 := accel_two_attractive (q := x) hG hm hx
  rw [h0, inner_zero_left] at h1
  exact lt_irrefl _ h1

/-! ### Symmetries used by the proof -/

/-- The energy sphere is invariant under every linear isometry of the plane, rotations and
reflections alike (project lemma `energySphere_map`). -/
theorem energySphere_isometry {m : Fin 3 → ℝ} {a b : Fin 3 → Pt} (σ : Pt →ₗᵢ[ℝ] Pt)
    (hb : b ∈ EnergySphere m a) : (fun i => σ (b i)) ∈ EnergySphere m a :=
  energySphere_map σ hb

/-- The scattering relation is invariant under every linear isometry of the plane (project
lemma `Scatters.map`). -/
theorem scatters_isometry {G : ℝ} {m : Fin n → ℝ} {a b : Fin n → Pt} (h : Scatters G m a b)
    (L : Pt →L[ℝ] Pt) (hL : ∀ x, ‖L x‖ = ‖x‖) :
    Scatters G m (fun i => L (a i)) (fun i => L (b i)) :=
  h.map L hL

/-! ### The closure and the conclusion -/

/-- The closure in the conclusion is the closure in the space of outgoing velocity vectors with
the product topology: `b` is in it iff for every `ε > 0` some reachable `c` has every velocity
`c i` within `ε` of `b i`. -/
theorem mem_closure_image_iff {G : ℝ} {m : Fin n → ℝ} {a b : Fin n → Pt} :
    b ∈ closure {b | Scatters G m a b} ↔
      ∀ ε > 0, ∃ c, Scatters G m a c ∧ ∀ i, dist (c i) (b i) < ε := by
  rw [Metric.mem_closure_iff]
  refine forall₂_congr fun ε hε => exists_congr fun c => and_congr_right fun _ => ?_
  rw [dist_comm, dist_pi_lt_iff hε]

/-- The closure of the scattering image lies in the closed set of velocity vectors with the
incoming momentum. -/
theorem closure_image_subset_momentum {G : ℝ} {m : Fin n → ℝ} {a : Fin n → Pt} :
    closure {b | Scatters G m a b} ⊆ {b | ∑ i, m i • b i = ∑ i, m i • a i} :=
  closure_minimal (fun _ hb => scatters_momentum hb)
    (isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).const_smul (m i))
      continuous_const)

/-- Negative check on the conclusion: a velocity vector whose momentum differs from that of the
beam (so it is not in the energy sphere of a centred beam) is not in the closure of the
scattering image. -/
theorem not_mem_closure_of_momentum {G : ℝ} {m : Fin n → ℝ} {a b : Fin n → Pt}
    (hb : ∑ i, m i • b i ≠ ∑ i, m i • a i) : b ∉ closure {b | Scatters G m a b} :=
  fun h => hb (closure_image_subset_momentum h)

/-- The density conclusion has content: for three equal positive masses and a centred beam, the
velocity vector `(c, c, c)` with `c ≠ 0` is outside the closure of the scattering image, so this
closure is not the whole space. -/
theorem const_not_mem_closure {G μ : ℝ} (hμ : 0 < μ) {a : Fin 3 → Pt}
    (h0 : ∑ i, (fun _ : Fin 3 => μ) i • a i = 0) {c : Pt} (hc : c ≠ 0) :
    (fun _ => c) ∉ closure {b | Scatters G (fun _ : Fin 3 => μ) a b} := by
  apply not_mem_closure_of_momentum
  rw [h0, Fin.sum_univ_three, ← add_smul, ← add_smul]
  exact smul_ne_zero (by linarith) hc

/-! ### Distinctness -/

/-- Negative check: a beam with two equal incoming velocities is not `Collinear`, so it is not
covered by the theorem. -/
theorem not_collinear_of_eq {a : Fin n → Pt} {i j : Fin n} (hij : i ≠ j) (h : a i = a j) :
    ¬ Collinear a := by
  rintro ⟨e, v, he, hv, ha⟩
  rw [ha i, ha j] at h
  exact hij (hv (smul_left_injective ℝ he h))

/-- The beam at rest (all velocities zero) is not covered. -/
theorem not_collinear_zero : ¬ Collinear (fun _ : Fin 3 => (0 : Pt)) :=
  not_collinear_of_eq (i := 0) (j := 1) (by decide) rfl

/-- Negative check: a velocity vector with two equal entries is not in the energy sphere. -/
theorem not_mem_energySphere_of_eq {m : Fin n → ℝ} {a b : Fin n → Pt} {i j : Fin n}
    (hij : i ≠ j) (h : b i = b j) : b ∉ EnergySphere m a :=
  fun hb => hb.2.2 i j hij h

end StatementChecks

end CollinearScattering
