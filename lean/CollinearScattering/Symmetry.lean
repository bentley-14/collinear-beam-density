/-
Reversing symmetries of the n-body problem and the exact principle behind the rigid rotations.

* `IsSolution.reverse`: if `(q, p)` is a solution and `L` is a linear isometry, then
  `(L q(-t), -L p(-t))` is a solution.
* `Scatters.reverse`: if `a` scatters to `b` then `-L b` scatters to `-L a`.
* `IsSolution.unique`: two collision-free solutions with the same state at time 0 are equal.
* `symmetric_scattering`: a solution whose positions at time 0 are fixed by an isometric
  involution `L` and whose velocities are negated by it has outgoing velocities `-L a`.
-/
import CollinearScattering.Force

open Filter Topology Set
open scoped NNReal

namespace CollinearScattering

variable {n : ℕ} {G : ℝ} {m : Fin n → ℝ} {q p q' p' : ℝ → Fin n → Pt}

theorem accel_map (L : Pt →L[ℝ] Pt) (hL : ∀ x, ‖L x‖ = ‖x‖) (x : Fin n → Pt) (i : Fin n) :
    accel G m (fun j => L (x j)) i = L (accel G m x i) := by
  unfold accel
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp
  · rw [map_smul, ← map_sub, hL]

/-- Time reversal combined with a linear isometry maps solutions to solutions. -/
theorem IsSolution.reverse (hsol : IsSolution G m q p) (L : Pt →L[ℝ] Pt)
    (hL : ∀ x, ‖L x‖ = ‖x‖) :
    IsSolution G m (fun t i => L (q (-t) i)) (fun t i => -L (p (-t) i)) := by
  refine ⟨fun t i j hij h => ?_, fun t i => ?_, fun t i => ?_⟩
  · have h0 : L (q (-t) i - q (-t) j) = 0 := by rw [map_sub, h, sub_self]
    have h1 : ‖q (-t) i - q (-t) j‖ = 0 := by rw [← hL, h0, norm_zero]
    exact hsol.collisionFree (-t) i j hij (sub_eq_zero.mp (norm_eq_zero.mp h1))
  · have h1 := HasDerivAt.scomp t (hsol.velocity (-t) i) (hasDerivAt_neg t)
    have h2 := L.hasFDerivAt.comp_hasDerivAt t h1
    simpa [Function.comp_def] using h2
  · have h1 := HasDerivAt.scomp t (hsol.newton (-t) i) (hasDerivAt_neg t)
    have h2 := (L.hasFDerivAt.comp_hasDerivAt t h1).neg
    rw [accel_map L hL]
    convert h2 using 1
    all_goals try rfl
    simp

/-- The scattering relation is invariant under reversal: if `a` scatters to `b`, then `-L b`
scatters to `-L a`. -/
theorem Scatters.reverse {a b : Fin n → Pt} (h : Scatters G m a b) (L : Pt →L[ℝ] Pt)
    (hL : ∀ x, ‖L x‖ = ‖x‖) :
    Scatters G m (fun i => -L (b i)) (fun i => -L (a i)) := by
  obtain ⟨q, p, hsol, hpast, hfut⟩ := h
  refine ⟨_, _, hsol.reverse L hL, fun i => ?_, fun i => ?_⟩
  · exact ((L.continuous.tendsto _).comp ((hfut i).comp tendsto_neg_atBot_atTop)).neg
  · exact ((L.continuous.tendsto _).comp ((hpast i).comp tendsto_neg_atTop_atBot)).neg

/-- A positive function on a finite type, restricted to a predicate, has a positive lower
bound. -/
theorem exists_pos_le_of_finite {ι : Type*} [Fintype ι] (P : ι → Prop) (f : ι → ℝ)
    (h : ∀ k, P k → 0 < f k) : ∃ r : ℝ, 0 < r ∧ ∀ k, P k → r ≤ f k := by
  classical
  rcases isEmpty_or_nonempty ι with he | hne
  · exact ⟨1, one_pos, fun k => (he.false k).elim⟩
  · obtain ⟨k0, -, hk0⟩ := Finset.exists_min_image Finset.univ
      (fun k => if P k then f k else 1) Finset.univ_nonempty
    refine ⟨if P k0 then f k0 else 1, ?_, fun k hk => ?_⟩
    · split_ifs with h0
      · exact h k0 h0
      · exact one_pos
    · have := hk0 k (Finset.mem_univ k)
      simpa [hk] using this

/-- The vector field of the n-body problem on phase space. -/
noncomputable def field (G : ℝ) (m : Fin n → ℝ) (x : (Fin n → Pt) × (Fin n → Pt)) :
    (Fin n → Pt) × (Fin n → Pt) :=
  (x.2, accel G m x.1)

/-- Configurations with all separations at least `r`. -/
def sepSet (n : ℕ) (r : ℝ) : Set ((Fin n → Pt) × (Fin n → Pt)) :=
  {x | ∀ i j, i ≠ j → r ≤ ‖x.1 j - x.1 i‖}

theorem field_lipschitzOn (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) {r : ℝ} (hr : 0 < r) :
    ∃ K : ℝ≥0, LipschitzOnWith K (field G m) (sepSet n r) := by
  have hC : 0 ≤ G * (∑ j, m j) * (8 / r ^ 3) := by
    have : 0 ≤ ∑ j, m j := Finset.sum_nonneg fun j _ => hm j
    positivity
  refine ⟨⟨1 + G * (∑ j, m j) * (8 / r ^ 3), by linarith⟩, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hxy := norm_nonneg (x - y)
  have h1 : ‖x.1 - y.1‖ ≤ ‖x - y‖ := norm_fst_le (x - y)
  have h2 : ‖x.2 - y.2‖ ≤ ‖x - y‖ := norm_snd_le (x - y)
  show ‖field G m x - field G m y‖ ≤ (1 + G * (∑ j, m j) * (8 / r ^ 3)) * ‖x - y‖
  have hfield : field G m x - field G m y = (x.2 - y.2, accel G m x.1 - accel G m y.1) := rfl
  rw [hfield, Prod.norm_def]
  refine max_le ?_ ?_
  · show ‖x.2 - y.2‖ ≤ _
    nlinarith
  · show ‖accel G m x.1 - accel G m y.1‖ ≤ _
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have h := norm_accel_sub_le (G := G) (m := m) (q := x.1) (q' := y.1) (i := i) hG hm hr
      (fun j hj => hx i j hj.symm) (fun j hj => hy i j hj.symm)
    have h3 : G * (∑ j, m j) * (8 * ‖x.1 - y.1‖ / r ^ 3)
        = G * (∑ j, m j) * (8 / r ^ 3) * ‖x.1 - y.1‖ := by ring
    rw [h3] at h
    calc ‖(accel G m x.1 - accel G m y.1) i‖ ≤ G * (∑ j, m j) * (8 / r ^ 3) * ‖x.1 - y.1‖ := h
      _ ≤ G * (∑ j, m j) * (8 / r ^ 3) * ‖x - y‖ := mul_le_mul_of_nonneg_left h1 hC
      _ ≤ (1 + G * (∑ j, m j) * (8 / r ^ 3)) * ‖x - y‖ := by nlinarith

theorem IsSolution.hasDerivAt_state (hsol : IsSolution G m q p) (t : ℝ) :
    HasDerivAt (fun s => (q s, p s)) (field G m (q t, p t)) t :=
  (hasDerivAt_pi.2 (hsol.velocity t)).prodMk (hasDerivAt_pi.2 (hsol.newton t))

theorem IsSolution.eventually_mem_sepSet (hsol : IsSolution G m q p) (t₀ : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ t in 𝓝 t₀, (q t, p t) ∈ sepSet n r := by
  obtain ⟨r, hr, hle⟩ := exists_pos_le_of_finite (fun k : Fin n × Fin n => k.1 ≠ k.2)
    (fun k => ‖q t₀ k.2 - q t₀ k.1‖)
    (fun k hk => norm_pos_iff.mpr (sub_ne_zero.mpr (hsol.collisionFree t₀ k.1 k.2 hk).symm))
  refine ⟨r / 2, by positivity, ?_⟩
  have hcont : ∀ i, ContinuousAt (fun s => q s i) t₀ := fun i => (hsol.velocity t₀ i).continuousAt
  unfold sepSet
  simp only [mem_ofPred_eq]
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun t h => (h hij).elim
  · have hc : ContinuousAt (fun s => ‖q s j - q s i‖) t₀ := ((hcont j).sub (hcont i)).norm
    have hlt : r / 2 < ‖q t₀ j - q t₀ i‖ := by
      have := hle (i, j) hij
      simp only at this
      linarith
    exact (hc.eventually (lt_mem_nhds hlt)).mono fun t ht _ => ht.le

/-- Uniqueness: two collision-free solutions with the same state at time 0 coincide. -/
theorem IsSolution.unique (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    (h1 : IsSolution G m q p) (h2 : IsSolution G m q' p')
    (hq : q 0 = q' 0) (hp : p 0 = p' 0) (t : ℝ) : q t = q' t ∧ p t = p' t := by
  set f : ℝ → (Fin n → Pt) × (Fin n → Pt) := fun s => (q s, p s) with hf
  set g : ℝ → (Fin n → Pt) × (Fin n → Pt) := fun s => (q' s, p' s) with hg
  have hfc : Continuous f :=
    continuous_iff_continuousAt.2 fun s => (h1.hasDerivAt_state s).continuousAt
  have hgc : Continuous g :=
    continuous_iff_continuousAt.2 fun s => (h2.hasDerivAt_state s).continuousAt
  have hclosed : IsClosed {s | f s = g s} := isClosed_eq hfc hgc
  have hopen : IsOpen {s | f s = g s} := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    obtain ⟨r1, hr1, he1⟩ := h1.eventually_mem_sepSet t₀
    obtain ⟨r2, hr2, he2⟩ := h2.eventually_mem_sepSet t₀
    have hr : 0 < min r1 r2 := lt_min hr1 hr2
    obtain ⟨K, hK⟩ := field_lipschitzOn (n := n) (G := G) (m := m) hG hm hr
    have hsub1 : sepSet n r1 ⊆ sepSet n (min r1 r2) :=
      fun x hx i j hij => (min_le_left _ _).trans (hx i j hij)
    have hsub2 : sepSet n r2 ⊆ sepSet n (min r1 r2) :=
      fun x hx i j hij => (min_le_right _ _).trans (hx i j hij)
    exact ODE_solution_unique_of_eventually (v := fun _ => field G m)
      (s := fun _ => sepSet n (min r1 r2)) (K := K) (Eventually.of_forall fun _ => hK)
      (he1.mono fun s hs => ⟨h1.hasDerivAt_state s, hsub1 hs⟩)
      (he2.mono fun s hs => ⟨h2.hasDerivAt_state s, hsub2 hs⟩) ht₀
  have h0 : (0 : ℝ) ∈ {s | f s = g s} := by
    show (q 0, p 0) = (q' 0, p' 0)
    rw [hq, hp]
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩
  have ht : f t = g t := by
    have : t ∈ {s | f s = g s} := huniv ▸ mem_univ t
    exact this
  exact ⟨congrArg Prod.fst ht, congrArg Prod.snd ht⟩

/-- A solution whose state at time 0 is symmetric under the reversing isometry `L` is
symmetric for all time. -/
theorem IsSolution.symmetric (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hsol : IsSolution G m q p)
    (L : Pt →L[ℝ] Pt) (hL : ∀ x, ‖L x‖ = ‖x‖)
    (hq0 : ∀ i, L (q 0 i) = q 0 i) (hp0 : ∀ i, L (p 0 i) = -p 0 i) (t : ℝ) (i : Fin n) :
    L (q (-t) i) = q t i ∧ -L (p (-t) i) = p t i := by
  have h := IsSolution.unique hG hm (hsol.reverse L hL) hsol
    (by funext i; simp [hq0]) (by funext i; simp [hp0]) t
  exact ⟨congrFun h.1 i, congrFun h.2 i⟩

/-- **Exact principle.** If at time 0 every position is fixed by the isometry `L` and every
velocity is negated by it, then the outgoing velocities are `-L` of the incoming ones.
For `L` the reflection in a line this says: a symmetric orbit scatters a beam to its mirror
image, whatever its size. -/
theorem symmetric_scattering (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hsol : IsSolution G m q p)
    (L : Pt →L[ℝ] Pt) (hL : ∀ x, ‖L x‖ = ‖x‖)
    (hq0 : ∀ i, L (q 0 i) = q 0 i) (hp0 : ∀ i, L (p 0 i) = -p 0 i)
    {a b : Fin n → Pt} (hpast : ∀ i, Tendsto (fun t => p t i) atBot (𝓝 (a i)))
    (hfut : ∀ i, Tendsto (fun t => p t i) atTop (𝓝 (b i))) (i : Fin n) :
    b i = -L (a i) := by
  have h1 : Tendsto (fun t => -L (p (-t) i)) atTop (𝓝 (-L (a i))) :=
    ((L.continuous.tendsto _).comp ((hpast i).comp tendsto_neg_atTop_atBot)).neg
  have h2 : (fun t => -L (p (-t) i)) = fun t => p t i := by
    funext t
    exact (hsol.symmetric hG hm L hL hq0 hp0 t i).2
  rw [h2] at h1
  exact tendsto_nhds_unique (hfut i) h1

end CollinearScattering
