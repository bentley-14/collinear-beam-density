import CollinearScattering.Orderings

/-!
# Gluing certified pieces without a shared parameter, and the angle modulo full turns

`RotationContinuityChain.lean` assumes one system, one parameter line and one continuous real-valued angle.
In the verifier this is not the case: from one parameter interval to the
next it may change the family parameter and the redundant equation it drops, and in each interval
it encloses the rotation on a branch of the argument chosen near stored reference values. This
file states and proves what the verifier's checks give.

* `const_of_int_mul`: a continuous function on a preconnected set with values in `ℤ p` is
  constant.
* `chain_values_mod`: let `P 0, …, P K` be preconnected sets of orbits (the pieces: one for each
  parameter interval), consecutive ones with a common point (the joined orbit). On each piece a
  continuous function `e k` is given (the enclosed angle) that differs from the rotation `Δ` by an
  integer multiple of `2π` at every point and lies in `[lo k, hi k]`; at every joint the union of
  the two enclosures is shorter than `2π` (the branch check of `verify_chain.py`). Then one
  integer `N` serves the whole chain, and `Δ + 2πN` takes every value between `hi 0` and `lo K`
  (or between `hi K` and `lo 0`).
* `RotationCoverageMod`: input IV (`RotationCoverage` of `DensityStatement.lean`) modulo full
  turns, the form that several chains with unknown integers `N` deliver; `rotationCoverageMod_of_intervals` derives it from finitely many such
  chains and the coverage test of `circle_cover.py`; `density_equal_masses_of_inputs_mod` is the
  conditional density theorem with this input.
-/

namespace CollinearScattering

open Filter Topology Set

/-- A continuous function on a preconnected set whose values are integer multiples of `p > 0`
is constant. -/
lemma const_of_int_mul {E : Type*} [TopologicalSpace E] {S : Set E} (hS : IsPreconnected S)
    {f : E → ℝ} (hf : ContinuousOn f S) {p : ℝ} (hp : 0 < p)
    (hint : ∀ x ∈ S, ∃ n : ℤ, f x = n * p) : ∀ x ∈ S, ∀ y ∈ S, f x = f y := by
  have key : ∀ x ∈ S, ∀ y ∈ S, ¬ f x < f y := by
    intro x hx y hy hlt
    obtain ⟨n, hn⟩ := hint x hx
    obtain ⟨m, hm⟩ := hint y hy
    have hnm : n < m := by
      have h1 : (n : ℝ) * p < m * p := by rw [← hn, ← hm]; exact hlt
      exact_mod_cast lt_of_mul_lt_mul_right h1 hp.le
    have hnm1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
    have hmem : (n : ℝ) * p + p / 2 ∈ Icc (f x) (f y) := by
      rw [hn, hm]
      constructor
      · linarith
      · nlinarith
    obtain ⟨z, hz, hzv⟩ := hS.intermediate_value hx hy hf hmem
    obtain ⟨k, hk⟩ := hint z hz
    have h2 : (k : ℝ) * p = n * p + p / 2 := by rw [← hk, hzv]
    have h3 : (2 * k : ℝ) = 2 * n + 1 := by
      have h4 : (2 * (k : ℝ) - (2 * n + 1)) * p = 0 := by linarith
      rcases mul_eq_zero.mp h4 with h5 | h5
      · linarith
      · exact absurd h5 hp.ne'
    have h6 : (2 * k : ℤ) = 2 * n + 1 := by exact_mod_cast h3
    omega
  intro x hx y hy
  rcases lt_trichotomy (f x) (f y) with h | h | h
  · exact absurd h (key x hx y hy)
  · exact h
  · exact absurd h (key y hy x hx)

/-- A finite chain of preconnected sets, consecutive ones meeting, has preconnected union. -/
lemma isPreconnected_chain_union {E : Type*} [TopologicalSpace E] (P : ℕ → Set E) :
    ∀ K : ℕ, (∀ k ≤ K, IsPreconnected (P k)) → (∀ k < K, (P k ∩ P (k + 1)).Nonempty) →
      IsPreconnected (⋃ k ∈ Iic K, P k) := by
  intro K
  induction K with
  | zero =>
    intro hP _
    have e : (⋃ k ∈ Iic 0, P k) = P 0 := by
      ext x
      simp
    rw [e]
    exact hP 0 le_rfl
  | succ K ih =>
    intro hP hjoin
    have e : (⋃ k ∈ Iic (K + 1), P k) = (⋃ k ∈ Iic K, P k) ∪ P (K + 1) := by
      ext x
      simp only [mem_iUnion, mem_Iic, mem_union, exists_prop]
      constructor
      · rintro ⟨k, hk, hx⟩
        rcases Nat.lt_or_ge k (K + 1) with h | h
        · exact Or.inl ⟨k, Nat.lt_succ_iff.mp h, hx⟩
        · have : k = K + 1 := le_antisymm hk h
          exact Or.inr (this ▸ hx)
      · rintro (⟨k, hk, hx⟩ | hx)
        · exact ⟨k, Nat.le_succ_of_le hk, hx⟩
        · exact ⟨K + 1, le_rfl, hx⟩
    rw [e]
    have h1 := ih (fun k hk => hP k (Nat.le_succ_of_le hk))
      (fun k hk => hjoin k (Nat.lt_succ_of_lt hk))
    obtain ⟨x, hx1, hx2⟩ := hjoin K (Nat.lt_succ_self K)
    refine IsPreconnected.union' ⟨x, ?_, hx2⟩ h1 (hP (K + 1) le_rfl)
    exact mem_iUnion₂.mpr ⟨K, mem_Iic.mpr le_rfl, hx1⟩

/-- **Gluing a chain of certified pieces.** See the header of the file. -/
theorem chain_values_mod {E : Type*} [TopologicalSpace E] (K : ℕ) (P : ℕ → Set E)
    (hP : ∀ k ≤ K, IsPreconnected (P k)) (hne : ∀ k ≤ K, (P k).Nonempty)
    (hjoin : ∀ k < K, (P k ∩ P (k + 1)).Nonempty)
    (Δ : E → ℝ) (hΔ : ContinuousOn Δ (⋃ k ∈ Iic K, P k))
    (e : ℕ → E → ℝ) (he : ∀ k ≤ K, ContinuousOn (e k) (P k))
    (hmod : ∀ k ≤ K, ∀ x ∈ P k, ∃ n : ℤ, e k x = Δ x + n * (2 * Real.pi))
    (lo hi : ℕ → ℝ) (henc : ∀ k ≤ K, ∀ x ∈ P k, e k x ∈ Icc (lo k) (hi k))
    (hwin : ∀ k < K, max (hi k) (hi (k + 1)) - min (lo k) (lo (k + 1)) < 2 * Real.pi) :
    ∃ N : ℤ, (∀ k ≤ K, ∀ x ∈ P k, e k x = Δ x + N * (2 * Real.pi)) ∧
      Icc (hi 0) (lo K) ⊆ (fun x => Δ x + N * (2 * Real.pi)) '' (⋃ k ∈ Iic K, P k) ∧
      Icc (hi K) (lo 0) ⊆ (fun x => Δ x + N * (2 * Real.pi)) '' (⋃ k ∈ Iic K, P k) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hsub : ∀ k ≤ K, P k ⊆ ⋃ k ∈ Iic K, P k := fun k hk x hx =>
    mem_iUnion₂.mpr ⟨k, mem_Iic.mpr hk, hx⟩
  -- one integer on each piece
  have hpiece : ∀ k ≤ K, ∃ n : ℤ, ∀ x ∈ P k, e k x = Δ x + n * (2 * Real.pi) := by
    intro k hk
    obtain ⟨x₀, hx₀⟩ := hne k hk
    obtain ⟨n, hn⟩ := hmod k hk x₀ hx₀
    refine ⟨n, fun x hx => ?_⟩
    have hcont : ContinuousOn (fun x => e k x - Δ x) (P k) :=
      (he k hk).sub (hΔ.mono (hsub k hk))
    have hint : ∀ x ∈ P k, ∃ m : ℤ, (fun x => e k x - Δ x) x = m * (2 * Real.pi) := by
      intro x hx
      obtain ⟨m, hm⟩ := hmod k hk x hx
      exact ⟨m, by simp only; linarith⟩
    have h := const_of_int_mul (hP k hk) hcont hpi hint x hx x₀ hx₀
    linarith
  choose! n hn using hpiece
  -- the integers of consecutive pieces agree
  have hstep : ∀ k < K, n k = n (k + 1) := by
    intro k hk
    obtain ⟨x, hx1, hx2⟩ := hjoin k hk
    have h1 := hn k hk.le x hx1
    have h2 := hn (k + 1) hk x hx2
    have h3 := henc k hk.le x hx1
    have h4 := henc (k + 1) hk x hx2
    have h5 := hwin k hk
    have hd : |((n k : ℝ) - n (k + 1)) * (2 * Real.pi)| < 2 * Real.pi := by
      have e1 : ((n k : ℝ) - n (k + 1)) * (2 * Real.pi) = e k x - e (k + 1) x := by
        rw [h1, h2]; ring
      rw [e1, abs_lt]
      have m1 := le_max_left (hi k) (hi (k + 1))
      have m2 := le_max_right (hi k) (hi (k + 1))
      have m3 := min_le_left (lo k) (lo (k + 1))
      have m4 := min_le_right (lo k) (lo (k + 1))
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    have hd2 : |((n k : ℝ) - n (k + 1))| < 1 := by
      rw [abs_mul, abs_of_pos hpi] at hd
      by_contra hge
      push_neg at hge
      nlinarith
    have hd3 : |n k - n (k + 1)| < 1 := by exact_mod_cast hd2
    have hd4 : n k - n (k + 1) = 0 := Int.abs_lt_one_iff.mp hd3
    omega
  have hall : ∀ k ≤ K, n k = n 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [← hstep k (Nat.lt_of_succ_le hk)]
      exact ih (Nat.le_of_succ_le hk)
  refine ⟨n 0, fun k hk x hx => by rw [← hall k hk]; exact hn k hk x hx, ?_, ?_⟩
  all_goals
    have hU := isPreconnected_chain_union P K hP hjoin
    have hg : ContinuousOn (fun x => Δ x + (n 0 : ℝ) * (2 * Real.pi)) (⋃ k ∈ Iic K, P k) :=
      hΔ.add continuousOn_const
    obtain ⟨x₀, hx₀⟩ := hne 0 (Nat.zero_le K)
    obtain ⟨xK, hxK⟩ := hne K le_rfl
    have g0 : Δ x₀ + (n 0 : ℝ) * (2 * Real.pi) ∈ Icc (lo 0) (hi 0) := by
      have := henc 0 (Nat.zero_le K) x₀ hx₀
      rwa [hn 0 (Nat.zero_le K) x₀ hx₀] at this
    have gK : Δ xK + (n 0 : ℝ) * (2 * Real.pi) ∈ Icc (lo K) (hi K) := by
      have := henc K le_rfl xK hxK
      rwa [hn K le_rfl xK hxK, hall K le_rfl] at this
  · intro y hy
    exact hU.intermediate_value (hsub 0 (Nat.zero_le K) hx₀) (hsub K le_rfl hxK) hg
      ⟨le_trans g0.2 hy.1, le_trans hy.2 gK.1⟩
  · intro y hy
    exact hU.intermediate_value (hsub K le_rfl hxK) (hsub 0 (Nat.zero_le K) hx₀) hg
      ⟨le_trans gK.2 hy.1, le_trans hy.2 g0.1⟩

/-- **Input IV modulo full turns.** Every angle is, up to a multiple of `2π`, a limit of
rotations of admissible connecting orbits or the negative of one. -/
def RotationCoverageMod : Prop :=
  ∀ θ : ℝ, ∃ x ∈ closure Reduced.AdmissibleRotations, ∃ n : ℤ,
    θ = x + n * (2 * Real.pi) ∨ θ = -x + n * (2 * Real.pi)

/-- The single-interval form of input IV implies the form modulo full turns. -/
theorem rotationCoverageMod_of_coverage (h : RotationCoverage) : RotationCoverageMod := by
  obtain ⟨A, B, k, j, hk, hj, hdense⟩ := h
  intro θ
  obtain ⟨x, hx, n, hn⟩ := circle_covered_of_mem hk hj θ
  exact ⟨x, hdense hx, n, hn⟩

/-- **Input IV from several chains.** Each chain `c` gives an interval `[A c, B c]` and an unknown
integer `N` such that `y - 2πN` is a limit of admissible rotations for every `y` of the interval
(`chain_values_mod`, with the density of the collision-free members). If the intervals and their
reflections cover the circle (the test of `circle_cover.py`), input IV holds modulo full turns. -/
theorem rotationCoverageMod_of_intervals {ι : Type*} (A B : ι → ℝ)
    (hchain : ∀ c, ∃ N : ℤ, ∀ y ∈ Icc (A c) (B c),
      y - N * (2 * Real.pi) ∈ closure Reduced.AdmissibleRotations)
    (hcov : ∀ θ : ℝ, ∃ c, ∃ y ∈ Icc (A c) (B c), ∃ n : ℤ,
      θ = y + n * (2 * Real.pi) ∨ θ = -y + n * (2 * Real.pi)) :
    RotationCoverageMod := by
  intro θ
  obtain ⟨c, y, hy, n, hn⟩ := hcov θ
  obtain ⟨N, hN⟩ := hchain c
  refine ⟨y - N * (2 * Real.pi), hN y hy, ?_⟩
  rcases hn with hn | hn
  · exact ⟨n + N, Or.inl (by rw [hn]; push_cast; ring)⟩
  · exact ⟨n - N, Or.inr (by rw [hn]; push_cast; ring)⟩

/-- **Density from the three inputs, with input IV modulo full turns.** -/
theorem density_of_three_inputs_mod {G : ℝ} {m : Fin 3 → ℝ} {a : Fin 3 → Pt}
    (hm : ∀ l, 0 < m l) {e : Pt} {v : Fin 3 → ℝ} (ha : ∀ i, a i = v i • e)
    (hII : EjectionCoverage G m a e) (hIII : ShadowingOneSided G m a)
    (hIV : RotationCoverageMod) :
    EnergySphere m a ⊆ closure {b | Scatters G m a b} := by
  obtain ⟨θ₀, hθ⟩ := rotated_leaf_of_rotations hIII
  -- the leaf rotated by θ₀
  set leaf' : Set (Fin 3 → Pt) := {c' | ∃ c ∈ EjectionLeaf G m a, c' = fun i => rot θ₀ (c i)}
  have hall : ∀ θ : ℝ, ∀ c' ∈ leaf',
      (fun i => rot θ (c' i)) ∈ closure {b | Scatters G m a b} := by
    rintro θ c' ⟨c, hc, rfl⟩
    obtain ⟨x, hx, n, hn | hn⟩ := hIV θ
    · have h1 := (hθ x hx c hc).1
      have e1 : (fun i => rot θ (rot θ₀ (c i))) = fun i => rot (θ₀ + x) (c i) := by
        funext i
        rw [hn, rot_rot, show x + n * (2 * Real.pi) + θ₀ = n * (2 * Real.pi) + (θ₀ + x) by ring,
          ← rot_rot, rot_int_mul_two_pi]
      rw [e1]; exact h1
    · have h1 := (hθ x hx c hc).2
      have e1 : (fun i => rot θ (rot θ₀ (c i))) = fun i => rot (θ₀ - x) (c i) := by
        funext i
        rw [hn, rot_rot, show -x + n * (2 * Real.pi) + θ₀ = n * (2 * Real.pi) + (θ₀ - x) by ring,
          ← rot_rot, rot_int_mul_two_pi]
      rw [e1]; exact h1
  refine collinear_dense_of_rotated_leaf hm ha (α := 0) (β := 2 * Real.pi)
    (by linarith [Real.pi_pos]) (fun ψ _ c hc => hall ψ c hc) ?_
  intro b hb hnc
  rcases hII b hb hnc with ⟨ψ, hψ⟩ | ⟨ψ, hψ⟩
  · left
    refine ⟨θ₀ + ψ, _, hψ, ?_⟩
    funext i; rw [rot_rot]
  · right
    refine ⟨θ₀ + ψ, _, hψ, ?_⟩
    funext i; rw [rot_rot]

/-- **Density for three equal masses, every ordering, input IV modulo full turns.** -/
theorem density_equal_masses_of_inputs_mod {G μ : ℝ} (hG : 0 < G) (hμ : 0 < μ)
    (hII : 0 < G → ∀ (e : Pt) (v : Fin 3 → ℝ), e ≠ 0 → Function.Injective v → ∑ i, v i = 0 →
      MiddleIsSecond v → EjectionCoverage G (fun _ => μ) (fun i => v i • e) e)
    (hIII : 0 < G → ∀ (e : Pt) (v : Fin 3 → ℝ), e ≠ 0 → Function.Injective v → ∑ i, v i = 0 →
      MiddleIsSecond v → ShadowingOneSided G (fun _ => μ) (fun i => v i • e))
    (hIV : RotationCoverageMod)
    {e : Pt} (he : e ≠ 0) {v : Fin 3 → ℝ} (hv : Function.Injective v) (hc : ∑ i, v i = 0) :
    EnergySphere (fun _ => μ) (fun i => v i • e)
      ⊆ closure {b | Scatters G (fun _ => μ) (fun i => v i • e) b} := by
  obtain ⟨σ, hσ⟩ := exists_perm_middle hv
  have hinj : Function.Injective (v ∘ σ) := hv.comp σ.injective
  have hsum : ∑ i, (v ∘ σ) i = 0 := by
    rw [← hc]
    exact Equiv.sum_comp σ v
  apply density_relabel σ
  show EnergySphere (fun _ => μ) (fun i => (v ∘ σ) i • e)
    ⊆ closure {b | Scatters G (fun _ => μ) (fun i => (v ∘ σ) i • e) b}
  exact density_of_three_inputs_mod (fun _ => hμ) (fun _ => rfl)
    (hII hG e _ he hinj hsum hσ) (hIII hG e _ he hinj hsum hσ) hIV

end CollinearScattering
