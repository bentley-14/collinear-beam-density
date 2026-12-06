import CollinearScattering.RotationContinuityChain

/-!
# Joint continuity across the joins of a chain, with a common time origin

The chain data (`FinalCertificate.FinalChain`, `JoinAndPieces`) give the following.

* `FinalChain.hred` gives at every join `k < K` a parameter `σ ∈ [-w k, w k]` with
  `joinParam σ ∈ [-w (k+1), w (k+1)]` and `ReducedJoin`; `JoinAndPieces.orbit_eq_of_reducedJoin`
  (with `BaseBoxL`, `BaseBoxE` of the next interval) turns this into the equality of time
  functions `F.toExplicit.orbit σ = F'.toExplicit.orbit (joinParam F F' σ)`. Both orbits are
  normalized in the same way (`EndToEnd.OrbitSpec`: the past on `t ≤ 0`, the first node at
  `t = 0`), so the common time origin is automatic at the joins.
* Inside one interval only the nodes and durations are known to be continuous
  (`EndToEndContinuity`, fields `hxc`, `hdc` of `RotationContinuityChain.CertifiedFamily`).

This file proves the gluing. `chain_window_cont` reparametrizes the chain by one
parameter `θ ∈ [0, K + 1]`, running through interval `k` from its entry parameter to its exit
parameter on `[k, k + 1]` (in either direction), and proves joint continuity in `(θ, t)` from
joint continuity on each interval and the join equalities.

Joint continuity of `(σ, t) ↦ Q σ t` on one interval, `JointContinuity` below, is proved for
`CertifiedFamily.Q` in `ChainJointContinuity.lean`. The common box times of `WindowFamily` are
obtained in `ChainCommonEnds.lean` and from `SlowBendingUniform.window_common_time`.
-/

open Set Filter Topology

namespace CollinearScattering.ChainJoinContinuity

/-- The lemma for one interval: the orbit is jointly continuous in `(σ, t)`. -/
def JointContinuity (I : Set ℝ) (Q : ℝ → ℝ → Fin 6 → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => Q p.1 p.2) (I ×ˢ univ)

variable {Y E : Type*} [TopologicalSpace Y] [TopologicalSpace E]

/-- Continuity on the unit pieces `[k, k+1] × Y`, `k ≤ K`, gives continuity on
`[0, K+1] × Y`. -/
theorem continuousOn_nat_pieces (K : ℕ) {Q : ℝ → Y → E}
    (hpiece : ∀ k ≤ K, ContinuousOn (fun p : ℝ × Y => Q p.1 p.2)
      (Icc (k : ℝ) (k + 1) ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × Y => Q p.1 p.2) (Icc (0 : ℝ) (K + 1) ×ˢ univ) := by
  induction K with
  | zero => simpa using hpiece 0 le_rfl
  | succ K ih =>
    have h1 := ih fun k hk => hpiece k (hk.trans (Nat.le_succ K))
    have h2 := hpiece (K + 1) le_rfl
    have hu : Icc (0 : ℝ) ((K + 1 : ℕ) + 1) ×ˢ (univ : Set Y) =
        (Icc (0 : ℝ) (K + 1) ×ˢ univ) ∪ (Icc ((K + 1 : ℕ) : ℝ) ((K + 1 : ℕ) + 1) ×ˢ univ) := by
      rw [← union_prod]
      congr 1
      push_cast
      exact (Icc_union_Icc_eq_Icc (by positivity) (by linarith)).symm
    rw [hu]
    exact h1.union_of_isClosed h2 (isClosed_Icc.prod isClosed_univ) (isClosed_Icc.prod isClosed_univ)

/-- One piece: the affine run from `σa` to `σb` through a family continuous on
`[-w, w] × Y`. -/
theorem continuousOn_affine_piece {w σa σb : ℝ} {q : ℝ → Y → E}
    (hq : ContinuousOn (fun p : ℝ × Y => q p.1 p.2) (Icc (-w) w ×ˢ univ))
    (ha : σa ∈ Icc (-w) w) (hb : σb ∈ Icc (-w) w) (k : ℝ) :
    ContinuousOn (fun p : ℝ × Y => q (σa + (p.1 - k) * (σb - σa)) p.2)
      (Icc k (k + 1) ×ˢ univ) := by
  have hm : MapsTo (fun p : ℝ × Y => (σa + (p.1 - k) * (σb - σa), p.2))
      (Icc k (k + 1) ×ˢ univ) (Icc (-w) w ×ˢ univ) := by
    rintro ⟨θ, y⟩ ⟨⟨h1, h2⟩, -⟩
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · show -w ≤ σa + (θ - k) * (σb - σa)
      nlinarith [ha.1, hb.1, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hb.1),
        mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr ha.1)]
    · show σa + (θ - k) * (σb - σa) ≤ w
      nlinarith [ha.2, hb.2, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hb.2),
        mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr ha.2)]
  exact hq.comp (by fun_prop) hm

/-- **The chain window.** Families `q k` continuous on `[-w k, w k] × Y`, entry and exit
parameters `σin k`, `σout k`, and the joins `q k (σout k) = q (k+1) (σin (k+1))` (equality of
time functions, as given by `JoinAndPieces.orbit_eq_of_reducedJoin`). The glued family
`Q θ = q ⌊θ⌋ (σin + (θ - ⌊θ⌋)(σout - σin))` (clamped at `K`) is jointly continuous on
`[0, K+1] × Y`, and every member is a member of one of the families. -/
theorem chain_window_cont (K : ℕ) (w : ℕ → ℝ) (q : ℕ → ℝ → Y → E)
    (hq : ∀ k ≤ K, ContinuousOn (fun p : ℝ × Y => q k p.1 p.2) (Icc (-w k) (w k) ×ˢ univ))
    (σin σout : ℕ → ℝ) (hin : ∀ k ≤ K, σin k ∈ Icc (-w k) (w k))
    (hout : ∀ k ≤ K, σout k ∈ Icc (-w k) (w k))
    (hjoin : ∀ k < K, q k (σout k) = q (k + 1) (σin (k + 1))) :
    let Q : ℝ → Y → E := fun θ => q (min K ⌊θ⌋₊)
      (σin (min K ⌊θ⌋₊) + (θ - (min K ⌊θ⌋₊ : ℕ)) * (σout (min K ⌊θ⌋₊) - σin (min K ⌊θ⌋₊)))
    ContinuousOn (fun p : ℝ × Y => Q p.1 p.2) (Icc (0 : ℝ) (K + 1) ×ˢ univ) ∧
      ∀ θ ∈ Icc (0 : ℝ) (K + 1), ∃ k ≤ K, ∃ σ ∈ Icc (-w k) (w k), Q θ = q k σ := by
  intro Q
  have hfloor : ∀ k : ℕ, ∀ θ : ℝ, (k : ℝ) ≤ θ → θ < k + 1 → ⌊θ⌋₊ = k := fun k θ h1 h2 =>
    (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans h1)).mpr ⟨h1, h2⟩
  have hseg : ∀ k ≤ K, ∀ θ ∈ Icc (k : ℝ) (k + 1),
      σin k + (θ - k) * (σout k - σin k) ∈ Icc (-w k) (w k) := by
    intro k hk θ hθ
    have h1 := (hin k hk); have h2 := (hout k hk)
    refine ⟨?_, ?_⟩
    · nlinarith [h1.1, h2.1, mul_nonneg (sub_nonneg.mpr hθ.1) (sub_nonneg.mpr h2.1),
        mul_nonneg (sub_nonneg.mpr hθ.2) (sub_nonneg.mpr h1.1)]
    · nlinarith [h1.2, h2.2, mul_nonneg (sub_nonneg.mpr hθ.1) (sub_nonneg.mpr h2.2),
        mul_nonneg (sub_nonneg.mpr hθ.2) (sub_nonneg.mpr h1.2)]
  -- on piece `k`, `Q` is the affine run through `q k`
  have hQk : ∀ k ≤ K, ∀ θ ∈ Icc (k : ℝ) (k + 1),
      Q θ = q k (σin k + (θ - k) * (σout k - σin k)) := by
    intro k hk θ hθ
    rcases lt_or_eq_of_le hθ.2 with hlt | heq
    · have hf := hfloor k θ hθ.1 hlt
      show q (min K ⌊θ⌋₊) _ = _
      rw [hf, min_eq_right hk]
    · subst heq
      rcases lt_or_eq_of_le hk with hk' | hk'
      · have hf : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by
          have := Nat.floor_natCast (R := ℝ) (k + 1)
          push_cast at this
          exact this
        show q (min K ⌊(k : ℝ) + 1⌋₊) _ = _
        rw [hf, min_eq_right (Nat.succ_le_of_lt hk')]
        have e1 : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
        have e2 : σin k + ((k : ℝ) + 1 - k) * (σout k - σin k) = σout k := by ring
        rw [e1, e2, sub_self, zero_mul, add_zero, hjoin k hk']
      · subst hk'
        have hf : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by
          have := Nat.floor_natCast (R := ℝ) (k + 1)
          push_cast at this
          exact this
        show q (min k ⌊(k : ℝ) + 1⌋₊) _ = _
        rw [hf, min_eq_left (Nat.le_succ k)]
  refine ⟨continuousOn_nat_pieces K fun k hk => ?_, fun θ hθ => ?_⟩
  · refine (continuousOn_affine_piece (hq k hk) (hin k hk) (hout k hk) k).congr ?_
    rintro ⟨θ, y⟩ ⟨hθ, -⟩
    show Q θ y = _
    rw [hQk k hk θ hθ]
  · obtain ⟨k, hk, hθk⟩ : ∃ k ≤ K, θ ∈ Icc (k : ℝ) (k + 1) := by
      refine ⟨min K ⌊θ⌋₊, min_le_left _ _, ?_, ?_⟩
      · exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hθ.1)
      · rcases le_total K ⌊θ⌋₊ with h | h
        · rw [min_eq_left h]; exact hθ.2
        · rw [min_eq_right h]; exact (Nat.lt_floor_add_one θ).le
    exact ⟨k, hk, _, hseg k hk θ hθk, hQk k hk θ hθk⟩

end CollinearScattering.ChainJoinContinuity
