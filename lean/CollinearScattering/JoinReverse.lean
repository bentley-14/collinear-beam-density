import CollinearScattering.FinalCertificate

/-!
# A reduced join can be read in either direction

`FinalInterval.ReducedJoin F F' σ` says that the node vector of `F` at `σ` lies in the boxes of
`F'` and in its family boxes at the mapped parameter `σ' = F.joinParam F' σ`. By the uniqueness
field `huniq` of `F'` that node vector is the node vector of `F'` at `σ'`. Since the node vector
of `F` at `σ` lies in the boxes of `F` itself (`hin`) and satisfies its family equation (`hfam`),
the node vector of `F'` at `σ'` lies in the boxes of `F` at the parameter `σ`, which is the join
of `F'` to `F`. So the joins of a chain that is traversed against the order in which its
intervals were computed follow from the joins in the computed order.
-/

namespace CollinearScattering.FinalCertificate

open Set
open CollinearScattering.EndToEndContinuity CollinearScattering.ComputedCertificate
  CollinearScattering.JoinAndPieces

namespace FinalInterval

variable {I I' : Set ℝ}

/-- **At a reduced join the two node vectors coincide**: the node vector of `F` at `σ` is the
node vector of `F'` at the mapped parameter. -/
theorem ReducedJoin.nodes_eq {F : FinalInterval I} {F' : FinalInterval I'} {σ : ℝ}
    (h : ReducedJoin F F' σ) (hσ : σ ∈ I) (hσ' : F.joinParam F' σ ∈ I')
    (hdGL : EndRowsManifold.DGcubeL) (hdGE : EndRowsManifold.DGcubeE) :
    ∀ j ≤ F'.N, F.nodes σ j = F'.nodes (F.joinParam F' σ) j := by
  have hsys := sys_of_reducedJoin (F.toComputed hdGL hdGE) (F'.toComputed hdGL hdGE) hσ
    F'.hB₁ F'.hB₂ (h.toComputed hdGL hdGE)
  have heq := F'.huniq (F.joinParam F' σ) hσ' _ h.box hsys
  intro j hj
  exact congrFun heq ⟨j, Nat.lt_succ_of_le hj⟩

/-- **The reverse of a reduced join.** If `F` joins `F'` at `σ`, with the mapped parameter
`σ' = F.joinParam F' σ` in the parameter interval of `F'`, then `F'` joins `F` at `σ'`, and the
parameter mapped back is `σ`. -/
theorem ReducedJoin.reverse {F : FinalInterval I} {F' : FinalInterval I'} {σ : ℝ}
    (h : ReducedJoin F F' σ) (hσ : σ ∈ I) (hσ' : F.joinParam F' σ ∈ I')
    (hdGL : EndRowsManifold.DGcubeL) (hdGE : EndRowsManifold.DGcubeE) :
    F'.joinParam F (F.joinParam F' σ) = σ ∧ ReducedJoin F' F (F.joinParam F' σ) := by
  have heq := h.nodes_eq hσ hσ' hdGL hdGE
  have hmidle : (F.mid : ℕ) ≤ F'.N := by
    rw [h.hN]; exact Nat.le_of_lt_succ F.mid.2
  have hjp : F'.joinParam F (F.joinParam F' σ) = σ := by
    have hf := F.hfam σ hσ
    have hm := heq F.mid hmidle
    unfold nodes at hm
    show familyV F.dvec (F'.nodes (F.joinParam F' σ) F.mid) - F.sval = σ
    unfold nodes
    rw [← hm, hf]; ring
  have hlc : ∀ j ≤ F'.N, F.lc j = F'.lc j := fun j hj => (h.hlc j (h.hN ▸ hj)).symm
  refine ⟨hjp, ⟨h.hN.symm, hlc, ?_, ?_, h.hmid.symm, h.hvhat.symm, ?_, ?_⟩⟩
  · intro i hi hf
    have hi' : i < F.N := h.hN ▸ hi
    exact (h.hdR i hi' ((hlc i hi.le).trans hf)).symm
  · intro i hi ht
    have hi' : i < F.N := h.hN ▸ hi
    exact (h.hT i hi' ((hlc i hi.le).trans ht)).symm
  · intro j _
    have hj : (j : ℕ) ≤ F'.N := by rw [h.hN]; exact Nat.le_of_lt_succ j.2
    show F'.nodes (F.joinParam F' σ) j ∈ Icc (F.blo j) (F.bhi j)
    rw [← heq j hj]
    exact (F.hin σ hσ j (Nat.le_of_lt_succ j.2)).1
  · intro j hj c
    have hj' : j ≤ F'.N := by rw [h.hN]; exact hj
    rw [hjp, ← heq j hj']
    exact (F.hin σ hσ j hj).2 c

/-- **The join condition of a chain in the reverse direction.** The field `hred` of `FinalChain`
and `ShootChain` for the pair `(F', F)` follows from the same condition for the pair `(F, F')`. -/
theorem exists_reducedJoin_reverse {F : FinalInterval I} {F' : FinalInterval I'}
    (hdGL : EndRowsManifold.DGcubeL) (hdGE : EndRowsManifold.DGcubeE)
    (h : ∃ σ ∈ I, F.joinParam F' σ ∈ I' ∧ ReducedJoin F F' σ) :
    ∃ σ' ∈ I', F'.joinParam F σ' ∈ I ∧ ReducedJoin F' F σ' := by
  obtain ⟨σ, hσ, hσ', hj⟩ := h
  obtain ⟨hjp, hr⟩ := hj.reverse hσ hσ' hdGL hdGE
  exact ⟨_, hσ', by rw [hjp]; exact hσ, hr⟩

end FinalInterval

end CollinearScattering.FinalCertificate
