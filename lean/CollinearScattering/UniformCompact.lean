import Mathlib

/-!
# One compactness lemma for uniform constants

`uniform_of_local`: a property `Q δ C θ` that is monotone (smaller radius `δ`, larger constant
`C`) and holds, with some `δ > 0` and `C`, at all points of a neighbourhood (within a compact set
`K`) of every point of `K`, holds with one `δ > 0` and one `C` at every point of `K`.
-/

open Set Filter Topology

namespace CollinearScattering.UniformCompact

/-- Finitely many radii and constants have a common positive lower and a common upper bound. -/
lemma finset_bounds {Θ : Type*} (t : Finset Θ) (δ C : Θ → ℝ) (hδ : ∀ θ ∈ t, 0 < δ θ) :
    ∃ δ₀ > 0, ∃ C₀ : ℝ, ∀ θ ∈ t, δ₀ ≤ δ θ ∧ C θ ≤ C₀ := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_pos, 0, fun θ h => absurd h (Finset.notMem_empty θ)⟩
  | insert a t ha ih =>
    obtain ⟨δ₀, hδ₀, C₀, h⟩ := ih (fun θ hθ => hδ θ (Finset.mem_insert_of_mem hθ))
    refine ⟨min δ₀ (δ a), lt_min hδ₀ (hδ a (Finset.mem_insert_self a t)), max C₀ (C a),
      fun θ hθ => ?_⟩
    rcases Finset.mem_insert.mp hθ with rfl | hθ
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
    · exact ⟨(min_le_left _ _).trans (h θ hθ).1, (h θ hθ).2.trans (le_max_left _ _)⟩

/-- **Uniform constants from local ones on a compact set.** -/
theorem uniform_of_local {Θ : Type*} [TopologicalSpace Θ] {K : Set Θ} (hK : IsCompact K)
    (Q : ℝ → ℝ → Θ → Prop)
    (mono : ∀ δ δ' C C' θ, 0 < δ' → δ' ≤ δ → C ≤ C' → Q δ C θ → Q δ' C' θ)
    (loc : ∀ θ ∈ K, ∃ δ > 0, ∃ C : ℝ, ∀ᶠ θ' in 𝓝[K] θ, Q δ C θ') :
    ∃ δ > 0, ∃ C : ℝ, ∀ θ ∈ K, Q δ C θ := by
  choose! δ hδ C hC using loc
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhdsWithin_subcover (fun θ => {θ' | Q (δ θ) (C θ) θ'})
    (fun θ hθ => hC θ hθ)
  obtain ⟨δ₀, hδ₀, C₀, hb⟩ := finset_bounds t δ C (fun θ hθ => hδ θ (htK θ hθ))
  refine ⟨δ₀, hδ₀, C₀, fun θ' hθ' => ?_⟩
  obtain ⟨θ, hθt, hθ'θ⟩ := mem_iUnion₂.mp (hcov hθ')
  exact mono _ _ _ _ _ hδ₀ (hb θ hθt).1 (hb θ hθt).2 hθ'θ

end CollinearScattering.UniformCompact
