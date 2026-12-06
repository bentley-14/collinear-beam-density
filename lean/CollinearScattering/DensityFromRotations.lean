import CollinearScattering.NearCollisionDensity
import CollinearScattering.RotationCoverage

/-!
# Density from an interval of rotations

The last logical step of the density argument for three equal masses, in the form in which the
computer-assisted part delivers its result.

`R` is the set of rotation angles of the admissible connecting orbits (transversal, free of binary
collisions, not in the strong unstable manifold). The hypotheses are:

* `hshadow` (the analytic shadowing theorem): for every angle of `R` the leaf rotated by that
  angle lies in the closure of the set of outcomes;
* `hsym` (mirror symmetry, equal masses): `R` is invariant under `ψ ↦ -ψ`;
* `hdense` (the computer-assisted chain, together with the lemma that collision members are
  isolated): `R` is dense in an interval `[A, B]`;
* `hk`, `hj` (the coverage criterion): `[A, B]` contains a multiple of `2π` and an odd multiple of `π`;
* `hcover` (ejection coverage, from published theorems).

The theorem of this file is the implication from these five hypotheses to density.
-/

namespace CollinearScattering

open Filter Topology Set

theorem collinear_dense_of_rotation_interval {G : ℝ} {m : Fin 3 → ℝ} {a : Fin 3 → Pt}
    (hm : ∀ l, 0 < m l) {e : Pt} {v : Fin 3 → ℝ} (ha : ∀ i, a i = v i • e)
    {leaf : Set (Fin 3 → Pt)} {R : Set ℝ} {A B : ℝ} {k j : ℤ}
    (hk : (k : ℝ) * (2 * Real.pi) ∈ Icc A B) (hj : (2 * (j : ℝ) + 1) * Real.pi ∈ Icc A B)
    (hdense : Icc A B ⊆ closure R)
    (hsym : ∀ ψ ∈ R, -ψ ∈ R)
    (hshadow : ∀ ψ ∈ R, ∀ c ∈ leaf,
      (fun i => rot ψ (c i)) ∈ closure {b | Scatters G m a b})
    (hcover : ∀ b ∈ EnergySphere m a, NonCollinear b →
      (∃ ψ, (fun i => rot ψ (b i)) ∈ leaf) ∨
      (∃ ψ, (fun i => rot ψ (Submodule.reflection (ℝ ∙ e) (b i))) ∈ leaf)) :
    EnergySphere m a ⊆ closure {b | Scatters G m a b} := by
  have hcl := shadow_of_dense hshadow
  -- the closure of `R` is symmetric too
  have hnegcl : ∀ x ∈ closure R, -x ∈ closure R := by
    intro x hx
    have h1 : -x ∈ closure ((fun t : ℝ => -t) '' R) :=
      image_closure_subset_closure_image (f := fun t : ℝ => -t) continuous_neg ⟨x, hx, rfl⟩
    refine closure_mono ?_ h1
    rintro _ ⟨ψ, hψ, rfl⟩
    exact hsym ψ hψ
  -- hence every angle works
  have hall : ∀ θ : ℝ, ∀ c ∈ leaf,
      (fun i => rot θ (c i)) ∈ closure {b | Scatters G m a b} := by
    intro θ c hc
    obtain ⟨x, hx, n, h | h⟩ := circle_covered_of_mem hk hj θ
    · have h2 := hcl x (hdense hx) c hc
      have hrot : (fun i => rot θ (c i)) = (fun i => rot x (c i)) := by
        funext i
        rw [h, add_comm, ← rot_rot, rot_int_mul_two_pi]
      rw [hrot]; exact h2
    · have h2 := hcl (-x) (hnegcl x (hdense hx)) c hc
      have hrot : (fun i => rot θ (c i)) = (fun i => rot (-x) (c i)) := by
        funext i
        rw [h, add_comm, ← rot_rot, rot_int_mul_two_pi]
      rw [hrot]; exact h2
  exact collinear_dense_of_rotated_leaf hm ha (α := 0) (β := 2 * Real.pi) (by linarith)
    (fun ψ _ c hc => hall ψ c hc) hcover

end CollinearScattering
