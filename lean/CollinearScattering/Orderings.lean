import CollinearScattering.InputReductions
import CollinearScattering.OpenImage

/-!
# Every ordering of the beam, for three equal masses

The special-paths statement (input III) is about orbits near the Euler configuration in which
body 2 lies between the other two; it is stated for beams in which body 2 has
the middle velocity. For equal masses the other orderings follow by relabelling the bodies. This
file makes that step formal and states the conditional density theorem in its final form:

`density_equal_masses_of_inputs`: for three equal masses and every centred collinear beam with
pairwise distinct velocities, if inputs II and III hold for the beams in which body 2 has the
middle velocity, and input IV holds, then the scattering image of the beam is dense in its
energy sphere.

The inputs are treated in the later files; the final statement is
`FinalCertificate.collinearDensityEqualMasses_of_shoot`.
-/

namespace CollinearScattering

open Filter Topology Set

/-- Body 2 (index `1`) has the middle velocity. -/
def MiddleIsSecond (v : Fin 3 → ℝ) : Prop :=
  (v 0 < v 1 ∧ v 1 < v 2) ∨ (v 2 < v 1 ∧ v 1 < v 0)

/-- Three pairwise distinct velocities can be relabelled so that body 2 has the middle one. -/
lemma exists_perm_middle {v : Fin 3 → ℝ} (hv : Function.Injective v) :
    ∃ σ : Equiv.Perm (Fin 3), MiddleIsSecond (v ∘ σ) := by
  have h01 : v 0 ≠ v 1 := fun h => by simpa using hv h
  have h02 : v 0 ≠ v 2 := fun h => by simpa using hv h
  have h12 : v 1 ≠ v 2 := fun h => by simpa using hv h
  have a0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := Equiv.swap_apply_left 0 1
  have a1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := Equiv.swap_apply_right 0 1
  have a2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have b0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have b1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := Equiv.swap_apply_left 1 2
  have b2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := Equiv.swap_apply_right 1 2
  have hswap01 : MiddleIsSecond (v ∘ Equiv.swap (0 : Fin 3) 1)
      ↔ (v 1 < v 0 ∧ v 0 < v 2) ∨ (v 2 < v 0 ∧ v 0 < v 1) := by
    simp only [MiddleIsSecond, Function.comp_apply, a0, a1, a2]
  have hswap12 : MiddleIsSecond (v ∘ Equiv.swap (1 : Fin 3) 2)
      ↔ (v 0 < v 2 ∧ v 2 < v 1) ∨ (v 1 < v 2 ∧ v 2 < v 0) := by
    simp only [MiddleIsSecond, Function.comp_apply, b0, b1, b2]
  rcases lt_or_gt_of_ne h01 with a | a <;> rcases lt_or_gt_of_ne h12 with c | c
  · exact ⟨1, Or.inl ⟨a, c⟩⟩
  · rcases lt_or_gt_of_ne h02 with b | b
    · exact ⟨Equiv.swap 1 2, hswap12.mpr (Or.inl ⟨b, c⟩)⟩
    · exact ⟨Equiv.swap 0 1, hswap01.mpr (Or.inr ⟨b, a⟩)⟩
  · rcases lt_or_gt_of_ne h02 with b | b
    · exact ⟨Equiv.swap 0 1, hswap01.mpr (Or.inl ⟨a, b⟩)⟩
    · exact ⟨Equiv.swap 1 2, hswap12.mpr (Or.inr ⟨c, b⟩)⟩
  · exact ⟨1, Or.inr ⟨c, a⟩⟩

/-- Density of the scattering image is invariant under relabelling the bodies. -/
theorem density_relabel {G : ℝ} {m : Fin 3 → ℝ} {a : Fin 3 → Pt} (σ : Equiv.Perm (Fin 3))
    (h : EnergySphere (m ∘ σ) (a ∘ σ) ⊆ closure {b | Scatters G (m ∘ σ) (a ∘ σ) b}) :
    EnergySphere m a ⊆ closure {b | Scatters G m a b} := by
  intro b hb
  have hb' : b ∘ σ ∈ EnergySphere (m ∘ σ) (a ∘ σ) := (mem_energySphere_relabel σ a b).mpr hb
  have h1 := h hb'
  have hcont : Continuous fun c : Fin 3 → Pt => c ∘ σ.symm :=
    continuous_pi fun i => continuous_apply (σ.symm i)
  have hmaps : MapsTo (fun c : Fin 3 → Pt => c ∘ σ.symm)
      {b | Scatters G (m ∘ σ) (a ∘ σ) b} {b | Scatters G m a b} := by
    intro c hc
    apply Scatters.relabel σ
    have e : (c ∘ σ.symm) ∘ σ = c := by funext i; simp
    rw [e]
    exact hc
  have h2 := map_mem_closure hcont h1 hmaps
  have e : (b ∘ σ) ∘ σ.symm = b := by funext i; simp
  rwa [e] at h2

/-- **Density for three equal masses from the three inputs, for every ordering of the beam.**
Let the three masses be equal to `μ > 0` and `G > 0`. Suppose that for every centred collinear
beam with pairwise distinct velocities in which body 2 has the middle velocity, ejection coverage
(input II) and the one-sided special-paths statement (input III) hold, and that rotation coverage
(input IV) holds. Then for every centred collinear beam with pairwise distinct velocities the
scattering image is dense in the energy sphere. -/
theorem density_equal_masses_of_inputs {G μ : ℝ} (hG : 0 < G) (hμ : 0 < μ)
    (hII : 0 < G → ∀ (e : Pt) (v : Fin 3 → ℝ), e ≠ 0 → Function.Injective v → ∑ i, v i = 0 →
      MiddleIsSecond v → EjectionCoverage G (fun _ => μ) (fun i => v i • e) e)
    (hIII : 0 < G → ∀ (e : Pt) (v : Fin 3 → ℝ), e ≠ 0 → Function.Injective v → ∑ i, v i = 0 →
      MiddleIsSecond v → ShadowingOneSided G (fun _ => μ) (fun i => v i • e))
    (hIV : RotationCoverage)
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
  exact density_of_three_inputs_oneSided (fun _ => hμ) (fun _ => rfl)
    (hII hG e _ he hinj hsum hσ) (hIII hG e _ he hinj hsum hσ) hIV

end CollinearScattering
