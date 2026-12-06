import CollinearScattering.RaySpine

/-!
# Assembly of Statement E from the four facts about the minimizing ray

`goodEjection_of` proves `FullImage.GoodEjectionAssembly` (stated in `RaySpine.lean`): from
E1 (zero angular momentum), E2 (no syzygy unless on a line), E3 (not on a line) and E4 (Lagrange
shape), every centred triple of pairwise distinct velocities is the outcome of a good ejection.
The ray is the one of `RayBridge.exists_minimizing_ray`.
-/

open Filter Topology Set

namespace CollinearScattering.FullImage

open CollinearScattering.RayBridge

theorem goodEjection_of : GoodEjectionAssembly := by
  intro E1 E2 E3 E4 b hb hdist
  obtain ⟨G, h0, hmin, hej, hmom, hcm, hC2⟩ := exists_minimizing_ray b hb hdist
  have hE : 0 < rayEnergy b := by
    unfold rayEnergy
    have hne : b 0 ≠ b 1 := hdist 0 1 (by decide)
    by_contra hcon
    push_neg at hcon
    have hsum : ∑ i, ‖b i‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖b i‖)).1 hsum
    have e0 : b 0 = 0 := by simpa using hz 0 (Finset.mem_univ _)
    have e1 : b 1 = 0 := by simpa using hz 1 (Finset.mem_univ _)
    exact hne (e0.trans e1.symm)
  have hray : IsMinRay b G := ⟨hE, hdist, h0, hmin, hej, hmom, hcm, hC2⟩
  have htri : ∀ t > 0, NonCollinear (posOf G t) := by
    by_contra hne
    push_neg at hne
    exact E3 b G hray (E2 b G hray hne)
  obtain ⟨L, ψ, hshape, hL⟩ := E4 b G hray htri
  exact ⟨posOf G, velOf G, L,
    isGoodEjection_of_ray hej hcm hshape (E1 b G hray) htri, ψ, hL⟩

end CollinearScattering.FullImage
