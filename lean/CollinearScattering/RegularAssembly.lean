/-
Assembly of Statement R (good ejections are regular points) from Statement K (physical kernel)
and Statement T (tangent vectors are kernel fields). Statement K is stated in
`FullImageSpine.lean`, Statements T and R in `TangentSpine.lean`.
-/
import CollinearScattering.TangentSpine

open Filter Topology Set

namespace CollinearScattering.FullImage

open CollinearScattering.EjectionFamily

/-- **R from K and T.** A vector in the kernel of the derivative of the outcome map gives a
kernel field (T), which vanishes (K), so the vector is zero. -/
theorem regular_of : RegularAssembly := by
  intro hK hT ℓL LL ρL ΦL ΨL hB s₀ χ₀ q p L b hmem hs ha hgood
  obtain ⟨D, hD, hker⟩ := hT hB s₀ χ₀ q p hmem hs ha
  refine ⟨D, hD, (injective_iff_map_eq_zero D).2 fun v hv => ?_⟩
  obtain ⟨J, Jd, hJ, hJv⟩ := hker v hv
  -- the outgoing velocities of the good ejection are those of the member: pairwise distinct
  obtain ⟨⟨ψ, hej⟩, -, hdist, -⟩ := Ej_isEjection hmem
  have hbO : b = Out ΨL s₀ χ₀ := funext fun i =>
    tendsto_nhds_unique (hgood.ejection.outgoing i) (hej.outgoing i)
  have hb : ∀ i j, i ≠ j → b i ≠ b j := by rw [hbO]; exact hdist
  exact hJv (hK 1 (fun _ => 1) _ _ L b J Jd one_pos (fun _ => one_pos) hgood hb hJ)

end CollinearScattering.FullImage
