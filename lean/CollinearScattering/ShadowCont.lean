import CollinearScattering.ShadowSpine
import CollinearScattering.GlobalNear
import CollinearScattering.AsymptoticSphere

/-!
# Continuity of the reversed outcome (`MatchingSpine.ContStatement`)

`revOutcome` is continuous along a continuous family of states at a parameter whose solution is
global with pairwise distinct velocity limits at both ends: nearby states start global solutions
with nearby past limits (`GlobalNear.global_near`), and the past limit is determined by the
state (`AsymptoticSphere.past_limit_unique`).
-/

open Filter Topology Set

namespace CollinearScattering.MatchingSpine

open CollinearScattering

/-- `revOutcome` of the state at time `0` of a global solution is minus its past limit. -/
theorem revOutcome_eq {S : (Fin 3 → Pt) × (Fin 3 → Pt)} {Q P : ℝ → Fin 3 → Pt} {b : Fin 3 → Pt}
    (hsol : IsSolution 1 (fun _ => 1) Q P) (hQ : Q 0 = S.1) (hP : P 0 = S.2)
    (hb : ∀ i, Tendsto (fun t => P t i) atBot (𝓝 (b i))) : revOutcome S = -b := by
  have h : ∃ (Q P : ℝ → Fin 3 → Pt) (b : Fin 3 → Pt), IsSolution 1 (fun _ => 1) Q P ∧
      Q 0 = S.1 ∧ P 0 = S.2 ∧ ∀ i, Tendsto (fun t => P t i) atBot (𝓝 (b i)) :=
    ⟨Q, P, b, hsol, hQ, hP, hb⟩
  unfold revOutcome
  rw [dif_pos h]
  obtain ⟨hs', hQ', hP', hb'⟩ := h.choose_spec.choose_spec.choose_spec
  rw [AsymptoticSphere.past_limit_unique hs' hsol (hQ'.trans hQ.symm) (hP'.trans hP.symm) hb' hb]

theorem cont : ContStatement := by
  intro S₀ c₀ U hU hS ⟨Q, P, b, a', hsol, hQ, hP, hb, hbd, ha, had⟩
  have hc : ContinuousAt S₀ c₀ := hS.continuousAt hU
  have h0 : revOutcome (S₀ c₀) = -b := revOutcome_eq hsol hQ hP hb
  have hS0 : S₀ c₀ = (Q 0, P 0) := Prod.ext hQ.symm hP.symm
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, H⟩ := GlobalNear.global_near hsol hb hbd ha had hε
  filter_upwards [Metric.tendsto_nhds.1 hc δ hδ] with c hcd
  rw [dist_eq_norm, hS0] at hcd
  obtain ⟨Q', P', b', hs', hQ', hP', hb', hbb⟩ := H (S₀ c) hcd
  rw [h0, revOutcome_eq hs' hQ' hP' hb', dist_eq_norm]
  have e : -b' - -b = -(b' - b) := by abel
  rw [e, norm_neg]
  exact hbb

end CollinearScattering.MatchingSpine
