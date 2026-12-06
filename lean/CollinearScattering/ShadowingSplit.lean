import CollinearScattering.EjectionRotation

/-!
# The shadowing statement split into its two parts

Input III (`ShadowingOneSided`) says that the outcomes of the ejections from the Lagrange
configuration at angle `θ₀ + Δ` are limits of outcomes of the beam. Its proof has two
parts of different nature, and this file states each as a Lean proposition and proves that
together they give input III.

* `BeamAccumulation`: for every admissible connecting orbit with rotation `Δ`, every hyperbolic
  ejection from the Lagrange configuration at angle `θ₀ + Δ`, every positive time `t₀` and every
  `δ > 0`, some solution with incoming velocities `a` passes within `δ` of the state of the
  ejection at time `t₀`. This is the analytic content (entry of the beam, passage near the
  two rest points, matching): Theorem "Accumulation" of the paper, proved as
  `AccumulationFinal.beamAccumulation_unit`.
* `OutgoingContinuity`: near a hyperbolic ejection orbit the outgoing velocities depend
  continuously on the state: a solution that passes close to a late point of the ejection has
  outgoing velocities close to those of the ejection. This is the classical continuity of the
  asymptotic velocity for hyperbolic motions (Chazy), proved as
  `outgoingContinuity` in `OutgoingContinuity.lean`.
* `shadowingOneSided_of_accumulation`: the two together imply `ShadowingOneSided`.

The second proposition says nothing about triple collision or about the beam.
-/

namespace CollinearScattering

open Filter Topology Set

/-- **Accumulation in phase space.** See the header. -/
def BeamAccumulation (G : ℝ) (m : Fin 3 → ℝ) (a : Fin 3 → Pt) : Prop :=
  ∃ θ₀ : ℝ, ∀ Δ ∈ Reduced.AdmissibleRotations, ∀ (q p : ℝ → Fin 3 → Pt) (b : Fin 3 → Pt),
    IsEjection G m q p (fun i => rot (θ₀ + Δ) (lagrange0 i)) b → b ∈ EnergySphere m a →
    ∀ t₀ > 0, ∀ δ > 0, ∃ (Q P : ℝ → Fin 3 → Pt) (s : ℝ), IsSolution G m Q P ∧
      (∀ i, Tendsto (fun t => P t i) atBot (𝓝 (a i))) ∧
      ‖Q s - q t₀‖ < δ ∧ ‖P s - p t₀‖ < δ

/-- **Continuity of the outgoing velocities at a hyperbolic ejection orbit.** For every ejection
whose outgoing velocities are pairwise distinct and every `ε > 0` there are a time `t₀ > 0` and a
`δ > 0` such that every solution that comes within `δ` of the state of the ejection at time `t₀`
has outgoing velocities, within `ε` of those of the ejection. -/
def OutgoingContinuity (G : ℝ) (m : Fin 3 → ℝ) : Prop :=
  ∀ (q p : ℝ → Fin 3 → Pt) (L b : Fin 3 → Pt), IsEjection G m q p L b →
    (∀ i j, i ≠ j → b i ≠ b j) → ∀ ε > 0, ∃ t₀ > 0, ∃ δ > 0,
      ∀ (Q P : ℝ → Fin 3 → Pt) (s : ℝ), IsSolution G m Q P →
        ‖Q s - q t₀‖ < δ → ‖P s - p t₀‖ < δ →
        ∃ b' : Fin 3 → Pt, (∀ i, Tendsto (fun t => P t i) atTop (𝓝 (b' i))) ∧ ‖b' - b‖ < ε

/-- **Input III from accumulation in phase space and continuity of the outgoing velocities.** -/
theorem shadowingOneSided_of_accumulation {G : ℝ} {m : Fin 3 → ℝ} {a : Fin 3 → Pt}
    (hacc : BeamAccumulation G m a) (hcont : OutgoingContinuity G m) :
    ShadowingOneSided G m a := by
  rw [shadowingOneSided_iff]
  obtain ⟨θ₀, hθ⟩ := hacc
  refine ⟨θ₀, fun Δ hΔ b hb => ?_⟩
  obtain ⟨hbS, q, p, hej⟩ := hb
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨t₀, ht₀, δ, hδ, hc⟩ := hcont q p _ b hej hbS.2.2 ε hε
  obtain ⟨Q, P, s, hsol, hpast, h1, h2⟩ := hθ Δ hΔ q p b hej hbS t₀ ht₀ δ hδ
  obtain ⟨b', hb', hdist⟩ := hc Q P s hsol h1 h2
  refine ⟨b', ⟨Q, P, hsol, hpast, hb'⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  exact hdist

end CollinearScattering
