import CollinearScattering.ShadowingSymmetry

/-!
# Rotating an ejection: the dictionary between the two forms of the special-paths theorem

The written form of the theorem speaks of "the ejection orbits from the
Lagrange configuration at angle `Δ`". The Lean statement `ShadowingOneSided` speaks of "the
ejection leaf rotated by `θ₀ + Δ`". This file proves that the two are the same set:

* a rotation of an ejection is an ejection, with rotated limiting configuration and rotated
  outcome (`IsEjection.rotate`);
* the energy sphere is invariant under rotations (`energySphere_rot`);
* hence the leaf rotated by `θ` is exactly the set of outcomes of the ejections whose limiting
  configuration is the Lagrange configuration rotated by `θ` (`rot_image_ejectionOutcomes`);
* and input III (`DensityStatement.lean`) has the equivalent form `shadowingOneSided_iff`.
-/

namespace CollinearScattering

open Filter Topology Set

/-- Rotation of the plane as a continuous linear map. -/
noncomputable def rotCLM (θ : ℝ) : Pt →L[ℝ] Pt := (rotIso θ).toContinuousLinearMap

lemma rotCLM_apply (θ : ℝ) (z : Pt) : rotCLM θ z = rot θ z := rfl

lemma rot_injective (θ : ℝ) : Function.Injective (rot θ) := (rotIso θ).injective

lemma configSize_rot (θ : ℝ) (q : Fin 3 → Pt) :
    configSize (fun i => rot θ (q i)) = configSize q := by
  simp only [configSize, norm_rot]

/-- The energy sphere is invariant under rotations. -/
theorem energySphere_rot {m : Fin 3 → ℝ} {a b : Fin 3 → Pt} (θ : ℝ)
    (hb : b ∈ EnergySphere m a) : (fun i => rot θ (b i)) ∈ EnergySphere m a := by
  obtain ⟨h1, h2, h3⟩ := hb
  refine ⟨?_, ?_, ?_⟩
  · have h : ∑ i, m i • rot θ (b i) = rotCLM θ (∑ i, m i • b i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      rfl
    rw [h, h1, map_zero]
  · simp only [norm_rot]
    exact h2
  · intro i j hij h
    exact h3 i j hij (rot_injective θ h)

/-- **A rotation of an ejection is an ejection.** -/
theorem IsEjection.rotate {G : ℝ} {m : Fin 3 → ℝ} {q p : ℝ → Fin 3 → Pt} {L b : Fin 3 → Pt}
    (h : IsEjection G m q p L b) (θ : ℝ) :
    IsEjection G m (fun t i => rot θ (q t i)) (fun t i => rot θ (p t i))
      (fun i => rot θ (L i)) (fun i => rot θ (b i)) where
  collisionFree t ht i j hij hEq := h.collisionFree t ht i j hij (rot_injective θ hEq)
  velocity t ht i := (rotCLM θ).hasFDerivAt.comp_hasDerivAt t (h.velocity t ht i)
  newton t ht i := by
    have h1 := (rotCLM θ).hasFDerivAt.comp_hasDerivAt t (h.newton t ht i)
    have h2 : accel G m (fun j => rot θ (q t j)) i = rot θ (accel G m (q t) i) :=
      accel_map (rotCLM θ) (norm_rot θ) (q t) i
    show HasDerivAt (fun s => rot θ (p s i)) (accel G m (fun j => rot θ (q t j)) i) t
    rw [h2]
    exact h1
  collision i := by
    have h1 := ((rotCLM θ).continuous.tendsto 0).comp (h.collision i)
    rw [map_zero] at h1
    exact h1
  shape i := by
    have h1 := ((rotCLM θ).continuous.tendsto (L i)).comp (h.shape i)
    refine Tendsto.congr (fun t => ?_) h1
    show rotCLM θ ((configSize (q t))⁻¹ • q t i)
      = (configSize fun i => rot θ (q t i))⁻¹ • rot θ (q t i)
    rw [configSize_rot, map_smul]
    rfl
  outgoing i := ((rotCLM θ).continuous.tendsto (b i)).comp (h.outgoing i)

/-- The outcomes, on the energy sphere of `a`, of the hyperbolic ejections with limiting
configuration `L`. -/
def EjectionOutcomes (G : ℝ) (m : Fin 3 → ℝ) (a L : Fin 3 → Pt) : Set (Fin 3 → Pt) :=
  {b | b ∈ EnergySphere m a ∧ ∃ q p, IsEjection G m q p L b}

lemma ejectionLeaf_eq (G : ℝ) (m : Fin 3 → ℝ) (a : Fin 3 → Pt) :
    EjectionLeaf G m a = EjectionOutcomes G m a lagrange0 := rfl

/-- **The rotated leaf.** Rotating the outcomes of the ejections with limiting configuration `L`
gives the outcomes of the ejections with the rotated limiting configuration. -/
theorem rot_image_ejectionOutcomes (G : ℝ) (m : Fin 3 → ℝ) (a L : Fin 3 → Pt) (θ : ℝ) :
    (fun b : Fin 3 → Pt => fun i => rot θ (b i)) '' EjectionOutcomes G m a L
      = EjectionOutcomes G m a (fun i => rot θ (L i)) := by
  ext c
  constructor
  · rintro ⟨b, ⟨hb, q, p, hqp⟩, rfl⟩
    exact ⟨energySphere_rot θ hb, _, _, hqp.rotate θ⟩
  · rintro ⟨hc, q, p, hqp⟩
    refine ⟨fun i => rot (-θ) (c i), ⟨energySphere_rot (-θ) hc,
      fun t i => rot (-θ) (q t i), fun t i => rot (-θ) (p t i), ?_⟩, ?_⟩
    · have h1 := hqp.rotate (-θ)
      have h2 : (fun i => rot (-θ) (rot θ (L i))) = L := by
        funext i
        rw [rot_rot, neg_add_cancel, rot_zero]
      rw [h2] at h1
      exact h1
    · funext i
      show rot θ (rot (-θ) (c i)) = c i
      rw [rot_rot, add_neg_cancel, rot_zero]

/-- **Input III in the form of the written theorem.** The one-sided shadowing statement holds if
and only if, for some fixed angle `θ₀` and every admissible connecting orbit with rotation `Δ`,
the outcomes of all hyperbolic ejections from the Lagrange configuration at angle `θ₀ + Δ` lie in
the closure of the scattering image. -/
theorem shadowingOneSided_iff {G : ℝ} {m : Fin 3 → ℝ} {a : Fin 3 → Pt} :
    ShadowingOneSided G m a ↔ ∃ θ₀ : ℝ, ∀ Δ ∈ Reduced.AdmissibleRotations,
      EjectionOutcomes G m a (fun i => rot (θ₀ + Δ) (lagrange0 i))
        ⊆ closure {b | Scatters G m a b} := by
  constructor
  · rintro ⟨θ₀, h⟩
    refine ⟨θ₀, fun Δ hΔ => ?_⟩
    rw [← rot_image_ejectionOutcomes]
    rintro _ ⟨c, hc, rfl⟩
    exact h Δ hΔ c hc
  · rintro ⟨θ₀, h⟩
    refine ⟨θ₀, fun Δ hΔ c hc => h Δ hΔ ?_⟩
    rw [← rot_image_ejectionOutcomes]
    exact ⟨c, hc, rfl⟩

end CollinearScattering
