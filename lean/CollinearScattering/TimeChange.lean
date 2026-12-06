import CollinearScattering.JacobiForm
import CollinearScattering.Variations

/-!
# The change of time

`JacobiForm.lean` shows that along a collision-free solution of Newton's equations the reduced
state `(ζ, β₁, β₂)` has derivative, in the physical time `t`, equal to the reduced field divided
by `R = r^(3/2)`. The analysis near triple collision uses the time `τ` with `dτ = dt / R`. This
file makes the change of time a theorem.

* `exists_time_change` (general): if `x' = R(t)⁻¹ F(x)` on an open interval `I` with `R` continuous
  and positive, then `θ(t) = ∫_{t₀}^t dσ / R(σ)` is strictly increasing on `I` with derivative
  `1 / R`, and there is a curve `y` with `y(θ(t)) = x(t)` and `y' = F(y)` at every `θ(t)`.
* `exists_reduced_time` (three bodies): for a collision-free solution of Newton's equations with
  three unit masses and centre of mass at the origin there are a strictly increasing `θ` with
  `θ' = 1 / R` and curves `y`, `ρ` with `y(θ(t))` the reduced state at time `t`, `ρ(θ(t))` the
  size `r(t)`, and

    `y' = fieldVec y`,   `ρ' = v(y) ρ`

  at every `θ(t)`. So in the new time the reduced state is an orbit of the reduced field of
  `CollisionManifold.lean` and the size obeys `r' = v r`.

Quantities that are functions of the state (the angle of the configuration, the energy relation)
are the same at corresponding times, so nothing else changes.
-/

namespace CollinearScattering

open Set Filter Topology

/-- **Change of time.** -/
theorem exists_time_change {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E}
    {x : ℝ → E} {R : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hc : Convex ℝ I) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) (hR : ContinuousOn R I) (hpos : ∀ t ∈ I, 0 < R t)
    (hx : ∀ t ∈ I, HasDerivAt x ((R t)⁻¹ • F (x t)) t) :
    ∃ (θ : ℝ → ℝ) (y : ℝ → E), StrictMonoOn θ I ∧ θ t₀ = 0 ∧
      (∀ t ∈ I, HasDerivAt θ (R t)⁻¹ t) ∧ (∀ t ∈ I, y (θ t) = x t) ∧
      ∀ t ∈ I, HasDerivAt y (F (y (θ t))) (θ t) := by
  have hfc : ContinuousOn (fun t => (R t)⁻¹) I := hR.inv₀ fun t ht => (hpos t ht).ne'
  have hint : ∀ t ∈ I, IntervalIntegrable (fun t => (R t)⁻¹) MeasureTheory.volume t₀ t :=
    fun t ht => (hfc.mono (hc.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable
  have hstrict : ∀ t ∈ I, HasStrictDerivAt (fun t => ∫ σ in t₀..t, (R σ)⁻¹) (R t)⁻¹ t :=
    fun t ht => intervalIntegral.integral_hasStrictDerivAt_right (hint t ht)
      (hfc.stronglyMeasurableAtFilter hI t ht) (hfc.continuousAt (hI.mem_nhds ht))
  have hderiv : ∀ t ∈ I, HasDerivAt (fun t => ∫ σ in t₀..t, (R σ)⁻¹) (R t)⁻¹ t :=
    fun t ht => (hstrict t ht).hasDerivAt
  have hfpos : ∀ t ∈ I, 0 < (R t)⁻¹ := fun t ht => inv_pos.mpr (hpos t ht)
  have hmono : StrictMonoOn (fun t => ∫ σ in t₀..t, (R σ)⁻¹) I := by
    apply strictMonoOn_of_deriv_pos hc
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [(hderiv t (interior_subset ht)).deriv]
      exact hfpos t (interior_subset ht)
  have hleft : ∀ t ∈ I,
      Function.invFunOn (fun t => ∫ σ in t₀..t, (R σ)⁻¹) I (∫ σ in t₀..t, (R σ)⁻¹) = t :=
    fun t ht => hmono.injOn.leftInvOn_invFunOn ht
  have hgd : ∀ t ∈ I, HasDerivAt (Function.invFunOn (fun t => ∫ σ in t₀..t, (R σ)⁻¹) I)
      ((R t)⁻¹)⁻¹ (∫ σ in t₀..t, (R σ)⁻¹) := fun t ht =>
    ((hstrict t ht).to_local_left_inverse (hfpos t ht).ne'
      (Filter.eventually_of_mem (hI.mem_nhds ht) hleft)).hasDerivAt
  refine ⟨fun t => ∫ σ in t₀..t, (R σ)⁻¹,
    fun τ => x (Function.invFunOn (fun t => ∫ σ in t₀..t, (R σ)⁻¹) I τ), hmono, ?_,
    hderiv, fun t ht => ?_, fun t ht => ?_⟩
  · exact intervalIntegral.integral_same
  · show x (Function.invFunOn (fun t => ∫ σ in t₀..t, (R σ)⁻¹) I (∫ σ in t₀..t, (R σ)⁻¹)) = x t
    rw [hleft t ht]
  · have h1 : HasDerivAt x ((R t)⁻¹ • F (x t))
        (Function.invFunOn (fun t => ∫ σ in t₀..t, (R σ)⁻¹) I (∫ σ in t₀..t, (R σ)⁻¹)) := by
      rw [hleft t ht]; exact hx t ht
    have h2 := h1.scomp (∫ σ in t₀..t, (R σ)⁻¹) (hgd t ht)
    have e : ((R t)⁻¹)⁻¹ • ((R t)⁻¹ • F (x t))
        = F (x (Function.invFunOn (fun t => ∫ σ in t₀..t, (R σ)⁻¹) I (∫ σ in t₀..t, (R σ)⁻¹))) := by
      rw [hleft t ht, smul_smul, inv_inv, mul_inv_cancel₀ (hpos t ht).ne', one_smul]
    rw [e] at h2
    exact h2

namespace Reduced

/-- From the complex components to the vector of six coordinates. -/
lemma hasDerivAt_toVec_of_complex {S : ℝ → State} {t R : ℝ}
    (h1 : HasDerivAt (fun u => (S u).ζ) ((S t).field.ζ / (R : ℂ)) t)
    (h2 : HasDerivAt (fun u => (S u).β₁) ((S t).field.β₁ / (R : ℂ)) t)
    (h3 : HasDerivAt (fun u => (S u).β₂) ((S t).field.β₂ / (R : ℂ)) t) :
    HasDerivAt (fun u => (S u).toVec) (R⁻¹ • fieldVec (S t).toVec) t := by
  have re : ∀ {f : ℝ → ℂ} {c : ℂ}, HasDerivAt f c t → HasDerivAt (fun u => (f u).re) c.re t :=
    fun h => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have im : ∀ {f : ℝ → ℂ} {c : ℂ}, HasDerivAt f c t → HasDerivAt (fun u => (f u).im) c.im t :=
    fun h => Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  have e1 := re h1
  have e2 := im h1
  have e3 := re h2
  have e4 := im h2
  have e5 := re h3
  have e6 := im h3
  rw [Complex.div_ofReal_re, div_eq_inv_mul] at e1 e3 e5
  rw [Complex.div_ofReal_im, div_eq_inv_mul] at e2 e4 e6
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact e6

end Reduced

open Reduced in
/-- **Newton's equations in the rescaled time.** See the header. -/
theorem exists_reduced_time {q p : ℝ → Fin 3 → Pt} (hsol : IsSolution 1 (fun _ => 1) q p)
    (hcm : ∀ t, q t 0 + q t 1 + q t 2 = 0) :
    ∃ (θ : ℝ → ℝ) (y : ℝ → Fin 6 → ℝ) (ρ : ℝ → ℝ), StrictMono θ ∧ θ 0 = 0 ∧
      (∀ t, HasDerivAt θ (bigR (jacobiZ₁ q t) (jacobiZ₂ q t))⁻¹ t) ∧
      (∀ t, y (θ t)
        = (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).toVec) ∧
      (∀ t, ρ (θ t) = size (jacobiZ₁ q t) (jacobiZ₂ q t)) ∧
      (∀ t, HasDerivAt y (fieldVec (y (θ t))) (θ t)) ∧
      ∀ t, HasDerivAt ρ ((State.ofVec (y (θ t))).v * ρ (θ t)) (θ t) := by
  -- the pair (reduced state, size) moves along the field `(fieldVec w, v(w) r)` divided by `R`
  have h0 : ∀ t, jacobiZ₁ q t ≠ 0 := jacobiZ₁_ne_zero hsol
  have hRc : Continuous fun t => bigR (jacobiZ₁ q t) (jacobiZ₂ q t) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_bigR (hasDerivAt_jacobiZ₁ hsol t) (hasDerivAt_jacobiZ₂ hsol t) (h0 t)).continuousAt
  have hRpos : ∀ t, 0 < bigR (jacobiZ₁ q t) (jacobiZ₂ q t) := fun t => bigR_pos _ (h0 t)
  have hx : ∀ t ∈ (univ : Set ℝ), HasDerivAt
      (fun u => ((toState (jacobiZ₁ q u) (jacobiZ₂ q u) (jacobiZ₁ p u) (jacobiZ₂ p u)).toVec,
        size (jacobiZ₁ q u) (jacobiZ₂ q u)))
      ((bigR (jacobiZ₁ q t) (jacobiZ₂ q t))⁻¹ •
        (fun z : (Fin 6 → ℝ) × ℝ => (fieldVec z.1, (State.ofVec z.1).v * z.2))
          ((toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).toVec,
            size (jacobiZ₁ q t) (jacobiZ₂ q t))) t := by
    intro t _
    obtain ⟨h1, h2, h3⟩ := reduced_of_newton hsol hcm t
    have hv := hasDerivAt_toVec_of_complex
      (S := fun u => toState (jacobiZ₁ q u) (jacobiZ₂ q u) (jacobiZ₁ p u) (jacobiZ₂ p u)) h1 h2 h3
    have hs := hasDerivAt_size' (hasDerivAt_jacobiZ₁ hsol t) (hasDerivAt_jacobiZ₂ hsol t) (h0 t)
    have hpair := hv.prodMk hs
    convert hpair using 1
    all_goals try rfl
    simp only [Prod.smul_mk, smul_eq_mul, State.ofVec_toVec]
    congr 1
    rw [div_eq_inv_mul]
  obtain ⟨θ, Y, hmono, hθ0, hθd, hY, hYd⟩ := exists_time_change (E := (Fin 6 → ℝ) × ℝ)
    (F := fun z : (Fin 6 → ℝ) × ℝ => (fieldVec z.1, (State.ofVec z.1).v * z.2))
    isOpen_univ convex_univ (mem_univ (0 : ℝ)) hRc.continuousOn (fun t _ => hRpos t) hx
  refine ⟨θ, fun τ => (Y τ).1, fun τ => (Y τ).2, strictMonoOn_univ.mp hmono, hθ0,
    fun t => hθd t (mem_univ t), fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · show (Y (θ t)).1 = _
    rw [hY t (mem_univ t)]
  · show (Y (θ t)).2 = _
    rw [hY t (mem_univ t)]
  · exact (ContinuousLinearMap.fst ℝ (Fin 6 → ℝ) ℝ).hasFDerivAt.comp_hasDerivAt (θ t)
      (hYd t (mem_univ t))
  · exact (ContinuousLinearMap.snd ℝ (Fin 6 → ℝ) ℝ).hasFDerivAt.comp_hasDerivAt (θ t)
      (hYd t (mem_univ t))

end CollinearScattering
