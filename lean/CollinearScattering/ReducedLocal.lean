import CollinearScattering.TimeChange

/-!
# The reduced flow along a solution on an interval

`JacobiForm.lean` and `TimeChange.lean` treat solutions of Newton's equations defined for all
time. Orbits that begin or end in triple collision are defined on a half-line only. This file has
the same statements for a solution on an open interval.

* `NewtonAt q p t`: Newton's equations for three unit masses hold at the time `t`, there is no
  collision at `t`, and the centre of mass is at the origin at `t`.
* `NewtonAt.reduced`: the reduced state moves along the reduced field divided by `R = r^(3/2)`.
* `exists_reduced_time_on`: on an open interval `I` on which `NewtonAt` holds there are a strictly
  increasing time `θ` with `θ' = 1/R` and curves `y`, `ρ` with `y (θ t)` the reduced state and
  `ρ (θ t)` the size at time `t`, and `y' = fieldVec y`, `ρ' = v(y) ρ` at every `θ t`.
-/

namespace CollinearScattering

open Set Filter Topology Reduced

/-- Newton's equations for three unit masses at one time, without collision and with centre of
mass at the origin. -/
structure NewtonAt (q p : ℝ → Fin 3 → Pt) (t : ℝ) : Prop where
  free : ∀ i j, i ≠ j → q t i ≠ q t j
  vel : ∀ i, HasDerivAt (fun s => q s i) (p t i) t
  newton : ∀ i, HasDerivAt (fun s => p s i) (accel 1 (fun _ => 1) (q t) i) t
  cm : q t 0 + q t 1 + q t 2 = 0

namespace NewtonAt

variable {q p : ℝ → Fin 3 → Pt} {t : ℝ}

lemma jacobi_A (h : NewtonAt q p t) :
    (a0 : ℂ) * jacobiZ₂ q t + b0 * jacobiZ₁ q t = toC (q t 1) - toC (q t 0) :=
  CollinearScattering.jacobi_A (q := fun _ => q t) (fun _ => h.cm) t

lemma jacobi_B (h : NewtonAt q p t) :
    (a0 : ℂ) * jacobiZ₂ q t - b0 * jacobiZ₁ q t = toC (q t 1) - toC (q t 2) :=
  CollinearScattering.jacobi_B (q := fun _ => q t) (fun _ => h.cm) t

lemma hasDerivAt_Z₁ (h : NewtonAt q p t) : HasDerivAt (jacobiZ₁ q) (jacobiZ₁ p t) t :=
  ((hasDerivAt_toC (h.vel 2)).sub (hasDerivAt_toC (h.vel 0))).const_mul _

lemma hasDerivAt_Z₂ (h : NewtonAt q p t) : HasDerivAt (jacobiZ₂ q) (jacobiZ₂ p t) t :=
  (hasDerivAt_toC (h.vel 1)).const_mul _

lemma hasDerivAt_V₁ (h : NewtonAt q p t) :
    HasDerivAt (jacobiZ₁ p) (jacobiForce₁ (jacobiZ₁ q t) (jacobiZ₂ q t)) t := by
  have h' := ((hasDerivAt_toC (h.newton 2)).sub (hasDerivAt_toC (h.newton 0))).const_mul
    (b0 : ℂ)
  show HasDerivAt (fun u => (b0 : ℂ) * (toC (p u 2) - toC (p u 0))) _ t
  convert h' using 1
  all_goals try rfl
  rw [jacobiForce₁_eq, h.jacobi_A, h.jacobi_B, toC_accel_two, toC_accel_zero]
  have e1 : pk (jacobiZ₁ q t) = pk (toC (q t 2) - toC (q t 0)) / (b0 : ℂ) ^ 2 :=
    pk_real_mul b0_pos _
  have e2 : pk (toC (q t 0) - toC (q t 2)) = -pk (toC (q t 2) - toC (q t 0)) := by
    rw [← pk_neg]; congr 1; ring
  rw [e1, e2, b0_sq_c]
  ring

lemma hasDerivAt_V₂ (h : NewtonAt q p t) :
    HasDerivAt (jacobiZ₂ p) (jacobiForce₂ (jacobiZ₁ q t) (jacobiZ₂ q t)) t := by
  have h' := (hasDerivAt_toC (h.newton 1)).const_mul (a0 : ℂ)
  show HasDerivAt (fun u => (a0 : ℂ) * toC (p u 1)) _ t
  convert h' using 1
  all_goals try rfl
  rw [jacobiForce₂_eq, h.jacobi_A, h.jacobi_B, toC_accel_one]
  have e2 : pk (toC (q t 0) - toC (q t 1)) = -pk (toC (q t 1) - toC (q t 0)) := by
    rw [← pk_neg]; congr 1; ring
  have e3 : pk (toC (q t 2) - toC (q t 1)) = -pk (toC (q t 1) - toC (q t 2)) := by
    rw [← pk_neg]; congr 1; ring
  rw [e2, e3]
  ring

lemma Z₁_ne_zero (h : NewtonAt q p t) : jacobiZ₁ q t ≠ 0 := by
  have h1 : toC (q t 2) - toC (q t 0) ≠ 0 :=
    sub_ne_zero.mpr fun h' => h.free 2 0 (by decide) (toC_injective h')
  have h2 : (b0 : ℂ) ≠ 0 := by exact_mod_cast b0_pos.ne'
  exact mul_ne_zero h2 h1

lemma A_ne_zero (h : NewtonAt q p t) : (a0 : ℂ) * jacobiZ₂ q t + b0 * jacobiZ₁ q t ≠ 0 := by
  rw [h.jacobi_A]
  exact sub_ne_zero.mpr fun h' => h.free 1 0 (by decide) (toC_injective h')

lemma B_ne_zero (h : NewtonAt q p t) : (a0 : ℂ) * jacobiZ₂ q t - b0 * jacobiZ₁ q t ≠ 0 := by
  rw [h.jacobi_B]
  exact sub_ne_zero.mpr fun h' => h.free 1 2 (by decide) (toC_injective h')

/-- **The reduced state moves along the reduced field divided by `R`.** -/
theorem reduced (h : NewtonAt q p t) :
    HasDerivAt
      (fun u => (toState (jacobiZ₁ q u) (jacobiZ₂ q u) (jacobiZ₁ p u) (jacobiZ₂ p u)).toVec)
      ((bigR (jacobiZ₁ q t) (jacobiZ₂ q t))⁻¹ •
        fieldVec (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).toVec) t := by
  obtain ⟨h1, h2, h3⟩ := hasDerivAt_toState h.hasDerivAt_Z₁ h.hasDerivAt_Z₂ h.hasDerivAt_V₁
    h.hasDerivAt_V₂ h.Z₁_ne_zero h.A_ne_zero h.B_ne_zero
  exact hasDerivAt_toVec_of_complex
    (S := fun u => toState (jacobiZ₁ q u) (jacobiZ₂ q u) (jacobiZ₁ p u) (jacobiZ₂ p u)) h1 h2 h3

end NewtonAt

/-- **Newton's equations in the rescaled time, on an interval.** -/
theorem exists_reduced_time_on {q p : ℝ → Fin 3 → Pt} {I : Set ℝ} (hI : IsOpen I)
    (hc : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hN : ∀ t ∈ I, NewtonAt q p t) :
    ∃ (θ : ℝ → ℝ) (y : ℝ → Fin 6 → ℝ) (ρ : ℝ → ℝ), StrictMonoOn θ I ∧ θ t₀ = 0 ∧
      (∀ t ∈ I, HasDerivAt θ (bigR (jacobiZ₁ q t) (jacobiZ₂ q t))⁻¹ t) ∧
      (∀ t ∈ I, y (θ t)
        = (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).toVec) ∧
      (∀ t ∈ I, ρ (θ t) = size (jacobiZ₁ q t) (jacobiZ₂ q t)) ∧
      (∀ t ∈ I, HasDerivAt y (fieldVec (y (θ t))) (θ t)) ∧
      ∀ t ∈ I, HasDerivAt ρ ((State.ofVec (y (θ t))).v * ρ (θ t)) (θ t) := by
  have h0 : ∀ t ∈ I, jacobiZ₁ q t ≠ 0 := fun t ht => (hN t ht).Z₁_ne_zero
  have hRc : ContinuousOn (fun t => bigR (jacobiZ₁ q t) (jacobiZ₂ q t)) I := fun t ht =>
    (hasDerivAt_bigR (hN t ht).hasDerivAt_Z₁ (hN t ht).hasDerivAt_Z₂
      (h0 t ht)).continuousAt.continuousWithinAt
  have hRpos : ∀ t ∈ I, 0 < bigR (jacobiZ₁ q t) (jacobiZ₂ q t) := fun t ht => bigR_pos _ (h0 t ht)
  have hx : ∀ t ∈ I, HasDerivAt
      (fun u => ((toState (jacobiZ₁ q u) (jacobiZ₂ q u) (jacobiZ₁ p u) (jacobiZ₂ p u)).toVec,
        size (jacobiZ₁ q u) (jacobiZ₂ q u)))
      ((bigR (jacobiZ₁ q t) (jacobiZ₂ q t))⁻¹ •
        (fun z : (Fin 6 → ℝ) × ℝ => (fieldVec z.1, (State.ofVec z.1).v * z.2))
          ((toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).toVec,
            size (jacobiZ₁ q t) (jacobiZ₂ q t))) t := by
    intro t ht
    have hv := (hN t ht).reduced
    have hs := hasDerivAt_size' (hN t ht).hasDerivAt_Z₁ (hN t ht).hasDerivAt_Z₂ (h0 t ht)
    have hpair := hv.prodMk hs
    convert hpair using 1
    all_goals try rfl
    simp only [Prod.smul_mk, smul_eq_mul, State.ofVec_toVec]
    congr 1
    rw [div_eq_inv_mul]
  obtain ⟨θ, Y, hmono, hθ0, hθd, hY, hYd⟩ := exists_time_change (E := (Fin 6 → ℝ) × ℝ)
    (F := fun z : (Fin 6 → ℝ) × ℝ => (fieldVec z.1, (State.ofVec z.1).v * z.2))
    hI hc ht₀ hRc hRpos hx
  refine ⟨θ, fun τ => (Y τ).1, fun τ => (Y τ).2, hmono, hθ0, hθd, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · show (Y (θ t)).1 = _
    rw [hY t ht]
  · show (Y (θ t)).2 = _
    rw [hY t ht]
  · exact (ContinuousLinearMap.fst ℝ (Fin 6 → ℝ) ℝ).hasFDerivAt.comp_hasDerivAt (θ t) (hYd t ht)
  · exact (ContinuousLinearMap.snd ℝ (Fin 6 → ℝ) ℝ).hasFDerivAt.comp_hasDerivAt (θ t) (hYd t ht)

end CollinearScattering
