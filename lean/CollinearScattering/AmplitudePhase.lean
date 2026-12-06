import CollinearScattering.Deflection

/-!
# Amplitude and phase of a spiral coordinate along a passage

This file gives the leading terms of the bending coordinate during a passage near the Euler
point. The bending coordinate `z` satisfies, in a suitable frame,
`z' = λ z + e(t)` with a complex number `λ` (rate and frequency of the spiral) and an error
`|e(t)| ≤ η(t) |z(t)|` whose coefficient `η` is integrable along the passage, uniformly in the
passage time (`PassageBVP.abs_integral_along_passage_le`).

* `norm_le_exp_integral`: if `|f'| ≤ η |f|` on `[0, T]` then
  `|f(t)| ≤ |f(0)| exp(∫₀ᵗ η)` and `|f(t) - f(0)| ≤ |f(0)| (exp(∫₀ᵗ η) - 1)`.
  This is Grönwall's inequality with a time-dependent rate.
* `amplitude_phase`: hence `|e^{-λ t} z(t) - z(0)| ≤ |z(0)| (exp(∫₀ᵗ η) - 1)`: up to a relative
  error controlled by `∫ η`, the coordinate is `e^{λ t} z(0)`, in modulus and in argument.
-/

namespace CollinearScattering

open Set Filter Topology MeasureTheory

section gronwall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Grönwall's inequality with a time-dependent rate.** -/
theorem norm_le_exp_integral {f f' : ℝ → E} {η : ℝ → ℝ} {T : ℝ}
    (hη : Continuous η) (hη0 : ∀ t ∈ Icc 0 T, 0 ≤ η t)
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Icc 0 T, ‖f' t‖ ≤ η t * ‖f t‖) :
    ∀ t ∈ Icc 0 T, ‖f t‖ ≤ ‖f 0‖ * Real.exp (∫ x in (0 : ℝ)..t, η x) ∧
      ‖f t - f 0‖ ≤ ‖f 0‖ * (Real.exp (∫ x in (0 : ℝ)..t, η x) - 1) := by
  have hH : ∀ t, HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, η x) (η t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hη.intervalIntegrable _ _)
      (hη.stronglyMeasurableAtFilter _ _) hη.continuousAt
  -- the bound for the norm, by comparison with a slightly larger function
  have hnorm : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ ‖f 0‖ * Real.exp (∫ x in (0 : ℝ)..t, η x) := by
    intro t ht
    have hε : ∀ ε : ℝ, 0 < ε →
        ‖f t‖ ≤ (‖f 0‖ + ε) * Real.exp ((∫ x in (0 : ℝ)..t, η x) + ε * t) := by
      intro ε hε
      have hBd : ∀ s, HasDerivAt
          (fun s => (‖f 0‖ + ε) * Real.exp ((∫ x in (0 : ℝ)..s, η x) + ε * s))
          ((‖f 0‖ + ε) * (Real.exp ((∫ x in (0 : ℝ)..s, η x) + ε * s) * (η s + ε))) s := by
        intro s
        have h1 : HasDerivAt (fun s => (∫ x in (0 : ℝ)..s, η x) + ε * s) (η s + ε) s := by
          have h2 : HasDerivAt (fun s : ℝ => ε * s) ε s := by
            simpa using (hasDerivAt_id s).const_mul ε
          exact (hH s).add h2
        exact (h1.exp).const_mul _
      have key := image_norm_le_of_norm_deriv_right_lt_deriv_boundary'
        (f := f) (f' := f') (a := 0) (b := t)
        (B := fun s => (‖f 0‖ + ε) * Real.exp ((∫ x in (0 : ℝ)..s, η x) + ε * s))
        (B' := fun s => (‖f 0‖ + ε) * (Real.exp ((∫ x in (0 : ℝ)..s, η x) + ε * s) * (η s + ε)))
        (fun s hs => (hf s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
        (fun s hs => (hf s ⟨hs.1, hs.2.le.trans ht.2⟩).hasDerivWithinAt)
        (by simp [hε.le])
        (fun s _ => (hBd s).continuousAt.continuousWithinAt)
        (fun s _ => (hBd s).hasDerivWithinAt)
        (fun s hs heq => by
          have hsI : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans ht.2⟩
          have hpos : 0 < (‖f 0‖ + ε) * Real.exp ((∫ x in (0 : ℝ)..s, η x) + ε * s) :=
            mul_pos (by have := norm_nonneg (f 0); linarith) (Real.exp_pos _)
          have h3 := hb s hsI
          rw [heq] at h3
          have h4 : η s * ((‖f 0‖ + ε) * Real.exp ((∫ x in (0 : ℝ)..s, η x) + ε * s))
              < (‖f 0‖ + ε) * (Real.exp ((∫ x in (0 : ℝ)..s, η x) + ε * s) * (η s + ε)) := by
            nlinarith
          exact lt_of_le_of_lt h3 h4)
      exact key (right_mem_Icc.mpr ht.1)
    have hlim : Tendsto (fun ε : ℝ => (‖f 0‖ + ε) * Real.exp ((∫ x in (0 : ℝ)..t, η x) + ε * t))
        (𝓝[>] 0) (𝓝 (‖f 0‖ * Real.exp (∫ x in (0 : ℝ)..t, η x))) := by
      have hc : Continuous fun ε : ℝ =>
          (‖f 0‖ + ε) * Real.exp ((∫ x in (0 : ℝ)..t, η x) + ε * t) :=
        (continuous_const.add continuous_id).mul
          (Real.continuous_exp.comp (continuous_const.add (continuous_id.mul continuous_const)))
      have h5 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using h5
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε'
    exact hε ε hε'
  intro t ht
  refine ⟨hnorm t ht, ?_⟩
  -- the bound for the increment, by integrating the bound of the derivative
  have hBd : ∀ s, HasDerivAt (fun s => ‖f 0‖ * Real.exp (∫ x in (0 : ℝ)..s, η x))
      (‖f 0‖ * (Real.exp (∫ x in (0 : ℝ)..s, η x) * η s)) s := fun s =>
    ((hH s).exp).const_mul _
  have key := norm_sub_le_of_norm_deriv_le (f := f) (f' := f')
    (B := fun s => ‖f 0‖ * Real.exp (∫ x in (0 : ℝ)..s, η x))
    (B' := fun s => ‖f 0‖ * (Real.exp (∫ x in (0 : ℝ)..s, η x) * η s)) ht.1
    (fun s hs => hf s ⟨hs.1, hs.2.trans ht.2⟩) (fun s _ => hBd s)
    (fun s hs => by
      have hsI : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
      calc ‖f' s‖ ≤ η s * ‖f s‖ := hb s hsI
        _ ≤ η s * (‖f 0‖ * Real.exp (∫ x in (0 : ℝ)..s, η x)) :=
          mul_le_mul_of_nonneg_left (hnorm s hsI) (hη0 s hsI)
        _ = ‖f 0‖ * (Real.exp (∫ x in (0 : ℝ)..s, η x) * η s) := by ring)
  simp only [intervalIntegral.integral_same, Real.exp_zero, mul_one] at key
  calc ‖f t - f 0‖ ≤ ‖f 0‖ * Real.exp (∫ x in (0 : ℝ)..t, η x) - ‖f 0‖ := key
    _ = ‖f 0‖ * (Real.exp (∫ x in (0 : ℝ)..t, η x) - 1) := by ring

end gronwall

/-- **Amplitude and phase of a spiral coordinate.** If `z' = λ z + e` with `|e| ≤ η |z|` on
`[0, T]`, then `e^{-λ t} z(t)` stays within `|z(0)| (exp(∫₀ᵗ η) - 1)` of `z(0)`. -/
theorem amplitude_phase {z e : ℝ → ℂ} {lam : ℂ} {η : ℝ → ℝ} {T : ℝ}
    (hη : Continuous η) (hη0 : ∀ t ∈ Icc 0 T, 0 ≤ η t)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (lam * z t + e t) t)
    (he : ∀ t ∈ Icc 0 T, ‖e t‖ ≤ η t * ‖z t‖) :
    ∀ t ∈ Icc 0 T, ‖Complex.exp (-lam * t) * z t - z 0‖
      ≤ ‖z 0‖ * (Real.exp (∫ x in (0 : ℝ)..t, η x) - 1) := by
  have hexp : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (-lam * t))
      (Complex.exp (-lam * t) * -lam) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => -lam * (t : ℂ)) (-lam) t := by
      have h2 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using h2.const_mul (-lam)
    exact h1.cexp
  have hζ : ∀ t ∈ Icc 0 T, HasDerivAt (fun t : ℝ => Complex.exp (-lam * t) * z t)
      (Complex.exp (-lam * t) * e t) t := by
    intro t ht
    have h3 := (hexp t).mul (hz t ht)
    refine h3.congr_deriv ?_
    ring
  have hb : ∀ t ∈ Icc 0 T, ‖Complex.exp (-lam * t) * e t‖
      ≤ η t * ‖Complex.exp (-lam * t) * z t‖ := by
    intro t ht
    rw [norm_mul, norm_mul]
    calc ‖Complex.exp (-lam * t)‖ * ‖e t‖ ≤ ‖Complex.exp (-lam * t)‖ * (η t * ‖z t‖) :=
          mul_le_mul_of_nonneg_left (he t ht) (norm_nonneg _)
      _ = η t * (‖Complex.exp (-lam * t)‖ * ‖z t‖) := by ring
  intro t ht
  have key := (norm_le_exp_integral (f := fun t : ℝ => Complex.exp (-lam * t) * z t)
    (f' := fun t : ℝ => Complex.exp (-lam * t) * e t) hη hη0 hζ hb t ht).2
  simpa using key

end CollinearScattering
