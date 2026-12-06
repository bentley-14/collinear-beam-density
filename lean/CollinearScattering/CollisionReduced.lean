import CollinearScattering.CollisionAsymptotics
import CollinearScattering.Spiral
import CollinearScattering.Blowup

/-!
# From the gaps to the reduced variables at a triple collision of three unit masses

For three unit masses on a line with centre of mass at the origin, let `σ = g₀ + g₁` and
`ρ = g₀ - g₁` be the sum and the difference of the two gaps, with velocities `σ'`, `ρ'`. The
Jacobi vectors are `Z₁ = b0 σ`, `Z₂ = (a0 / 3) ρ` along the line, and the reduced state has

  `x = a0 ρ / (3 b0 σ)`,  `a = R̂ σ' / σ`,  `c = R̂ a0 ρ' / (3 b0 σ)`,  `y = b = d = 0`,

where `R̂ = r^(3/2)` and `r² = σ² / 2 + ρ² / 6`.

`reduced_limits`: if `σ`, `ρ`, `σ'`, `ρ'` have the asymptotics that `velocity_asymptotics` gives
for a solution between the Euler barriers (`k = 10`, `e₀ = e₁ = 1/2`), then as `t → 0⁺`

  `x → 0`,  `a → v_E`,  `c → 0`:

the reduced state tends to the Euler ejection point `E⁺`.

* `unitMass_eulerRay`: for three unit masses the Euler proportions are `1/2, 1/2` with `k = 10`.
* `toState_collinear`: the reduced state of real Jacobi vectors `b0 σ`, `(a0/3) ρ` with
  velocities `b0 σ'`, `(a0/3) ρ'` has exactly the coordinates above.
* `tendsto_Eplus_of_gapSolution`: **a solution of the gap equations of three unit masses
  between the Euler barriers has reduced state tending to the Euler ejection point `E⁺` as
  `t → 0⁺`.**

The existence of such a solution with prescribed gap velocities at infinity is proved in
`GapCollisionOrbit.lean` (`exists_gapSolution`, `exists_unit_collision_orbit`).
-/

open Set Filter Topology

namespace CollinearScattering.CollisionAsymptotics

open Reduced

private lemma tendsto_of_abs_sub_le {l : Filter ℝ} {f g : ℝ → ℝ} {L c : ℝ}
    (h : ∀ᶠ t in l, |f t - L| ≤ c * g t) (hg : Tendsto g l (𝓝 0)) : Tendsto f l (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun t => c * g t) l (𝓝 0) := by simpa using hg.const_mul c
  exact squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
    (h.mono fun t ht => by rwa [Real.norm_eq_abs]) h0

lemma tendsto_scaleR_zero {k : ℝ} : Tendsto (scaleR k) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (scaleR k) := by
    unfold scaleR
    exact (Real.continuous_rpow_const (by norm_num)).comp (by fun_prop)
  have h := hc.tendsto 0
  have e : scaleR k 0 = 0 := by
    unfold scaleR
    rw [show (9 * k / 2 * (0 : ℝ) ^ 2) = 0 by ring]
    exact Real.zero_rpow (by norm_num)
  rw [e] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- The limit of the scaled radial velocity is `v_E`. -/
lemma limit_value : √45 * √(1 / 2 : ℝ) * √(1 * √(1 / 2 : ℝ)) * (2 / 3) = vE := by
  have h45 : √(45 : ℝ) * √45 = 45 := Real.mul_self_sqrt (by norm_num)
  have hb : √(1 / 2 : ℝ) * √(1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have hbb : √(1 * √(1 / 2 : ℝ)) * √(1 * √(1 / 2 : ℝ)) = 1 * √(1 / 2 : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have h2 : √(1 / 2 : ℝ) = √2 / 2 := b0_eq
  unfold vE
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  symm
  calc √45 * √(1 / 2 : ℝ) * √(1 * √(1 / 2 : ℝ)) * (2 / 3)
        * (√45 * √(1 / 2 : ℝ) * √(1 * √(1 / 2 : ℝ)) * (2 / 3))
      = (√45 * √45) * (√(1 / 2 : ℝ) * √(1 / 2))
          * (√(1 * √(1 / 2 : ℝ)) * √(1 * √(1 / 2 : ℝ))) * (4 / 9) := by ring
    _ = 5 * √2 := by rw [h45, hb, hbb, h2]; ring

/-- **The reduced state of a collinear collision orbit tends to the Euler ejection point.** In
terms of the sum `σ` and the difference `ρ` of the two gaps of three unit masses: if
`|σ - R| ≤ 2 C R²`, `|ρ| ≤ 2 C R²`, `|σ' - R'| ≤ 6 K t / R`, `|ρ'| ≤ 6 K t / R` and `σ ≥ R` on
`(0, t₁]`, where `R` is the parabolic scale for `k = 10`, then the three nonzero reduced
coordinates tend to `0`, `v_E`, `0` as `t → 0⁺`. -/
theorem reduced_limits {σ ρ σ' ρ' : ℝ → ℝ} {t₁ C K : ℝ} (ht₁ : 0 < t₁) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hσR : ∀ t ∈ Ioc 0 t₁, scaleR 10 t ≤ σ t)
    (hσ : ∀ t ∈ Ioc 0 t₁, |σ t - scaleR 10 t| ≤ 2 * C * scaleR 10 t ^ 2)
    (hρ : ∀ t ∈ Ioc 0 t₁, |ρ t| ≤ 2 * C * scaleR 10 t ^ 2)
    (hσ' : ∀ t ∈ Ioc 0 t₁, |σ' t - 2 / 3 * scaleR 10 t / t| ≤ 6 * K * t / scaleR 10 t)
    (hρ' : ∀ t ∈ Ioc 0 t₁, |ρ' t| ≤ 6 * K * t / scaleR 10 t) :
    Tendsto (fun t => a0 * ρ t / (3 * b0 * σ t)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t => √(σ t ^ 2 / 2 + ρ t ^ 2 / 6) * √(√(σ t ^ 2 / 2 + ρ t ^ 2 / 6))
      * σ' t / σ t) (𝓝[>] 0) (𝓝 vE) ∧
    Tendsto (fun t => √(σ t ^ 2 / 2 + ρ t ^ 2 / 6) * √(√(σ t ^ 2 / 2 + ρ t ^ 2 / 6))
      * (a0 * ρ' t) / (3 * b0 * σ t)) (𝓝[>] 0) (𝓝 0) := by
  have hk : (0 : ℝ) < 10 := by norm_num
  have hR0 : Tendsto (scaleR 10) (𝓝[>] 0) (𝓝 0) := tendsto_scaleR_zero
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 t₁ := Ioc_mem_nhdsGT ht₁
  have ha0 := a0_pos
  have hb0 := b0_pos
  -- basic facts on `(0, t₁]`
  have hRpos : ∀ t ∈ Ioc 0 t₁, 0 < scaleR 10 t := fun t ht => scaleR_pos hk ht.1
  have hσpos : ∀ t ∈ Ioc 0 t₁, 0 < σ t := fun t ht => (hRpos t ht).trans_le (hσR t ht)
  have hcube : ∀ t ∈ Ioc 0 t₁, scaleR 10 t ^ 3 = 45 * t ^ 2 := by
    intro t ht
    have h := scaleR_cube hk ht.1
    linarith
  -- the three small quantities
  have hA : Tendsto (fun t => σ t / scaleR 10 t) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_of_abs_sub_le (c := 2 * C) (hev.mono fun t ht => ?_) hR0
    have hR := hRpos t ht
    have e : σ t / scaleR 10 t - 1 = (σ t - scaleR 10 t) / scaleR 10 t := by field_simp
    rw [e, abs_div, abs_of_pos hR, div_le_iff₀ hR]
    have h := hσ t ht
    nlinarith
  have hu : Tendsto (fun t => ρ t / σ t) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_abs_sub_le (c := 2 * C) (hev.mono fun t ht => ?_) hR0
    have hR := hRpos t ht
    have hs := hσpos t ht
    rw [sub_zero, abs_div, abs_of_pos hs, div_le_iff₀ hs]
    have h := hρ t ht
    have h2 : 2 * C * scaleR 10 t * scaleR 10 t ≤ 2 * C * scaleR 10 t * σ t :=
      mul_le_mul_of_nonneg_left (hσR t ht) (by positivity)
    nlinarith
  have hD : Tendsto (fun t => σ' t * t / scaleR 10 t) (𝓝[>] 0) (𝓝 (2 / 3)) := by
    refine tendsto_of_abs_sub_le (c := 6 * K / 45) (hev.mono fun t ht => ?_) hR0
    have hR := hRpos t ht
    have hc3 := hcube t ht
    have e : σ' t * t / scaleR 10 t - 2 / 3
        = (σ' t - 2 / 3 * scaleR 10 t / t) * (t / scaleR 10 t) := by
      have := ht.1.ne'
      field_simp
    rw [e, abs_mul, abs_of_pos (div_pos ht.1 hR)]
    have h := mul_le_mul_of_nonneg_right (hσ' t ht) (div_pos ht.1 hR).le
    have e2 : 6 * K * t / scaleR 10 t * (t / scaleR 10 t) = 6 * K / 45 * scaleR 10 t := by
      have : t ^ 2 = scaleR 10 t ^ 3 / 45 := by rw [hc3]; ring
      field_simp
      nlinarith [this]
    rw [e2] at h
    exact h
  -- the first coordinate
  refine ⟨?_, ?_, ?_⟩
  · have h := hu.const_mul (a0 / (3 * b0))
    rw [mul_zero] at h
    refine h.congr' (hev.mono fun t ht => ?_)
    have hs := (hσpos t ht).ne'
    field_simp
  · -- the second coordinate
    have hh : Tendsto (fun t => √(1 / 2 + (ρ t / σ t) ^ 2 / 6)) (𝓝[>] 0) (𝓝 (√(1 / 2 : ℝ))) := by
      have h1 : Tendsto (fun t => 1 / 2 + (ρ t / σ t) ^ 2 / 6) (𝓝[>] 0)
          (𝓝 (1 / 2 + (0 : ℝ) ^ 2 / 6)) := ((hu.pow 2).div_const 6).const_add (1 / 2)
      have h2 := (Real.continuous_sqrt.tendsto _).comp h1
      simpa [Function.comp_def] using h2
    have hAh : Tendsto (fun t => √(σ t / scaleR 10 t * √(1 / 2 + (ρ t / σ t) ^ 2 / 6)))
        (𝓝[>] 0) (𝓝 (√(1 * √(1 / 2 : ℝ)))) :=
      (Real.continuous_sqrt.tendsto _).comp (hA.mul hh)
    have hprod := ((hh.const_mul (√45)).mul hAh).mul hD
    rw [limit_value] at hprod
    refine hprod.congr' (hev.mono fun t ht => ?_)
    have hR := hRpos t ht
    have hs := hσpos t ht
    have hc3 := hcube t ht
    have htp := ht.1
    -- `√I = σ h`
    have hI : σ t ^ 2 / 2 + ρ t ^ 2 / 6 = σ t ^ 2 * (1 / 2 + (ρ t / σ t) ^ 2 / 6) := by
      field_simp
    have hsqI : √(σ t ^ 2 / 2 + ρ t ^ 2 / 6) = σ t * √(1 / 2 + (ρ t / σ t) ^ 2 / 6) := by
      rw [hI, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
    -- `√R R / t = √45`
    have h45 : √(scaleR 10 t) * scaleR 10 t / t = √45 := by
      symm
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
      have hsq : √(scaleR 10 t) * √(scaleR 10 t) = scaleR 10 t := Real.mul_self_sqrt hR.le
      have e : √(scaleR 10 t) * scaleR 10 t / t * (√(scaleR 10 t) * scaleR 10 t / t)
          = (√(scaleR 10 t) * √(scaleR 10 t)) * scaleR 10 t ^ 2 / t ^ 2 := by
        ring
      rw [e, hsq]
      have : scaleR 10 t * scaleR 10 t ^ 2 = scaleR 10 t ^ 3 := by ring
      rw [this, hc3]
      field_simp
    -- split the square root of `σ h = R (A h)`
    have hsplit : √(σ t * √(1 / 2 + (ρ t / σ t) ^ 2 / 6))
        = √(scaleR 10 t) * √(σ t / scaleR 10 t * √(1 / 2 + (ρ t / σ t) ^ 2 / 6)) := by
      rw [← Real.sqrt_mul hR.le]
      congr 1
      have hcancel : scaleR 10 t * (σ t / scaleR 10 t) = σ t := by field_simp
      rw [← mul_assoc, hcancel]
    show √45 * √(1 / 2 + (ρ t / σ t) ^ 2 / 6)
        * √(σ t / scaleR 10 t * √(1 / 2 + (ρ t / σ t) ^ 2 / 6)) * (σ' t * t / scaleR 10 t)
      = √(σ t ^ 2 / 2 + ρ t ^ 2 / 6) * √(√(σ t ^ 2 / 2 + ρ t ^ 2 / 6)) * σ' t / σ t
    rw [hsqI, hsplit, ← h45]
    field_simp
  · -- the third coordinate
    have hsq : Tendsto (fun t => √(scaleR 10 t / 45)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t => scaleR 10 t / 45) (𝓝[>] 0) (𝓝 (0 / 45)) := hR0.div_const 45
      have h2 := (Real.continuous_sqrt.tendsto _).comp h1
      rw [zero_div, Real.sqrt_zero] at h2
      exact h2
    -- eventually `R ≤ 1` and `2 C R ≤ 1`
    have hsmall1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), scaleR 10 t ≤ 1 :=
      hR0.eventually (ge_mem_nhds zero_lt_one)
    have hsmall2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 2 * C * scaleR 10 t ≤ 1 :=
      (hR0.const_mul (2 * C)).eventually (ge_mem_nhds (by norm_num))
    refine tendsto_of_abs_sub_le (c := a0 / (3 * b0) * (6 * K) * 2)
      ((hev.and (hsmall1.and hsmall2)).mono fun t ⟨ht, hsm1, hsm2⟩ => ?_) hsq
    have hR := hRpos t ht
    have hs := hσpos t ht
    have hc3 := hcube t ht
    have htp := ht.1
    rw [sub_zero]
    have hCR2 : 2 * C * scaleR 10 t ^ 2 ≤ scaleR 10 t := by
      have h := mul_le_mul_of_nonneg_right hsm2 hR.le
      have e : 2 * C * scaleR 10 t * scaleR 10 t = 2 * C * scaleR 10 t ^ 2 := by ring
      linarith
    -- `ρ² ≤ σ²`, hence `r² ≤ σ²`
    have hρσ : |ρ t| ≤ σ t := ((hρ t ht).trans hCR2).trans (hσR t ht)
    have hI : σ t ^ 2 / 2 + ρ t ^ 2 / 6 ≤ σ t ^ 2 := by
      have h : ρ t ^ 2 ≤ σ t ^ 2 := sq_le_sq' (by linarith [(abs_le.mp hρσ).1]) (abs_le.mp hρσ).2
      have h2 := sq_nonneg (σ t)
      linarith
    have hsqI : √(σ t ^ 2 / 2 + ρ t ^ 2 / 6) ≤ σ t := by
      have h := Real.sqrt_le_sqrt hI
      rwa [Real.sqrt_sq hs.le] at h
    have hσ4 : σ t ≤ 4 := by
      have h := (abs_le.mp (hσ t ht)).2
      linarith
    have hsqσ : √(σ t) ≤ 2 := by
      calc √(σ t) ≤ √4 := Real.sqrt_le_sqrt hσ4
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq2 : √(√(σ t ^ 2 / 2 + ρ t ^ 2 / 6)) ≤ 2 := (Real.sqrt_le_sqrt hsqI).trans hsqσ
    -- `t / R = √(R / 45)`
    have htR : t / scaleR 10 t = √(scaleR 10 t / 45) := by
      symm
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      have e : t / scaleR 10 t * (t / scaleR 10 t) = t ^ 2 / scaleR 10 t ^ 2 := by
        ring
      rw [e, eq_div_iff (by positivity)]
      linear_combination (1 / 45 : ℝ) * hc3
    have hρb : |ρ' t| ≤ 6 * K * √(scaleR 10 t / 45) := by
      have h := hρ' t ht
      have e : 6 * K * t / scaleR 10 t = 6 * K * (t / scaleR 10 t) := by ring
      rw [e, htR] at h
      exact h
    have e : √(σ t ^ 2 / 2 + ρ t ^ 2 / 6) * √(√(σ t ^ 2 / 2 + ρ t ^ 2 / 6)) * (a0 * ρ' t)
        / (3 * b0 * σ t)
        = (√(σ t ^ 2 / 2 + ρ t ^ 2 / 6) * √(√(σ t ^ 2 / 2 + ρ t ^ 2 / 6)) * a0 / (3 * b0 * σ t))
          * ρ' t := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    have hM : √(σ t ^ 2 / 2 + ρ t ^ 2 / 6) * √(√(σ t ^ 2 / 2 + ρ t ^ 2 / 6)) * a0 / (3 * b0 * σ t)
        ≤ 2 * a0 / (3 * b0) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : √(σ t ^ 2 / 2 + ρ t ^ 2 / 6) * √(√(σ t ^ 2 / 2 + ρ t ^ 2 / 6)) ≤ σ t * 2 :=
        mul_le_mul hsqI hsq2 (Real.sqrt_nonneg _) hs.le
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ a0 * (3 * b0) by positivity)
      linarith
    calc √(σ t ^ 2 / 2 + ρ t ^ 2 / 6) * √(√(σ t ^ 2 / 2 + ρ t ^ 2 / 6)) * a0 / (3 * b0 * σ t)
          * |ρ' t|
        ≤ 2 * a0 / (3 * b0) * (6 * K * √(scaleR 10 t / 45)) :=
          mul_le_mul hM hρb (abs_nonneg _) (by positivity)
      _ = a0 / (3 * b0) * (6 * K) * 2 * √(scaleR 10 t / 45) := by ring

/-! ## Three unit masses -/

/-- For three unit masses (`p_i = 2`, `q_i = 1`) the Euler proportions are `1/2, 1/2` and
`k = 10`. -/
theorem unitMass_eulerRay : EulerRay 2 1 2 1 (1 / 2) (1 / 2) 10 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_⟩ <;> (unfold gapForce; norm_num)

/-- The reduced state of a collinear configuration of three unit masses with centre of mass at
the origin, in terms of the sum `σ` and the difference `ρ` of the gaps. -/
theorem toState_collinear (σ ρ σ' ρ' : ℝ) (hσ : 0 < σ) :
    toState ((b0 * σ : ℝ) : ℂ) ((a0 / 3 * ρ : ℝ) : ℂ) ((b0 * σ' : ℝ) : ℂ) ((a0 / 3 * ρ' : ℝ) : ℂ)
      = ⟨a0 * ρ / (3 * b0 * σ), 0,
        √(σ ^ 2 / 2 + ρ ^ 2 / 6) * √(√(σ ^ 2 / 2 + ρ ^ 2 / 6)) * σ' / σ, 0,
        √(σ ^ 2 / 2 + ρ ^ 2 / 6) * √(√(σ ^ 2 / 2 + ρ ^ 2 / 6)) * (a0 * ρ') / (3 * b0 * σ), 0⟩ := by
  have hb := b0_pos.ne'
  have hs := hσ.ne'
  have hin : inertia ((b0 * σ : ℝ) : ℂ) ((a0 / 3 * ρ : ℝ) : ℂ) = σ ^ 2 / 2 + ρ ^ 2 / 6 := by
    unfold inertia
    rw [Complex.normSq_ofReal, Complex.normSq_ofReal]
    linear_combination (σ ^ 2) * b0_sq + (ρ ^ 2 / 9) * a0_sq
  have hbig : bigR ((b0 * σ : ℝ) : ℂ) ((a0 / 3 * ρ : ℝ) : ℂ)
      = √(σ ^ 2 / 2 + ρ ^ 2 / 6) * √(√(σ ^ 2 / 2 + ρ ^ 2 / 6)) := by
    unfold bigR size
    rw [hin]
  have h1 : (((a0 / 3 * ρ : ℝ) : ℂ) / ((b0 * σ : ℝ) : ℂ)) = ((a0 * ρ / (3 * b0 * σ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div]
    congr 1
    rw [div_eq_div_iff (mul_pos b0_pos hσ).ne' (mul_pos (mul_pos three_pos b0_pos) hσ).ne']
    ring
  have h2 : ((bigR ((b0 * σ : ℝ) : ℂ) ((a0 / 3 * ρ : ℝ) : ℂ) : ℝ) : ℂ) * ((b0 * σ' : ℝ) : ℂ)
      / ((b0 * σ : ℝ) : ℂ)
      = ((√(σ ^ 2 / 2 + ρ ^ 2 / 6) * √(√(σ ^ 2 / 2 + ρ ^ 2 / 6)) * σ' / σ : ℝ) : ℂ) := by
    rw [hbig, ← Complex.ofReal_mul, ← Complex.ofReal_div]
    congr 1
    field_simp
  have h3 : ((bigR ((b0 * σ : ℝ) : ℂ) ((a0 / 3 * ρ : ℝ) : ℂ) : ℝ) : ℂ) * ((a0 / 3 * ρ' : ℝ) : ℂ)
      / ((b0 * σ : ℝ) : ℂ)
      = ((√(σ ^ 2 / 2 + ρ ^ 2 / 6) * √(√(σ ^ 2 / 2 + ρ ^ 2 / 6)) * (a0 * ρ') / (3 * b0 * σ) : ℝ)
        : ℂ) := by
    rw [hbig, ← Complex.ofReal_mul, ← Complex.ofReal_div]
    congr 1
    rw [div_eq_div_iff (mul_pos b0_pos hσ).ne' (mul_pos (mul_pos three_pos b0_pos) hσ).ne']
    ring
  ext
  · show (((a0 / 3 * ρ : ℝ) : ℂ) / ((b0 * σ : ℝ) : ℂ)).re = _
    rw [h1, Complex.ofReal_re]
  · show (((a0 / 3 * ρ : ℝ) : ℂ) / ((b0 * σ : ℝ) : ℂ)).im = _
    rw [h1, Complex.ofReal_im]
  · show (((bigR ((b0 * σ : ℝ) : ℂ) ((a0 / 3 * ρ : ℝ) : ℂ) : ℝ) : ℂ) * ((b0 * σ' : ℝ) : ℂ)
      / ((b0 * σ : ℝ) : ℂ)).re = _
    rw [h2, Complex.ofReal_re]
  · show (((bigR ((b0 * σ : ℝ) : ℂ) ((a0 / 3 * ρ : ℝ) : ℂ) : ℝ) : ℂ) * ((b0 * σ' : ℝ) : ℂ)
      / ((b0 * σ : ℝ) : ℂ)).im = _
    rw [h2, Complex.ofReal_im]
  · show (((bigR ((b0 * σ : ℝ) : ℂ) ((a0 / 3 * ρ : ℝ) : ℂ) : ℝ) : ℂ) * ((a0 / 3 * ρ' : ℝ) : ℂ)
      / ((b0 * σ : ℝ) : ℂ)).re = _
    rw [h3, Complex.ofReal_re]
  · show (((bigR ((b0 * σ : ℝ) : ℂ) ((a0 / 3 * ρ : ℝ) : ℂ) : ℝ) : ℂ) * ((a0 / 3 * ρ' : ℝ) : ℂ)
      / ((b0 * σ : ℝ) : ℂ)).im = _
    rw [h3, Complex.ofReal_im]

/-- **Convergence to the Euler ejection point.** Let `g₀, g₁` be the gaps of three unit masses on
a line, solving the gap equations on `(0, T]` between the Euler barriers
`R/2 ≤ g_i ≤ (R + B t)/2`, `R = (45 t²)^(1/3)`. Then the reduced state of the motion (Jacobi
vectors `b0 (g₀ + g₁)` and `(a0/3)(g₀ - g₁)` along the line) tends to `E⁺` as `t → 0⁺`. -/
theorem tendsto_Eplus_of_gapSolution {g₀ g₁ v₀ v₁ : ℝ → ℝ} {T B : ℝ}
    (hsol : GapSolution 2 1 2 1 g₀ g₁ v₀ v₁ T) (hB : 0 < B) (hT : 0 < T)
    (hlow : ∀ t ∈ Ioc 0 T, 1 / 2 * scaleR 10 t ≤ g₀ t ∧ 1 / 2 * scaleR 10 t ≤ g₁ t)
    (hup : ∀ t ∈ Ioc 0 T,
      g₀ t ≤ 1 / 2 * (scaleR 10 t + B * t) ∧ g₁ t ≤ 1 / 2 * (scaleR 10 t + B * t)) :
    TendstoState (fun t => toState ((b0 * (g₀ t + g₁ t) : ℝ) : ℂ) ((a0 / 3 * (g₀ t - g₁ t) : ℝ) : ℂ)
      ((b0 * (v₀ t + v₁ t) : ℝ) : ℂ) ((a0 / 3 * (v₀ t - v₁ t) : ℝ) : ℂ)) (𝓝[>] 0) Eplus := by
  obtain ⟨t₁, ht₁, C, K, hC, hK, h⟩ :=
    velocity_asymptotics unitMass_eulerRay hsol hB hT hlow hup
  have hk : (0 : ℝ) < 10 := by norm_num
  have hsub : ∀ t, t ∈ Ioc 0 t₁ → t ∈ Ioc 0 T := fun t ht => ⟨ht.1, ht.2.trans ht₁.2⟩
  have hσpos : ∀ t ∈ Ioc 0 t₁, 0 < g₀ t + g₁ t := by
    intro t ht
    have h1 := hlow t (hsub t ht)
    have h2 := scaleR_pos hk ht.1
    linarith [h1.1, h1.2]
  obtain ⟨hx, ha, hc⟩ := reduced_limits (σ := fun t => g₀ t + g₁ t) (ρ := fun t => g₀ t - g₁ t)
    (σ' := fun t => v₀ t + v₁ t) (ρ' := fun t => v₀ t - v₁ t) ht₁.1 hC hK
    (fun t ht => by
      have h1 := hlow t (hsub t ht)
      show scaleR 10 t ≤ g₀ t + g₁ t
      linarith [h1.1, h1.2])
    (fun t ht => by
      obtain ⟨h0, h1, -, -⟩ := h t ht
      show |g₀ t + g₁ t - scaleR 10 t| ≤ 2 * C * scaleR 10 t ^ 2
      have e : g₀ t + g₁ t - scaleR 10 t
          = (g₀ t - 1 / 2 * scaleR 10 t) + (g₁ t - 1 / 2 * scaleR 10 t) := by ring
      rw [e]
      exact (abs_add_le _ _).trans (by linarith))
    (fun t ht => by
      obtain ⟨h0, h1, -, -⟩ := h t ht
      show |g₀ t - g₁ t| ≤ 2 * C * scaleR 10 t ^ 2
      have e : g₀ t - g₁ t
          = (g₀ t - 1 / 2 * scaleR 10 t) - (g₁ t - 1 / 2 * scaleR 10 t) := by ring
      rw [e]
      exact (abs_sub _ _).trans (by linarith))
    (fun t ht => by
      obtain ⟨-, -, h2, h3⟩ := h t ht
      show |v₀ t + v₁ t - 2 / 3 * scaleR 10 t / t| ≤ 6 * K * t / scaleR 10 t
      have e : v₀ t + v₁ t - 2 / 3 * scaleR 10 t / t
          = (v₀ t - 1 / 2 * (2 / 3 * scaleR 10 t / t))
            + (v₁ t - 1 / 2 * (2 / 3 * scaleR 10 t / t)) := by ring
      have e6 : 6 * K * t / scaleR 10 t
          = 3 * K * t / scaleR 10 t + 3 * K * t / scaleR 10 t := by ring
      rw [e, e6]
      exact (abs_add_le _ _).trans (add_le_add h2 h3))
    (fun t ht => by
      obtain ⟨-, -, h2, h3⟩ := h t ht
      show |v₀ t - v₁ t| ≤ 6 * K * t / scaleR 10 t
      have e : v₀ t - v₁ t
          = (v₀ t - 1 / 2 * (2 / 3 * scaleR 10 t / t))
            - (v₁ t - 1 / 2 * (2 / 3 * scaleR 10 t / t)) := by ring
      have e6 : 6 * K * t / scaleR 10 t
          = 3 * K * t / scaleR 10 t + 3 * K * t / scaleR 10 t := by ring
      rw [e, e6]
      exact (abs_sub _ _).trans (add_le_add h2 h3))
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 t₁ := Ioc_mem_nhdsGT ht₁.1
  have hstate : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      toState ((b0 * (g₀ t + g₁ t) : ℝ) : ℂ) ((a0 / 3 * (g₀ t - g₁ t) : ℝ) : ℂ)
        ((b0 * (v₀ t + v₁ t) : ℝ) : ℂ) ((a0 / 3 * (v₀ t - v₁ t) : ℝ) : ℂ)
      = ⟨a0 * (g₀ t - g₁ t) / (3 * b0 * (g₀ t + g₁ t)), 0,
        √((g₀ t + g₁ t) ^ 2 / 2 + (g₀ t - g₁ t) ^ 2 / 6)
          * √(√((g₀ t + g₁ t) ^ 2 / 2 + (g₀ t - g₁ t) ^ 2 / 6)) * (v₀ t + v₁ t) / (g₀ t + g₁ t),
        0,
        √((g₀ t + g₁ t) ^ 2 / 2 + (g₀ t - g₁ t) ^ 2 / 6)
          * √(√((g₀ t + g₁ t) ^ 2 / 2 + (g₀ t - g₁ t) ^ 2 / 6)) * (a0 * (v₀ t - v₁ t))
          / (3 * b0 * (g₀ t + g₁ t)), 0⟩ :=
    hev.mono fun t ht => toState_collinear _ _ _ _ (hσpos t ht)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hx.congr' (hstate.mono fun t ht => (congrArg State.x ht).symm)
  · exact tendsto_const_nhds.congr' (hstate.mono fun t ht => (congrArg State.y ht).symm)
  · exact ha.congr' (hstate.mono fun t ht => (congrArg State.a ht).symm)
  · exact tendsto_const_nhds.congr' (hstate.mono fun t ht => (congrArg State.b ht).symm)
  · exact hc.congr' (hstate.mono fun t ht => (congrArg State.c ht).symm)
  · exact tendsto_const_nhds.congr' (hstate.mono fun t ht => (congrArg State.d ht).symm)

end CollinearScattering.CollisionAsymptotics
