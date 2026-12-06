import CollinearScattering.BeamDerivative
import CollinearScattering.HalfLine

/-!
# Existence of the Jacobi fields of the beam

Entry of the beam: the existence of the Jacobi field that is a hypothesis of
`BeamDerivative.beam_taylor`.

Let `q` be a curve of configurations on the past half-line whose mutual distances grow at least
like `κ (R + |t|)` (a solution with prescribed incoming velocities has this property). For every
displacement `h` of the configuration at time `0`:

* `exists_jacobi_field`: there is a solution `Y` of the linearized equation
  `Y'' = accelD G m (q t) (Y t)` on `t ≤ 0` with `Y 0 = h` and `Y' → 0` in the past;
* `jacobi_unique`: it is unique, and `jacobi_bounds`: `|Y t| ≤ 2 |h| (1 + |t|)`,
  `|Y' t| ≤ 2 lipK |h| / R`;
* `exists_beam_derivative`: hence there is a linear map `D` with `|D h| ≤ 2 lipK |h| / R` such
  that every solution `(q', p')` with the same incoming velocities as a solution `(q, p)` satisfies
  `|p' 0 - p 0 - D (q' 0 - q 0)| ≤ 2 taylorK |q' 0 - q 0|² / R`.

The last statement says that the beam, as a graph `p = η(q)` over the configurations at a far
time, is differentiable at every point with a quadratic remainder whose constant depends only
on the separation. The proof of existence is the contraction of `HalfLine.lean`, for a linear
equation.
-/

open Filter Topology Set
open scoped BoundedContinuousFunction NNReal

namespace CollinearScattering

section kernel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem pairKernelD_smul (u k : F) (c : ℝ) : pairKernelD u (c • k) = c • pairKernelD u k := by
  unfold pairKernelD
  rw [inner_smul_right]
  module

theorem continuous_pairKernelD {A B : ℝ → F} (hA : Continuous A) (hB : Continuous B)
    (h0 : ∀ u, A u ≠ 0) : Continuous fun u => pairKernelD (A u) (B u) := by
  have hn : Continuous fun u => ‖A u‖⁻¹ := hA.norm.inv₀ fun u => norm_ne_zero_iff.mpr (h0 u)
  have hw : Continuous fun u => ‖A u‖⁻¹ • A u := hn.smul hA
  have hin : Continuous fun u => (inner ℝ (‖A u‖⁻¹ • A u) (B u) : ℝ) := hw.inner hB
  show Continuous fun u => (‖A u‖⁻¹) ^ 3 •
    (B u - (3 * (inner ℝ (‖A u‖⁻¹ • A u) (B u) : ℝ)) • (‖A u‖⁻¹ • A u))
  exact (hn.pow 3).smul (hB.sub ((continuous_const.mul hin).smul hw))

end kernel

variable {n : ℕ} {G κ R : ℝ} {m : Fin n → ℝ}

theorem accelD_add (G : ℝ) (m : Fin n → ℝ) (q h h' : Fin n → Pt) :
    accelD G m q (h + h') = accelD G m q h + accelD G m q h' := by
  funext i
  simp only [accelD, Pi.add_apply]
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp
  · rw [← smul_add]
    congr 1
    have e : h j + h' j - (h i + h' i) = (h j - h i) + (h' j - h' i) := by abel
    rw [e, pairKernelD_add]

theorem accelD_smul (G : ℝ) (m : Fin n → ℝ) (q h : Fin n → Pt) (c : ℝ) :
    accelD G m q (c • h) = c • accelD G m q h := by
  funext i
  simp only [accelD, Pi.smul_apply]
  rw [smul_comm c G, Finset.smul_sum (r := c)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp
  · rw [← smul_sub, pairKernelD_smul, smul_comm]

theorem continuous_accelD_comp {γ η : ℝ → Fin n → Pt} (hγ : Continuous γ) (hη : Continuous η)
    (hd : ∀ u i j, i ≠ j → γ u j - γ u i ≠ 0) :
    Continuous fun u => accelD G m (γ u) (η u) := by
  refine continuous_pi fun i => ?_
  show Continuous fun u => G • ∑ j, if j = i then 0
    else m j • pairKernelD (γ u j - γ u i) (η u j - η u i)
  refine Continuous.const_smul (continuous_finsetSum _ fun j _ => ?_) G
  by_cases h : j = i
  · simp only [if_pos h]
    exact continuous_const
  · simp only [if_neg h]
    have hA : Continuous fun u => γ u j - γ u i :=
      ((continuous_apply j).comp hγ).sub ((continuous_apply i).comp hγ)
    have hB : Continuous fun u => η u j - η u i :=
      ((continuous_apply j).comp hη).sub ((continuous_apply i).comp hη)
    exact (continuous_pairKernelD hA hB fun u => hd u i j (Ne.symm h)).const_smul (m j)

/-- The linearized force along a separated curve is bounded like `|w| / (R + |t|)³`. -/
theorem norm_accelD_sol_le (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 0 < R)
    {x w : Fin n → Pt} {t : ℝ} (hsep : ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖x j - x i‖) :
    ‖accelD G m x w‖ ≤ lipK G κ m * ‖w‖ * ((R + |t|) ^ 3)⁻¹ := by
  have ht : 0 ≤ |t| := abs_nonneg t
  have hpos : 0 < R + |t| := by positivity
  have h1 := norm_accelD_le (G := G) (m := m) (q := x) (h := w) (r := κ * (R + |t|)) hG hm
    (by positivity) hsep
  have e : G * (∑ j, m j) * (8 * ‖w‖ / (κ * (R + |t|)) ^ 3)
      = lipK G κ m * ‖w‖ * ((R + |t|) ^ 3)⁻¹ := by
    unfold lipK
    have h3 : R + |t| ≠ 0 := hpos.ne'
    have h4 : κ ≠ 0 := hκ.ne'
    field_simp
  rw [e] at h1
  exact h1

/-! ## Uniqueness and bounds -/

/-- Bounds for a Jacobi field with velocity tending to zero in the past. -/
theorem jacobi_bounds {q Y Y' : ℝ → Fin n → Pt} (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ)
    (hR : 1 ≤ R)
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hL : 4 * lipK G κ m ≤ R)
    (hY : ∀ t, t ≤ 0 → HasDerivAt Y (Y' t) t)
    (hY' : ∀ t, t ≤ 0 → HasDerivAt Y' (accelD G m (q t) (Y t)) t)
    (hlim : Tendsto Y' atBot (𝓝 0)) :
    (∀ t, t ≤ 0 → ‖Y t‖ ≤ 2 * ‖Y 0‖ * (1 + |t|)) ∧
    (∀ t, t ≤ 0 → ‖Y' t‖ ≤ 2 * lipK G κ m * ‖Y 0‖ / R) := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hLk := lipK_nonneg (m := m) hG hm hκ
  have h1 := halfline_apriori (e := Y) (e' := Y') (f := fun t => accelD G m (q t) (Y t))
    (K := lipK G κ m) (c := 0) (R := R) hLk le_rfl hR hL hY hY'
    (fun t ht => by
      have h := norm_accelD_sol_le (G := G) (m := m) (w := Y t) hG hm hκ hR0 (hsep t ht)
      simpa using h) hlim
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have h := h1.1 t ht
    simpa using h
  · have h := h1.2.1 t ht
    have e : (lipK G κ m * (2 * ‖Y 0‖ + 2 * 0 / R) + 0) / R = 2 * lipK G κ m * ‖Y 0‖ / R := by
      ring
    rw [e] at h
    exact h

/-- **Uniqueness of the Jacobi field** with given value at time `0` and velocity tending to
zero in the past. -/
theorem jacobi_unique {q Y Y' W W' : ℝ → Fin n → Pt} (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    (hκ : 0 < κ) (hR : 1 ≤ R)
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hL : 4 * lipK G κ m ≤ R)
    (hY : ∀ t, t ≤ 0 → HasDerivAt Y (Y' t) t)
    (hY' : ∀ t, t ≤ 0 → HasDerivAt Y' (accelD G m (q t) (Y t)) t)
    (hlim : Tendsto Y' atBot (𝓝 0))
    (hW : ∀ t, t ≤ 0 → HasDerivAt W (W' t) t)
    (hW' : ∀ t, t ≤ 0 → HasDerivAt W' (accelD G m (q t) (W t)) t)
    (hlimW : Tendsto W' atBot (𝓝 0)) (h0 : Y 0 = W 0) :
    ∀ t, t ≤ 0 → Y t = W t ∧ Y' t = W' t := by
  have hb := jacobi_bounds (q := q) (Y := fun t => Y t - W t) (Y' := fun t => Y' t - W' t)
    hG hm hκ hR hsep hL (fun t ht => (hY t ht).sub (hW t ht))
    (fun t ht => by
      have h := (hY' t ht).sub (hW' t ht)
      rwa [← accelD_sub] at h)
    (by simpa using hlim.sub hlimW)
  have e0 : Y 0 - W 0 = 0 := by rw [h0, sub_self]
  intro t ht
  constructor
  · have h := hb.1 t ht
    simp only [e0, norm_zero, mul_zero, zero_mul] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  · have h := hb.2 t ht
    simp only [e0, norm_zero, mul_zero, zero_div] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-! ## Existence -/

section existence

variable {q : ℝ → Fin n → Pt}

/-- The linearized force along the trial field `(1 + |t|) ζ`, evaluated at time `-|t|`. -/
noncomputable def jForce (G : ℝ) (m : Fin n → ℝ) (q : ℝ → Fin n → Pt)
    (ζ : ℝ →ᵇ (Fin n → Pt)) (t : ℝ) : Fin n → Pt :=
  accelD G m (q (-|t|)) ((1 + |t|) • ζ (-|t|))

theorem jForce_sub (ζ ζ' : ℝ →ᵇ (Fin n → Pt)) (t : ℝ) :
    jForce G m q ζ t - jForce G m q ζ' t = jForce G m q (ζ - ζ') t := by
  unfold jForce
  rw [← accelD_sub, ← smul_sub]
  rfl

theorem continuous_jForce (hκ : 0 < κ) (hR : 1 ≤ R) (hqc : ContinuousOn q (Iic 0))
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (ζ : ℝ →ᵇ (Fin n → Pt)) : Continuous (jForce G m q ζ) := by
  have hγ : Continuous fun t : ℝ => q (-|t|) :=
    hqc.comp_continuous continuous_abs.neg (fun t => by simp)
  have hη : Continuous fun t : ℝ => (1 + |t|) • ζ (-|t|) :=
    (continuous_const.add continuous_abs).smul (ζ.continuous.comp continuous_abs.neg)
  refine continuous_accelD_comp hγ hη fun t i j hij h0 => ?_
  have h1 := hsep (-|t|) (by simp) i j hij
  rw [h0, norm_zero] at h1
  have h2 : 0 < κ * (R + |(-|t|)|) := by
    have := abs_nonneg (-|t|)
    have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
    positivity
  linarith

theorem norm_jForce_le (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 1 ≤ R)
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (ζ : ℝ →ᵇ (Fin n → Pt)) (t : ℝ) :
    ‖jForce G m q ζ t‖ ≤ lipK G κ m * ‖ζ‖ * ((R + |t|) ^ 2)⁻¹ := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hLk := lipK_nonneg (m := m) hG hm hκ
  have ht : 0 ≤ |t| := abs_nonneg t
  have hpos : 0 < R + |t| := by positivity
  have hs : ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q (-|t|) j - q (-|t|) i‖ := fun i j hij => by
    have h := hsep (-|t|) (by simp) i j hij
    rwa [abs_neg, abs_abs] at h
  have h1 := norm_accelD_sol_le (G := G) (m := m) (w := (1 + |t|) • ζ (-|t|)) hG hm hκ hR0 hs
  have hw : ‖(1 + |t|) • ζ (-|t|)‖ ≤ (R + |t|) * ‖ζ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith) (ζ.norm_coe_le_norm _) (norm_nonneg _) hpos.le
  calc ‖jForce G m q ζ t‖ ≤ lipK G κ m * ‖(1 + |t|) • ζ (-|t|)‖ * ((R + |t|) ^ 3)⁻¹ := h1
    _ ≤ lipK G κ m * ((R + |t|) * ‖ζ‖) * ((R + |t|) ^ 3)⁻¹ := by gcongr
    _ = lipK G κ m * ‖ζ‖ * ((R + |t|) ^ 2)⁻¹ := by
        have h3 : R + |t| ≠ 0 := hpos.ne'
        field_simp

/-- `ξ` is the image of `ζ`: `(1 + |t|) ξ t = h + Z t` with `Z'' = jForce ζ`, `Z 0 = 0`,
`Z' → 0` in the past. -/
def IsJImage (G : ℝ) (m : Fin n → ℝ) (q : ℝ → Fin n → Pt) (h : Fin n → Pt)
    (ζ ξ : ℝ →ᵇ (Fin n → Pt)) : Prop :=
  ∃ V Z : ℝ → (Fin n → Pt), (∀ t, HasDerivAt V (jForce G m q ζ t) t) ∧
    (∀ t, HasDerivAt Z (V t) t) ∧ Z 0 = 0 ∧ Tendsto V atBot (𝓝 0) ∧
    ∀ t, (1 + |t|) • ξ t = h + Z t

theorem exists_jImage (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 1 ≤ R)
    (hqc : ContinuousOn q (Iic 0))
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (h : Fin n → Pt) (ζ : ℝ →ᵇ (Fin n → Pt)) :
    ∃ ξ : ℝ →ᵇ (Fin n → Pt), IsJImage G m q h ζ ξ := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hLk := lipK_nonneg (m := m) hG hm hκ
  have hc : 0 ≤ lipK G κ m * ‖ζ‖ := mul_nonneg hLk (norm_nonneg _)
  obtain ⟨V, Z, hV, hZ, hZ0, hbot, -⟩ :=
    exists_primitives (continuous_jForce (G := G) (m := m) hκ hR hqc hsep ζ) hR
      (norm_jForce_le hG hm hκ hR hsep ζ)
  have hVb : ∀ t, ‖V t‖ ≤ 2 * (lipK G κ m * ‖ζ‖) / R :=
    norm_le_of_deriv_decay hc hR0 hV (norm_jForce_le hG hm hκ hR hsep ζ) hbot
  have hZb := norm_le_mul_abs_of_deriv_le hZ hVb hZ0
  have hK0 : 0 ≤ 2 * (lipK G κ m * ‖ζ‖) / R := by positivity
  have hZc : Continuous Z := continuous_iff_continuousAt.2 fun t => (hZ t).continuousAt
  have hcont : Continuous fun t : ℝ => (1 + |t|)⁻¹ • (h + Z t) :=
    ((continuous_const.add continuous_abs).inv₀ fun t => by show (1 + |t|) ≠ 0; positivity).smul
      (continuous_const.add hZc)
  have hbound : ∀ t : ℝ, ‖(1 + |t|)⁻¹ • (h + Z t)‖ ≤ ‖h‖ + 2 * (lipK G κ m * ‖ζ‖) / R := by
    intro t
    have ht : 0 ≤ |t| := abs_nonneg t
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    have h1 := hZb t
    have h2 := norm_add_le h (Z t)
    nlinarith [norm_nonneg h, mul_nonneg (norm_nonneg h) ht]
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hcont _ hbound,
    V, Z, hV, hZ, hZ0, hbot, fun t => ?_⟩
  have ht : (1 + |t|) ≠ 0 := by positivity
  simp [smul_smul, ht]

theorem jImage_dist_le (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 1 ≤ R)
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hL : 4 * lipK G κ m ≤ R) {h : Fin n → Pt} {ζ ζ' ξ ξ' : ℝ →ᵇ (Fin n → Pt)}
    (hi : IsJImage G m q h ζ ξ) (hi' : IsJImage G m q h ζ' ξ') :
    dist ξ ξ' ≤ 2⁻¹ * dist ζ ζ' := by
  obtain ⟨V, Z, hV, hZ, hZ0, hbot, hξ⟩ := hi
  obtain ⟨V', Z', hV', hZ', hZ0', hbot', hξ'⟩ := hi'
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hLk := lipK_nonneg (m := m) hG hm hκ
  have hd : 0 ≤ dist ζ ζ' := dist_nonneg
  have hWlim : Tendsto (fun t => V t - V' t) atBot (𝓝 0) := by
    simpa using hbot.sub hbot'
  have hWb : ∀ t, ‖V t - V' t‖ ≤ 2 * (lipK G κ m * dist ζ ζ') / R :=
    norm_le_of_deriv_decay (W := fun t => V t - V' t) (mul_nonneg hLk hd) hR0
      (fun t => (hV t).sub (hV' t))
      (fun t => by
        rw [jForce_sub, dist_eq_norm]
        exact norm_jForce_le hG hm hκ hR hsep (ζ - ζ') t) hWlim
  have hYb := norm_le_mul_abs_of_deriv_le (Z := fun t => Z t - Z' t)
    (fun t => (hZ t).sub (hZ' t)) hWb (by simp [hZ0, hZ0'])
  have hK : 2 * (lipK G κ m * dist ζ ζ') / R ≤ 2⁻¹ * dist ζ ζ' := by
    rw [div_le_iff₀ hR0]
    nlinarith
  refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_
  have ht : 0 ≤ |t| := abs_nonneg t
  have e : (1 + |t|) • (ξ t - ξ' t) = Z t - Z' t := by
    rw [smul_sub, hξ, hξ']
    abel
  have h1 := hYb t
  rw [← e, norm_smul, Real.norm_of_nonneg (by positivity)] at h1
  rw [dist_eq_norm]
  have hn := norm_nonneg (ξ t - ξ' t)
  have hK0 : 0 ≤ 2 * (lipK G κ m * dist ζ ζ') / R := by positivity
  nlinarith

/-- **Existence of the Jacobi field** with prescribed value at time `0` and velocity tending
to zero in the past. -/
theorem exists_jacobi_field (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 1 ≤ R)
    (hqc : ContinuousOn q (Iic 0))
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hL : 4 * lipK G κ m ≤ R) (h : Fin n → Pt) :
    ∃ Y Y' : ℝ → Fin n → Pt, (∀ t, t ≤ 0 → HasDerivAt Y (Y' t) t) ∧
      (∀ t, t ≤ 0 → HasDerivAt Y' (accelD G m (q t) (Y t)) t) ∧ Y 0 = h ∧
      Tendsto Y' atBot (𝓝 0) := by
  classical
  let Φ : (ℝ →ᵇ (Fin n → Pt)) → (ℝ →ᵇ (Fin n → Pt)) :=
    fun ζ => (exists_jImage (G := G) (m := m) hG hm hκ hR hqc hsep h ζ).choose
  have hΦ : ∀ ζ, IsJImage G m q h ζ (Φ ζ) :=
    fun ζ => (exists_jImage (G := G) (m := m) hG hm hκ hR hqc hsep h ζ).choose_spec
  have hcontr : ContractingWith (2⁻¹ : ℝ≥0) Φ := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; push_cast; norm_num,
      LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have := jImage_dist_le hG hm hκ hR hsep hL (hΦ x) (hΦ y)
    simpa using this
  have hfix := hcontr.fixedPoint_isFixedPt
  have him := hΦ (ContractingWith.fixedPoint Φ hcontr)
  rw [hfix.eq] at him
  obtain ⟨V, Z, hV, hZ, hZ0, hbot, hξ⟩ := him
  refine ⟨fun t => h + Z t, V, fun t _ => (hZ t).const_add h, fun t ht => ?_, by simp [hZ0],
    hbot⟩
  have e1 : -|t| = t := by rw [abs_of_nonpos ht, neg_neg]
  have e2 : jForce G m q (ContractingWith.fixedPoint Φ hcontr) t
      = accelD G m (q t) (h + Z t) := by
    unfold jForce
    rw [e1, hξ t]
  rw [← e2]
  exact hV t

end existence

/-! ## The derivative of the beam -/

/-- **The derivative of the beam.** Along a solution `(q, p)` on the past half-line with
separated bodies there is a linear map `D`, bounded by `2 lipK / R`, such that every solution
`(q', p')` with the same incoming velocities satisfies
`|p' 0 - p 0 - D (q' 0 - q 0)| ≤ 2 taylorK |q' 0 - q 0|² / R`; moreover `D h` is the velocity at
time `0` of the Jacobi field with value `h` at time `0`. -/
theorem exists_beam_derivative {q p : ℝ → Fin n → Pt} {a : Fin n → Pt}
    (hq : ∀ t, t ≤ 0 → HasDerivAt q (p t) t) (hp : ∀ t, t ≤ 0 → HasDerivAt p (accel G m (q t)) t)
    (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 1 ≤ R)
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hlim : Tendsto p atBot (𝓝 a)) (hL : 4 * lipK G κ m ≤ R) :
    ∃ D : (Fin n → Pt) →ₗ[ℝ] (Fin n → Pt),
      (∀ h, ‖D h‖ ≤ 2 * lipK G κ m * ‖h‖ / R) ∧
      (∀ (Y Y' : ℝ → Fin n → Pt), (∀ t, t ≤ 0 → HasDerivAt Y (Y' t) t) →
        (∀ t, t ≤ 0 → HasDerivAt Y' (accelD G m (q t) (Y t)) t) →
        Tendsto Y' atBot (𝓝 0) → Y' 0 = D (Y 0)) ∧
      ∀ (q' p' : ℝ → Fin n → Pt), (∀ t, t ≤ 0 → HasDerivAt q' (p' t) t) →
        (∀ t, t ≤ 0 → HasDerivAt p' (accel G m (q' t)) t) →
        (∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q' t j - q' t i‖) →
        Tendsto p' atBot (𝓝 a) → 8 * ‖q' 0 - q 0‖ ≤ κ →
        ‖p' 0 - p 0 - D (q' 0 - q 0)‖ ≤ 2 * taylorK G κ m * ‖q' 0 - q 0‖ ^ 2 / R := by
  classical
  have hqc : ContinuousOn q (Iic 0) := fun t ht => (hq t ht).continuousAt.continuousWithinAt
  have hex := fun h => exists_jacobi_field (G := G) (m := m) hG hm hκ hR hqc hsep hL h
  choose Yf Yf' hYf hYf' hYf0 hYflim using hex
  have huniq : ∀ (Y Y' : ℝ → Fin n → Pt), (∀ t, t ≤ 0 → HasDerivAt Y (Y' t) t) →
      (∀ t, t ≤ 0 → HasDerivAt Y' (accelD G m (q t) (Y t)) t) →
      Tendsto Y' atBot (𝓝 0) → Y' 0 = Yf' (Y 0) 0 := by
    intro Y Y' hY hY' hYl
    exact (jacobi_unique hG hm hκ hR hsep hL hY hY' hYl (hYf (Y 0)) (hYf' (Y 0)) (hYflim (Y 0))
      (hYf0 (Y 0)).symm 0 le_rfl).2
  let D : (Fin n → Pt) →ₗ[ℝ] (Fin n → Pt) :=
    { toFun := fun h => Yf' h 0
      map_add' := by
        intro h h'
        have key := huniq (fun t => Yf h t + Yf h' t) (fun t => Yf' h t + Yf' h' t)
          (fun t ht => (hYf h t ht).add (hYf h' t ht))
          (fun t ht => by
            have h1 := (hYf' h t ht).add (hYf' h' t ht)
            rwa [← accelD_add] at h1)
          (by simpa using (hYflim h).add (hYflim h'))
        simp only [hYf0] at key
        exact key.symm
      map_smul' := by
        intro c h
        have key := huniq (fun t => c • Yf h t) (fun t => c • Yf' h t)
          (fun t ht => (hYf h t ht).const_smul c)
          (fun t ht => by
            have h1 := (hYf' h t ht).const_smul c
            rwa [← accelD_smul] at h1)
          (by simpa using (hYflim h).const_smul c)
        simp only [hYf0] at key
        exact key.symm }
  refine ⟨D, fun h => ?_, fun Y Y' hY hY' hYl => huniq Y Y' hY hY' hYl, ?_⟩
  · have hb := (jacobi_bounds hG hm hκ hR hsep hL (hYf h) (hYf' h) (hYflim h)).2 0 le_rfl
    rw [hYf0] at hb
    exact hb
  · intro q' p' hq' hp' hsep' hlim' hsmall
    have key := beam_taylor hq hp hq' hp' (hYf (q' 0 - q 0)) (hYf' (q' 0 - q 0)) hG hm hκ hR
      hsep hsep' hlim hlim' (hYflim (q' 0 - q 0)) (hYf0 (q' 0 - q 0)) hL hsmall 0 le_rfl
    exact key.2

end CollinearScattering
