import CollinearScattering.RayNotOnLineAux
import CollinearScattering.RaySpine
import CollinearScattering.DensityFromMV
import CollinearScattering.BeamSide

/-!
# E3: a minimizing ray does not lie on one line

`FullImage.rayNotOnLine : FullImage.RayNotOnLineStatement`.

Suppose all positions lie on the line `ℝ e`, and let `n` be a unit normal. The limiting shape
(`ShapeLimit.Ej.classification`) cannot be a Lagrange configuration (the limit of collinear
normalized configurations is collinear), so it is a rotation of a relabelling `euler0 ∘ σ`. Put
`w i = ω (σ i)` with `ω = (1, -2, 1)`, so that the middle body gets `-2`.

* The size bound (`euler_bound`). With `s = ‖G‖`, energy conservation and the shape limit give
  `s Σ ‖G'_i‖² → 5 √2` and `s³ Σ_{i,j} (w_i - w_j)² / r_ij³ → 72 √2`. Fix `α = 103 / 100`. Near
  `t = 0` the first quantity is below `α 5 √2`, hence `(s^{3/2})' ≤ (3/2) √(α 5 √2)` and
  `s³ ≤ (9/4) α 5 √2 t²`; the second is above `72 √2 / α`. Together
  `k t² ≥ 8 / (15 α²) > 1/2` for `k = Σ_{i<j} (w_i - w_j)² / (6 r_ij³)`.
* The variation (`variation_contra`). `exists_negative_trial` gives a trial `β = beta s0`
  supported in `(0, 1)` with `Q = ∫ (β'² - k β²) < 0`. The competitor
  `G + ε β(t) (w_i n)_i` has the endpoints of `G` on `[0, 1]`, is absolutely continuous, and by
  `lagR_add_le` its Lagrangian is at most `L(G) + 3 ε² (β'² - k β²) + ε⁴ β⁴ R4`. With
  `ε² = -3 Q / (C + 1)`, `C = ∫ β⁴ R4`, its action is strictly smaller, against minimality.
-/

open Filter Topology Set MeasureTheory
open scoped ENNReal

namespace CollinearScattering.RayNotOnLine

open CollinearScattering.RayBridge CollinearScattering.FullImage CollinearScattering.RayEulerTrial
  CollinearScattering.RayAngularMomentum

local notation "F3" => PiLp 2 (fun _ : Fin 3 => Pt)

/-- Shortcut: instance search for this goes through a long path and times out. -/
local instance : ContinuousSMul ℝ F3 := IsBoundedSMul.continuousSMul

lemma Kp_eq (w : Fin 3 → ℝ) (x : F3) :
    Kp w x = (∑ i, ∑ j, (w i - w j) ^ 2 / ‖x i - x j‖ ^ 3) / 2 := by
  rw [Kp, pair_sum (fun i j => (w i - w j) ^ 2 / dist (x i) (x j) ^ 3)]
  simp only [Fin.sum_univ_three, dist_eq_norm, sub_self, norm_zero]
  rw [norm_sub_rev (x 1) (x 0), norm_sub_rev (x 2) (x 0), norm_sub_rev (x 2) (x 1)]
  ring

lemma pot2_eq (x : Fin 3 → Pt) :
    pot2 (fun _ => (1 : ℝ)) x = ∑ i, ∑ j, ‖x j - x i‖⁻¹ := by
  unfold pot2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hji
  · subst hji
    simp
  · simp

/-! ## The size bound near the collision -/

set_option maxHeartbeats 1600000 in
theorem euler_bound {b : Fin 3 → Pt} {G : ℝ → F3} (hray : IsMinRay b G)
    (σ : Equiv.Perm (Fin 3)) (ψ : ℝ)
    (hshape : ∀ i, Tendsto (fun t => (configSize (posOf G t))⁻¹ • posOf G t i) (𝓝[>] 0)
      (𝓝 (rot ψ (EulerEjection.euler0 (σ i))))) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ, 1 / 2 ≤ Kp (fun i => ω (σ i)) (G t) / 6 * t ^ 2 := by
  set w : Fin 3 → ℝ := fun i => ω (σ i) with hwdef
  set q := posOf G with hqdef
  set s : ℝ → ℝ := fun t => configSize (q t) with hsdef
  have hdiff : ∀ t > 0, HasDerivAt G (deriv G t) t := fun t ht =>
    ((hray.smooth.differentiableOn (by norm_num)).differentiableAt
      (Ioi_mem_nhds ht)).hasDerivAt
  have hs_norm : ∀ t, s t = ‖G t‖ := fun t => by
    rw [PiLp.norm_eq_of_L2]
    rfl
  have hspos : ∀ t > 0, 0 < s t := by
    intro t ht
    rw [hs_norm, norm_pos_iff]
    intro h0
    apply hray.ejection.collisionFree t ht 0 1 (by decide)
    show G t 0 = G t 1
    rw [h0]
    rfl
  have hs0 : Tendsto s (𝓝[>] 0) (𝓝 0) := by
    have := (tendsto_finsetSum Finset.univ fun i _ =>
      ((hray.ejection.collision i).norm.pow 2)).sqrt
    simpa [hsdef, configSize] using this
  have hρ : ∀ i j, Tendsto (fun t => ‖q t i - q t j‖ / s t) (𝓝[>] 0)
      (𝓝 ‖EulerEjection.euler0 (σ i) - EulerEjection.euler0 (σ j)‖) := by
    intro i j
    have := ((hshape i).sub (hshape j)).norm
    rw [← rot_sub, norm_rot] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg (hspos t ht).le, inv_mul_eq_div]
  -- energy
  have hE : ∀ t > 0, energy2 1 (fun _ => (1 : ℝ)) (q t) (velOf G t) =
      energy2 1 (fun _ => (1 : ℝ)) (q 1) (velOf G 1) := fun t ht =>
    LagrangeEjection.eq_of_hasDerivAt_zero_pos (fun τ hτ =>
      BeamSide.hasDerivAt_energy2_at (hray.ejection.velocity τ hτ) (hray.ejection.newton τ hτ)
        (hray.ejection.collisionFree τ hτ)) ht one_pos
  set E1 := energy2 1 (fun _ => (1 : ℝ)) (q 1) (velOf G 1) with hE1
  set K : ℝ → ℝ := fun t => ∑ i, ‖velOf G t i‖ ^ 2 with hKdef
  have hK : ∀ t > 0, K t = E1 + ∑ i, ∑ j, ‖q t j - q t i‖⁻¹ := by
    intro t ht
    have := hE t ht
    unfold energy2 at this
    rw [pot2_eq] at this
    simp only [one_mul] at this
    simp only [hKdef]
    linarith
  -- the two limits
  have hf1 : Tendsto (fun t => s t * K t) (𝓝[>] 0) (𝓝 (5 * √2)) := by
    have hlim : Tendsto (fun t => s t * E1 + ∑ i, ∑ j, (‖q t j - q t i‖ / s t)⁻¹) (𝓝[>] 0)
        (𝓝 (0 * E1 + ∑ i, ∑ j, ‖EulerEjection.euler0 (σ j) - EulerEjection.euler0 (σ i)‖⁻¹)) := by
      refine (hs0.mul_const E1).add (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _
        fun j _ => ?_)
      by_cases hji : j = i
      · subst hji
        simp only [sub_self, norm_zero, zero_div, inv_zero]
        exact tendsto_const_nhds
      · exact (hρ j i).inv₀ (eu_ne (σ.injective.ne hji))
    rw [euler_pot, zero_mul, zero_add] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hK t ht, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inv_div, div_eq_mul_inv]
  set K2 : ℝ → ℝ := fun t => ∑ i, ∑ j, (w i - w j) ^ 2 / ‖q t i - q t j‖ ^ 3 with hK2def
  have hf2 : Tendsto (fun t => s t ^ 3 * K2 t) (𝓝[>] 0) (𝓝 (72 * √2)) := by
    have hlim : Tendsto (fun t => ∑ i, ∑ j, (w i - w j) ^ 2 / (‖q t i - q t j‖ / s t) ^ 3)
        (𝓝[>] 0) (𝓝 (∑ i, ∑ j, (w i - w j) ^ 2 /
          ‖EulerEjection.euler0 (σ i) - EulerEjection.euler0 (σ j)‖ ^ 3)) := by
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      by_cases hij : i = j
      · subst hij
        simp only [sub_self, norm_zero, zero_div]
        exact tendsto_const_nhds
      · exact tendsto_const_nhds.div ((hρ i j).pow 3)
          (pow_ne_zero 3 (eu_ne (σ.injective.ne hij)))
    rw [show (∑ i, ∑ j, (w i - w j) ^ 2 /
        ‖EulerEjection.euler0 (σ i) - EulerEjection.euler0 (σ j)‖ ^ 3) = 72 * √2 from
      euler_K σ] at hlim
    refine hlim.congr' (Eventually.of_forall fun t => ?_)
    simp only [hK2def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [div_pow, div_div_eq_mul_div]
    ring
  -- the threshold
  set a := √2 with hadef
  have ha : 0 < a := by positivity
  set A : ℝ := 103 / 100 * (5 * a) with hAdef
  have hA : 0 < A := by positivity
  have ev1 : ∀ᶠ t in 𝓝[>] 0, s t * K t < A :=
    hf1.eventually (gt_mem_nhds (by rw [hAdef]; linarith))
  have ev2 : ∀ᶠ t in 𝓝[>] 0, 72 * a / (103 / 100) < s t ^ 3 * K2 t :=
    hf2.eventually (lt_mem_nhds (by
      rw [div_lt_iff₀ (by norm_num)]
      linarith))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (ev1.and ev2)
  have hu0 : (0 : ℝ) < u := hu
  refine ⟨min u 1, lt_min hu0 one_pos, fun t ht => ?_⟩
  have htu : t < u := ht.2.trans_le (min_le_left _ _)
  have ht1 : t ≤ 1 := (ht.2.trans_le (min_le_right _ _)).le
  have ht0 : 0 < t := ht.1
  -- the size bound `s t ^ 3 ≤ (9 / 4) A t²`
  set φ : ℝ → ℝ := fun τ => √(‖G τ‖ ^ 3) with hφdef
  have hGcont : ContinuousOn G (uIcc 0 1) := (hray.minimizing 1 one_pos).2.1.continuousOn
  have hφc : ContinuousOn φ (Icc 0 t) := by
    have hsub' : Icc 0 t ⊆ uIcc 0 1 := by
      rw [uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl ht1
    exact ((hGcont.mono hsub').norm.pow 3).sqrt
  have hderφ : ∀ τ > 0, ∃ d, HasDerivAt φ d τ ∧ d ≤ 3 / 2 * √A ∨ τ ≥ u := by
    intro τ hτ
    by_cases hτu : τ < u
    swap
    · exact ⟨0, Or.inr (not_lt.1 hτu)⟩
    have hS : 0 < ‖G τ‖ := by rw [← hs_norm]; exact hspos τ hτ
    have hn2 := (hdiff τ hτ).norm_sq
    have hsq := hn2.sqrt (by positivity)
    have hfun : (fun x => √((fun y => ‖G y‖ ^ 2) x)) = fun y => ‖G y‖ := by
      funext y
      exact Real.sqrt_sq (norm_nonneg _)
    rw [hfun] at hsq
    have hpow := hsq.pow 3
    have hφd := hpow.sqrt (by show ‖G τ‖ ^ 3 ≠ 0; positivity)
    refine ⟨_, Or.inl ⟨hφd, ?_⟩⟩
    set S := ‖G τ‖ with hSdef
    set P := (inner ℝ (G τ) (deriv G τ) : ℝ) with hPdef
    have hsqS : √(S ^ 2) = S := Real.sqrt_sq (norm_nonneg _)
    simp only [hsqS]
    have hS3 : 0 < √(S ^ 3) := Real.sqrt_pos.2 (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have hev := hsub ⟨hτ, hτu⟩
    have hsK : S * ‖deriv G τ‖ ^ 2 < A := by
      have h1 : ‖deriv G τ‖ ^ 2 = K τ := by
        rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (by positivity)]
        rfl
      rw [h1, hSdef, ← hs_norm]
      exact hev.1
    have hP : |P| ≤ S * ‖deriv G τ‖ := abs_real_inner_le_norm _ _
    -- `S'` is `2 P / (2 S)`
    have key : (↑3 * S ^ 2 * (2 * P / (2 * S))) ≤ 3 / 2 * √A * (2 * √(S ^ 3)) := by
      have e1 : (↑3 * S ^ 2 * (2 * P / (2 * S))) = 3 * (S * P) := by
        field_simp
      rw [e1]
      have e2 : 3 / 2 * √A * (2 * √(S ^ 3)) = 3 * √(A * S ^ 3) := by
        rw [Real.sqrt_mul hA.le]
        ring
      rw [e2]
      have h3 : S * P ≤ √(A * S ^ 3) := by
        refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
        have h4 : P ^ 2 ≤ S ^ 2 * ‖deriv G τ‖ ^ 2 := by
          have := sq_le_sq' (abs_le.1 hP).1 (abs_le.1 hP).2
          linarith [this, show (S * ‖deriv G τ‖) ^ 2 = S ^ 2 * ‖deriv G τ‖ ^ 2 by ring]
        have h5 : S ^ 3 * (S * ‖deriv G τ‖ ^ 2) ≤ S ^ 3 * A :=
          mul_le_mul_of_nonneg_left hsK.le (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ S ^ 2 by positivity)]
      linarith
    exact key
  have hφ' : ∀ τ ∈ interior (Icc 0 t), HasDerivAt φ (deriv φ τ) τ ∧ deriv φ τ ≤ 3 / 2 * √A := by
    intro τ hτ
    rw [interior_Icc] at hτ
    obtain ⟨d, hd⟩ := hderφ τ hτ.1
    rcases hd with ⟨hd1, hd2⟩ | hd
    · exact ⟨hd1.deriv ▸ hd1, hd1.deriv ▸ hd2⟩
    · exact absurd (hτ.2.trans htu) (not_lt.2 hd)
  have hmvt := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 t) hφc
    (fun τ hτ => (hφ' τ hτ).1.differentiableAt.differentiableWithinAt)
    (fun τ hτ => (hφ' τ hτ).2) 0 ⟨le_rfl, ht0.le⟩ t ⟨ht0.le, le_rfl⟩ ht0.le
  have hφ0 : φ 0 = 0 := by simp [hφdef, hray.start]
  rw [hφ0, sub_zero, sub_zero] at hmvt
  have hs3 : s t ^ 3 ≤ 9 / 4 * A * t ^ 2 := by
    have h1 : 0 ≤ φ t := Real.sqrt_nonneg _
    have h2 : φ t ^ 2 = s t ^ 3 := by
      rw [hφdef, hs_norm]
      exact Real.sq_sqrt (by positivity)
    have h3 : φ t ^ 2 ≤ (3 / 2 * √A * t) ^ 2 := pow_le_pow_left₀ h1 hmvt 2
    have h4 : (3 / 2 * √A * t) ^ 2 = 9 / 4 * A * t ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hA.le]
      ring
    linarith
  -- conclusion
  have hev := hsub ⟨ht0, htu⟩
  have hK2 : 0 ≤ K2 t := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hKp : Kp w (G t) = K2 t / 2 := Kp_eq w (G t)
  rw [hKp]
  have h1 : K2 t * s t ^ 3 ≤ K2 t * (9 / 4 * A * t ^ 2) := mul_le_mul_of_nonneg_left hs3 hK2
  have h2 := hev.2
  by_contra hc
  replace hc := not_le.1 hc
  have h3 : K2 t * t ^ 2 < 6 := by linarith
  have h4 := mul_lt_mul_of_pos_right h3 ha
  rw [hAdef] at h1
  nlinarith [h1, h2, h4, ha]

/-! ## The variation -/

set_option maxHeartbeats 1600000 in
theorem variation_contra {b : Fin 3 → Pt} {G : ℝ → F3} (hray : IsMinRay b G) {n : Pt}
    (hn : ‖n‖ = 1) (hqn : ∀ t > 0, ∀ i, (inner ℝ (G t i) n : ℝ) = 0)
    (hvn : ∀ t > 0, ∀ i, (inner ℝ (deriv G t i) n : ℝ) = 0) {w : Fin 3 → ℝ}
    (hw : ∑ i, w i ^ 2 = 6) {δ : ℝ} (hδ : 0 < δ)
    (hk : ∀ t ∈ Ioo 0 δ, 1 / 2 ≤ Kp w (G t) / 6 * t ^ 2) : False := by
  set h := rayEnergy b with hhdef
  have hh : 0 ≤ h := by
    show 0 ≤ (∑ i, ‖b i‖ ^ 2) / 2
    positivity
  have hdiff : ∀ t > 0, HasDerivAt G (deriv G t) t := fun t ht =>
    ((hray.smooth.differentiableOn (by norm_num)).differentiableAt
      (Ioi_mem_nhds ht)).hasDerivAt
  have hcol : ∀ t > 0, ∀ i j, i ≠ j → G t i ≠ G t j := hray.ejection.collisionFree
  have hwc : ∀ t > 0, ViscositySolutions.WithoutCollisions (G t) := fun t ht i j hij =>
    dist_ne_zero.2 (hcol t ht i j hij)
  have hGc : ContinuousOn G (Ioi 0) := hray.smooth.continuousOn
  have hG'c : ContinuousOn (deriv G) (Ioi 0) :=
    hray.smooth.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hcolS : ∀ t ∈ Ioi (0 : ℝ), ∀ i j, i ≠ j → G t i ≠ G t j := fun t ht => hcol t ht
  set k : ℝ → ℝ := fun t => Kp w (G t) / 6 with hkdef
  have hkc : ContinuousOn k (Ioi 0) := (continuousOn_Kp hGc hcolS w).div_const 6
  have hu0 : 0 < min δ 1 := lt_min hδ one_pos
  obtain ⟨s0, hlo, hhi, -, hneg⟩ := exists_negative_trial hu0
    (hkc.mono fun u hu => hu.1)
    (fun u hu => hk u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩)
  have hhi1 : hi s0 < 1 := hhi.trans_le (min_le_right _ _)
  set β := beta s0 with hβdef
  set βD := betaD s0 with hβDdef
  set Q := ∫ u, (βD u ^ 2 - k u * β u ^ 2) with hQdef
  set a := lo s0 / 2 with hadef
  have ha0 : 0 < a := by positivity
  have halo : a < lo s0 := by linarith
  have hIcc : Icc a 1 ⊆ Ioi 0 := fun t ht => ha0.trans_le ht.1
  have hIoc : Ioc a 1 ⊆ Ioi 0 := fun t ht => ha0.trans ht.1
  set R : ℝ → ℝ := fun t => β t ^ 4 * R4 w (G t) with hRdef
  have hRc : ContinuousOn R (Ioi 0) :=
    ((continuous_beta s0).pow 4).continuousOn.mul (continuousOn_R4 hGc hcolS w)
  have hRI : IntegrableOn R (Ioc a 1) :=
    ((hRc.mono hIcc).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  set C := ∫ t in Ioc a 1, R t with hCdef
  have hC : 0 ≤ C := setIntegral_nonneg measurableSet_Ioc fun t _ =>
    mul_nonneg (by positivity) (R4_nonneg _ _)
  set e2 := -(3 * Q) / (C + 1) with he2def
  have he2 : 0 < e2 := div_pos (by linarith) (by linarith)
  set ε := √e2 with hεdef
  have hε2 : ε ^ 2 = e2 := Real.sq_sqrt he2.le
  have hε4 : ε ^ 4 = e2 ^ 2 := by rw [← hε2]; ring
  set W : F3 := Wof w n with hWdef
  set var : ℝ → F3 := fun t => G t + (ε * β t) • W with hvardef
  set varV : ℝ → F3 := fun t => deriv G t + (ε * βD t) • W with hvarVdef
  have hβ0 : ∀ t, t ∉ Ioo (lo s0) (hi s0) → var t = G t := fun t ht => by
    simp only [hvardef, hβdef, beta_eq_zero ht, mul_zero, zero_smul, add_zero]
  have hwcv : ∀ t > 0, ViscositySolutions.WithoutCollisions (var t) := by
    intro t ht i j hij
    intro h0
    have hxn : (inner ℝ (G t i - G t j) n : ℝ) = 0 := by rw [inner_sub_left, hqn t ht, hqn t ht,
      sub_zero]
    have hsq := norm_add_smul_sq hxn hn (ε * β t * (w i - w j))
    have he : var t i - var t j = (G t i - G t j) + (ε * β t * (w i - w j)) • n := by
      simp only [hvardef, hWdef, add_smul_Wof_apply, smul_smul, mul_sub, sub_smul]
      abel
    have hd : dist (var t i) (var t j) = 0 := h0
    rw [dist_eq_norm, he] at hd
    rw [hd] at hsq
    have h5 : ‖G t i - G t j‖ ^ 2 = 0 := by
      have h00 : (0 : ℝ) ^ 2 = 0 := by norm_num
      linarith [sq_nonneg (ε * β t * (w i - w j)), sq_nonneg (‖G t i - G t j‖)]
    exact hcol t ht i j hij
      (sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h5)))
  have hderiv : ∀ t > 0, t ≠ lo s0 → t ≠ mid s0 → t ≠ hi s0 →
      HasDerivAt var (varV t) t := fun t ht h1 h2 h3 =>
    (hdiff t ht).add (((hasDerivAt_beta s0 h1 h2 h3).const_mul ε).smul_const W)
  have hvarc : ContinuousOn var (Ioi 0) :=
    hGc.add ((continuous_const.mul (continuous_beta s0)).continuousOn.smul continuousOn_const)
  have hvarcol : ∀ t ∈ Ioi (0 : ℝ), ∀ i j, i ≠ j → var t i ≠ var t j := fun t ht i j hij h0 =>
    hwcv t ht i j hij (by show dist _ _ = 0; rw [h0, dist_self])
  -- integrands
  set g0 : ℝ → ℝ := fun t => lagR h (G t) (deriv G t) with hg0def
  set fε : ℝ → ℝ := fun t => lagR h (var t) (varV t) with hfεdef
  have hUc := continuousOn_U hGc hcolS
  have hUvc := continuousOn_U hvarc hvarcol
  have hg0c : ContinuousOn g0 (Ioi 0) := by
    simp only [hg0def, lagR]
    have hG'i : ∀ i, ContinuousOn (fun t => deriv G t i) (Ioi 0) := continuousOn_comp_apply hG'c
    exact ((continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
      continuousOn_const.mul ((hG'i i).norm.pow 2))).add hUc).add continuousOn_const
  have hg0I : IntegrableOn g0 (Ioc a 1) :=
    ((hg0c.mono hIcc).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hβDI : IntegrableOn (fun t => βD t ^ 2) (Ioc a 1) := by
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le (lo_lt_hi s0).le).1
      (intervalIntegrable_betaD_sq s0)).of_forall_sdiff_eq_zero measurableSet_Ioc
      fun t ht => ?_
    simp only [betaD_eq_zero ht.2]
    ring
  have hfeq : EqOn (fun t => g0 t + 3 * ε ^ 2 * βD t ^ 2 +
      (ViscositySolutions.U (fun _ => (1 : ℝ)) (var t) -
        ViscositySolutions.U (fun _ => (1 : ℝ)) (G t))) fε (Ioc a 1) := by
    intro t ht
    simp only [hfεdef, hvardef, hvarVdef, hg0def]
    rw [lagR_add_eq h hn (hvn t (hIoc ht)) w hw]
    ring
  have hfI : IntegrableOn fε (Ioc a 1) := by
    refine IntegrableOn.congr_fun ?_ hfeq measurableSet_Ioc
    exact (hg0I.add (hβDI.const_mul _)).add
      (((hUvc.sub hUc).mono hIcc).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hkβI : IntegrableOn (fun t => k t * β t ^ 2) (Ioc a 1) :=
    (((hkc.mul ((continuous_beta s0).pow 2).continuousOn).mono hIcc).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hQI : IntegrableOn (fun t => βD t ^ 2 - k t * β t ^ 2) (Ioc a 1) := hβDI.sub hkβI
  have hBI : IntegrableOn (fun t => g0 t + 3 * ε ^ 2 * (βD t ^ 2 - k t * β t ^ 2) +
      ε ^ 4 * R t) (Ioc a 1) :=
    (hg0I.add (hQI.const_mul _)).add (hRI.const_mul _)
  have hfle : ∀ t ∈ Ioc a 1, fε t ≤ g0 t + 3 * ε ^ 2 * (βD t ^ 2 - k t * β t ^ 2) +
      ε ^ 4 * R t := fun t ht =>
    lagR_add_le h hn (hqn t (hIoc ht)) (hvn t (hIoc ht)) (hcol t (hIoc ht)) w hw ε (β t) (βD t)
  have hQset : ∫ t in Ioc a 1, (βD t ^ 2 - k t * β t ^ 2) = Q := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have ht' : t ∉ Ioc (lo s0) (hi s0) := fun h' => ht ⟨halo.trans h'.1, h'.2.trans hhi1.le⟩
    simp only [hβDdef, hβdef, betaD_eq_zero ht', beta_eq_zero_of_Ioc ht']
    ring
  have hbound : ∫ t in Ioc a 1, fε t ≤ (∫ t in Ioc a 1, g0 t) + 3 * ε ^ 2 * Q + ε ^ 4 * C := by
    refine (setIntegral_mono_on hfI hBI measurableSet_Ioc hfle).trans_eq ?_
    have e1 : ∫ x in Ioc a 1, (g0 x + 3 * ε ^ 2 * (βD x ^ 2 - k x * β x ^ 2) + ε ^ 4 * R x) =
        (∫ x in Ioc a 1, (g0 x + 3 * ε ^ 2 * (βD x ^ 2 - k x * β x ^ 2))) +
          ∫ x in Ioc a 1, ε ^ 4 * R x :=
      integral_add (hg0I.add (hQI.const_mul _)) (hRI.const_mul _)
    have e2 : ∫ x in Ioc a 1, (g0 x + 3 * ε ^ 2 * (βD x ^ 2 - k x * β x ^ 2)) =
        (∫ x in Ioc a 1, g0 x) + ∫ x in Ioc a 1, 3 * ε ^ 2 * (βD x ^ 2 - k x * β x ^ 2) :=
      integral_add hg0I (hQI.const_mul _)
    have e3 : ∫ x in Ioc a 1, 3 * ε ^ 2 * (βD x ^ 2 - k x * β x ^ 2) =
        3 * ε ^ 2 * ∫ x in Ioc a 1, (βD x ^ 2 - k x * β x ^ 2) := integral_const_mul _ _
    have e4 : ∫ x in Ioc a 1, ε ^ 4 * R x = ε ^ 4 * ∫ x in Ioc a 1, R x := integral_const_mul _ _
    rw [e1, e2, e3, e4, hQset]
  -- the action comparison on `[0, 1]`
  obtain ⟨hmin1, hac1, hfin1⟩ := hray.minimizing 1 one_pos
  have hmin1' : Submission.NBody.actionOn (E := Pt) (N := 3) (fun _ => (1 : ℝ)) h G 0 1 =
      Submission.NBody.actionPot (E := Pt) (N := 3) (fun _ => (1 : ℝ)) h (G 0) (G 1) := hmin1
  have hvac : AbsolutelyContinuousOnInterval var 0 1 := by
    have hW : AbsolutelyContinuousOnInterval (fun _ : ℝ => W) 0 1 :=
      (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => W) (uIcc 0 1)).absolutelyContinuousOnInterval
    have hsum := hac1.add (((ac_beta s0 hhi1.le).const_mul ε).smul hW)
    have hfun : var = G + (fun t => ε * β t) • (fun _ : ℝ => W) := by
      funext t
      simp only [hvardef, Pi.add_apply, Pi.smul_apply']
    rw [hfun]
    exact hsum
  have hv0 : var 0 = G 0 := hβ0 0 fun h' => by linarith [h'.1, lo_pos s0]
  have hv1 : var 1 = G 1 := hβ0 1 fun h' => by linarith [h'.2]
  have hpot := Submission.NBody.actionPot_le_of_interval (E := Pt) (N := 3)
    (m := fun _ => (1 : ℝ)) (h := h) (x := G 0) (y := G 1) (by norm_num : (0 : ℝ) < 1) hv0 hv1
    hvac
  rw [← hmin1',
    Submission.NBody.actionOn_add (E := Pt) (N := 3) (m := fun _ => (1 : ℝ)) (h := h) G
      ha0.le (by linarith [lo_lt_hi s0] : a ≤ 1),
    Submission.NBody.actionOn_add (E := Pt) (N := 3) (m := fun _ => (1 : ℝ)) (h := h) var
      ha0.le (by linarith [lo_lt_hi s0] : a ≤ 1)] at hpot
  have hfirst : Submission.NBody.actionOn (E := Pt) (N := 3) (fun _ => (1 : ℝ)) h var 0 a =
      Submission.NBody.actionOn (E := Pt) (N := 3) (fun _ => (1 : ℝ)) h G 0 a := by
    unfold Submission.NBody.actionOn
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have htlo : t < lo s0 := ht.2.trans_lt halo
    have hEv : var =ᶠ[𝓝 t] G := by
      filter_upwards [Iio_mem_nhds htlo] with x hx
      exact hβ0 x fun h' => by linarith [h'.1, show x < lo s0 from hx]
    rw [hEv.deriv_eq, hEv.eq_of_nhds]
  have hfinA : Submission.NBody.actionOn (E := Pt) (N := 3) (fun _ => (1 : ℝ)) h G 0 a ≠ ⊤ := by
    have := hfin1
    rw [Submission.NBody.actionOn_add (E := Pt) (N := 3) (m := fun _ => (1 : ℝ)) (h := h) G
      ha0.le (by linarith [lo_lt_hi s0] : a ≤ 1)] at this
    exact (ENNReal.add_lt_top.1 this).1.ne
  rw [hfirst] at hpot
  have hle := (ENNReal.add_le_add_iff_left hfinA).1 hpot
  have hG2 : Submission.NBody.actionOn (E := Pt) (N := 3) (fun _ => (1 : ℝ)) h G a 1 =
      ENNReal.ofReal (∫ t in Ioc a 1, g0 t) := by
    unfold Submission.NBody.actionOn
    rw [setLIntegral_congr_fun measurableSet_Ioc fun t ht => lagrangian_eq (hwc t (hIoc ht))]
    exact (ofReal_integral_eq_lintegral_ofReal hg0I ((ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun t _ => lagR_nonneg hh _ _))).symm
  have hV2 : Submission.NBody.actionOn (E := Pt) (N := 3) (fun _ => (1 : ℝ)) h var a 1 =
      ENNReal.ofReal (∫ t in Ioc a 1, fε t) := by
    unfold Submission.NBody.actionOn
    have hS : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ ({lo s0, mid s0, hi s0} : Set ℝ) :=
      (Set.toFinite _).countable.ae_notMem _
    rw [setLIntegral_congr_fun_ae (g := fun t => ENNReal.ofReal (fε t)) measurableSet_Ioc (by
      filter_upwards [hS] with t hts ht
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hts
      obtain ⟨h1, h2, h3⟩ := hts
      have ht0 : 0 < t := hIoc ht
      rw [(hderiv t ht0 h1 h2 h3).deriv]
      exact lagrangian_eq (hwcv t ht0))]
    exact (ofReal_integral_eq_lintegral_ofReal hfI ((ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun t _ => lagR_nonneg hh _ _))).symm
  rw [hG2, hV2] at hle
  have hnn : 0 ≤ ∫ t in Ioc a 1, fε t :=
    setIntegral_nonneg measurableSet_Ioc fun t _ => lagR_nonneg hh _ _
  rw [ENNReal.ofReal_le_ofReal_iff hnn] at hle
  have hkey : 3 * e2 * Q + e2 ^ 2 * C = -e2 ^ 2 := by
    have : e2 * (C + 1) = -(3 * Q) := by
      rw [he2def]
      field_simp
    linear_combination e2 * this
  rw [hε2, hε4] at hbound
  linarith [hle, hbound, hkey, pow_pos he2 2]

/-! ## E3 -/

theorem not_onLine {b : Fin 3 → Pt} {G : ℝ → F3} (hray : IsMinRay b G) :
    ¬ OnLine (posOf G) := by
  rintro ⟨e0, he0, hline⟩
  set n : Pt := ‖e0‖⁻¹ • perp e0 with hndef
  have hn : ‖n‖ = 1 := by
    rw [hndef, norm_smul, norm_perp, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 he0)]
  have hqn : ∀ t > 0, ∀ i, (inner ℝ (G t i) n : ℝ) = 0 := by
    intro t ht i
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hline t ht i)
    have hc' : G t i = c • e0 := hc.symm
    rw [hc', hndef, inner_smul_left, inner_smul_right, inner_perp_self']
    simp
  have hvn : ∀ t > 0, ∀ i, (inner ℝ (deriv G t i) n : ℝ) = 0 := by
    intro t ht i
    have hv : HasDerivAt (fun s => G s i) (deriv G t i) t := hray.ejection.velocity t ht i
    have h1 := hv.inner ℝ (hasDerivAt_const t n)
    have hev : (fun s => (inner ℝ (G s i) n : ℝ)) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hqn s hs i
    have h2 := h1.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
    simpa using h2
  have h : ShapeLimit.Ej (posOf G) (velOf G) b := ⟨hray.ejection, hray.momentum, hray.centred⟩
  have hcl := Clustering.classicalShapeClusteringDistinct DensityFromMV.reducedClusteringStatement
    (posOf G) (velOf G) b hray.ejection hray.momentum hray.centred hray.distinct
  have hmem : ∀ L : Fin 3 → Pt, (∀ i, Tendsto (fun t => (configSize (posOf G t))⁻¹ • posOf G t i)
      (𝓝[>] 0) (𝓝 (L i))) → ∀ i, L i ∈ (ℝ ∙ e0) := fun L hL i =>
    (Submodule.closed_of_finiteDimensional _).mem_of_tendsto (hL i)
      (eventually_nhdsWithin_of_forall fun t ht => Submodule.smul_mem _ _ (hline t ht i))
  rcases h.classification hray.distinct hcl with ⟨ψ, hE⟩ | ⟨ψ, hE⟩ | ⟨⟨ψ, σ, hE⟩, -⟩
  · exact EulerExclusion.not_nonCollinear_of_mem_span (hmem _ hE.shape)
      (nonCollinear_rot_lagrange0 ψ)
  · exact EulerExclusion.not_nonCollinear_of_mem_span (hmem _ hE.shape)
      (nonCollinear_rot_lagrangeMirror ψ)
  · obtain ⟨δ, hδ, hk⟩ := euler_bound hray σ ψ hE.shape
    exact variation_contra hray hn hqn hvn (sum_ω_sq σ) hδ hk

end CollinearScattering.RayNotOnLine

namespace CollinearScattering.FullImage

/-- **E3.** A minimizing ray does not lie on one line. -/
theorem rayNotOnLine : RayNotOnLineStatement := fun _ _ hray =>
  RayNotOnLine.not_onLine hray

end CollinearScattering.FullImage
