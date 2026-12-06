/-
The model total as an explicit sum of correlation totals, and its Lipschitz
dependence on the configuration.
-/
import CollinearScattering.Model

open Filter Topology Set

namespace CollinearScattering

variable {n : ℕ}

/-- Time shift of the pair `(i, l)`: `(x_l - x_i) / (v_l - v_i)`. -/
noncomputable def sig (x v : Fin n → ℝ) (i l : Fin n) : ℝ := (x l - x i) / (v l - v i)

theorem conf_pair_line (e : Pt) (x y v : Fin n → ℝ) (t : ℝ) {i l : Fin n}
    (hv : v l - v i ≠ 0) :
    (conf e x y + t • beam e v) l - (conf e x y + t • beam e v) i
      = line0 e (y l - y i) (v l - v i) (t + sig x v i l) := by
  rw [conf_free_sep]
  unfold line0 sig
  have h : (v l - v i) * (t + (x l - x i) / (v l - v i)) = (x l - x i) + t * (v l - v i) := by
    field_simp; ring
  rw [h, add_smul, smul_smul]
  abel

/-- Free-line velocity perturbation of the configuration `conf e x y`. -/
noncomputable def V0c (G : ℝ) (m : Fin n → ℝ) (e : Pt) (x y v : Fin n → ℝ) (t : ℝ) :
    Fin n → Pt :=
  fun i => G • ∑ l, if l = i then 0 else m l • PP e (y l - y i) (v l - v i) (t + sig x v i l)

variable {G : ℝ} {m : Fin n → ℝ} {e : Pt} {x y v : Fin n → ℝ}

theorem hasDerivAt_V0c (he : ‖e‖ = 1) (hy : ∀ i l, l ≠ i → y l - y i ≠ 0)
    (hv : ∀ i l, l ≠ i → v l - v i ≠ 0) (t : ℝ) :
    HasDerivAt (V0c G m e x y v) (accel G m (conf e x y + t • beam e v)) t := by
  refine hasDerivAt_pi.2 fun i => ?_
  rw [accel_eq]
  refine HasDerivAt.const_smul G (HasDerivAt.fun_sum fun l _ => ?_)
  by_cases h : l = i
  · simp only [if_pos h]; exact hasDerivAt_const t 0
  · simp only [if_neg h]
    rw [conf_pair_line e x y v t (hv i l h)]
    exact ((hasDerivAt_PP he (hy i l h) (hv i l h) (t + sig x v i l)).comp_add_const t
      (sig x v i l)).const_smul (m l)

theorem tendsto_V0c_atBot (he : ‖e‖ = 1) (hv : ∀ i l, l ≠ i → v l - v i ≠ 0) :
    Tendsto (V0c G m e x y v) atBot (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  have hsum : Tendsto (fun t => ∑ l, if l = i then (0 : Pt)
      else m l • PP e (y l - y i) (v l - v i) (t + sig x v i l)) atBot
      (𝓝 (∑ _l : Fin n, (0 : Pt))) := by
    refine tendsto_finset_sum _ fun l _ => ?_
    by_cases h : l = i
    · simp only [if_pos h]; exact tendsto_const_nhds
    · simp only [if_neg h]
      have h1 := (tendsto_PP_atBot he (Y := y l - y i) (hv i l h)).comp
        (tendsto_atBot_add_const_right atBot (sig x v i l) tendsto_id)
      simpa using h1.const_smul (m l)
  simpa [V0c] using hsum.const_smul G

theorem cor_shift (e : Pt) (Yα uα Yβ uβ a b t : ℝ) :
    cor e Yα uα Yβ uβ (b - a) (t + a)
      = inner ℝ (pairKernel (line0 e Yα uα (t + a))) (PP e Yβ uβ (t + b)) := by
  unfold cor
  congr 2
  ring

/-- The second-order model for the longitudinal velocity change of body `k`. -/
noncomputable def LamK (G : ℝ) (m : Fin n → ℝ) (e : Pt) (x y v : Fin n → ℝ) (k : Fin n) : ℝ :=
  -G * ∑ j, coefK m v k j * (G *
    ((∑ l, if l = j then 0 else m l *
        Jtot e (y j - y k) (v j - v k) (y l - y j) (v l - v j) (sig x v j l - sig x v k j))
      - ∑ l, if l = k then 0 else m l *
        Jtot e (y j - y k) (v j - v k) (y l - y k) (v l - v k) (sig x v k l - sig x v k j)))

/-- The model integrand has total `LamK`. -/
theorem total_model (he : ‖e‖ = 1) (hy : ∀ i l, l ≠ i → y l - y i ≠ 0)
    (hv : ∀ i l, l ≠ i → v l - v i ≠ 0) (k : Fin n) :
    HasTotal (fun t => Xil G m v k (conf e x y + t • beam e v) (V0c G m e x y v t))
      (LamK G m e x y v k) := by
  unfold LamK Xil wsum
  refine HasTotal.const_mul (HasTotal.sum Finset.univ fun j _ => ?_) (-G)
  by_cases hj : j = k
  · have hc : coefK m v k j = 0 := by simp [coefK, hj]
    simp only [hc, zero_mul]
    exact hasTotal_zero
  · refine HasTotal.const_mul ?_ (coefK m v k j)
    have h1 : ∀ l, HasTotal (fun t : ℝ => if l = j then (0 : ℝ) else m l *
        cor e (y j - y k) (v j - v k) (y l - y j) (v l - v j) (sig x v j l - sig x v k j)
          (t + sig x v k j))
        (if l = j then 0 else m l *
          Jtot e (y j - y k) (v j - v k) (y l - y j) (v l - v j) (sig x v j l - sig x v k j)) := by
      intro l
      by_cases hl : l = j
      · simp only [if_pos hl]; exact hasTotal_zero
      · simp only [if_neg hl]
        exact ((hasTotal_cor he (hy k j hj) (hv k j hj) (hy j l hl) (hv j l hl) _).shift
          (sig x v k j)).const_mul (m l)
    have h2 : ∀ l, HasTotal (fun t : ℝ => if l = k then (0 : ℝ) else m l *
        cor e (y j - y k) (v j - v k) (y l - y k) (v l - v k) (sig x v k l - sig x v k j)
          (t + sig x v k j))
        (if l = k then 0 else m l *
          Jtot e (y j - y k) (v j - v k) (y l - y k) (v l - v k) (sig x v k l - sig x v k j)) := by
      intro l
      by_cases hl : l = k
      · simp only [if_pos hl]; exact hasTotal_zero
      · simp only [if_neg hl]
        exact ((hasTotal_cor he (hy k j hj) (hv k j hj) (hy k l hl) (hv k l hl) _).shift
          (sig x v k j)).const_mul (m l)
    have h3 := ((HasTotal.sum Finset.univ fun l _ => h1 l).sub
      (HasTotal.sum Finset.univ fun l _ => h2 l)).const_mul G
    refine h3.congr fun t => ?_
    beta_reduce
    rw [conf_pair_line e x y v t (hv k j hj)]
    unfold V0c
    rw [inner_sub_right, inner_smul_right, inner_smul_right, inner_sum, inner_sum, ← mul_sub]
    congr 2
    · refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : l = j
      · simp [hl]
      · simp only [if_neg hl]
        rw [cor_shift, inner_smul_right]
    · refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : l = k
      · simp [hl]
      · simp only [if_neg hl]
        rw [cor_shift, inner_smul_right]

theorem model_alg {κ C L β τ : ℝ} (hκ : κ ≠ 0) (hP : 1 + τ ≠ 0) :
    4 * (2 * β) / (κ * (1 + τ)) ^ 3 * (2 * (2 * C)) + ((κ * (1 + τ)) ^ 2)⁻¹ * (2 * (2 * L * β))
      = 32 * C / κ ^ 3 * β * ((1 + τ) ^ 3)⁻¹ + 4 * L / κ ^ 2 * β * ((1 + τ) ^ 2)⁻¹ := by
  field_simp
  ring

/-- **The model is Lipschitz in the configuration.** -/
theorem model_lipschitz {b b' a : Fin n → Pt} {κ : ℝ} {k : Fin n}
    (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ)
    (hfree : ∀ t i j, i ≠ j → κ * (1 + |t|) ≤ ‖(b + t • a) j - (b + t • a) i‖)
    (hfree' : ∀ t i j, i ≠ j → κ * (1 + |t|) ≤ ‖(b' + t • a) j - (b' + t • a) i‖)
    {V0 V0' : ℝ → Fin n → Pt} (hV0 : ∀ t, HasDerivAt V0 (accel G m (b + t • a)) t)
    (hV0' : ∀ t, HasDerivAt V0' (accel G m (b' + t • a)) t)
    (hV0lim : Tendsto V0 atBot (𝓝 0)) (hV0lim' : Tendsto V0' atBot (𝓝 0)) {l l' : ℝ}
    (hl : HasTotal (fun t => Xil G m v k (b + t • a) (V0 t)) l)
    (hl' : HasTotal (fun t => Xil G m v k (b' + t • a) (V0' t)) l') :
    |l - l'| ≤ 2 * (G * Mk m v k * (32 * forceConst G κ m / κ ^ 3 + 4 * lipK G κ m / κ ^ 2)
      * ‖b - b'‖) := by
  have hC := forceConst_nonneg (m := m) hG hm hκ
  have hLk := lipK_nonneg (m := m) hG hm hκ
  have hMk := Mk_nonneg m v k
  have hβ0 := norm_nonneg (b - b')
  have hV : ∀ t, ‖V0 t‖ ≤ 2 * forceConst G κ m := fun t => by
    have := norm_le_of_deriv_decay hC one_pos hV0
      (norm_accel_sol_le (q := fun t => b + t • a) hG hm hκ one_pos hfree) hV0lim t
    simpa using this
  have hVV : ∀ t, ‖V0 t - V0' t‖ ≤ 2 * lipK G κ m * ‖b - b'‖ := fun t => by
    have hlim : Tendsto (fun s => V0 s - V0' s) atBot (𝓝 0) := by
      simpa using hV0lim.sub hV0lim'
    have := norm_le_of_deriv_decay (W := fun s => V0 s - V0' s)
      (c := lipK G κ m * ‖b - b'‖) (by positivity) one_pos
      (fun s => (hV0 s).sub (hV0' s)) (fun s => by
        have h1 := norm_accel_sol_sub_le (G := G) (m := m) hG hm hκ one_pos (hfree s) (hfree' s)
        have e : (b + s • a) - (b' + s • a) = b - b' := by abel
        rw [e] at h1
        refine h1.trans ?_
        exact mul_le_mul_of_nonneg_left (inv3_le (abs_nonneg s)) (by positivity)) hlim t
    simp only [div_one] at this
    linarith
  have key := (hl.sub hl').norm_le
    (c := G * Mk m v k * (32 * forceConst G κ m / κ ^ 3 + 4 * lipK G κ m / κ ^ 2) * ‖b - b'‖)
    (R := 1) (by positivity) one_pos (fun t => ?_)
  · rw [Real.norm_eq_abs] at key
    linarith
  rw [Real.norm_eq_abs]
  have hτ : 0 ≤ |t| := abs_nonneg t
  have hr1 : 0 < κ * (1 + |t|) := by positivity
  have hP0 : 1 + |t| ≠ 0 := by positivity
  have hGM : 0 ≤ G * Mk m v k := mul_nonneg hG hMk
  have T3 := abs_Xil_sub_le (G := G) (m := m) (v := v) (k := k) (ω := V0 t) hG hr1
    (hfree t) (hfree' t)
  have T4 := abs_Xil_le (G := G) (m := m) (v := v) (k := k) (ω := V0 t - V0' t) hG hr1
    (hfree' t)
  have e : (b + t • a) - (b' + t • a) = b - b' := by abel
  rw [e] at T3
  have hsplit : Xil G m v k (b + t • a) (V0 t) - Xil G m v k (b' + t • a) (V0' t)
      = (Xil G m v k (b + t • a) (V0 t) - Xil G m v k (b' + t • a) (V0 t))
        + Xil G m v k (b' + t • a) (V0 t - V0' t) := by
    rw [Xil_sub_right]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ((add_le_add T3 T4).trans ?_)
  have hi3 := inv3_le hτ
  calc G * Mk m v k * (4 * (2 * ‖b - b'‖) / (κ * (1 + |t|)) ^ 3) * (2 * ‖V0 t‖)
        + G * Mk m v k * ((κ * (1 + |t|)) ^ 2)⁻¹ * (2 * ‖V0 t - V0' t‖)
      ≤ G * Mk m v k * (4 * (2 * ‖b - b'‖) / (κ * (1 + |t|)) ^ 3 * (2 * (2 * forceConst G κ m)))
        + G * Mk m v k * (((κ * (1 + |t|)) ^ 2)⁻¹ * (2 * (2 * lipK G κ m * ‖b - b'‖))) := by
        rw [mul_assoc (G * Mk m v k), mul_assoc (G * Mk m v k)]
        have := hV t
        have := hVV t
        gcongr
    _ = G * Mk m v k * (32 * forceConst G κ m / κ ^ 3 * ‖b - b'‖ * ((1 + |t|) ^ 3)⁻¹
        + 4 * lipK G κ m / κ ^ 2 * ‖b - b'‖ * ((1 + |t|) ^ 2)⁻¹) := by
        rw [← mul_add, model_alg hκ.ne' hP0]
    _ ≤ G * Mk m v k * (32 * forceConst G κ m / κ ^ 3 * ‖b - b'‖ * ((1 + |t|) ^ 2)⁻¹
        + 4 * lipK G κ m / κ ^ 2 * ‖b - b'‖ * ((1 + |t|) ^ 2)⁻¹) := by gcongr
    _ = _ := by ring

end CollinearScattering
