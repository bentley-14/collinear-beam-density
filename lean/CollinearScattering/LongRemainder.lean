/-
The longitudinal velocity change minus its second-order model is Lipschitz in the
offsets with a third-order constant.
-/
import CollinearScattering.Longitudinal

open Filter Topology Set

namespace CollinearScattering

theorem tau_inv4_le {τ : ℝ} (hτ : 0 ≤ τ) : τ * ((1 + τ) ^ 4)⁻¹ ≤ ((1 + τ) ^ 2)⁻¹ := by
  have h : (1 + τ) ^ 4 = (1 + τ) ^ 2 * (1 + τ) ^ 2 := by ring
  rw [h, mul_inv, ← mul_assoc]
  have h2 : τ * ((1 + τ) ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; nlinarith
  calc τ * ((1 + τ) ^ 2)⁻¹ * ((1 + τ) ^ 2)⁻¹ ≤ 1 * ((1 + τ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = ((1 + τ) ^ 2)⁻¹ := one_mul _

theorem tau_inv3_le {τ : ℝ} (hτ : 0 ≤ τ) : τ * ((1 + τ) ^ 3)⁻¹ ≤ ((1 + τ) ^ 2)⁻¹ := by
  have h : (1 + τ) ^ 3 = (1 + τ) * (1 + τ) ^ 2 := by ring
  rw [h, mul_inv, ← mul_assoc]
  have h2 : τ * (1 + τ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
  calc τ * (1 + τ)⁻¹ * ((1 + τ) ^ 2)⁻¹ ≤ 1 * ((1 + τ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = ((1 + τ) ^ 2)⁻¹ := one_mul _

theorem inv3_le {τ : ℝ} (hτ : 0 ≤ τ) : ((1 + τ) ^ 3)⁻¹ ≤ ((1 + τ) ^ 2)⁻¹ := by
  apply inv_anti₀ (by positivity)
  have h : (1 + τ) ^ 3 = (1 + τ) * (1 + τ) ^ 2 := by ring
  rw [h]
  nlinarith [sq_nonneg (1 + τ)]

theorem long_alg1 {κ C L β τ : ℝ} (hκ : κ ≠ 0) (hP : 1 + τ ≠ 0) :
    (24 * (2 * (2 * C * τ)) * (2 * β) / (κ / 2 * (1 + τ)) ^ 4
        + 4 * (2 * (4 * L * β * τ)) / (κ / 2 * (1 + τ)) ^ 3) * (2 * (2 * C))
      = 12288 * C ^ 2 / κ ^ 4 * β * (τ * ((1 + τ) ^ 4)⁻¹)
        + 1024 * L * C / κ ^ 3 * β * (τ * ((1 + τ) ^ 3)⁻¹) := by
  field_simp
  ring

theorem long_alg2 {κ C L β τ : ℝ} (hκ : κ ≠ 0) (hP : 1 + τ ≠ 0) :
    4 * (2 * (2 * C * τ)) / (κ * (1 + τ)) ^ 3 * (2 * (4 * L * β))
      = 128 * L * C / κ ^ 3 * β * (τ * ((1 + τ) ^ 3)⁻¹) := by
  field_simp
  ring

theorem long_alg3 {κ C L β τ : ℝ} (hκ : κ ≠ 0) (hP : 1 + τ ≠ 0) :
    4 * (2 * β) / (κ * (1 + τ)) ^ 3 * (2 * (2 * L * C))
      = 32 * L * C / κ ^ 3 * β * ((1 + τ) ^ 3)⁻¹ := by
  field_simp
  ring

theorem long_alg4 {κ rem β τ : ℝ} (hκ : κ ≠ 0) (hP : 1 + τ ≠ 0) :
    ((κ * (1 + τ)) ^ 2)⁻¹ * (2 * (rem * β)) = 2 * rem / κ ^ 2 * β * ((1 + τ) ^ 2)⁻¹ := by
  field_simp

variable {n : ℕ} {G : ℝ} {m v : Fin n → ℝ} {k : Fin n}

theorem long_pointwise (hG : 0 ≤ G) {x x' z z' w w' d d' : Fin n → Pt} {κ C L rem β τ : ℝ}
    (hκ : 0 < κ) (hτ : 0 ≤ τ) (hC : 0 ≤ C) (hL : 0 ≤ L) (hrem : 0 ≤ rem)
    (hsepq' : ∀ i j, i ≠ j → κ * (1 + τ) ≤ ‖(x' + z') j - (x' + z') i‖)
    (hfree : ∀ i j, i ≠ j → κ * (1 + τ) ≤ ‖x j - x i‖)
    (hfree' : ∀ i j, i ≠ j → κ * (1 + τ) ≤ ‖x' j - x' i‖)
    (hβ : ‖x - x'‖ = β) (hβs : β ≤ κ / 8) (hC16 : 16 * C ≤ κ)
    (hw : ‖w‖ ≤ 2 * C) (hz : ‖z‖ ≤ 2 * C * τ) (hz' : ‖z'‖ ≤ 2 * C * τ)
    (hzz : ‖z - z'‖ ≤ 4 * L * β * τ) (hww : ‖w - w'‖ ≤ 4 * L * β) (hd : ‖d‖ ≤ 2 * L * C)
    (hdd : ‖d - d'‖ ≤ rem * β) :
    |(Xil G m v k (x + z) w - Xil G m v k x (w - d))
        - (Xil G m v k (x' + z') w' - Xil G m v k x' (w' - d'))|
      ≤ G * Mk m v k * (12288 * C ^ 2 / κ ^ 4 + 1184 * L * C / κ ^ 3 + 2 * rem / κ ^ 2) * β
        * ((1 + τ) ^ 2)⁻¹ := by
  have hMk := Mk_nonneg m v k
  have hβ0 : 0 ≤ β := by rw [← hβ]; exact norm_nonneg _
  have hP : 0 < 1 + τ := by linarith
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hP0 : 1 + τ ≠ 0 := hP.ne'
  have hr1 : 0 < κ * (1 + τ) := by positivity
  have hr : 0 < κ / 2 * (1 + τ) := by positivity
  have hGM : 0 ≤ G * Mk m v k := mul_nonneg hG hMk
  have hi4 := tau_inv4_le hτ
  have hi3 := tau_inv3_le hτ
  have hi3' := inv3_le hτ
  have hinv : 0 ≤ ((1 + τ) ^ 2)⁻¹ := by positivity
  -- T1
  have T1 := abs_Xil_second_diff (G := G) (m := m) (v := v) (k := k) (ω := w) hG hr
    (x := x) (x' := x') (h := z) (h' := z') (μ := 2 * C * τ)
    (fun i j hij => by have := hfree' i j hij; linarith)
    (by rw [hβ]; nlinarith) hz hz' (by nlinarith)
  have T1' : |(Xil G m v k (x + z) w - Xil G m v k x w)
      - (Xil G m v k (x' + z') w - Xil G m v k x' w)|
      ≤ G * Mk m v k * (12288 * C ^ 2 / κ ^ 4 + 1024 * L * C / κ ^ 3) * β * ((1 + τ) ^ 2)⁻¹ := by
    refine T1.trans ?_
    rw [hβ]
    calc G * Mk m v k * (24 * (2 * (2 * C * τ)) * (2 * β) / (κ / 2 * (1 + τ)) ^ 4
            + 4 * (2 * ‖z - z'‖) / (κ / 2 * (1 + τ)) ^ 3) * (2 * ‖w‖)
        ≤ G * Mk m v k * ((24 * (2 * (2 * C * τ)) * (2 * β) / (κ / 2 * (1 + τ)) ^ 4
            + 4 * (2 * (4 * L * β * τ)) / (κ / 2 * (1 + τ)) ^ 3) * (2 * (2 * C))) := by
          rw [mul_assoc]
          gcongr
      _ = G * Mk m v k * (12288 * C ^ 2 / κ ^ 4 * β * (τ * ((1 + τ) ^ 4)⁻¹)
            + 1024 * L * C / κ ^ 3 * β * (τ * ((1 + τ) ^ 3)⁻¹)) := by rw [long_alg1 hκ0 hP0]
      _ ≤ G * Mk m v k * (12288 * C ^ 2 / κ ^ 4 * β * ((1 + τ) ^ 2)⁻¹
            + 1024 * L * C / κ ^ 3 * β * ((1 + τ) ^ 2)⁻¹) := by gcongr
      _ = _ := by ring
  -- T2
  have T2 := abs_Xil_sub_le (G := G) (m := m) (v := v) (k := k) (ω := w - w') hG hr1
    (x := x' + z') (x' := x') hsepq' hfree'
  have T2' : |Xil G m v k (x' + z') (w - w') - Xil G m v k x' (w - w')|
      ≤ G * Mk m v k * (128 * L * C / κ ^ 3) * β * ((1 + τ) ^ 2)⁻¹ := by
    refine T2.trans ?_
    have e : x' + z' - x' = z' := by abel
    rw [e]
    calc G * Mk m v k * (4 * (2 * ‖z'‖) / (κ * (1 + τ)) ^ 3) * (2 * ‖w - w'‖)
        ≤ G * Mk m v k * (4 * (2 * (2 * C * τ)) / (κ * (1 + τ)) ^ 3 * (2 * (4 * L * β))) := by
          rw [mul_assoc]
          gcongr
      _ = G * Mk m v k * (128 * L * C / κ ^ 3 * β * (τ * ((1 + τ) ^ 3)⁻¹)) := by
          rw [long_alg2 hκ0 hP0]
      _ ≤ G * Mk m v k * (128 * L * C / κ ^ 3 * β * ((1 + τ) ^ 2)⁻¹) := by gcongr
      _ = _ := by ring
  -- T3
  have T3 := abs_Xil_sub_le (G := G) (m := m) (v := v) (k := k) (ω := d) hG hr1
    (x := x) (x' := x') hfree hfree'
  have T3' : |Xil G m v k x d - Xil G m v k x' d|
      ≤ G * Mk m v k * (32 * L * C / κ ^ 3) * β * ((1 + τ) ^ 2)⁻¹ := by
    refine T3.trans ?_
    rw [hβ]
    calc G * Mk m v k * (4 * (2 * β) / (κ * (1 + τ)) ^ 3) * (2 * ‖d‖)
        ≤ G * Mk m v k * (4 * (2 * β) / (κ * (1 + τ)) ^ 3 * (2 * (2 * L * C))) := by
          rw [mul_assoc]
          gcongr
      _ = G * Mk m v k * (32 * L * C / κ ^ 3 * β * ((1 + τ) ^ 3)⁻¹) := by
          rw [long_alg3 hκ0 hP0]
      _ ≤ G * Mk m v k * (32 * L * C / κ ^ 3 * β * ((1 + τ) ^ 2)⁻¹) := by gcongr
      _ = _ := by ring
  -- T4
  have T4 := abs_Xil_le (G := G) (m := m) (v := v) (k := k) (ω := d - d') hG hr1 (x := x') hfree'
  have T4' : |Xil G m v k x' (d - d')|
      ≤ G * Mk m v k * (2 * rem / κ ^ 2) * β * ((1 + τ) ^ 2)⁻¹ := by
    refine T4.trans ?_
    calc G * Mk m v k * ((κ * (1 + τ)) ^ 2)⁻¹ * (2 * ‖d - d'‖)
        ≤ G * Mk m v k * (((κ * (1 + τ)) ^ 2)⁻¹ * (2 * (rem * β))) := by
          rw [mul_assoc]
          gcongr
      _ = _ := by rw [long_alg4 hκ0 hP0]; ring
  have hsplit : (Xil G m v k (x + z) w - Xil G m v k x (w - d))
      - (Xil G m v k (x' + z') w' - Xil G m v k x' (w' - d'))
      = ((Xil G m v k (x + z) w - Xil G m v k x w)
          - (Xil G m v k (x' + z') w - Xil G m v k x' w))
        + (Xil G m v k (x' + z') (w - w') - Xil G m v k x' (w - w'))
        + (Xil G m v k x d - Xil G m v k x' d) + Xil G m v k x' (d - d') := by
    simp only [Xil_sub_right]
    ring
  rw [hsplit]
  have habs : ∀ a b c e : ℝ, |a + b + c + e| ≤ |a| + |b| + |c| + |e| := fun a b c e =>
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  refine (habs _ _ _ _).trans ?_
  have hsum := add_le_add (add_le_add (add_le_add T1' T2') T3') T4'
  refine hsum.trans (le_of_eq ?_)
  ring

/-- The third-order constant. -/
noncomputable def cH (G κ : ℝ) (m v : Fin n → ℝ) (k : Fin n) : ℝ :=
  G * Mk m v k * (12288 * forceConst G κ m ^ 2 / κ ^ 4
    + 1184 * lipK G κ m * forceConst G κ m / κ ^ 3 + 2 * remConst G κ 1 m / κ ^ 2)

/-- **Longitudinal remainder.** For two separated solutions (R = 1) with the same parallel
incoming beam, the difference of (true integrand minus model integrand) has total at most
`2 cH β`. -/
theorem longitudinal_remainder {q p q' p' : ℝ → Fin n → Pt} {κ : ℝ} {e : Pt}
    (hsol : IsSolution G m q p) (hsol' : IsSolution G m q' p')
    (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ)
    (hsep : ∀ t i j, i ≠ j → κ * (1 + |t|) ≤ ‖q t j - q t i‖)
    (hsep' : ∀ t i j, i ≠ j → κ * (1 + |t|) ≤ ‖q' t j - q' t i‖)
    (hfree : ∀ t i j, i ≠ j →
      κ * (1 + |t|) ≤ ‖(q 0 + t • beam e v) j - (q 0 + t • beam e v) i‖)
    (hfree' : ∀ t i j, i ≠ j →
      κ * (1 + |t|) ≤ ‖(q' 0 + t • beam e v) j - (q' 0 + t • beam e v) i‖)
    (hpast : ∀ i, Tendsto (fun t => p t i) atBot (𝓝 (beam e v i)))
    (hpast' : ∀ i, Tendsto (fun t => p' t i) atBot (𝓝 (beam e v i)))
    (hL : 4 * lipK G κ m ≤ 1) (hC16 : 16 * forceConst G κ m ≤ κ)
    (hβ : ‖q 0 - q' 0‖ ≤ κ / 8)
    {V0 V0' : ℝ → Fin n → Pt}
    (hV0 : ∀ t, HasDerivAt V0 (accel G m (q 0 + t • beam e v)) t)
    (hV0' : ∀ t, HasDerivAt V0' (accel G m (q' 0 + t • beam e v)) t)
    (hV0lim : Tendsto V0 atBot (𝓝 0)) (hV0lim' : Tendsto V0' atBot (𝓝 0)) {l l' : ℝ}
    (hl : HasTotal (fun t => Xil G m v k (q t) (p t - beam e v)
      - Xil G m v k (q 0 + t • beam e v) (V0 t)) l)
    (hl' : HasTotal (fun t => Xil G m v k (q' t) (p' t - beam e v)
      - Xil G m v k (q' 0 + t • beam e v) (V0' t)) l') :
    |l - l'| ≤ 2 * (cH G κ m v k * ‖q 0 - q' 0‖) := by
  have hC := forceConst_nonneg (m := m) hG hm hκ
  have hLk := lipK_nonneg (m := m) hG hm hκ
  have hrem : 0 ≤ remConst G κ 1 m := by unfold remConst; positivity
  have hMk := Mk_nonneg m v k
  have hcH : 0 ≤ cH G κ m v k := by unfold cH; positivity
  have h1 : (1 : ℝ) ≤ 1 := le_rfl
  have hκR : ∀ t : ℝ, κ * (1 + |t|) = κ * (1 + |t|) := fun _ => rfl
  have hC16' : 16 * forceConst G κ m ≤ κ * 1 := by linarith
  have hβ' : ‖q 0 - q' 0‖ ≤ κ * 1 / 8 := by linarith
  have key := (hl.sub hl').norm_le (c := cH G κ m v k * ‖q 0 - q' 0‖) (R := 1)
    (by positivity) one_pos (fun t => ?_)
  · rw [Real.norm_eq_abs] at key
    linarith
  rw [Real.norm_eq_abs]
  have hw := norm_p_sub_le hsol hG hm hκ one_pos hsep hpast t
  have hz := norm_q_sub_free_le hsol hG hm hκ one_pos hsep hpast t
  have hz' := norm_q_sub_free_le hsol' hG hm hκ one_pos hsep' hpast' t
  have hdf := solutions_diff hsol hsol' hG hm hκ h1 hsep hsep' hpast hpast' hL t
  have hd := first_order_error hsol hG hm hκ one_pos hsep hfree hpast hV0 hV0lim t
  have hdd := first_order_remainder hsol hsol' hG hm hκ h1 hsep hsep' hfree' hpast hpast' hL
    hC16' hβ' hV0 hV0' hV0lim hV0lim' t
  simp only [div_one] at hw hz hz' hdf hd hdd
  have e1 : q t = (q 0 + t • beam e v) + (q t - (q 0 + t • beam e v)) := by abel
  have e2 : q' t = (q' 0 + t • beam e v) + (q' t - (q' 0 + t • beam e v)) := by abel
  have e3 : V0 t = (p t - beam e v) - ((p t - beam e v) - V0 t) := by abel
  have e4 : V0' t = (p' t - beam e v) - ((p' t - beam e v) - V0' t) := by abel
  have hpt := long_pointwise (G := G) (m := m) (v := v) (k := k) hG
    (x := q 0 + t • beam e v) (x' := q' 0 + t • beam e v)
    (z := q t - (q 0 + t • beam e v)) (z' := q' t - (q' 0 + t • beam e v))
    (w := p t - beam e v) (w' := p' t - beam e v)
    (d := (p t - beam e v) - V0 t) (d' := (p' t - beam e v) - V0' t)
    (κ := κ) (C := forceConst G κ m) (L := lipK G κ m) (rem := remConst G κ 1 m)
    (β := ‖q 0 - q' 0‖) (τ := |t|) hκ (abs_nonneg t) hC hLk hrem
    (fun i j hij => by rw [← e2]; exact hsep' t i j hij) (hfree t) (hfree' t)
    (by congr 1; abel) hβ hC16 hw hz hz'
    (by
      have e : (q t - (q 0 + t • beam e v)) - (q' t - (q' 0 + t • beam e v))
          = (q t - q' t) - (q 0 - q' 0) := by abel
      rw [e]; exact hdf.2.1)
    (by
      have e : (p t - beam e v) - (p' t - beam e v) = p t - p' t := by abel
      rw [e]; exact hdf.1)
    (by linarith) hdd
  rw [← e1, ← e2, ← e3, ← e4] at hpt
  refine hpt.trans (le_of_eq ?_)
  unfold cH
  ring

end CollinearScattering
