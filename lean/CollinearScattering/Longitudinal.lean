/-
The longitudinal velocity change through the pair identity.

For a parallel beam `a_i = v_i e` and body `k`, put
  `Xil(x, ω) = -G ∑_{j ≠ k} m_j / (v_j - v_k) * ⟨g(x_j - x_k), ω_j - ω_k⟩`.
Along a solution with velocity perturbation `ω = p - a`, the total of `Xil(q, p - a)` is the
longitudinal velocity change `⟨e, c_k - a_k⟩`. The integrand is of second order.
-/
import CollinearScattering.FirstOrder
import CollinearScattering.FreeImpulse
import CollinearScattering.Conservation

open Filter Topology Set

namespace CollinearScattering

variable {n : ℕ}

/-- `∑_j c_j ⟨A_j, ω_j - ω_k⟩`. -/
noncomputable def wsum (c : Fin n → ℝ) (A ω : Fin n → Pt) (k : Fin n) : ℝ :=
  ∑ j, c j * (inner ℝ (A j) (ω j - ω k) : ℝ)

theorem wsum_sub_left (c : Fin n → ℝ) (A A' ω : Fin n → Pt) (k : Fin n) :
    wsum c (fun j => A j - A' j) ω k = wsum c A ω k - wsum c A' ω k := by
  unfold wsum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sub_left]; ring

theorem wsum_sub_right (c : Fin n → ℝ) (A ω ω' : Fin n → Pt) (k : Fin n) :
    wsum c A (ω - ω') k = wsum c A ω k - wsum c A ω' k := by
  unfold wsum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (ω - ω') j - (ω - ω') k = (ω j - ω k) - (ω' j - ω' k) := by
    simp only [Pi.sub_apply]; abel
  rw [this, inner_sub_right]; ring

theorem abs_wsum_le {c : Fin n → ℝ} {A ω : Fin n → Pt} {k : Fin n} {α : ℝ} (hα : 0 ≤ α)
    (hc : c k = 0) (hA : ∀ j, j ≠ k → ‖A j‖ ≤ α) :
    |wsum c A ω k| ≤ (∑ j, |c j|) * α * (2 * ‖ω‖) := by
  unfold wsum
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  by_cases hj : j = k
  · rw [hj, hc]; simp
  · rw [abs_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h1 := abs_real_inner_le_norm (A j) (ω j - ω k)
    have h2 := norm_coord_sub_le ω k j
    exact h1.trans (mul_le_mul (hA j hj) h2 (norm_nonneg _) hα)

/-- Coefficients `m_j / (v_j - v_k)`, zero for `j = k`. -/
noncomputable def coefK (m v : Fin n → ℝ) (k j : Fin n) : ℝ :=
  if j = k then 0 else m j / (v j - v k)

/-- `∑_{j ≠ k} m_j / |v_j - v_k|`. -/
noncomputable def Mk (m v : Fin n → ℝ) (k : Fin n) : ℝ := ∑ j, |coefK m v k j|

theorem Mk_nonneg (m v : Fin n → ℝ) (k : Fin n) : 0 ≤ Mk m v k :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The second-order longitudinal integrand. -/
noncomputable def Xil (G : ℝ) (m v : Fin n → ℝ) (k : Fin n) (x ω : Fin n → Pt) : ℝ :=
  -G * wsum (coefK m v k) (fun j => pairKernel (x j - x k)) ω k

variable {G : ℝ} {m v : Fin n → ℝ} {k : Fin n}

theorem Xil_sub_right (x ω ω' : Fin n → Pt) :
    Xil G m v k x (ω - ω') = Xil G m v k x ω - Xil G m v k x ω' := by
  unfold Xil; rw [wsum_sub_right]; ring

theorem abs_Xil_le (hG : 0 ≤ G) {x ω : Fin n → Pt} {r : ℝ} (hr : 0 < r)
    (hsep : ∀ i j, i ≠ j → r ≤ ‖x j - x i‖) :
    |Xil G m v k x ω| ≤ G * Mk m v k * (r ^ 2)⁻¹ * (2 * ‖ω‖) := by
  unfold Xil
  rw [abs_mul, abs_neg, abs_of_nonneg hG, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hG
  have := abs_wsum_le (c := coefK m v k) (A := fun j => pairKernel (x j - x k)) (ω := ω)
    (k := k) (α := (r ^ 2)⁻¹) (by positivity) (by simp [coefK])
    (fun j hj => norm_pairKernel_le hr (hsep k j (Ne.symm hj)))
  simpa [Mk, mul_assoc] using this

theorem abs_Xil_sub_le (hG : 0 ≤ G) {x x' ω : Fin n → Pt} {r : ℝ} (hr : 0 < r)
    (hsep : ∀ i j, i ≠ j → r ≤ ‖x j - x i‖) (hsep' : ∀ i j, i ≠ j → r ≤ ‖x' j - x' i‖) :
    |Xil G m v k x ω - Xil G m v k x' ω|
      ≤ G * Mk m v k * (4 * (2 * ‖x - x'‖) / r ^ 3) * (2 * ‖ω‖) := by
  unfold Xil
  rw [← mul_sub, ← wsum_sub_left, abs_mul, abs_neg, abs_of_nonneg hG, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hG
  have := abs_wsum_le (c := coefK m v k)
    (A := fun j => pairKernel (x j - x k) - pairKernel (x' j - x' k)) (ω := ω)
    (k := k) (α := 4 * (2 * ‖x - x'‖) / r ^ 3) (by positivity) (by simp [coefK])
    (fun j hj => by
      have h1 := pairKernel_sub_le hr (hsep k j (Ne.symm hj)) (hsep' k j (Ne.symm hj))
      have e : (x j - x k) - (x' j - x' k) = (x - x') j - (x - x') k := by
        simp only [Pi.sub_apply]; abel
      rw [e] at h1
      have h2 := norm_coord_sub_le (x - x') k j
      have hr3 : 0 < r ^ 3 := by positivity
      exact h1.trans (div_le_div_of_nonneg_right (by linarith) hr3.le))
  simpa [Mk, mul_assoc] using this

theorem abs_Xil_second_diff (hG : 0 ≤ G) {x x' h h' ω : Fin n → Pt} {r μ : ℝ} (hr : 0 < r)
    (hsep : ∀ i j, i ≠ j → 2 * r ≤ ‖x' j - x' i‖)
    (hx : ‖x - x'‖ ≤ r / 4) (hh : ‖h‖ ≤ μ) (hh' : ‖h'‖ ≤ μ) (hμ : μ ≤ r / 4) :
    |(Xil G m v k (x + h) ω - Xil G m v k x ω) - (Xil G m v k (x' + h') ω - Xil G m v k x' ω)|
      ≤ G * Mk m v k * (24 * (2 * μ) * (2 * ‖x - x'‖) / r ^ 4 + 4 * (2 * ‖h - h'‖) / r ^ 3)
        * (2 * ‖ω‖) := by
  have hμ0 : 0 ≤ μ := (norm_nonneg h).trans hh
  unfold Xil
  rw [← mul_sub, ← mul_sub, ← mul_sub, ← wsum_sub_left, ← wsum_sub_left, ← wsum_sub_left,
    abs_mul, abs_neg, abs_of_nonneg hG, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hG
  have := abs_wsum_le (c := coefK m v k)
    (A := fun j => (pairKernel ((x + h) j - (x + h) k) - pairKernel (x j - x k))
      - (pairKernel ((x' + h') j - (x' + h') k) - pairKernel (x' j - x' k))) (ω := ω)
    (k := k) (α := 24 * (2 * μ) * (2 * ‖x - x'‖) / r ^ 4 + 4 * (2 * ‖h - h'‖) / r ^ 3)
    (by positivity) (by simp [coefK])
    (fun j hj => by
      have hd := norm_coord_sub_le (x - x') k j
      have hk := norm_coord_sub_le h k j
      have hk' := norm_coord_sub_le h' k j
      have hkk := norm_coord_sub_le (h - h') k j
      have e3 : (x j - x k) - (x' j - x' k) = (x - x') j - (x - x') k := by
        simp only [Pi.sub_apply]; abel
      have e4 : (h j - h k) - (h' j - h' k) = (h - h') j - (h - h') k := by
        simp only [Pi.sub_apply]; abel
      have key := pairKernel_second_diff (u := x j - x k) (u' := x' j - x' k)
        (k := h j - h k) (k' := h' j - h' k) (μ := 2 * μ) hr (hsep k j (Ne.symm hj))
        (by rw [e3]; linarith) (by linarith) (by linarith) (by linarith)
      have e1 : (x + h) j - (x + h) k = (x j - x k) + (h j - h k) := by
        simp only [Pi.add_apply]; abel
      have e2 : (x' + h') j - (x' + h') k = (x' j - x' k) + (h' j - h' k) := by
        simp only [Pi.add_apply]; abel
      beta_reduce
      rw [e1, e2]
      rw [e3, e4] at key
      refine key.trans ?_
      gcongr)
  simpa [Mk, mul_assoc] using this

/-- **Pair identity for the longitudinal velocity change.** -/
theorem total_Xil_solution {q p : ℝ → Fin n → Pt} {κ R : ℝ} {e : Pt} {c : Fin n → Pt}
    (hsol : IsSolution G m q p) (hκ : 0 < κ) (hR : 0 < R)
    (hsep : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hv : ∀ j, j ≠ k → v j - v k ≠ 0)
    (hpast : ∀ i, Tendsto (fun t => p t i) atBot (𝓝 (beam e v i)))
    (hfut : ∀ i, Tendsto (fun t => p t i) atTop (𝓝 (c i))) :
    HasTotal (fun t => Xil G m v k (q t) (p t - beam e v)) (inner ℝ e (c k - beam e v k) : ℝ) := by
  set Θ : ℝ → ℝ := fun t => (inner ℝ e (p t k - beam e v k) : ℝ)
    + G * ∑ j, coefK m v k j * ‖q t j - q t k‖⁻¹ with hΘ
  have hd : ∀ t, HasDerivAt Θ (Xil G m v k (q t) (p t - beam e v)) t := by
    intro t
    have h1 : HasDerivAt (fun s => (inner ℝ e (p s k - beam e v k) : ℝ))
        (inner ℝ e (accel G m (q t) k) : ℝ) t :=
      (hasDerivAt_const t e).inner ℝ ((hsol.newton t k).sub_const _) |> fun h => by
        simpa using h
    have h2 : HasDerivAt (fun s => ∑ j, coefK m v k j * ‖q s j - q s k‖⁻¹)
        (∑ j, coefK m v k j * (-(inner ℝ (pairKernel (q t j - q t k)) (p t j - p t k) : ℝ))) t := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      by_cases hj : j = k
      · have : coefK m v k j = 0 := by simp [coefK, hj]
        simp only [this, zero_mul]
        exact hasDerivAt_const t 0
      · have hr : HasDerivAt (fun s => q s j - q s k) (p t j - p t k) t :=
          (hsol.velocity t j).sub (hsol.velocity t k)
        exact (hasDerivAt_inv_norm hr
          (sub_ne_zero.mpr (hsol.collisionFree t j k hj))).const_mul _
    have h3 := h1.add (h2.const_mul G)
    refine h3.congr_deriv (Eq.symm ?_)
    rw [inner_accel]
    unfold Xil wsum
    rw [neg_mul, ← mul_add, ← mul_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = k
    · simp [coefK, hj]
    · have hvj := hv j hj
      have e1 : p t j - p t k = (v j - v k) • e + ((p t - beam e v) j - (p t - beam e v) k) := by
        simp only [Pi.sub_apply, beam, sub_smul]; abel
      rw [if_neg hj]
      conv_rhs => rw [e1, inner_add_right, inner_smul_right, real_inner_comm e]
      simp only [coefK, if_neg hj]
      field_simp
      ring
  have hinv : ∀ {l : Filter ℝ}, Tendsto (fun t : ℝ => |t|) l atTop →
      Tendsto (fun t => ∑ j, coefK m v k j * ‖q t j - q t k‖⁻¹) l (𝓝 0) := by
    intro l hl
    have hadd : Tendsto (fun t : ℝ => R + |t|) l atTop := tendsto_atTop_add_const_left l R hl
    have hmul : Tendsto (fun t : ℝ => κ * (R + |t|)) l atTop := hadd.const_mul_atTop hκ
    have hi : Tendsto (fun t : ℝ => (κ * (R + |t|))⁻¹) l (𝓝 0) :=
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hmul
    suffices key : Tendsto (fun t => ∑ j, coefK m v k j * ‖q t j - q t k‖⁻¹) l
        (𝓝 (∑ _j : Fin n, (0 : ℝ))) by simpa using key
    refine tendsto_finsetSum _ fun j _ => ?_
    by_cases hj : j = k
    · have : coefK m v k j = 0 := by simp [coefK, hj]
      simp only [this, zero_mul]; exact tendsto_const_nhds
    · have hz : Tendsto (fun t => ‖q t j - q t k‖⁻¹) l (𝓝 0) := by
        refine squeeze_zero (fun t => by positivity) (fun t => ?_) hi
        have hpos : 0 < κ * (R + |t|) := by positivity
        exact inv_anti₀ hpos (hsep t k j (Ne.symm hj))
      simpa using hz.const_mul (coefK m v k j)
  refine HasTotal.of_primitive hd ?_ ?_
  · have h1 : Tendsto (fun t => (inner ℝ e (p t k - beam e v k) : ℝ)) atBot
        (𝓝 (inner ℝ e (beam e v k - beam e v k))) :=
      Filter.Tendsto.inner (𝕜 := ℝ) tendsto_const_nhds ((hpast k).sub_const (beam e v k))
    rw [sub_self, inner_zero_right] at h1
    have h2 := h1.add ((hinv tendsto_abs_atBot_atTop).const_mul G)
    rw [mul_zero, add_zero] at h2
    exact h2
  · have h1 : Tendsto (fun t => (inner ℝ e (p t k - beam e v k) : ℝ)) atTop
        (𝓝 (inner ℝ e (c k - beam e v k))) :=
      Filter.Tendsto.inner (𝕜 := ℝ) tendsto_const_nhds ((hfut k).sub_const (beam e v k))
    have h2 := h1.add ((hinv tendsto_abs_atTop_atTop).const_mul G)
    rw [mul_zero, add_zero] at h2
    exact h2

end CollinearScattering
