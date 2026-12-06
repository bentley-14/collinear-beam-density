/-
A solution on the past half-line with incoming velocities exactly `a`, ending at a
prescribed configuration `b` at time 0. Only the free lines `b + t a` for `t ≤ 0` need to be
separated. The proof is the contraction of `Existence.lean` with the force evaluated along the
trial trajectory at time `-|t|`; the fixed point is a solution for `t ≤ 0`.
-/
import CollinearScattering.Existence
import CollinearScattering.FirstOrder

open Filter Topology Set
open scoped NNReal BoundedContinuousFunction

namespace CollinearScattering

variable {n : ℕ} {G κ R : ℝ} {m : Fin n → ℝ} {b a : Fin n → Pt}

/-- Hypotheses of the half-line existence theorem. -/
structure SetupH (G κ R : ℝ) (m : Fin n → ℝ) (b a : Fin n → Pt) : Prop where
  hG : 0 ≤ G
  hm : ∀ j, 0 ≤ m j
  hκ : 0 < κ
  hR : 1 ≤ R
  hfree : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖(b j - b i) + t • (a j - a i)‖
  hR1 : 8 * forceConst G (κ / 2) m ≤ κ * R
  hR2 : 4 * lipConst G κ m ≤ R

/-- Trial trajectory evaluated at time `-|t|`. -/
noncomputable def trajH (b a : Fin n → Pt) (ζ : ℝ →ᵇ (Fin n → Pt)) (t : ℝ) : Fin n → Pt :=
  traj b a ζ (-|t|)

theorem continuous_trajH (ζ : ℝ →ᵇ (Fin n → Pt)) : Continuous (trajH b a ζ) :=
  (continuous_traj ζ).comp continuous_abs.neg

theorem trajH_of_nonpos (ζ : ℝ →ᵇ (Fin n → Pt)) {t : ℝ} (ht : t ≤ 0) :
    trajH b a ζ t = traj b a ζ t := by
  unfold trajH; rw [abs_of_nonpos ht, neg_neg]

theorem trajH_sep (S : SetupH G κ R m b a) {ζ : ℝ →ᵇ (Fin n → Pt)} (hζ : ‖ζ‖ ≤ κ / 4)
    (t : ℝ) (i j : Fin n) (hij : i ≠ j) :
    κ / 2 * (R + |t|) ≤ ‖trajH b a ζ t j - trajH b a ζ t i‖ := by
  have hfree := S.hfree (-|t|) (by simp) i j hij
  rw [abs_neg, abs_abs] at hfree
  have ht : 0 ≤ |t| := abs_nonneg t
  have hR := S.hR
  have hκ := S.hκ
  obtain ⟨x, hx⟩ : ∃ x : Pt, x = (b j - b i) + (-|t|) • (a j - a i) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Pt, y = (1 + |t|) • (ζ (-|t|) j - ζ (-|t|) i) := ⟨_, rfl⟩
  rw [← hx] at hfree
  have hsplit : trajH b a ζ t j - trajH b a ζ t i = x + y := by
    simp only [trajH, traj, Pi.add_apply, Pi.smul_apply, hx, hy, smul_sub, abs_neg, abs_abs]
    abel
  have hy' : ‖y‖ ≤ (1 + |t|) * (κ / 4 + κ / 4) := by
    rw [hy, norm_smul, Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (norm_sub_le _ _).trans
      (add_le_add ((norm_coord_le ζ _ j).trans hζ) ((norm_coord_le ζ _ i).trans hζ))
  have hxy : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by
    calc ‖x‖ = ‖(x + y) - y‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  rw [hsplit]
  nlinarith

theorem continuous_accel_trajH (S : SetupH G κ R m b a) {ζ : ℝ →ᵇ (Fin n → Pt)}
    (hζ : ‖ζ‖ ≤ κ / 4) : Continuous fun t => accel G m (trajH b a ζ t) := by
  have hc := continuous_trajH (b := b) (a := a) ζ
  refine continuous_pi fun i => ?_
  unfold accel
  refine (continuous_finset_sum _ fun j _ => ?_).const_smul G
  by_cases h : j = i
  · simp only [if_pos h]; exact continuous_const
  · simp only [if_neg h]
    have hd : Continuous fun t => trajH b a ζ t j - trajH b a ζ t i :=
      ((continuous_apply j).comp hc).sub ((continuous_apply i).comp hc)
    refine (continuous_const.div (hd.norm.pow 3) fun t => ?_).smul hd
    have hs := trajH_sep S hζ t i j (Ne.symm h)
    have hpos : 0 < κ / 2 * (R + |t|) := by
      have := S.hκ; have := S.hR; have := abs_nonneg t
      positivity
    exact pow_ne_zero 3 (lt_of_lt_of_le hpos hs).ne'

theorem norm_accel_trajH_le (S : SetupH G κ R m b a) {ζ : ℝ →ᵇ (Fin n → Pt)}
    (hζ : ‖ζ‖ ≤ κ / 4) (t : ℝ) :
    ‖accel G m (trajH b a ζ t)‖ ≤ forceConst G (κ / 2) m * ((R + |t|) ^ 2)⁻¹ := by
  have hκ2 : 0 < κ / 2 := half_pos S.hκ
  have hR0 : 0 < R := lt_of_lt_of_le one_pos S.hR
  have hC := forceConst_nonneg (m := m) S.hG S.hm hκ2
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  exact norm_accel_le_of_sep (q := trajH b a ζ) S.hG S.hm hκ2 hR0 (trajH_sep S hζ) t i

theorem lipConst_nonnegH (S : SetupH G κ R m b a) : 0 ≤ lipConst G κ m := by
  have := S.hG; have := S.hκ
  have : 0 ≤ ∑ j, m j := Finset.sum_nonneg fun j _ => S.hm j
  unfold lipConst; positivity

theorem norm_accel_trajH_sub_le (S : SetupH G κ R m b a) {ζ ζ' : ℝ →ᵇ (Fin n → Pt)}
    (hζ : ‖ζ‖ ≤ κ / 4) (hζ' : ‖ζ'‖ ≤ κ / 4) (t : ℝ) :
    ‖accel G m (trajH b a ζ t) - accel G m (trajH b a ζ' t)‖
      ≤ lipConst G κ m * dist ζ ζ' * ((R + |t|) ^ 2)⁻¹ := by
  have hκ := S.hκ
  have hR := S.hR
  have ht : 0 ≤ |t| := abs_nonneg t
  have hpos : 0 < R + |t| := by linarith
  have hr : 0 < κ / 2 * (R + |t|) := by positivity
  have hM : 0 ≤ ∑ j, m j := Finset.sum_nonneg fun j _ => S.hm j
  have hG := S.hG
  have hd : ‖trajH b a ζ t - trajH b a ζ' t‖ ≤ (R + |t|) * dist ζ ζ' := by
    have e : trajH b a ζ t - trajH b a ζ' t = (1 + |t|) • (ζ (-|t|) - ζ' (-|t|)) := by
      simp only [trajH, traj, smul_sub, abs_neg, abs_abs]; abel
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖ζ (-|t|) - ζ' (-|t|)‖ ≤ dist ζ ζ' := by
      rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist _
    have h2 : 0 ≤ dist ζ ζ' := dist_nonneg
    nlinarith [norm_nonneg (ζ (-|t|) - ζ' (-|t|))]
  refine (pi_norm_le_iff_of_nonneg (by have := lipConst_nonnegH S; positivity)).2 fun i => ?_
  have h := norm_accel_sub_le (G := G) (m := m) (q := trajH b a ζ t) (q' := trajH b a ζ' t)
    (i := i) hG S.hm hr (fun j hj => trajH_sep S hζ t i j hj.symm)
    (fun j hj => trajH_sep S hζ' t i j hj.symm)
  have hr3 : 0 < (κ / 2 * (R + |t|)) ^ 3 := by positivity
  calc ‖(accel G m (trajH b a ζ t) - accel G m (trajH b a ζ' t)) i‖
      ≤ G * (∑ j, m j) * (8 * ‖trajH b a ζ t - trajH b a ζ' t‖ / (κ / 2 * (R + |t|)) ^ 3) := h
    _ ≤ G * (∑ j, m j) * (8 * ((R + |t|) * dist ζ ζ') / (κ / 2 * (R + |t|)) ^ 3) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hG hM)
        apply div_le_div_of_nonneg_right _ hr3.le
        linarith
    _ = lipConst G κ m * dist ζ ζ' * ((R + |t|) ^ 2)⁻¹ := by
        unfold lipConst
        have h1 : κ ≠ 0 := hκ.ne'
        have h2 : R + |t| ≠ 0 := hpos.ne'
        field_simp

/-- `ξ` is the image of `ζ` under the integral operator. -/
def IsImageH (G : ℝ) (m : Fin n → ℝ) (b a : Fin n → Pt) (ζ ξ : ℝ →ᵇ (Fin n → Pt)) : Prop :=
  ∃ V Z : ℝ → (Fin n → Pt), (∀ t, HasDerivAt V (accel G m (trajH b a ζ t)) t) ∧
    (∀ t, HasDerivAt Z (V t) t) ∧ Z 0 = 0 ∧ Tendsto V atBot (𝓝 0) ∧
    (∃ l, Tendsto V atTop (𝓝 l)) ∧ ∀ t, (1 + |t|) • ξ t = Z t

theorem exists_imageH (S : SetupH G κ R m b a) {ζ : ℝ →ᵇ (Fin n → Pt)} (hζ : ‖ζ‖ ≤ κ / 4) :
    ∃ ξ : ℝ →ᵇ (Fin n → Pt), ‖ξ‖ ≤ κ / 4 ∧ IsImageH G m b a ζ ξ := by
  have hκ := S.hκ
  have hR0 : 0 < R := lt_of_lt_of_le one_pos S.hR
  have hC := forceConst_nonneg (m := m) S.hG S.hm (half_pos hκ)
  obtain ⟨V, Z, hV, hZ, hZ0, hbot, htop⟩ := exists_primitives (continuous_accel_trajH S hζ) S.hR
    (norm_accel_trajH_le S hζ)
  have hVb : ∀ t, ‖V t‖ ≤ 2 * forceConst G (κ / 2) m / R :=
    norm_le_of_deriv_decay hC hR0 hV (norm_accel_trajH_le S hζ) hbot
  have hZb := norm_le_mul_abs_of_deriv_le hZ hVb hZ0
  have hK : 2 * forceConst G (κ / 2) m / R ≤ κ / 4 := by
    rw [div_le_iff₀ hR0]; have := S.hR1; linarith
  have hK0 : 0 ≤ 2 * forceConst G (κ / 2) m / R := by positivity
  have hZc : Continuous Z := continuous_iff_continuousAt.2 fun t => (hZ t).continuousAt
  have hcont : Continuous fun t : ℝ => (1 + |t|)⁻¹ • Z t :=
    ((continuous_const.add continuous_abs).inv₀ fun t => by show (1:ℝ) + |t| ≠ 0; positivity).smul hZc
  have hbound : ∀ t : ℝ, ‖(1 + |t|)⁻¹ • Z t‖ ≤ κ / 4 := by
    intro t
    have ht : 0 ≤ |t| := abs_nonneg t
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    have := hZb t
    nlinarith
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hcont (κ / 4) hbound, ?_,
    V, Z, hV, hZ, hZ0, hbot, htop, fun t => ?_⟩
  · exact (BoundedContinuousFunction.norm_le (by positivity)).2 hbound
  · have ht : (1 + |t|) ≠ 0 := by positivity
    simp [smul_smul, ht]

theorem image_dist_leH (S : SetupH G κ R m b a) {ζ ζ' ξ ξ' : ℝ →ᵇ (Fin n → Pt)}
    (hζ : ‖ζ‖ ≤ κ / 4) (hζ' : ‖ζ'‖ ≤ κ / 4)
    (h : IsImageH G m b a ζ ξ) (h' : IsImageH G m b a ζ' ξ') :
    dist ξ ξ' ≤ 2⁻¹ * dist ζ ζ' := by
  obtain ⟨V, Z, hV, hZ, hZ0, hbot, -, hξ⟩ := h
  obtain ⟨V', Z', hV', hZ', hZ0', hbot', -, hξ'⟩ := h'
  have hR0 : 0 < R := lt_of_lt_of_le one_pos S.hR
  have hL := lipConst_nonnegH S
  have hd : 0 ≤ dist ζ ζ' := dist_nonneg
  have hWlim : Tendsto (fun t => V t - V' t) atBot (𝓝 0) := by
    simpa using hbot.sub hbot'
  have hWb : ∀ t, ‖V t - V' t‖ ≤ 2 * (lipConst G κ m * dist ζ ζ') / R :=
    norm_le_of_deriv_decay (W := fun t => V t - V' t) (mul_nonneg hL hd) hR0
      (fun t => (hV t).sub (hV' t)) (norm_accel_trajH_sub_le S hζ hζ') hWlim
  have hYb := norm_le_mul_abs_of_deriv_le (Z := fun t => Z t - Z' t)
    (fun t => (hZ t).sub (hZ' t)) hWb (by simp [hZ0, hZ0'])
  have hK : 2 * (lipConst G κ m * dist ζ ζ') / R ≤ 2⁻¹ * dist ζ ζ' := by
    rw [div_le_iff₀ hR0]; nlinarith [S.hR2]
  refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_
  have ht : 0 ≤ |t| := abs_nonneg t
  have e : (1 + |t|) • (ξ t - ξ' t) = Z t - Z' t := by rw [smul_sub, hξ, hξ']
  have h1 := hYb t
  rw [← e, norm_smul, Real.norm_of_nonneg (by positivity)] at h1
  rw [dist_eq_norm]
  have hn := norm_nonneg (ξ t - ξ' t)
  have hK0 : 0 ≤ 2 * (lipConst G κ m * dist ζ ζ') / R := by positivity
  nlinarith

theorem exists_fixedH (S : SetupH G κ R m b a) :
    ∃ ζ : ℝ →ᵇ (Fin n → Pt), ‖ζ‖ ≤ κ / 4 ∧ IsImageH G m b a ζ ζ := by
  classical
  have hclosed : IsClosed {ζ : ℝ →ᵇ (Fin n → Pt) | ‖ζ‖ ≤ κ / 4} :=
    isClosed_le continuous_norm continuous_const
  haveI : CompleteSpace ↥{ζ : ℝ →ᵇ (Fin n → Pt) | ‖ζ‖ ≤ κ / 4} := hclosed.completeSpace_coe
  haveI : Nonempty ↥{ζ : ℝ →ᵇ (Fin n → Pt) | ‖ζ‖ ≤ κ / 4} :=
    ⟨⟨0, by simp only [mem_setOf_eq, norm_zero]; have := S.hκ; positivity⟩⟩
  let Φ : ↥{ζ : ℝ →ᵇ (Fin n → Pt) | ‖ζ‖ ≤ κ / 4} → ↥{ζ : ℝ →ᵇ (Fin n → Pt) | ‖ζ‖ ≤ κ / 4} :=
    fun ζ => ⟨(exists_imageH S ζ.2).choose, (exists_imageH S ζ.2).choose_spec.1⟩
  have hΦ : ∀ ζ, IsImageH G m b a ζ.1 (Φ ζ).1 := fun ζ => (exists_imageH S ζ.2).choose_spec.2
  have hcontr : ContractingWith (2⁻¹ : ℝ≥0) Φ := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; push_cast; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have := image_dist_leH S x.2 y.2 (hΦ x) (hΦ y)
    simpa [Subtype.dist_eq] using this
  refine ⟨(ContractingWith.fixedPoint Φ hcontr).1, (ContractingWith.fixedPoint Φ hcontr).2, ?_⟩
  have hfix := hcontr.fixedPoint_isFixedPt
  have := hΦ (ContractingWith.fixedPoint Φ hcontr)
  rwa [hfix.eq] at this

/-- **Past half-line solution.** Under `SetupH` there are `q, p` with `q 0 = b`, satisfying
Newton's equations at every `t ≤ 0`, with incoming velocities exactly `a`, pair separations at
least `κ / 2 * (R + |t|)` and velocities within `2 C / R` of `a`, for `t ≤ 0`. -/
theorem exists_past_solution (S : SetupH G κ R m b a) :
    ∃ q p : ℝ → Fin n → Pt, q 0 = b ∧
      (∀ t, t ≤ 0 → HasDerivAt q (p t) t ∧ HasDerivAt p (accel G m (q t)) t) ∧
      (∀ i, Tendsto (fun t => p t i) atBot (𝓝 (a i))) ∧
      (∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ / 2 * (R + |t|) ≤ ‖q t j - q t i‖) ∧
      ∀ t, ‖p t - a‖ ≤ 2 * forceConst G (κ / 2) m / R := by
  obtain ⟨ζ, hζ, V, Z, hV, hZ, hZ0, hbot, -, hξ⟩ := exists_fixedH S
  have hR0 : 0 < R := lt_of_lt_of_le one_pos S.hR
  have hC := forceConst_nonneg (m := m) S.hG S.hm (half_pos S.hκ)
  have hq : traj b a ζ = fun s => b + s • a + Z s := by
    funext s; simp only [traj, hξ]
  have hqd : ∀ t, HasDerivAt (traj b a ζ) (a + V t) t := by
    intro t
    rw [hq]
    have h1 : HasDerivAt (fun s : ℝ => b + s • a) a t := by
      simpa using ((hasDerivAt_id t).smul_const a).const_add b
    exact h1.add (hZ t)
  have hVb : ∀ t, ‖V t‖ ≤ 2 * forceConst G (κ / 2) m / R :=
    norm_le_of_deriv_decay hC hR0 hV (norm_accel_trajH_le S hζ) hbot
  refine ⟨traj b a ζ, fun t => a + V t, ?_, fun t ht => ⟨hqd t, ?_⟩, fun i => ?_,
    fun t ht i j hij => ?_, fun t => ?_⟩
  · rw [hq]; simp [hZ0]
  · have := (hV t).const_add a
    rwa [trajH_of_nonpos ζ ht] at this
  · have h := (tendsto_pi_nhds.1 hbot i).const_add (a i)
    simpa using h
  · have := trajH_sep S hζ t i j hij
    rwa [trajH_of_nonpos ζ ht] at this
  · simpa using hVb t

end CollinearScattering
