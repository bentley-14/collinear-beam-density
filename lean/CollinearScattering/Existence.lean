/-
Existence of scattering solutions with prescribed incoming velocities.

Given free lines `b + t a` whose pair separations are at least `κ (R + |t|)`, and `R` large
in terms of `G`, the masses and `κ`, there is a collision-free solution of Newton's equations
for all time with `q 0 = b`, incoming velocities exactly `a`, and convergent outgoing
velocities. The proof is a contraction on bounded continuous functions `ζ`, with trajectory
`b + t a + (1 + |t|) ζ(t)`.
-/
import CollinearScattering.Primitives

open Filter Topology Set
open scoped NNReal BoundedContinuousFunction

namespace CollinearScattering

variable {n : ℕ} {G κ R : ℝ} {m : Fin n → ℝ} {b a : Fin n → Pt}

/-- Lipschitz constant of the force along trial trajectories. -/
noncomputable def lipConst (G κ : ℝ) (m : Fin n → ℝ) : ℝ := 8 * G * (∑ j, m j) / (κ / 2) ^ 3

/-- Hypotheses of the existence theorem. -/
structure Setup (G κ R : ℝ) (m : Fin n → ℝ) (b a : Fin n → Pt) : Prop where
  hG : 0 ≤ G
  hm : ∀ j, 0 ≤ m j
  hκ : 0 < κ
  hR : 1 ≤ R
  hfree : ∀ t i j, i ≠ j → κ * (R + |t|) ≤ ‖(b j - b i) + t • (a j - a i)‖
  hR1 : 8 * forceConst G (κ / 2) m ≤ κ * R
  hR2 : 4 * lipConst G κ m ≤ R

/-- Trial trajectory. -/
noncomputable def traj (b a : Fin n → Pt) (ζ : ℝ →ᵇ (Fin n → Pt)) (t : ℝ) : Fin n → Pt :=
  b + t • a + (1 + |t|) • ζ t

theorem continuous_traj (ζ : ℝ →ᵇ (Fin n → Pt)) : Continuous (traj b a ζ) :=
  (continuous_const.add (continuous_id.smul continuous_const)).add
    ((continuous_const.add continuous_abs).smul ζ.continuous)

theorem norm_coord_le (ζ : ℝ →ᵇ (Fin n → Pt)) (t : ℝ) (i : Fin n) : ‖ζ t i‖ ≤ ‖ζ‖ :=
  (norm_le_pi_norm (ζ t) i).trans (ζ.norm_coe_le_norm t)

theorem traj_sep (S : Setup G κ R m b a) {ζ : ℝ →ᵇ (Fin n → Pt)} (hζ : ‖ζ‖ ≤ κ / 4)
    (t : ℝ) (i j : Fin n) (hij : i ≠ j) :
    κ / 2 * (R + |t|) ≤ ‖traj b a ζ t j - traj b a ζ t i‖ := by
  have hfree := S.hfree t i j hij
  have ht : 0 ≤ |t| := abs_nonneg t
  have hR := S.hR
  have hκ := S.hκ
  set x := (b j - b i) + t • (a j - a i) with hx
  set y := (1 + |t|) • (ζ t j - ζ t i) with hy
  have hsplit : traj b a ζ t j - traj b a ζ t i = x + y := by
    simp only [traj, Pi.add_apply, Pi.smul_apply, hx, hy, smul_sub]
    abel
  have hy' : ‖y‖ ≤ (1 + |t|) * (κ / 4 + κ / 4) := by
    rw [hy, norm_smul, Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (norm_sub_le _ _).trans
      (add_le_add ((norm_coord_le ζ t j).trans hζ) ((norm_coord_le ζ t i).trans hζ))
  have hxy : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by
    calc ‖x‖ = ‖(x + y) - y‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  rw [hsplit]
  nlinarith

theorem continuous_accel_traj (S : Setup G κ R m b a) {ζ : ℝ →ᵇ (Fin n → Pt)}
    (hζ : ‖ζ‖ ≤ κ / 4) : Continuous fun t => accel G m (traj b a ζ t) := by
  have hc := continuous_traj (b := b) (a := a) ζ
  refine continuous_pi fun i => ?_
  unfold accel
  refine (continuous_finsetSum _ fun j _ => ?_).const_smul G
  by_cases h : j = i
  · simp only [if_pos h]; exact continuous_const
  · simp only [if_neg h]
    have hd : Continuous fun t => traj b a ζ t j - traj b a ζ t i :=
      ((continuous_apply j).comp hc).sub ((continuous_apply i).comp hc)
    refine (continuous_const.div (hd.norm.pow 3) fun t => ?_).smul hd
    have hs := traj_sep S hζ t i j (Ne.symm h)
    have hpos : 0 < κ / 2 * (R + |t|) := by
      have := S.hκ; have := S.hR; have := abs_nonneg t
      positivity
    exact pow_ne_zero 3 (lt_of_lt_of_le hpos hs).ne'

theorem norm_accel_traj_le (S : Setup G κ R m b a) {ζ : ℝ →ᵇ (Fin n → Pt)}
    (hζ : ‖ζ‖ ≤ κ / 4) (t : ℝ) :
    ‖accel G m (traj b a ζ t)‖ ≤ forceConst G (κ / 2) m * ((R + |t|) ^ 2)⁻¹ := by
  have hκ2 : 0 < κ / 2 := half_pos S.hκ
  have hR0 : 0 < R := lt_of_lt_of_le one_pos S.hR
  have hC := forceConst_nonneg (m := m) S.hG S.hm hκ2
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  exact norm_accel_le_of_sep (q := traj b a ζ) S.hG S.hm hκ2 hR0 (traj_sep S hζ) t i

theorem lipConst_nonneg (S : Setup G κ R m b a) : 0 ≤ lipConst G κ m := by
  have := S.hG; have := S.hκ
  have : 0 ≤ ∑ j, m j := Finset.sum_nonneg fun j _ => S.hm j
  unfold lipConst; positivity

theorem norm_accel_traj_sub_le (S : Setup G κ R m b a) {ζ ζ' : ℝ →ᵇ (Fin n → Pt)}
    (hζ : ‖ζ‖ ≤ κ / 4) (hζ' : ‖ζ'‖ ≤ κ / 4) (t : ℝ) :
    ‖accel G m (traj b a ζ t) - accel G m (traj b a ζ' t)‖
      ≤ lipConst G κ m * dist ζ ζ' * ((R + |t|) ^ 2)⁻¹ := by
  have hκ := S.hκ
  have hR := S.hR
  have ht : 0 ≤ |t| := abs_nonneg t
  have hpos : 0 < R + |t| := by linarith
  have hr : 0 < κ / 2 * (R + |t|) := by positivity
  have hM : 0 ≤ ∑ j, m j := Finset.sum_nonneg fun j _ => S.hm j
  have hG := S.hG
  have hd : ‖traj b a ζ t - traj b a ζ' t‖ ≤ (R + |t|) * dist ζ ζ' := by
    have e : traj b a ζ t - traj b a ζ' t = (1 + |t|) • (ζ t - ζ' t) := by
      simp only [traj, smul_sub]; abel
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖ζ t - ζ' t‖ ≤ dist ζ ζ' := by
      rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist t
    have h2 : 0 ≤ dist ζ ζ' := dist_nonneg
    nlinarith [norm_nonneg (ζ t - ζ' t)]
  refine (pi_norm_le_iff_of_nonneg (by have := lipConst_nonneg S; positivity)).2 fun i => ?_
  have h := norm_accel_sub_le (G := G) (m := m) (q := traj b a ζ t) (q' := traj b a ζ' t)
    (i := i) hG S.hm hr (fun j hj => traj_sep S hζ t i j hj.symm)
    (fun j hj => traj_sep S hζ' t i j hj.symm)
  have hr3 : 0 < (κ / 2 * (R + |t|)) ^ 3 := by positivity
  calc ‖(accel G m (traj b a ζ t) - accel G m (traj b a ζ' t)) i‖
      ≤ G * (∑ j, m j) * (8 * ‖traj b a ζ t - traj b a ζ' t‖ / (κ / 2 * (R + |t|)) ^ 3) := h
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
def IsImage (G : ℝ) (m : Fin n → ℝ) (b a : Fin n → Pt) (ζ ξ : ℝ →ᵇ (Fin n → Pt)) : Prop :=
  ∃ V Z : ℝ → (Fin n → Pt), (∀ t, HasDerivAt V (accel G m (traj b a ζ t)) t) ∧
    (∀ t, HasDerivAt Z (V t) t) ∧ Z 0 = 0 ∧ Tendsto V atBot (𝓝 0) ∧
    (∃ l, Tendsto V atTop (𝓝 l)) ∧ ∀ t, (1 + |t|) • ξ t = Z t

theorem exists_image (S : Setup G κ R m b a) {ζ : ℝ →ᵇ (Fin n → Pt)} (hζ : ‖ζ‖ ≤ κ / 4) :
    ∃ ξ : ℝ →ᵇ (Fin n → Pt), ‖ξ‖ ≤ κ / 4 ∧ IsImage G m b a ζ ξ := by
  have hκ := S.hκ
  have hR0 : 0 < R := lt_of_lt_of_le one_pos S.hR
  have hC := forceConst_nonneg (m := m) S.hG S.hm (half_pos hκ)
  obtain ⟨V, Z, hV, hZ, hZ0, hbot, htop⟩ := exists_primitives (continuous_accel_traj S hζ) S.hR
    (norm_accel_traj_le S hζ)
  have hVb : ∀ t, ‖V t‖ ≤ 2 * forceConst G (κ / 2) m / R :=
    norm_le_of_deriv_decay hC hR0 hV (norm_accel_traj_le S hζ) hbot
  have hZb := norm_le_mul_abs_of_deriv_le hZ hVb hZ0
  have hK : 2 * forceConst G (κ / 2) m / R ≤ κ / 4 := by
    rw [div_le_iff₀ hR0]; have := S.hR1; linarith
  have hK0 : 0 ≤ 2 * forceConst G (κ / 2) m / R := by positivity
  have hZc : Continuous Z := continuous_iff_continuousAt.2 fun t => (hZ t).continuousAt
  have hcont : Continuous fun t : ℝ => (1 + |t|)⁻¹ • Z t :=
    ((continuous_const.add continuous_abs).inv₀ fun t => (by positivity : (1 + |t| : ℝ) ≠ 0)).smul hZc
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

theorem image_dist_le (S : Setup G κ R m b a) {ζ ζ' ξ ξ' : ℝ →ᵇ (Fin n → Pt)}
    (hζ : ‖ζ‖ ≤ κ / 4) (hζ' : ‖ζ'‖ ≤ κ / 4)
    (h : IsImage G m b a ζ ξ) (h' : IsImage G m b a ζ' ξ') :
    dist ξ ξ' ≤ 2⁻¹ * dist ζ ζ' := by
  obtain ⟨V, Z, hV, hZ, hZ0, hbot, -, hξ⟩ := h
  obtain ⟨V', Z', hV', hZ', hZ0', hbot', -, hξ'⟩ := h'
  have hR0 : 0 < R := lt_of_lt_of_le one_pos S.hR
  have hL := lipConst_nonneg S
  have hd : 0 ≤ dist ζ ζ' := dist_nonneg
  have hWlim : Tendsto (fun t => V t - V' t) atBot (𝓝 0) := by
    simpa using hbot.sub hbot'
  have hWb : ∀ t, ‖V t - V' t‖ ≤ 2 * (lipConst G κ m * dist ζ ζ') / R :=
    norm_le_of_deriv_decay (W := fun t => V t - V' t) (mul_nonneg hL hd) hR0
      (fun t => (hV t).sub (hV' t)) (norm_accel_traj_sub_le S hζ hζ') hWlim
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

theorem exists_fixed (S : Setup G κ R m b a) :
    ∃ ζ : ℝ →ᵇ (Fin n → Pt), ‖ζ‖ ≤ κ / 4 ∧ IsImage G m b a ζ ζ := by
  classical
  have hclosed : IsClosed {ζ : ℝ →ᵇ (Fin n → Pt) | ‖ζ‖ ≤ κ / 4} :=
    isClosed_le continuous_norm continuous_const
  haveI : CompleteSpace ↥{ζ : ℝ →ᵇ (Fin n → Pt) | ‖ζ‖ ≤ κ / 4} := hclosed.completeSpace_coe
  haveI : Nonempty ↥{ζ : ℝ →ᵇ (Fin n → Pt) | ‖ζ‖ ≤ κ / 4} :=
    ⟨⟨0, by simp only [mem_ofPred_eq, norm_zero]; have := S.hκ; positivity⟩⟩
  let Φ : ↥{ζ : ℝ →ᵇ (Fin n → Pt) | ‖ζ‖ ≤ κ / 4} → ↥{ζ : ℝ →ᵇ (Fin n → Pt) | ‖ζ‖ ≤ κ / 4} :=
    fun ζ => ⟨(exists_image S ζ.2).choose, (exists_image S ζ.2).choose_spec.1⟩
  have hΦ : ∀ ζ, IsImage G m b a ζ.1 (Φ ζ).1 := fun ζ => (exists_image S ζ.2).choose_spec.2
  have hcontr : ContractingWith (2⁻¹ : ℝ≥0) Φ := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; push_cast; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have := image_dist_le S x.2 y.2 (hΦ x) (hΦ y)
    simpa [Subtype.dist_eq] using this
  refine ⟨(ContractingWith.fixedPoint Φ hcontr).1, (ContractingWith.fixedPoint Φ hcontr).2, ?_⟩
  have hfix := hcontr.fixedPoint_isFixedPt
  have := hΦ (ContractingWith.fixedPoint Φ hcontr)
  rwa [hfix.eq] at this

/-- **Existence of scattering solutions.** Under `Setup`, there is a collision-free solution
for all time with `q 0 = b`, incoming velocities exactly `a`, convergent outgoing velocities,
and pair separations at least `κ / 2 * (R + |t|)`. -/
theorem exists_scattering_solution (S : Setup G κ R m b a) :
    ∃ (q p : ℝ → Fin n → Pt) (c : Fin n → Pt), IsSolution G m q p ∧ q 0 = b ∧
      (∀ i, Tendsto (fun t => p t i) atBot (𝓝 (a i))) ∧
      (∀ i, Tendsto (fun t => p t i) atTop (𝓝 (c i))) ∧
      ∀ t i j, i ≠ j → κ / 2 * (R + |t|) ≤ ‖q t j - q t i‖ := by
  obtain ⟨ζ, hζ, V, Z, hV, hZ, hZ0, hbot, ⟨l, htop⟩, hξ⟩ := exists_fixed S
  have hq : traj b a ζ = fun s => b + s • a + Z s := by
    funext s; simp only [traj, hξ]
  have hsep := traj_sep S hζ
  have hqd : ∀ t, HasDerivAt (traj b a ζ) (a + V t) t := by
    intro t
    rw [hq]
    have h1 : HasDerivAt (fun s : ℝ => b + s • a) a t := by
      simpa using ((hasDerivAt_id t).smul_const a).const_add b
    exact h1.add (hZ t)
  refine ⟨traj b a ζ, fun t => a + V t, a + l, ⟨fun t i j hij h => ?_, fun t i => ?_,
    fun t i => ?_⟩, ?_, fun i => ?_, fun i => ?_, hsep⟩
  · have hs := hsep t i j hij
    rw [h, sub_self, norm_zero] at hs
    have : 0 < κ / 2 * (R + |t|) := by
      have := S.hκ; have := S.hR; have := abs_nonneg t
      positivity
    linarith
  · exact hasDerivAt_pi.1 (hqd t) i
  · exact hasDerivAt_pi.1 ((hV t).const_add a) i
  · rw [hq]; simp [hZ0]
  · have h := (tendsto_pi_nhds.1 hbot i).const_add (a i)
    simpa using h
  · exact (tendsto_pi_nhds.1 htop i).const_add (a i)

/-- Under `Setup`, the incoming velocities `a` scatter to some outgoing velocities. -/
theorem exists_scatters (S : Setup G κ R m b a) : ∃ c, Scatters G m a c := by
  obtain ⟨q, p, c, hsol, -, hpast, hfut, -⟩ := exists_scattering_solution S
  exact ⟨c, q, p, hsol, hpast, hfut⟩

end CollinearScattering
