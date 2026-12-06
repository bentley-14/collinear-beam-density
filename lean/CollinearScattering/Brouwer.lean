import CollinearScattering.BrouwerSmooth

/-!
# The Brouwer fixed point theorem for the closed ball

From `not_exists_retraction` (no continuously differentiable retraction of the ball onto the
sphere), by the classical reduction:

* `exists_smooth_approx`: a continuous map on a compact set is uniformly approximated by
  continuously differentiable maps (Stone and Weierstrass, applied to the algebra of
  restrictions of differentiable functions, in the coordinates of an orthonormal basis);
* a differentiable map of the ball into the open ball without fixed points gives the
  retraction `x ↦` the point where the ray from `h x` through `x` leaves the ball, which is
  differentiable because the discriminant of the quadratic equation is positive;
* `brouwer_closedBall`: **every continuous map of the closed unit ball of a finite-dimensional
  real inner ℝ product space into itself has a fixed point**; `brouwer_closedBall_radius` for
  any positive radius.
-/

namespace CollinearScattering.Brouwer

open Set Metric Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Smooth approximation -/

/-- The algebra of restrictions to `K` of continuously differentiable functions. -/
def smoothAlg (K : Set E) : Subalgebra ℝ C(K, ℝ) where
  carrier := {g | ∃ G : E → ℝ, ContDiff ℝ 1 G ∧ ∀ x : K, g x = G x}
  mul_mem' := by
    rintro g₁ g₂ ⟨G₁, h₁, e₁⟩ ⟨G₂, h₂, e₂⟩
    exact ⟨fun x => G₁ x * G₂ x, h₁.mul h₂, fun x => by simp [e₁ x, e₂ x]⟩
  one_mem' := ⟨fun _ => 1, contDiff_const, fun _ => rfl⟩
  add_mem' := by
    rintro g₁ g₂ ⟨G₁, h₁, e₁⟩ ⟨G₂, h₂, e₂⟩
    exact ⟨fun x => G₁ x + G₂ x, h₁.add h₂, fun x => by simp [e₁ x, e₂ x]⟩
  zero_mem' := ⟨fun _ => 0, contDiff_const, fun _ => rfl⟩
  algebraMap_mem' := fun r => ⟨fun _ => r, contDiff_const, fun _ => by simp⟩

theorem smoothAlg_separatesPoints (K : Set E) : (smoothAlg K).SeparatesPoints := by
  intro x y hxy
  have hc : Continuous fun z : K => (inner ℝ (z : E) ((x : E) - (y : E)) : ℝ) :=
    continuous_subtype_val.inner continuous_const
  refine ⟨fun z : K => (inner ℝ (z : E) ((x : E) - (y : E)) : ℝ),
    ⟨⟨_, hc⟩, ⟨fun z => (inner ℝ z ((x : E) - (y : E)) : ℝ), ?_, fun _ => rfl⟩, rfl⟩, ?_⟩
  · exact contDiff_id.inner ℝ contDiff_const
  · intro h
    have h1 : (inner ℝ ((x : E) - (y : E)) ((x : E) - (y : E)) : ℝ) = 0 := by
      rw [inner_sub_left]
      exact sub_eq_zero.mpr h
    rw [inner_self_eq_zero, sub_eq_zero] at h1
    exact hxy (Subtype.ext h1)

/-- A continuous map on a compact set is uniformly approximated by continuously differentiable
maps. -/
theorem exists_smooth_approx {K : Set E} (hK : IsCompact K) {f : E → E} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) : ∃ p : E → E, ContDiff ℝ 1 p ∧ ∀ x ∈ K, ‖p x - f x‖ < ε := by
  classical
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨b, -⟩ : ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E, True :=
    ⟨stdOrthonormalBasis ℝ E, trivial⟩
  have hn : (0 : ℝ) < Module.finrank ℝ E + 1 := by positivity
  have hfK : Continuous fun x : K => f x := continuousOn_iff_continuous_restrict.mp hf
  have hex : ∀ i, ∃ G : E → ℝ, ContDiff ℝ 1 G ∧
      ∀ x ∈ K, |G x - (inner ℝ (b i) (f x) : ℝ)| < ε / (Module.finrank ℝ E + 1) := by
    intro i
    have hc : Continuous fun x : K => (inner ℝ (b i) (f x) : ℝ) := continuous_const.inner hfK
    obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      (smoothAlg K) (smoothAlg_separatesPoints K) _ hc _ (div_pos hε hn)
    obtain ⟨G, hG, hGe⟩ := g.2
    refine ⟨G, hG, fun x hx => ?_⟩
    have h1 := hg ⟨x, hx⟩
    rw [Real.norm_eq_abs] at h1
    have h2 := hGe ⟨x, hx⟩
    simp only at h2
    rw [← h2]
    exact h1
  choose G hG hGe using hex
  refine ⟨fun x => ∑ i, G i x • b i, ContDiff.sum fun i _ => (hG i).smul contDiff_const,
    fun x hx => ?_⟩
  have h1 : (∑ i, G i x • b i) - f x = ∑ i, (G i x - (inner ℝ (b i) (f x) : ℝ)) • b i := by
    conv_lhs => rw [← b.sum_repr' (f x)]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [sub_smul]
  rw [h1]
  calc ‖∑ i, (G i x - (inner ℝ (b i) (f x) : ℝ)) • b i‖
      ≤ ∑ i, ‖(G i x - (inner ℝ (b i) (f x) : ℝ)) • b i‖ := norm_sum_le _ _
    _ = ∑ i, |G i x - (inner ℝ (b i) (f x) : ℝ)| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs]
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E), ε / (Module.finrank ℝ E + 1) :=
        Finset.sum_le_sum fun i _ => (hGe i x hx).le
    _ = Module.finrank ℝ E * (ε / (Module.finrank ℝ E + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ hn]
        nlinarith

/-! ## The ray retraction -/

/-- The retraction built from a map `h` without fixed points: the point of the unit sphere on
the ray from `h x` through `x`. -/
noncomputable def rayRetraction (h : E → E) (x : E) : E :=
  x + ((-(inner ℝ x (x - h x) : ℝ)
    + √((inner ℝ x (x - h x) : ℝ) ^ 2 + ‖x - h x‖ ^ 2 * (1 - ‖x‖ ^ 2))) / ‖x - h x‖ ^ 2)
    • (x - h x)

theorem norm_rayRetraction {h : E → E} {x : E} (hw : x - h x ≠ 0)
    (hD : 0 ≤ (inner ℝ x (x - h x) : ℝ) ^ 2 + ‖x - h x‖ ^ 2 * (1 - ‖x‖ ^ 2)) :
    ‖rayRetraction h x‖ = 1 := by
  have hW : 0 < ‖x - h x‖ ^ 2 := by positivity
  have hsq := Real.sq_sqrt hD
  have key : ‖rayRetraction h x‖ ^ 2 = 1 := by
    unfold rayRetraction
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hW' : ‖x - h x‖ ^ 2 ≠ 0 := hW.ne'
    field_simp
    nlinarith [hsq]
  have h1 : ‖rayRetraction h x‖ ^ 2 = 1 ^ 2 := by rw [key]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h1 |>.trans rfl

theorem rayRetraction_of_norm_eq_one {h : E → E} {x : E} (hx : ‖x‖ = 1)
    (hs : 0 ≤ (inner ℝ x (x - h x) : ℝ)) : rayRetraction h x = x := by
  unfold rayRetraction
  rw [hx]
  have h1 : √((inner ℝ x (x - h x) : ℝ) ^ 2 + ‖x - h x‖ ^ 2 * (1 - 1 ^ 2))
      = (inner ℝ x (x - h x) : ℝ) := by
    rw [show (1 : ℝ) - 1 ^ 2 = 0 by norm_num, mul_zero, add_zero]
    exact Real.sqrt_sq hs
  rw [h1, neg_add_cancel, zero_div, zero_smul, add_zero]

theorem contDiffAt_rayRetraction {h : E → E} (hh : ContDiff ℝ 1 h) {x : E} (hw : x - h x ≠ 0)
    (hD : 0 < (inner ℝ x (x - h x) : ℝ) ^ 2 + ‖x - h x‖ ^ 2 * (1 - ‖x‖ ^ 2)) :
    ContDiffAt ℝ 1 (rayRetraction h) x := by
  have hwc : ContDiff ℝ 1 fun x : E => x - h x := contDiff_id.sub hh
  have hs : ContDiff ℝ 1 fun x : E => (inner ℝ x (x - h x) : ℝ) := contDiff_id.inner ℝ hwc
  have hW : ContDiff ℝ 1 fun x : E => ‖x - h x‖ ^ 2 := hwc.norm_sq ℝ
  have hX : ContDiff ℝ 1 fun x : E => ‖x‖ ^ 2 := contDiff_id.norm_sq ℝ
  have hDc : ContDiff ℝ 1 fun x : E =>
      (inner ℝ x (x - h x) : ℝ) ^ 2 + ‖x - h x‖ ^ 2 * (1 - ‖x‖ ^ 2) :=
    (hs.pow 2).add (hW.mul (contDiff_const.sub hX))
  have hsqrt : ContDiffAt ℝ 1 (fun x : E =>
      √((inner ℝ x (x - h x) : ℝ) ^ 2 + ‖x - h x‖ ^ 2 * (1 - ‖x‖ ^ 2))) x :=
    hDc.contDiffAt.sqrt hD.ne'
  have hlam : ContDiffAt ℝ 1 (fun x : E => (-(inner ℝ x (x - h x) : ℝ)
      + √((inner ℝ x (x - h x) : ℝ) ^ 2 + ‖x - h x‖ ^ 2 * (1 - ‖x‖ ^ 2))) / ‖x - h x‖ ^ 2) x :=
    (hs.contDiffAt.neg.add hsqrt).div hW.contDiffAt (by positivity)
  exact contDiffAt_id.add (hlam.smul hwc.contDiffAt)

/-! ## The fixed point theorem -/

/-- **Brouwer's fixed point theorem for the closed unit ball.** -/
theorem brouwer_closedBall {f : E → E} (hf : ContinuousOn f (closedBall (0 : E) 1))
    (hmaps : ∀ x ∈ closedBall (0 : E) 1, f x ∈ closedBall (0 : E) 1) :
    ∃ x ∈ closedBall (0 : E) 1, f x = x := by
  by_contra hno
  push_neg at hno
  borelize E
  have hK : IsCompact (closedBall (0 : E) 1) := isCompact_closedBall 0 1
  -- a positive lower bound for the displacement
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn (nonempty_closedBall.mpr zero_le_one)
    ((hf.sub continuousOn_id).norm)
  have hδ : 0 < ‖f x₀ - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hno x₀ hx₀))
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = ‖f x₀ - x₀‖ := ⟨_, rfl⟩
  rw [← hδdef] at hδ
  have hδle : ∀ x ∈ closedBall (0 : E) 1, δ ≤ ‖f x - x‖ := fun x hx => by
    rw [hδdef]
    exact hmin hx
  -- a differentiable approximation, pushed into the open ball
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = δ / 4 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  obtain ⟨p, hp, hpf⟩ := exists_smooth_approx hK hf hε
  obtain ⟨h, hhdef⟩ : ∃ h : E → E, h = fun x => (1 + ε)⁻¹ • p x := ⟨_, rfl⟩
  have hh : ContDiff ℝ 1 h := by
    rw [hhdef]
    exact contDiff_const.smul hp
  have hinv : 0 < (1 + ε)⁻¹ := by positivity
  have hpn : ∀ x ∈ closedBall (0 : E) 1, ‖p x‖ < 1 + ε := by
    intro x hx
    have h1 := hpf x hx
    have h2 := mem_closedBall_zero_iff.mp (hmaps x hx)
    have h3 : ‖p x‖ ≤ ‖p x - f x‖ + ‖f x‖ := by
      have := norm_add_le (p x - f x) (f x)
      rwa [sub_add_cancel] at this
    linarith
  have hhn : ∀ x ∈ closedBall (0 : E) 1, ‖h x‖ < 1 := by
    intro x hx
    rw [hhdef]
    simp only
    rw [norm_smul, Real.norm_of_nonneg hinv.le, inv_mul_lt_iff₀ (by positivity), mul_one]
    exact hpn x hx
  have hhx : ∀ x ∈ closedBall (0 : E) 1, x - h x ≠ 0 := by
    intro x hx h0
    have h1 := hpf x hx
    have h2 := hpn x hx
    have h3 := hδle x hx
    -- `h x = x`, so `p x = (1 + ε) x` and `|f x - x| ≤ |f x - p x| + ε |x| < 2 ε`
    have h4 : h x = x := (sub_eq_zero.mp h0).symm
    have h4' : (1 + ε)⁻¹ • p x = x := by
      have h10 := h4
      rw [hhdef] at h10
      exact h10
    have h5 : p x = (1 + ε) • x := by
      calc p x = (1 + ε) • ((1 + ε)⁻¹ • p x) := by
            rw [smul_smul, mul_inv_cancel₀ (by positivity : (1 + ε) ≠ 0), one_smul]
        _ = (1 + ε) • x := by rw [h4']
    have h6 : f x - x = (f x - p x) + ε • x := by
      rw [h5]
      module
    have h7 : ‖f x - x‖ ≤ ‖f x - p x‖ + ‖ε • x‖ := by
      rw [h6]
      exact norm_add_le _ _
    rw [norm_sub_rev (f x) (p x), norm_smul, Real.norm_of_nonneg hε.le] at h7
    have h8 := mem_closedBall_zero_iff.mp hx
    have h9 : ε * ‖x‖ ≤ ε * 1 := mul_le_mul_of_nonneg_left h8 hε.le
    rw [hεdef] at h1 h7 h9
    linarith
  -- the discriminant is positive on the closed ball
  have hD : ∀ x ∈ closedBall (0 : E) 1,
      0 < (inner ℝ x (x - h x) : ℝ) ^ 2 + ‖x - h x‖ ^ 2 * (1 - ‖x‖ ^ 2) := by
    intro x hx
    have hx1 := mem_closedBall_zero_iff.mp hx
    have hW : 0 < ‖x - h x‖ ^ 2 := by
      have := norm_pos_iff.mpr (hhx x hx)
      positivity
    rcases hx1.lt_or_eq with hlt | heq
    · have h1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      have h2 := mul_pos hW h1
      nlinarith [sq_nonneg (inner ℝ x (x - h x) : ℝ)]
    · have h1 : (inner ℝ x (x - h x) : ℝ) = 1 - (inner ℝ x (h x) : ℝ) := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq, heq]
        norm_num
      have h2 : (inner ℝ x (h x) : ℝ) ≤ ‖x‖ * ‖h x‖ := real_inner_le_norm x (h x)
      have h3 := hhn x hx
      have h4 : 0 < (inner ℝ x (x - h x) : ℝ) := by
        rw [h1, heq, one_mul] at *
        linarith
      rw [heq]
      nlinarith [sq_pos_of_pos h4]
  have hs1 : ∀ x : E, ‖x‖ = 1 → 0 ≤ (inner ℝ x (x - h x) : ℝ) := by
    intro x hx
    have hxB : x ∈ closedBall (0 : E) 1 := mem_closedBall_zero_iff.mpr hx.le
    have h1 : (inner ℝ x (x - h x) : ℝ) = 1 - (inner ℝ x (h x) : ℝ) := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hx]
      norm_num
    have h2 : (inner ℝ x (h x) : ℝ) ≤ ‖x‖ * ‖h x‖ := real_inner_le_norm x (h x)
    have h3 := hhn x hxB
    rw [h1]
    rw [hx, one_mul] at h2
    linarith
  -- the open set on which the retraction is differentiable
  have hwc : Continuous fun x : E => x - h x := continuous_id.sub hh.continuous
  have hDc : Continuous fun x : E =>
      (inner ℝ x (x - h x) : ℝ) ^ 2 + ‖x - h x‖ ^ 2 * (1 - ‖x‖ ^ 2) :=
    ((continuous_id.inner hwc).pow 2).add
      ((hwc.norm.pow 2).mul (continuous_const.sub (continuous_norm.pow 2)))
  have hU : IsOpen ({x : E | x - h x ≠ 0} ∩
      {x : E | 0 < (inner ℝ x (x - h x) : ℝ) ^ 2 + ‖x - h x‖ ^ 2 * (1 - ‖x‖ ^ 2)}) :=
    (isOpen_ne_fun hwc continuous_const).inter (isOpen_lt continuous_const hDc)
  exact not_exists_retraction hU (fun x hx => ⟨hhx x hx, hD x hx⟩)
    (fun x hx => (contDiffAt_rayRetraction hh hx.1 hx.2).contDiffWithinAt)
    (fun x hx => norm_rayRetraction (hhx x hx) (hD x hx).le)
    (fun x hx => rayRetraction_of_norm_eq_one hx (hs1 x hx))

/-- Brouwer's fixed point theorem for a closed ball of positive radius. -/
theorem brouwer_closedBall_radius {R : ℝ} (hR : 0 < R) {f : E → E}
    (hf : ContinuousOn f (closedBall (0 : E) R))
    (hmaps : ∀ x ∈ closedBall (0 : E) R, f x ∈ closedBall (0 : E) R) :
    ∃ x ∈ closedBall (0 : E) R, f x = x := by
  have hscale : ∀ x ∈ closedBall (0 : E) 1, R • x ∈ closedBall (0 : E) R := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    nlinarith
  obtain ⟨x, hx, hfx⟩ := brouwer_closedBall (f := fun x => R⁻¹ • f (R • x))
    ((hf.comp (continuous_const.smul continuous_id).continuousOn hscale).const_smul R⁻¹)
    (fun x hx => by
      have h1 := mem_closedBall_zero_iff.mp (hmaps _ (hscale x hx))
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
        inv_mul_le_iff₀ hR, mul_one]
      exact h1)
  refine ⟨R • x, hscale x hx, ?_⟩
  have h2 : R • (R⁻¹ • f (R • x)) = R • x := by rw [hfx]
  rwa [smul_smul, mul_inv_cancel₀ hR.ne', one_smul] at h2

end CollinearScattering.Brouwer
