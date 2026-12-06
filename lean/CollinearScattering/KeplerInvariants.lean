/-
Invariants and growth for solutions of the two-body problem: energy, angular momentum, the
eccentricity vector, and the lower bound `‖r t‖² ≥ ‖r 0‖² + 2⟨r 0, w 0⟩ t + E t²`
(Lagrange-Jacobi), where `E = ‖w‖² - 2μ/‖r‖` is twice the energy.
-/
import CollinearScattering.TwoBody

open Filter Topology Set

namespace CollinearScattering

theorem perp_perp (z : Pt) : perp (perp z) = -z := by
  ext i; fin_cases i <;> simp [perp]

theorem frame_expansion_sq (z x : Pt) :
    ‖z‖ ^ 2 • x = (inner ℝ z x : ℝ) • z + (inner ℝ (perp z) x : ℝ) • perp z := by
  have h : ‖z‖ ^ 2 = z 0 * z 0 + z 1 * z 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  ext i
  fin_cases i
  · simp [perp, PiLp.inner_apply, Fin.sum_univ_two, h]; ring
  · simp [perp, PiLp.inner_apply, Fin.sum_univ_two, h]; ring

theorem perp_pairKernel (z : Pt) : perp (pairKernel z) = (‖z‖ ^ 3)⁻¹ • perp z := by
  unfold pairKernel; rw [perp_smul]

variable {μ : ℝ} {r w : ℝ → Pt}

theorem IsKepler.kEnergy_const (h : IsKepler μ r w) (t : ℝ) :
    kEnergy μ (r t) (w t) = kEnergy μ (r 0) (w 0) := by
  have hd : ∀ t, HasDerivAt (fun τ => kEnergy μ (r τ) (w τ)) 0 t := by
    intro t
    have h1 := (h.acc t).norm_sq
    have h2 := (hasDerivAt_inv_norm (h.vel t) (h.ne_zero t)).const_mul (2 * μ)
    have h3 := h1.sub h2
    unfold kEnergy
    convert h3 using 1
    all_goals try rfl
    rw [inner_smul_right, real_inner_comm (pairKernel (r t)) (w t)]
    ring
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0

theorem IsKepler.kAng_const (h : IsKepler μ r w) (t : ℝ) :
    kAng (r t) (w t) = kAng (r 0) (w 0) := by
  have hd : ∀ t, HasDerivAt (fun τ => kAng (r τ) (w τ)) 0 t := by
    intro t
    have h1 : HasDerivAt (fun τ => perpL (r τ)) (perpL (w t)) t :=
      perpL.hasFDerivAt.comp_hasDerivAt t (h.vel t)
    have h2 := h1.inner ℝ (h.acc t)
    unfold kAng
    convert h2 using 1
    all_goals try rfl
    rw [perpL_apply, perpL_apply, inner_perp_self]
    unfold pairKernel
    rw [inner_smul_right, inner_smul_right, inner_perp_self]
    ring
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0

/-- The eccentricity vector `L perp w + μ r/|r|`, with `L` the angular momentum. -/
noncomputable def ecc (μ : ℝ) (L : ℝ) (r w : Pt) : Pt := L • perp w + μ • unitVec r

theorem IsKepler.ecc_const (h : IsKepler μ r w) (t : ℝ) :
    ecc μ (kAng (r 0) (w 0)) (r t) (w t) = ecc μ (kAng (r 0) (w 0)) (r 0) (w 0) := by
  have hd : ∀ t, HasDerivAt (fun τ => ecc μ (kAng (r 0) (w 0)) (r τ) (w τ)) 0 t := by
    intro t
    have hn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr (h.ne_zero t)
    have h1 : HasDerivAt (fun τ => perpL (w τ)) (perpL (-μ • pairKernel (r t))) t :=
      perpL.hasFDerivAt.comp_hasDerivAt t (h.acc t)
    have h2 : HasDerivAt (fun τ => ‖r τ‖⁻¹ • r τ)
        (‖r t‖⁻¹ • w t + (-(inner ℝ (pairKernel (r t)) (w t) : ℝ)) • r t) t :=
      (hasDerivAt_inv_norm (h.vel t) (h.ne_zero t)).smul (h.vel t)
    have h3 := (h1.const_smul (kAng (r 0) (w 0))).add (h2.const_smul μ)
    unfold ecc unitVec
    convert h3 using 1
    all_goals try rfl
    have hL : kAng (r 0) (w 0) = (inner ℝ (perp (r t)) (w t) : ℝ) := (h.kAng_const t).symm
    have hg : (inner ℝ (pairKernel (r t)) (w t) : ℝ) = (‖r t‖ ^ 3)⁻¹ * (inner ℝ (r t) (w t) : ℝ) := by
      unfold pairKernel; rw [inner_smul_left]; simp
    have hinv : (‖r t‖ ^ 3)⁻¹ * ‖r t‖ ^ 2 = ‖r t‖⁻¹ := by
      rw [pow_succ, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hn), one_mul]
    have key : ‖r t‖⁻¹ • w t = (‖r t‖ ^ 3)⁻¹ • ((inner ℝ (r t) (w t) : ℝ) • r t
        + (inner ℝ (perp (r t)) (w t) : ℝ) • perp (r t)) := by
      rw [← frame_expansion_sq, smul_smul, hinv]
    rw [perpL_apply, perp_smul, perp_pairKernel, hL, hg, key]
    module
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0

/-- Lagrange-Jacobi lower bound for the size. -/
theorem IsKepler.norm_sq_ge (h : IsKepler μ r w) (hμ : 0 ≤ μ) (t : ℝ) :
    ‖r 0‖ ^ 2 + 2 * (inner ℝ (r 0) (w 0) : ℝ) * t + kEnergy μ (r 0) (w 0) * t ^ 2 ≤ ‖r t‖ ^ 2 := by
  obtain ⟨E, hE⟩ : ∃ E, E = kEnergy μ (r 0) (w 0) := ⟨_, rfl⟩
  rw [← hE]
  have hf : ∀ t, HasDerivAt (fun τ => ‖r τ‖ ^ 2) (2 * (inner ℝ (r t) (w t) : ℝ)) t :=
    fun t => (h.vel t).norm_sq
  have hg : ∀ t, HasDerivAt (fun τ => 2 * (inner ℝ (r τ) (w τ) : ℝ))
      (2 * (‖w t‖ ^ 2 - μ * ‖r t‖⁻¹)) t := by
    intro t
    have h1 := ((h.vel t).inner ℝ (h.acc t)).const_mul 2
    convert h1 using 1
    all_goals try rfl
    rw [inner_smul_right, real_inner_comm (pairKernel (r t)) (r t),
      inner_pairKernel_self (h.ne_zero t), real_inner_self_eq_norm_sq]
    ring
  have hsecond : ∀ t, 2 * E ≤ 2 * (‖w t‖ ^ 2 - μ * ‖r t‖⁻¹) := by
    intro t
    have hc := h.kEnergy_const t
    rw [← hE] at hc
    unfold kEnergy at hc
    have : 0 ≤ μ * ‖r t‖⁻¹ := by positivity
    linarith
  -- first integration
  have hφ : ∀ t, HasDerivAt (fun τ => 2 * (inner ℝ (r τ) (w τ) : ℝ) - 2 * E * τ)
      (2 * (‖w t‖ ^ 2 - μ * ‖r t‖⁻¹) - 2 * E) t := fun t => by
    have := (hg t).sub ((hasDerivAt_id t).const_mul (2 * E))
    simp at this
    exact this
  have hmono : Monotone fun τ => 2 * (inner ℝ (r τ) (w τ) : ℝ) - 2 * E * τ :=
    monotone_of_deriv_nonneg (fun t => (hφ t).differentiableAt)
      (fun t => by rw [(hφ t).deriv]; linarith [hsecond t])
  -- second integration
  have hψ : ∀ t, HasDerivAt
      (fun τ => ‖r τ‖ ^ 2 - 2 * (inner ℝ (r 0) (w 0) : ℝ) * τ - E * τ ^ 2)
      (2 * (inner ℝ (r t) (w t) : ℝ) - 2 * (inner ℝ (r 0) (w 0) : ℝ) - 2 * E * t) t := fun t => by
    have h1 := ((hf t).sub ((hasDerivAt_id t).const_mul (2 * (inner ℝ (r 0) (w 0) : ℝ)))).sub
      (((hasDerivAt_id t).pow 2).const_mul E)
    convert h1 using 1
    all_goals try rfl
    simp
    ring
  have hcont : Continuous fun τ => ‖r τ‖ ^ 2 - 2 * (inner ℝ (r 0) (w 0) : ℝ) * τ - E * τ ^ 2 :=
    continuous_iff_continuousAt.2 fun t => (hψ t).continuousAt
  have key : ‖r 0‖ ^ 2 ≤ ‖r t‖ ^ 2 - 2 * (inner ℝ (r 0) (w 0) : ℝ) * t - E * t ^ 2 := by
    rcases le_total 0 t with ht | ht
    · have hm : MonotoneOn
          (fun τ => ‖r τ‖ ^ 2 - 2 * (inner ℝ (r 0) (w 0) : ℝ) * τ - E * τ ^ 2) (Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
          (fun x _ => (hψ x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
        rw [interior_Ici] at hx
        rw [(hψ x).deriv]
        have := hmono (le_of_lt hx)
        simp only at this
        linarith
      have := hm (Set.self_mem_Ici) ht ht
      simpa using this
    · have hm : AntitoneOn
          (fun τ => ‖r τ‖ ^ 2 - 2 * (inner ℝ (r 0) (w 0) : ℝ) * τ - E * τ ^ 2) (Iic 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic 0) hcont.continuousOn
          (fun x _ => (hψ x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
        rw [interior_Iic] at hx
        rw [(hψ x).deriv]
        have := hmono (le_of_lt hx)
        simp only at this
        linarith
      have := hm ht (Set.mem_Iic.2 le_rfl) ht
      simpa using this
  linarith

/-- `⟨r, w⟩ - E t` is nondecreasing: the radial motion turns around at most once. -/
theorem IsKepler.inner_mono (h : IsKepler μ r w) (hμ : 0 ≤ μ) :
    Monotone fun τ => (inner ℝ (r τ) (w τ) : ℝ) - kEnergy μ (r 0) (w 0) * τ := by
  have hg : ∀ t, HasDerivAt (fun τ => (inner ℝ (r τ) (w τ) : ℝ))
      (‖w t‖ ^ 2 - μ * ‖r t‖⁻¹) t := by
    intro t
    have h1 := (h.vel t).inner ℝ (h.acc t)
    convert h1 using 1
    all_goals try rfl
    rw [inner_smul_right, real_inner_comm (pairKernel (r t)) (r t),
      inner_pairKernel_self (h.ne_zero t), real_inner_self_eq_norm_sq]
    ring
  have hφ : ∀ t, HasDerivAt (fun τ => (inner ℝ (r τ) (w τ) : ℝ) - kEnergy μ (r 0) (w 0) * τ)
      (‖w t‖ ^ 2 - μ * ‖r t‖⁻¹ - kEnergy μ (r 0) (w 0)) t := fun t => by
    have := (hg t).sub ((hasDerivAt_id t).const_mul (kEnergy μ (r 0) (w 0)))
    simp at this
    exact this
  refine monotone_of_deriv_nonneg (fun t => (hφ t).differentiableAt) (fun t => ?_)
  rw [(hφ t).deriv]
  have hc := h.kEnergy_const t
  unfold kEnergy at hc ⊢
  have : 0 ≤ μ * ‖r t‖⁻¹ := by positivity
  linarith

end CollinearScattering
