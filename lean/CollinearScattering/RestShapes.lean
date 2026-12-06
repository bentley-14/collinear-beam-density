import CollinearScattering.ShapeLimit

/-!
# Zeros of the shape force are central configurations

If a regular reduced state `s`
has `F₂ = ζ F₁` (the shape force `H = N √N (F₂ - ζ F₁)` vanishes), then `ζ` is the shape of a
central configuration, hence `ζ ∈ CCζ`.

Route: the torque identity forces `F₁` to be real; the configuration `bodies k (ζ k)` with
`k = N^(-1/2)` then has accelerations `c • bodies k (ζ k)` (by `force₁_of_state`,
`force₂_of_state`, `bodies_force`, `smul_bodies`), unit size and shape `ζ`, and
`zeta_central_mem` concludes. No rescaling via `accel_smul` is needed, since the forces are
evaluated directly at the scale `k`.
-/

namespace CollinearScattering.Clustering

open CollinearScattering Reduced ShapeLimit

/-- **Zeros of the shape force are central.** -/
theorem zeta_mem_CC_of_force (s : State) (hs : s.Regular) (hF : s.F₂ = s.ζ * s.F₁) :
    s.ζ ∈ ShapeLimit.CCζ := by
  have hc := congrArg Complex.re hF
  have hd := congrArg Complex.im hF
  simp only [State.F₂, State.F₁, State.ζ, Complex.mul_re, Complex.mul_im] at hc hd
  have ht := s.torque
  -- the torque forces `F₁` to be real
  have hF1i : s.F1i = 0 := by
    have h : s.F1i * s.N = 0 := by
      unfold State.N
      linear_combination ht - s.x * hd + s.y * hc
    rcases mul_eq_zero.mp h with h | h
    · exact h
    · exact absurd h s.N_pos.ne'
  have hF1 : s.F₁ = ((s.F1r : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [State.F₁]
    · simp [State.F₁, hF1i]
  -- the scale `k = N^(-1/2)`
  set k : ℝ := (s.rN)⁻¹ with hk
  have hkpos : 0 < k := inv_pos.mpr s.rN_pos
  set z : ℂ := ((k : ℝ) : ℂ) with hzdef
  have hz : z ≠ 0 := by
    rw [hzdef]; exact_mod_cast hkpos.ne'
  set R : ℝ := bigR z (s.ζ * z) with hRdef
  have hR : 0 < R := bigR_pos _ hz
  have hR2 : ((R : ℝ) : ℂ) ^ 2 ≠ 0 := by
    apply pow_ne_zero; exact_mod_cast hR.ne'
  have hRc : ((R : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  set c : ℝ := s.N * s.rN / R ^ 2 * s.F1r with hcdef
  have h1 := force₁_of_state s hs hz
  have h2 := force₂_of_state s hs hz
  have j1 : jacobiForce₁ z (s.ζ * z) = (c : ℂ) * z := by
    apply mul_left_cancel₀ hR2
    rw [h1, hF1, hcdef]
    push_cast
    field_simp
  have j2 : jacobiForce₂ z (s.ζ * z) = (c : ℂ) * (s.ζ * z) := by
    apply mul_left_cancel₀ hR2
    rw [h2, hF, hF1, hcdef]
    push_cast
    field_simp
    try ring
  -- the configuration
  have hA : (a0 : ℂ) * (s.ζ * z) + b0 * z ≠ 0 := by
    have hP : (a0 : ℂ) * s.ζ + b0 ≠ 0 := by
      have h := hs.1
      rw [State.P_eq] at h
      exact Complex.normSq_pos.mp h
    have e : (a0 : ℂ) * (s.ζ * z) + b0 * z = ((a0 : ℂ) * s.ζ + b0) * z := by ring
    rw [e]
    exact mul_ne_zero hP hz
  have hB : (a0 : ℂ) * (s.ζ * z) - b0 * z ≠ 0 := by
    have hM : (a0 : ℂ) * s.ζ - b0 ≠ 0 := by
      have h := hs.2
      rw [State.M_eq] at h
      exact Complex.normSq_pos.mp h
    have e : (a0 : ℂ) * (s.ζ * z) - b0 * z = ((a0 : ℂ) * s.ζ - b0) * z := by ring
    rw [e]
    exact mul_ne_zero hM hz
  have hcentral : CentralConfigs.IsCentral (bodies z (s.ζ * z)) := by
    refine ⟨?_, bodies_free hz hA hB, ⟨-c, fun i => ?_⟩⟩
    · rw [Fin.sum_univ_three]; exact bodies_cm _ _
    · rw [← bodies_force, j1, j2, neg_neg, smul_bodies]
  have hsize : configSize (bodies z (s.ζ * z)) = 1 := by
    rw [configSize_bodies, Complex.normSq_mul, hzdef, Complex.normSq_ofReal]
    have hn : Complex.normSq s.ζ = s.N - 1 := by
      simp only [State.ζ, Complex.normSq_mk, State.N]; ring
    rw [hn]
    have e : k * k + (s.N - 1) * (k * k) = 1 := by
      have hrN : s.rN ≠ 0 := s.rN_pos.ne'
      have hsq := s.rN_sq
      rw [hk]
      field_simp
      linear_combination -hsq
    rw [e, Real.sqrt_one]
  have hmem := zeta_central_mem hcentral hsize
  rwa [zetaOf_bodies, mul_div_cancel_right₀ _ hz] at hmem

/-- The corollary in the form used in `ClusteringReduced.lean`: if both components of the shape
force `H = N √N (F₂ - ζ F₁)` vanish (these are `Hr s` and `Hi s` of `ClusteringAlgebra.lean`, by
definition), then `ζ ∈ CCζ`. -/
theorem zeta_mem_CC_of_H (s : State) (hs : s.Regular)
    (hHr : s.N * s.rN * (s.F2r - (s.x * s.F1r - s.y * s.F1i)) = 0)
    (hHi : s.N * s.rN * (s.F2i - (s.x * s.F1i + s.y * s.F1r)) = 0) :
    s.ζ ∈ ShapeLimit.CCζ := by
  have hNr : s.N * s.rN ≠ 0 := (mul_pos s.N_pos s.rN_pos).ne'
  have e1 := (mul_eq_zero.mp hHr).resolve_left hNr
  have e2 := (mul_eq_zero.mp hHi).resolve_left hNr
  apply zeta_mem_CC_of_force s hs
  apply Complex.ext
  · simp only [State.F₂, State.F₁, State.ζ, Complex.mul_re]
    linarith
  · simp only [State.F₂, State.F₁, State.ζ, Complex.mul_im]
    linarith

end CollinearScattering.Clustering
