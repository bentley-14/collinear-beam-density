import CollinearScattering.CollisionOrbitBodies
import CollinearScattering.ReducedLocal
import CollinearScattering.EulerRestData

/-!
# The collinear ejection orbit in the rescaled time

Three unit masses, `G = 1`. `GapCollisionOrbit.lean` gives the two gaps of an orbit that leaves
triple collision at time `0` with prescribed gap velocities at infinity. Here the same orbit is
put on the line of a unit vector `e` (`lineConf`), Newton's equations are checked in the form of
`ReducedLocal.lean` (`newtonAt_of_gaps`), and the orbit is followed in the reduced variables and
the rescaled time `τ` (`exists_ejection_reduced`):

* the reduced state is the one of `CollisionReduced.lean`, whatever the direction of the line
  (`toState_lineConf`);
* `τ → -∞` as `t → 0⁺` (the size is at most `2 R`, so `r^(3/2) ≤ 19 t` near `0`);
* the reduced orbit tends to the Euler ejection point `E⁺` as `τ → -∞`.

`ejection_backwardOrbit`: in the adapted coordinates at `E⁺` the reduced orbit is, up to a shift
of `τ`, a backward orbit in any given ball. By the uniqueness part of the unstable manifold
theorem it therefore lies on the local unstable manifold of `E⁺`.
-/

open Set Filter Topology

namespace CollinearScattering.EjectionOrbitReduced

open CollisionAsymptotics CollisionOrbitBodies Reduced

/-- Unit masses. -/
abbrev m1 : Fin 3 → ℝ := fun _ => 1

lemma hM1 : m1 0 + m1 1 + m1 2 ≠ 0 := by
  show (1 : ℝ) + 1 + 1 ≠ 0
  norm_num

/-- Three unit masses on the line of `e` with gaps `f₀ s`, `f₁ s` and centre of mass zero. Used
for the positions (with the gaps) and for the velocities (with the gap velocities). -/
noncomputable def lineConf (e : Pt) (f₀ f₁ : ℝ → ℝ) (s : ℝ) (i : Fin 3) : Pt :=
  pos m1 (f₀ s) (f₁ s) i • e

lemma pos_unit (a b : ℝ) :
    pos m1 a b 0 = (-2 * a - b) / 3 ∧ pos m1 a b 1 = (a - b) / 3 ∧
      pos m1 a b 2 = (a + 2 * b) / 3 := by
  rw [pos_zero_div, pos_one_div, pos_two_div]
  refine ⟨?_, ?_, ?_⟩
  · show (-((1 : ℝ) + 1) * a - 1 * b) / (1 + 1 + 1) = (-2 * a - b) / 3
    ring
  · show ((1 : ℝ) * a - 1 * b) / (1 + 1 + 1) = (a - b) / 3
    ring
  · show ((1 : ℝ) * a + (1 + 1) * b) / (1 + 1 + 1) = (a + 2 * b) / 3
    ring

/-- **Newton's equations for the bodies of a gap solution, in the time of the ejection.** -/
theorem newtonAt_of_gaps {e : Pt} (he : ‖e‖ = 1) {g₀ g₁ v₀ v₁ : ℝ → ℝ}
    (hsol : ∀ T, 0 < T → GapSolution 2 1 2 1 g₀ g₁ v₀ v₁ T)
    (hpos : ∀ t, 0 < t → 0 < g₀ t ∧ 0 < g₁ t) {s : ℝ} (hs : 0 < s) :
    NewtonAt (lineConf e g₀ g₁) (lineConf e v₀ v₁) s := by
  have S := hsol s hs
  have hmem : s ∈ Ioc 0 s := ⟨hs, le_rfl⟩
  obtain ⟨hp0, hp1⟩ := hpos s hs
  have he0 : e ≠ 0 := by
    intro h
    rw [h, norm_zero] at he
    exact zero_ne_one he
  refine ⟨fun i j hij h => hij ((pos_strictMono hM1 hp0 hp1).injective
    (smul_left_injective ℝ he0 h)), fun i => ?_, fun i => ?_, ?_⟩
  · exact (CollisionOrbitBodies.hasDerivAt_pos (S.d₀ s hmem) (S.d₁ s hmem) i).smul_const e
  · have h3 := (CollisionOrbitBodies.hasDerivAt_pos (m := m1) (S.dd₀ s hmem)
      (S.dd₁ s hmem) i).smul_const e
    have e2 : pos m1 (gapForce 2 1 (g₀ s) (g₁ s)) (gapForce 2 1 (g₁ s) (g₀ s)) i • e
        = accel 1 m1 (lineConf e g₀ g₁ s) i := by
      have h4 := neg_pairLap_pos (G := 1) (m := m1) hM1 hp0 hp1 i
      have e3 : (1 : ℝ) * (m1 0 + m1 1) = 2 := by
        show (1 : ℝ) * (1 + 1) = 2
        norm_num
      have e4 : (1 : ℝ) * m1 2 = 1 := by
        show (1 : ℝ) * 1 = 1
        norm_num
      rw [e3, e4] at h4
      rw [← h4]
      exact (TransverseJacobi.accel_line 1 m1 (pos m1 (g₀ s) (g₁ s)) he i).symm
    rw [e2] at h3
    exact h3
  · obtain ⟨h0, h1, h2⟩ := pos_unit (g₀ s) (g₁ s)
    show pos m1 (g₀ s) (g₁ s) 0 • e + pos m1 (g₀ s) (g₁ s) 1 • e + pos m1 (g₀ s) (g₁ s) 2 • e = 0
    rw [← add_smul, ← add_smul, h0, h1, h2]
    have e7 : (-2 * g₀ s - g₁ s) / 3 + (g₀ s - g₁ s) / 3 + (g₀ s + 2 * g₁ s) / 3 = 0 := by ring
    rw [e7, zero_smul]

/-! ## The reduced state -/

lemma jacobi_lineConf {e : Pt} (f₀ f₁ : ℝ → ℝ) (s : ℝ) :
    jacobiZ₁ (lineConf e f₀ f₁) s = ((b0 * (f₀ s + f₁ s) : ℝ) : ℂ) * toC e ∧
    jacobiZ₂ (lineConf e f₀ f₁) s = ((a0 / 3 * (f₀ s - f₁ s) : ℝ) : ℂ) * toC e := by
  obtain ⟨h0, h1, h2⟩ := pos_unit (f₀ s) (f₁ s)
  constructor
  · show (b0 : ℂ) * (toC (pos m1 (f₀ s) (f₁ s) 2 • e) - toC (pos m1 (f₀ s) (f₁ s) 0 • e)) = _
    rw [map_smul, map_smul, Complex.real_smul, Complex.real_smul, h2, h0]
    push_cast
    ring
  · show (a0 : ℂ) * toC (pos m1 (f₀ s) (f₁ s) 1 • e) = _
    rw [map_smul, Complex.real_smul, h1]
    push_cast
    ring

/-- The reduced state does not change when the configuration is turned. -/
lemma toState_mul_unit {ε : ℂ} (hε : ‖ε‖ = 1) (Z₁ Z₂ V₁ V₂ : ℂ) :
    toState (Z₁ * ε) (Z₂ * ε) (V₁ * ε) (V₂ * ε) = toState Z₁ Z₂ V₁ V₂ := by
  have hε0 : ε ≠ 0 := by
    intro h
    rw [h, norm_zero] at hε
    exact zero_ne_one hε
  have hn : Complex.normSq ε = 1 := by rw [Complex.normSq_eq_norm_sq, hε]; norm_num
  have hR : bigR (Z₁ * ε) (Z₂ * ε) = bigR Z₁ Z₂ := by
    simp [bigR, size, inertia, Complex.normSq_mul, hn]
  have e1 : Z₂ * ε / (Z₁ * ε) = Z₂ / Z₁ := mul_div_mul_right _ _ hε0
  have e2 : (bigR Z₁ Z₂ : ℂ) * (V₁ * ε) / (Z₁ * ε) = (bigR Z₁ Z₂ : ℂ) * V₁ / Z₁ := by
    rw [← mul_assoc]
    exact mul_div_mul_right _ _ hε0
  have e3 : (bigR Z₁ Z₂ : ℂ) * (V₂ * ε) / (Z₁ * ε) = (bigR Z₁ Z₂ : ℂ) * V₂ / Z₁ := by
    rw [← mul_assoc]
    exact mul_div_mul_right _ _ hε0
  unfold toState
  rw [hR, e1, e2, e3]

lemma toState_lineConf {e : Pt} (he : ‖e‖ = 1) (g₀ g₁ v₀ v₁ : ℝ → ℝ) (s : ℝ) :
    toState (jacobiZ₁ (lineConf e g₀ g₁) s) (jacobiZ₂ (lineConf e g₀ g₁) s)
        (jacobiZ₁ (lineConf e v₀ v₁) s) (jacobiZ₂ (lineConf e v₀ v₁) s)
      = toState ((b0 * (g₀ s + g₁ s) : ℝ) : ℂ) ((a0 / 3 * (g₀ s - g₁ s) : ℝ) : ℂ)
          ((b0 * (v₀ s + v₁ s) : ℝ) : ℂ) ((a0 / 3 * (v₀ s - v₁ s) : ℝ) : ℂ) := by
  rw [(jacobi_lineConf g₀ g₁ s).1, (jacobi_lineConf g₀ g₁ s).2, (jacobi_lineConf v₀ v₁ s).1,
    (jacobi_lineConf v₀ v₁ s).2]
  exact toState_mul_unit (by rw [abs_toC, he]) _ _ _ _

/-- The factor `R = r^(3/2)` of the change of time is at most `σ^(3/2)` if the sum of the gaps
is at most `σ`. -/
lemma bigR_sq_le {e : Pt} (he : ‖e‖ = 1) {g₀ g₁ : ℝ → ℝ} {s σ : ℝ} (h₀ : 0 < g₀ s)
    (h₁ : 0 < g₁ s) (hσ : g₀ s + g₁ s ≤ σ) :
    bigR (jacobiZ₁ (lineConf e g₀ g₁) s) (jacobiZ₂ (lineConf e g₀ g₁) s) ^ 2 ≤ σ ^ 3 := by
  have hε : ‖toC e‖ = 1 := by rw [abs_toC, he]
  have hε0 : toC e ≠ 0 := by
    intro h
    rw [h, norm_zero] at hε
    exact zero_ne_one hε
  have hn : Complex.normSq (toC e) = 1 := by rw [Complex.normSq_eq_norm_sq, hε]; norm_num
  have hb := b0_pos
  have hsum : 0 < g₀ s + g₁ s := add_pos h₀ h₁
  rw [(jacobi_lineConf g₀ g₁ s).1, (jacobi_lineConf g₀ g₁ s).2]
  have hZ1 : ((b0 * (g₀ s + g₁ s) : ℝ) : ℂ) * toC e ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (mul_pos hb hsum).ne') hε0
  rw [bigR_sq _ hZ1]
  have hin : inertia (((b0 * (g₀ s + g₁ s) : ℝ) : ℂ) * toC e)
      (((a0 / 3 * (g₀ s - g₁ s) : ℝ) : ℂ) * toC e)
      = (g₀ s + g₁ s) ^ 2 / 2 + (g₀ s - g₁ s) ^ 2 / 6 := by
    unfold inertia
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal, hn]
    linear_combination ((g₀ s + g₁ s) ^ 2) * b0_sq + ((g₀ s - g₁ s) ^ 2 / 9) * a0_sq
  have hle : inertia (((b0 * (g₀ s + g₁ s) : ℝ) : ℂ) * toC e)
      (((a0 / 3 * (g₀ s - g₁ s) : ℝ) : ℂ) * toC e) ≤ (g₀ s + g₁ s) ^ 2 := by
    rw [hin]
    nlinarith [mul_pos h₀ h₁]
  have hsz : size (((b0 * (g₀ s + g₁ s) : ℝ) : ℂ) * toC e)
      (((a0 / 3 * (g₀ s - g₁ s) : ℝ) : ℂ) * toC e) ≤ σ := by
    unfold size
    exact (Real.sqrt_le_iff.mpr ⟨hsum.le, hle⟩).trans hσ
  exact pow_le_pow_left₀ (size_pos _ hZ1).le hsz 3

/-! ## The rescaled time -/

/-- **The collinear ejection orbit in the reduced variables and the rescaled time.** -/
theorem exists_ejection_reduced {w₀ w₁ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) {e : Pt}
    (he : ‖e‖ = 1) :
    ∃ (g₀ g₁ v₀ v₁ θ : ℝ → ℝ) (y : ℝ → Fin 6 → ℝ) (r : ℝ → ℝ),
      (∀ s, 0 < s → NewtonAt (lineConf e g₀ g₁) (lineConf e v₀ v₁) s) ∧
      (Tendsto v₀ atTop (𝓝 w₀) ∧ Tendsto v₁ atTop (𝓝 w₁)) ∧
      StrictMonoOn θ (Ioi 0) ∧
      (∀ s, 0 < s → HasDerivAt θ
        (bigR (jacobiZ₁ (lineConf e g₀ g₁) s) (jacobiZ₂ (lineConf e g₀ g₁) s))⁻¹ s) ∧
      (∀ s, 0 < s → y (θ s) = (toState (jacobiZ₁ (lineConf e g₀ g₁) s)
        (jacobiZ₂ (lineConf e g₀ g₁) s) (jacobiZ₁ (lineConf e v₀ v₁) s)
        (jacobiZ₂ (lineConf e v₀ v₁) s)).toVec) ∧
      (∀ s, 0 < s → r (θ s)
        = size (jacobiZ₁ (lineConf e g₀ g₁) s) (jacobiZ₂ (lineConf e g₀ g₁) s)) ∧
      (∀ s, 0 < s → HasDerivAt y (fieldVec (y (θ s))) (θ s)) ∧
      (∀ s, 0 < s → HasDerivAt r ((State.ofVec (y (θ s))).v * r (θ s)) (θ s)) ∧
      Tendsto θ (𝓝[>] 0) atBot ∧
      Tendsto (fun s => y (θ s)) (𝓝[>] 0) (𝓝 Eplus.toVec) := by
  obtain ⟨B, hBd⟩ : ∃ B : ℝ, B = 2 * (w₀ + w₁) + 1 := ⟨_, rfl⟩
  have hB : 0 < B := by rw [hBd]; linarith
  obtain ⟨g₀, g₁, v₀, v₁, hsol, hbd, hv₀, hv₁⟩ :=
    GapCollisionOrbit.exists_gapSolution unitMass_eulerRay (B := B) hw₀ (by rw [hBd]; linarith)
      hw₁ (by rw [hBd]; linarith)
  have hk : (0 : ℝ) < 10 := by norm_num
  have hpos : ∀ t, 0 < t → 0 < g₀ t ∧ 0 < g₁ t := by
    intro t ht
    have hRt := scaleR_pos hk ht
    obtain ⟨⟨h1, -⟩, ⟨h2, -⟩⟩ := hbd t ht
    exact ⟨by linarith, by linarith⟩
  have hN : ∀ s ∈ Ioi (0 : ℝ), NewtonAt (lineConf e g₀ g₁) (lineConf e v₀ v₁) s :=
    fun s hs => newtonAt_of_gaps he hsol hpos hs
  obtain ⟨θ, y, r, hmono, -, hθd, hy, hr, hyd, hrd⟩ :=
    exists_reduced_time_on isOpen_Ioi (convex_Ioi 0) (mem_Ioi.mpr (one_pos : (0 : ℝ) < 1)) hN
  have hEplus := tendsto_Eplus_of_gapSolution (hsol 1 one_pos) hB one_pos
    (fun t ht => ⟨(hbd t ht.1).1.1, (hbd t ht.1).2.1⟩)
    (fun t ht => ⟨(hbd t ht.1).1.2, (hbd t ht.1).2.2⟩)
  refine ⟨g₀, g₁, v₀, v₁, θ, y, r, hN, ⟨hv₀, hv₁⟩, hmono, hθd, hy, hr, hyd, hrd, ?_, ?_⟩
  · -- the rescaled time tends to `-∞` at the collision
    obtain ⟨s₁, hs₁d⟩ : ∃ s₁ : ℝ, s₁ = min 1 (45 / B ^ 3) := ⟨_, rfl⟩
    have hs₁ : 0 < s₁ := by rw [hs₁d]; exact lt_min one_pos (by positivity)
    have hRb : ∀ s ∈ Ioc 0 s₁,
        bigR (jacobiZ₁ (lineConf e g₀ g₁) s) (jacobiZ₂ (lineConf e g₀ g₁) s) ≤ 19 * s := by
      intro s hs
      have hs0 := hs.1
      have hRs := scaleR_pos hk hs0
      have hc := scaleR_cube hk hs0
      obtain ⟨hp0, hp1⟩ := hpos s hs0
      obtain ⟨⟨-, hu0⟩, ⟨-, hu1⟩⟩ := hbd s hs0
      have hsB : s ≤ 45 / B ^ 3 := hs.2.trans (by rw [hs₁d]; exact min_le_right _ _)
      have hBs : B * s ≤ scaleR 10 s := by
        refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hRs.le ?_
        rw [hc, mul_pow]
        have h1 : s * B ^ 3 ≤ 45 := (le_div_iff₀ (by positivity)).mp hsB
        nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg s)]
      have hσ : g₀ s + g₁ s ≤ 2 * scaleR 10 s := by linarith
      have h2 := bigR_sq_le he hp0 hp1 hσ
      have h3 : (2 * scaleR 10 s) ^ 3 ≤ (19 * s) ^ 2 := by
        have e8 : (2 * scaleR 10 s) ^ 3 = 8 * scaleR 10 s ^ 3 := by ring
        rw [e8, hc]
        nlinarith [sq_nonneg s]
      exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (h2.trans h3)
    obtain ⟨φ, hφd⟩ : ∃ φ : ℝ → ℝ, φ = fun s => θ s - 1 / 19 * Real.log s := ⟨_, rfl⟩
    have hφ : ∀ s ∈ Ioc 0 s₁, HasDerivAt φ
        ((bigR (jacobiZ₁ (lineConf e g₀ g₁) s) (jacobiZ₂ (lineConf e g₀ g₁) s))⁻¹
          - 1 / 19 * s⁻¹) s := by
      intro s hs
      rw [hφd]
      exact (hθd s hs.1).sub ((Real.hasDerivAt_log hs.1.ne').const_mul (1 / 19))
    have hφmono : MonotoneOn φ (Ioc 0 s₁) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 s₁)
        (fun s hs => (hφ s hs).continuousAt.continuousWithinAt)
        (fun s hs => ((hφ s (interior_subset hs)).differentiableAt).differentiableWithinAt)
        fun s hs => ?_
      have hs' : s ∈ Ioc 0 s₁ := interior_subset hs
      rw [(hφ s hs').deriv]
      have hb := hRb s hs'
      have hpos' := bigR_pos (jacobiZ₂ (lineConf e g₀ g₁) s) (hN s hs'.1).Z₁_ne_zero
      have h4 := one_div_le_one_div_of_le hpos' hb
      have e5 : (1 : ℝ) / 19 * s⁻¹ = 1 / (19 * s) := by rw [one_div, one_div, mul_inv]
      rw [e5, ← one_div]
      linarith
    have hle : ∀ᶠ s in 𝓝[>] (0 : ℝ), θ s ≤ φ s₁ + 1 / 19 * Real.log s := by
      filter_upwards [Ioc_mem_nhdsGT hs₁] with s hs
      have h := hφmono hs ⟨hs₁, le_rfl⟩ hs.2
      have e9 : φ s = θ s - 1 / 19 * Real.log s := by rw [hφd]
      linarith
    exact tendsto_atBot_mono' _ hle (tendsto_atBot_add_const_left _ (φ s₁)
      (Real.tendsto_log_nhdsGT_zero.const_mul_atBot (by norm_num : (0 : ℝ) < 1 / 19)))
  · -- the limit at the collision
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hEplus
    have hvec : Tendsto (fun s => (toState ((b0 * (g₀ s + g₁ s) : ℝ) : ℂ)
        ((a0 / 3 * (g₀ s - g₁ s) : ℝ) : ℂ) ((b0 * (v₀ s + v₁ s) : ℝ) : ℂ)
        ((a0 / 3 * (v₀ s - v₁ s) : ℝ) : ℂ)).toVec) (𝓝[>] 0) (𝓝 Eplus.toVec) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      fin_cases i
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h6
    refine hvec.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hy s hs, toState_lineConf he]

/-! ## Backward orbits in adapted coordinates -/

section adapted

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- A solution of `y' = F y` that stays in a ball of the coordinates `W (y - p)` up to the time
`τ₁` is, in these coordinates and after the shift of the time by `τ₁`, a backward orbit of the
adapted field. -/
lemma backwardOrbit_of_ball {F : E → E} {p : E} (W : E ≃L[ℝ] X × Y) {y : ℝ → E} {τ₁ ρ : ℝ}
    (hy : ∀ τ ≤ τ₁, HasDerivAt y (F (y τ)) τ) (hball : ∀ τ ≤ τ₁, ‖W (y τ - p)‖ ≤ ρ) :
    Cone.BackwardOrbit (adaptedU F p W) (adaptedS F p W) (Metric.closedBall (0 : X × Y) ρ)
      (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2) 0 := by
  have hz : ∀ τ ≤ 0, HasDerivAt (fun τ => W (y (τ + τ₁) - p)) (W (F (y (τ + τ₁)))) τ := by
    intro τ hτ
    have h1 : HasDerivAt (fun τ => y (τ + τ₁)) (F (y (τ + τ₁))) τ := by
      have h := (hy (τ + τ₁) (by linarith)).scomp τ ((hasDerivAt_id τ).add_const τ₁)
      simpa [Function.comp_def] using h
    exact (W : E →L[ℝ] X × Y).hasFDerivAt.comp_hasDerivAt τ (h1.sub_const p)
  have hkey : ∀ τ, W (F (y (τ + τ₁)))
      = (adaptedU F p W (W (y (τ + τ₁) - p)), adaptedS F p W (W (y (τ + τ₁) - p))) := by
    intro τ
    have e : p + (y (τ + τ₁) - p) = y (τ + τ₁) := by abel
    unfold adaptedU adaptedS
    rw [W.symm_apply_apply, e]
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · have h := (ContinuousLinearMap.fst ℝ X Y).hasFDerivAt.comp_hasDerivAt τ (hz τ hτ)
    rw [hkey τ] at h
    exact h
  · have h := (ContinuousLinearMap.snd ℝ X Y).hasFDerivAt.comp_hasDerivAt τ (hz τ hτ)
    rw [hkey τ] at h
    exact h
  · rw [mem_closedBall_zero_iff]
    exact hball (τ + τ₁) (by linarith)

end adapted

/-- A strictly increasing continuous time that tends to `-∞` at `0⁺` takes every value below
`θ s₁` on `(0, s₁]`. -/
lemma exists_time_eq {θ : ℝ → ℝ} (hc : ContinuousOn θ (Ioi 0)) (hbot : Tendsto θ (𝓝[>] 0) atBot)
    {s₁ : ℝ} (hs₁ : 0 < s₁) {τ : ℝ} (hτ : τ ≤ θ s₁) : ∃ s ∈ Ioc 0 s₁, θ s = τ := by
  obtain ⟨s₀, hs₀τ, hs₀⟩ :=
    ((hbot.eventually (eventually_le_atBot τ)).and (Ioc_mem_nhdsGT hs₁)).exists
  have hsub : Icc s₀ s₁ ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hs₀.1 hx.1
  obtain ⟨s, hs, hsτ⟩ := intermediate_value_Icc hs₀.2 (hc.mono hsub) ⟨hs₀τ, hτ⟩
  exact ⟨s, ⟨lt_of_lt_of_le hs₀.1 hs.1, hs.2⟩, hsτ⟩

/-- **The collinear ejection orbit is a backward orbit at the Euler point.** For every radius
`ρ > 0` the reduced orbit of `exists_ejection_reduced` is, from some time on backwards, inside the
ball of radius `ρ` of the adapted coordinates at `E⁺`. -/
theorem ejection_backwardOrbit {θ : ℝ → ℝ} {y : ℝ → Fin 6 → ℝ}
    (hc : ContinuousOn θ (Ioi 0)) (hbot : Tendsto θ (𝓝[>] 0) atBot)
    (hyd : ∀ s, 0 < s → HasDerivAt y (fieldVec (y (θ s))) (θ s))
    (hlim : Tendsto (fun s => y (θ s)) (𝓝[>] 0) (𝓝 Eplus.toVec)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ s₁ > 0, Cone.BackwardOrbit (adaptedU fieldVec Eplus.toVec EulerFrame.frame)
      (adaptedS fieldVec Eplus.toVec EulerFrame.frame)
      (Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ)
      (fun τ => (EulerFrame.frame (y (τ + θ s₁) - Eplus.toVec)).1)
      (fun τ => (EulerFrame.frame (y (τ + θ s₁) - Eplus.toVec)).2) 0 := by
  have hcont : Tendsto (fun s => ‖EulerFrame.frame (y (θ s) - Eplus.toVec)‖) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun s => EulerFrame.frame (y (θ s) - Eplus.toVec)) (𝓝[>] 0)
        (𝓝 (EulerFrame.frame (Eplus.toVec - Eplus.toVec))) :=
      (EulerFrame.frame.continuous.tendsto _).comp (hlim.sub_const _)
    rw [sub_self, map_zero] at h1
    have h2 := h1.norm
    rwa [norm_zero] at h2
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖EulerFrame.frame (y (θ s) - Eplus.toVec)‖ ≤ ρ :=
    hcont.eventually (eventually_le_nhds hρ)
  obtain ⟨s₂, hs₂, hs₂ball⟩ : ∃ s₂ > 0, ∀ s ∈ Ioc 0 s₂,
      ‖EulerFrame.frame (y (θ s) - Eplus.toVec)‖ ≤ ρ := by
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hsmall
    exact ⟨u, hu, fun s hs => hsub hs⟩
  refine ⟨s₂, hs₂, backwardOrbit_of_ball EulerFrame.frame (fun τ hτ => ?_) (fun τ hτ => ?_)⟩
  · obtain ⟨s, hs, hsτ⟩ := exists_time_eq hc hbot hs₂ hτ
    have h := hyd s hs.1
    rw [hsτ] at h
    exact h
  · obtain ⟨s, hs, hsτ⟩ := exists_time_eq hc hbot hs₂ hτ
    have h := hs₂ball s hs
    rw [hsτ] at h
    exact h

end CollinearScattering.EjectionOrbitReduced
