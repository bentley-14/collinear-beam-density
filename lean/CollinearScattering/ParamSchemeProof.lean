import CollinearScattering.ParamSchemeData
import CollinearScattering.FaceLemma

/-!
# Proof of `ParamSchemeSpec.ParamSchemeStatement'`

For every window family `W`, with the boxes `hB` and the chart `K` of
`AccumulationFinal.exists_scheme_solution_unif`:

* `paramFace`: the face data (`FaceLemma.FaceData`) at the parameters `(s, θ)`, with the
  uniform constants of `uniform_scheme_data`; its residuals are `resid` and its controls are
  `ctrl` (both by definition);
* `rot_ph`: the winding time `tn θ n = (arg Z₀ - ph θ + 2 π n) / ω` rotates `z*(θ)` onto
  `r(θ) Z₀`;
* `paramScheme`: the statement, with one threshold `N` for all `(s, θ)` (every smallness
  condition of `FaceData.faces` is implied by one uniform condition on the winding time, and
  `tn θ n` is bounded below uniformly in `θ` by the bound of the phase lift).
-/

open Set Filter Topology Metric

namespace CollinearScattering.ParamScheme

open CollinearScattering CollinearScattering.Reduced CollinearScattering.ConnectingData
open CollinearScattering.PassageBVP CollinearScattering.Reduced.EulerBendingNative
open CollinearScattering.PassageData CollinearScattering.TransitDefect
open CollinearScattering.EnergyCoordinate CollinearScattering.ReducedShadow
open CollinearScattering.ChainFamily CollinearScattering.UniformCompact
open CollinearScattering.ParamSchemeSpec

noncomputable section

variable {θ₀ θ₁ ℓL LL ρL ℓE LE ρE : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
  {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}

/-- **The face data at the parameters `(s, θ)`.** -/
def paramFace (hB : Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE) (K : ChartData ℓE ρE ΦE)
    (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE)
      (ρE := ρE) ΨE)
    {P : Type*} (sL : P → LagrangeFrame.E3) (s : P) {θ : ℝ} (hθ : θ ∈ Icc θ₀ θ₁)
    {μmax T₀ S₀ Cβ H Kb : ℝ} (hμ : 0 < μmax) (hT₀ : 0 ≤ T₀) (hCβ : 0 ≤ Cβ) (hH : 0 ≤ H)
    (Hb : ∀ {τ : ℝ} {s₀ : EulerFrame.E4} {u₁ : EulerFrame.E2}, 0 ≤ τ →
      ‖s₀‖ + ℓE * ρE / (vE / 4) ≤ ρE → ‖u₁‖ + ℓE * ρE / vE ≤ ρE →
      |ellE (u₁, SEp ρE τ s₀ u₁)| ≤
        |ellE (UEp ρE τ s₀ u₁, s₀)| * Real.exp (-(vE / 2) * τ) * Real.exp (Kb * ρE))
    (hd : ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀,
      ‖(zTp W sL v s θ).2‖ + ℓE * ρE / (vE / 4) ≤ ρE ∧
      ‖bendE (zTp W sL v s θ).2‖ ≤ 2 * ‖bendP (W.q θ W.τE)‖ ∧
      |ellE (UEq W K sL v s θ, (zTp W sL v s θ).2)| ≤ ‖bendP (W.q θ W.τE)‖ ∧
      0 < gam (UEq W K sL v s θ, (zTp W sL v s θ).2) ∧
      0 < gam (zTp W sL v s θ) ∧
      |Real.log (gam (UEq W K sL v s θ, (zTp W sL v s θ).2)) -
        Real.log (gam (zTp W sL v s θ)) - (√6 * v 5 - vE * v 3)| ≤ H) :
    FaceLemma.FaceData where
  ν := vE / 4
  ω := RestMargins.omega
  ρ := vE / 2
  bK := vE / 4 - 2 * ℓE
  α := vE - 2 * ℓE
  β := LagrangeFrame.bL - 2 * ℓL
  γE := vE
  γL := √6
  H := H
  ε := 1 / 200
  Mz := 2 * ‖bendP (W.q θ W.τE)‖
  Mℓ := ‖bendP (W.q θ W.τE)‖
  Cb := K.Cb
  Cℓ := K.Cℓ
  LΛ := K.LΛ
  CK := 2 * ρE
  Cα := 2 * ρE
  Cβ := Cβ
  Kℓ := Kb * ρE
  c := cpar W θ
  g₀ := K.g₀
  zstar := bendP (W.q θ W.τE)
  Z₀ := K.Z₀
  ξmax := K.ξmax
  xmax := K.xmax
  ymax := K.ymax
  μmax := μmax
  T₀ := T₀
  S₀ := S₀
  zB := fun ξ x y => bendP (State.ofVec (K.chart ξ x y))
  gB := K.gB
  ℓB := fun ξ x y => (State.ofVec (K.chart ξ x y)).ell
  Λ := fun ξ x y => lam3 ΦE (K.chart ξ x y)
  zS := fun v => bendP (State.ofVec (ptE (u1v K.chart v, SEq W K sL v s θ)))
  ℓS := fun v => ellE (u1v K.chart v, SEq W K sL v s θ)
  eK := fun v => (SEq W K sL v s θ - ΦE (u1v K.chart v)) 3
  z0 := fun v => bendP (State.ofVec (ptE (UEq W K sL v s θ, (zTp W sL v s θ).2)))
  ℓ0 := fun v => ellE (UEq W K sL v s θ, (zTp W sL v s θ).2)
  eU := fun v => W.φ θ (UEq W K sL v s θ - ΨE (zTp W sL v s θ).2)
  δ := fun v => W.φ θ ((zTp W sL v s θ).1 - ΨE (zTp W sL v s θ).2)
  enE := fun v => gam (UEq W K sL v s θ, (zTp W sL v s θ).2)
  enL := fun v => gam (zTp W sL v s θ)
  ν_pos := by linarith [vE_pos]
  ω_pos := RestMargins.omega_pos
  ν_lt_ρ := by linarith [vE_pos]
  ρ_le_two_ν := by linarith [vE_pos]
  bK_pos := by linarith [hB.hBE.gapb]
  α_pos := by linarith [hB.hBE.gapa]
  β_pos := by linarith [hB.hBL.gapb]
  γE_pos := vE_pos
  γL_pos := LagrangeFrame.sqrt_six_pos
  H_nonneg := hH
  ε_nonneg := by norm_num
  Mℓ_nonneg := norm_nonneg _
  Cb_nonneg := K.Cb_nonneg
  Cℓ_nonneg := K.Cℓ_nonneg
  LΛ_nonneg := K.LΛ_nonneg
  CK_nonneg := by linarith [hB.hBE.hρ]
  Cα_nonneg := by linarith [hB.hBE.hρ]
  Cβ_nonneg := hCβ
  c_ne := fun h => by
    have h1 := W.rank_lower θ hθ
    have h2 := W.cφ_pos
    rw [show W.φ θ (W.Λ θ (W.e θ)) = cpar W θ from rfl, h, abs_zero] at h1
    linarith
  g₀_pos := K.g₀_pos
  zstar_ne := fun h => by
    have h1 := W.bend_lower θ hθ
    have h2 := W.cz_pos
    rw [h, norm_zero] at h1
    linarith
  Z₀_ne := K.Z₀_ne
  ξmax_pos := K.ξmax_pos
  xmax_pos := K.xmax_pos
  ymax_pos := K.ymax_pos
  μmax_pos := hμ
  bend_exit := fun v hv => hB.bend (hT₀.trans hv.2.2.2.1) (hd v hv).1
    (K.adm (v 0) (v 1) (v 2) hv.1 hv.2.1 hv.2.2.1)
  z0_bound := fun v hv => by
    show ‖bendP (State.ofVec (ptE (UEq W K sL v s θ, (zTp W sL v s θ).2)))‖ ≤ _
    rw [bendP_ptE]; exact (hd v hv).2.1
  ℓ0_bound := fun v hv => (hd v hv).2.2.1
  bend_budget := by
    show 1 / 200 * (2 * ‖bendP (W.q θ W.τE)‖ + ‖bendP (W.q θ W.τE)‖) ≤
      ‖bendP (W.q θ W.τE)‖ / 40
    linarith [norm_nonneg (bendP (W.q θ W.τE))]
  ell_exit := fun v hv => Hb (hT₀.trans hv.2.2.2.1) (hd v hv).1
    (K.adm (v 0) (v 1) (v 2) hv.1 hv.2.1 hv.2.2.1)
  long_exit := fun v hv => (long_exit_E hB.hBE (hT₀.trans hv.2.2.2.1) (hd v hv).1
    (K.adm (v 0) (v 1) (v 2) hv.1 hv.2.1 hv.2.2.1)).2
  bend_family := fun v hv => K.bend _ _ _ hv.1 hv.2.1 hv.2.2.1
  ell_family := fun v hv => K.gB_ge _ _ _ hv.1 hv.2.1 hv.2.2.1
  ell_expand := fun v hv => K.ell _ _ _ hv.1 hv.2.1 hv.2.2.1
  long_lip := fun v hv => K.long_lip _ _ _ hv.1 hv.2.1 hv.2.2.1
  entr_unstable := fun v hv => (entr_unstable_E hB.hBE (hT₀.trans hv.2.2.2.1) (hd v hv).1
    (K.adm (v 0) (v 1) (v 2) hv.1 hv.2.1 hv.2.2.1) (W.hφ θ hθ)).2
  enE_pos := fun v hv => (hd v hv).2.2.2.1
  enL_pos := fun v hv => (hd v hv).2.2.2.2.1
  energy := fun v hv => (hd v hv).2.2.2.2.2

/-- **The winding time from the phase lift.** -/
lemma rot_ph {z Z : ℂ} (hZ : Z ≠ 0) {ph ω : ℝ} (hω : ω ≠ 0)
    (hz : z = (‖z‖ : ℂ) * Complex.exp (ph * Complex.I)) (n : ℕ) :
    Complex.exp ((ω * ((Complex.arg Z - ph + 2 * Real.pi * n) / ω) : ℝ) * Complex.I) * z =
      ((‖z‖ / ‖Z‖ : ℝ) : ℂ) * Z := by
  have h1 : ((ω * ((Complex.arg Z - ph + 2 * Real.pi * n) / ω) : ℝ) : ℂ) =
      (Complex.arg Z : ℂ) - ph + 2 * Real.pi * n := by
    rw [mul_div_cancel₀ _ hω]; push_cast; ring
  have hZ' := Complex.norm_mul_exp_arg_mul_I Z
  have hZn : ((‖Z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hZ)
  calc Complex.exp ((ω * ((Complex.arg Z - ph + 2 * Real.pi * n) / ω) : ℝ) * Complex.I) * z
      = Complex.exp (((Complex.arg Z : ℂ) - ph + 2 * Real.pi * n) * Complex.I) *
          ((‖z‖ : ℂ) * Complex.exp (ph * Complex.I)) := by rw [h1, ← hz]
    _ = (‖z‖ : ℂ) * Complex.exp ((Complex.arg Z : ℂ) * Complex.I) := by
        rw [mul_left_comm, ← Complex.exp_add,
          show ((Complex.arg Z : ℂ) - ph + 2 * Real.pi * n) * Complex.I + ph * Complex.I =
            (Complex.arg Z : ℂ) * Complex.I + n * (2 * Real.pi * Complex.I) by ring,
          Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    _ = ((‖z‖ / ‖Z‖ : ℝ) : ℂ) * Z := by
        rw [show ((‖z‖ / ‖Z‖ : ℝ) : ℂ) * Z =
            ((‖z‖ / ‖Z‖ : ℝ) : ℂ) * (((‖Z‖ : ℝ) : ℂ) * Complex.exp ((Complex.arg Z : ℂ) *
              Complex.I)) by rw [hZ'], ← mul_assoc, ← Complex.ofReal_mul,
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hZ)]

lemma lt_of_bound {a a' x R R' : ℝ} (ha : a ≤ a') (hx : 0 ≤ x) (h : a' * x < R')
    (hR : R' ≤ R) : a * x < R :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right ha hx) (h.trans_le hR)

set_option maxHeartbeats 8000000 in
/-- **The parametric matching scheme** (`ParamSchemeSpec.ParamSchemeStatement'`). -/
theorem paramScheme (hB : Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE) (K : ChartData ℓE ρE ΦE)
    (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE)
      (ρE := ρE) ΨE)
    {P : Type*} [TopologicalSpace P] (Sb : Set P) (sL : P → LagrangeFrame.E3) :
    ParamSchemeStatement' ΦL ΨL ΦE ΨE K W Sb sL := by
  intro hSb hsLc hsL
  have hBL := hB.hBL
  have hBE := hB.hBE
  have hv := vE_pos
  have hω := RestMargins.omega_pos
  obtain ⟨δT, hδT, HR⟩ := continuousOn_resid W K sL hB hsLc (fun s hs => (hsL s hs).1)
  obtain ⟨μmax, hμmax, T₀, hT₀, S₀, hS₀, Cβ, hCβ, H, hH, Cq, hCq, Htr, Hz0, Hd⟩ :=
    uniform_scheme_data hB K W hSb hsLc hsL hδT
  obtain ⟨Kb, hKb, Hb⟩ := hB.ell
  obtain ⟨zmax', hzmax'⟩ := bend_upper W
  obtain ⟨Mph, hMph⟩ := exists_upper (f := fun θ => |W.ph θ|) isCompact_Icc
    (continuous_abs.comp_continuousOn W.ph_cont)
  obtain ⟨zmax, hzmaxd⟩ : ∃ z, z = max zmax' 0 := ⟨_, rfl⟩
  have hzmax0 : 0 ≤ zmax := by rw [hzmaxd]; exact le_max_right _ _
  have hzmax : ∀ θ ∈ Icc θ₀ θ₁, ‖bendP (W.q θ W.τE)‖ ≤ zmax := fun θ hθ =>
    (hzmax' θ hθ).trans (by rw [hzmaxd]; exact le_max_left _ _)
  have hZn : 0 < ‖K.Z₀‖ := norm_pos_iff.mpr K.Z₀_ne
  have hcz := W.cz_pos
  have hcφ := W.cφ_pos
  -- the amplitude, the winding times, the width
  set r : ℝ → ℝ := fun θ => ‖bendP (W.q θ W.τE)‖ / ‖K.Z₀‖ with hr
  set tn : ℝ → ℕ → ℝ := fun θ (n : ℕ) =>
      (Complex.arg K.Z₀ - W.ph θ + 2 * Real.pi * (n : ℝ)) / RestMargins.omega with htn
  set Wc : ℝ := H + vE * (Real.pi / (2 * RestMargins.omega)) + 1 with hWc
  have hrc : ContinuousOn r (Icc θ₀ θ₁) := by
    exact (continuousOn_norm_bend W).div_const _
  have htc : ∀ n : ℕ, ContinuousOn (fun θ => (fun θ (n : ℕ) =>
      (Complex.arg K.Z₀ - W.ph θ + 2 * Real.pi * (n : ℝ)) / RestMargins.omega) θ n)
      (Icc θ₀ θ₁) := fun n => by
    exact ((continuousOn_const.sub W.ph_cont).add continuousOn_const).div_const _
  refine ⟨μmax, T₀, S₀, Wc, Cq, r, tn, hT₀, hS₀, hCq, fun θ hθ => ?_, hrc, htc,
    fun θ hθ => ?_, ?_⟩
  · exact div_pos (hcz.trans_le (W.bend_lower θ hθ)) hZn
  · show Tendsto (fun n : ℕ => (Complex.arg K.Z₀ - W.ph θ + 2 * Real.pi * (n : ℝ)) /
      RestMargins.omega) atTop atTop
    have h1 : Tendsto (fun n : ℕ => 2 * Real.pi * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    exact (tendsto_atTop_add_const_left atTop (Complex.arg K.Z₀ - W.ph θ) h1).atTop_div_const hω
  intro ξ₁ μ₁' hξ₁ hμ₁'
  -- the choices of `exists_solution`, uniform in `(s, θ)`
  obtain ⟨μz, hμz, σ₁, Hz⟩ := Hz0 (W.cz / 40) (by positivity)
  obtain ⟨μT, hμT, HtrT⟩ := Htr (W.cφ / 4) (by positivity)
  obtain ⟨ξ₀, hξ₀⟩ : ∃ ξ₀, ξ₀ = min (min K.ξmax ξ₁) (‖K.Z₀‖ / (80 * (K.Cb + 1))) := ⟨_, rfl⟩
  have hCb := K.Cb_nonneg
  have hξ₀pos : 0 < ξ₀ := by
    rw [hξ₀]; exact lt_min (lt_min K.ξmax_pos hξ₁) (by positivity)
  have hξ₀max : ξ₀ ≤ K.ξmax := by rw [hξ₀]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hξ₀1 : ξ₀ ≤ ξ₁ := by rw [hξ₀]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hξ₀b : 80 * K.Cb * ξ₀ ≤ ‖K.Z₀‖ := by
    have h1 : ξ₀ ≤ ‖K.Z₀‖ / (80 * (K.Cb + 1)) := by rw [hξ₀]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hΛp := K.long_pos ξ₀ hξ₀pos hξ₀max
  have hΛn := K.long_neg (-ξ₀) (by linarith) (by linarith)
  obtain ⟨mΛ, hmΛ⟩ : ∃ m, m = min (lam3 ΦE (K.chart ξ₀ 0 0)) (-lam3 ΦE (K.chart (-ξ₀) 0 0)) :=
    ⟨_, rfl⟩
  have hmΛpos : 0 < mΛ := by rw [hmΛ]; exact lt_min hΛp (by linarith)
  have hmΛ1 : mΛ ≤ lam3 ΦE (K.chart ξ₀ 0 0) := by rw [hmΛ]; exact min_le_left _ _
  have hmΛ2 : mΛ ≤ -lam3 ΦE (K.chart (-ξ₀) 0 0) := by rw [hmΛ]; exact min_le_right _ _
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀, μ₀ = min (min μmax μ₁') (min μz μT) := ⟨_, rfl⟩
  have hμ₀pos : 0 < μ₀ := by
    rw [hμ₀]; exact lt_min (lt_min hμmax hμ₁') (lt_min hμz hμT)
  have hμ₀max : μ₀ ≤ μmax := by rw [hμ₀]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hμ₀1' : μ₀ ≤ μ₁' := by rw [hμ₀]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hμ₀1 : μ₀ ≤ μz := by rw [hμ₀]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hμ₀T : μ₀ ≤ μT := by rw [hμ₀]; exact (min_le_right _ _).trans (min_le_right _ _)
  -- one uniform condition on the winding time
  set Pp : ℝ := Real.pi / (2 * RestMargins.omega) with hPp
  obtain ⟨rmax, hrmax⟩ : ∃ m, m = zmax / ‖K.Z₀‖ := ⟨_, rfl⟩
  have hrmax0 : 0 ≤ rmax := by rw [hrmax]; positivity
  have hrle : ∀ θ ∈ Icc θ₀ θ₁, r θ ≤ rmax := fun θ hθ => by
    show ‖bendP (W.q θ W.τE)‖ / ‖K.Z₀‖ ≤ rmax
    rw [hrmax]; exact div_le_div_of_nonneg_right (hzmax θ hθ) hZn.le
  have hr0 : ∀ θ, 0 ≤ (fun θ => ‖bendP (W.q θ W.τE)‖ / ‖K.Z₀‖) θ := fun θ => by
    show 0 ≤ ‖bendP (W.q θ W.τE)‖ / ‖K.Z₀‖; positivity
  have hν : (0 : ℝ) < vE / 4 := by linarith
  have hθp : (0 : ℝ) < (vE / 4 + vE / 2) / 2 := by linarith
  have hθν : (0 : ℝ) < (vE / 4 + vE / 2) / 2 - vE / 4 := by linarith
  have hρθ : (0 : ℝ) < vE / 2 - (vE / 4 + vE / 2) / 2 := by linarith
  have h2νθ : (0 : ℝ) < 2 * (vE / 4) - (vE / 4 + vE / 2) / 2 := by linarith
  have hbK : 0 < vE / 4 - 2 * ℓE := by linarith [hBE.gapb]
  have hα : 0 < vE - 2 * ℓE := by linarith [hBE.gapa]
  have hβ : 0 < LagrangeFrame.bL - 2 * ℓL := by linarith [hBL.gapb]
  have hs6 := LagrangeFrame.sqrt_six_pos
  have hβγ : 0 < (LagrangeFrame.bL - 2 * ℓL) * vE / √6 := by positivity
  have hg3 : 0 < K.g₀ / 3 := by have := K.g₀_pos; positivity
  have e1 : ∀ᶠ t in atTop, T₀ ≤ t - Pp :=
    (eventually_ge_atTop (T₀ + Pp)).mono fun t ht => by linarith
  have e2 : ∀ᶠ t in atTop, S₀ ≤ (vE * t - Wc) / √6 ∧ σ₁ ≤ (vE * t - Wc) / √6 :=
    (eventually_ge_atTop ((√6 * max S₀ σ₁ + Wc) / vE)).mono fun t ht => by
      have h1 : √6 * max S₀ σ₁ + Wc ≤ t * vE := (div_le_iff₀ hv).mp ht
      have h2 : max S₀ σ₁ ≤ (vE * t - Wc) / √6 := (le_div_iff₀ hs6).mpr (by linarith)
      exact ⟨(le_max_left _ _).trans h2, (le_max_right _ _).trans h2⟩
  have e3 := MatchingScheme.ev_exp_lin hν (-(vE / 4 * Pp)) (2 * rmax) K.xmax_pos
  have e4 := MatchingScheme.ev_exp_lin hθp 0 1 K.ymax_pos
  have e5 := MatchingScheme.ev_exp_lin hν (-(vE / 4 * Pp)) (K.LΛ * (2 * rmax))
    (by positivity : 0 < mΛ / 3)
  have e6 := MatchingScheme.ev_exp_lin hθp 0 K.LΛ (by positivity : 0 < mΛ / 3)
  have e7 := MatchingScheme.ev_exp_lin hbK (-((vE / 4 - 2 * ℓE) * Pp)) (2 * ρE)
    (by positivity : 0 < mΛ / 3)
  have e8 := MatchingScheme.ev_exp_lin hθν (-(vE / 4 * Pp)) K.Cb
    (by positivity : 0 < W.cz / 40)
  have e9 := MatchingScheme.ev_exp_lin hν (-(vE / 4 * Pp)) (K.Cb * (4 * rmax ^ 2))
    (by positivity : 0 < W.cz / 40)
  have e10 := MatchingScheme.ev_exp_lin hρθ (-(vE / 2 * Pp)) (zmax * Real.exp (Kb * ρE)) hg3
  have e13 := MatchingScheme.ev_exp_lin h2νθ (-(2 * (vE / 4) * Pp)) (K.Cℓ * (4 * rmax ^ 2)) hg3
  have e14 := MatchingScheme.ev_exp_lin hθp 0 K.Cℓ hg3
  have e11 := MatchingScheme.ev_exp_lin hβγ (-((LagrangeFrame.bL - 2 * ℓL) * Wc / √6)) Cβ
    (by positivity : 0 < W.cφ * μ₀ / 4)
  have e12 := MatchingScheme.ev_exp_lin hα (-((vE - 2 * ℓE) * Pp)) (2 * ρE)
    (by positivity : 0 < W.cφ * μ₀ / 4)
  obtain ⟨tstar, htstar⟩ := eventually_atTop.mp
    (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and (e7.and (e8.and (e9.and (e10.and
      (e11.and (e12.and (e13.and e14)))))))))))))
  -- one threshold for the winding index
  obtain ⟨N, hN⟩ := exists_nat_ge ((tstar * RestMargins.omega + Real.pi + Mph) / (2 * Real.pi))
  have htlow : ∀ n ≥ N, ∀ θ ∈ Icc θ₀ θ₁, tstar ≤ tn θ n := by
    intro n hn θ hθ
    show tstar ≤ (Complex.arg K.Z₀ - W.ph θ + 2 * Real.pi * n) / RestMargins.omega
    rw [le_div_iff₀ hω]
    have h1 := Complex.neg_pi_lt_arg K.Z₀
    have h2 := (le_abs_self (W.ph θ)).trans (hMph θ hθ)
    have h3 : (tstar * RestMargins.omega + Real.pi + Mph) / (2 * Real.pi) ≤ n :=
      hN.trans (by exact_mod_cast hn)
    rw [div_le_iff₀ (by positivity)] at h3
    nlinarith
  refine ⟨N, fun n hn => ?_⟩
  -- the per-parameter face data
  have hdF : ∀ s ∈ Sb, ∀ θ ∈ Icc θ₀ θ₁,
      ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀,
      ‖(zTp W sL v s θ).2‖ + ℓE * ρE / (vE / 4) ≤ ρE ∧
      ‖bendE (zTp W sL v s θ).2‖ ≤ 2 * ‖bendP (W.q θ W.τE)‖ ∧
      |ellE (UEq W K sL v s θ, (zTp W sL v s θ).2)| ≤ ‖bendP (W.q θ W.τE)‖ ∧
      0 < gam (UEq W K sL v s θ, (zTp W sL v s θ).2) ∧
      0 < gam (zTp W sL v s θ) ∧
      |Real.log (gam (UEq W K sL v s θ, (zTp W sL v s θ).2)) -
        Real.log (gam (zTp W sL v s θ)) - (√6 * v 5 - vE * v 3)| ≤ H :=
    fun s hs θ hθ v hv => by
      obtain ⟨-, d2, -, -, d5, d6, d7, d8, d9, -⟩ := Hd θ hθ s hs v hv
      exact ⟨d2, d5, d6, d7, d8, d9⟩
  -- the face lemma at `(s, θ)`, with the winding time `tn θ n`
  have hface : ∀ s (hs : s ∈ Sb) θ (hθ : θ ∈ Icc θ₀ θ₁), ∀ X ∈ Brouwer.cube 6,
      let S := paramFace hB K W sL s hθ hμmax hT₀ hCβ hH Hb (hdF s hs θ hθ)
      (S.vX ξ₀ μ₀ (tn θ n) X ∈ S.D ∧ |S.vX ξ₀ μ₀ (tn θ n) X 0| ≤ ξ₁ ∧
        S.r / 4 * Real.exp (-S.ν * S.vX ξ₀ μ₀ (tn θ n) X 3) ≤ S.vX ξ₀ μ₀ (tn θ n) X 1 ∧
        S.vX ξ₀ μ₀ (tn θ n) X 1 ≤ 2 * S.r * Real.exp (-S.ν * S.vX ξ₀ μ₀ (tn θ n) X 3) ∧
        |S.vX ξ₀ μ₀ (tn θ n) X 2| ≤ S.yWin (tn θ n) ∧
        |S.vX ξ₀ μ₀ (tn θ n) X 3 - tn θ n| ≤ Real.pi / (2 * S.ω) ∧
        |S.vX ξ₀ μ₀ (tn θ n) X 4| ≤ μ₁' ∧
        |S.vX ξ₀ μ₀ (tn θ n) X 5 - S.γE * tn θ n / S.γL| ≤ S.W / S.γL) ∧
      (∀ i, X i = -1 → S.G (S.vX ξ₀ μ₀ (tn θ n) X) i ≤ 0) ∧
      (∀ i, X i = 1 → 0 ≤ S.G (S.vX ξ₀ μ₀ (tn θ n) X) i) ∧
      (S.G (S.vX ξ₀ μ₀ (tn θ n) X) = 0 →
        S.Λ (S.vX ξ₀ μ₀ (tn θ n) X 0) (S.vX ξ₀ μ₀ (tn θ n) X 1) (S.vX ξ₀ μ₀ (tn θ n) X 2) =
          S.eK (S.vX ξ₀ μ₀ (tn θ n) X) ∧
        S.zB (S.vX ξ₀ μ₀ (tn θ n) X 0) (S.vX ξ₀ μ₀ (tn θ n) X 1) (S.vX ξ₀ μ₀ (tn θ n) X 2) =
          S.zS (S.vX ξ₀ μ₀ (tn θ n) X) ∧
        S.ℓB (S.vX ξ₀ μ₀ (tn θ n) X 0) (S.vX ξ₀ μ₀ (tn θ n) X 1) (S.vX ξ₀ μ₀ (tn θ n) X 2) =
          S.ℓS (S.vX ξ₀ μ₀ (tn θ n) X) ∧
        S.enE (S.vX ξ₀ μ₀ (tn θ n) X) = S.enL (S.vX ξ₀ μ₀ (tn θ n) X) ∧
        S.eU (S.vX ξ₀ μ₀ (tn θ n) X) = S.δ (S.vX ξ₀ μ₀ (tn θ n) X)) := by
    intro s hs θ hθ X hX S
    obtain ⟨c1, ⟨c2a, c2b⟩, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ :=
      htstar (tn θ n) (htlow n hn θ hθ)
    obtain ⟨t, ht⟩ : ∃ t, t = tn θ n := ⟨_, rfl⟩
    rw [← ht] at c1 c2a c2b c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 ⊢
    have hzs := W.bend_lower θ hθ
    have hzm := hzmax θ hθ
    have hrθ := hrle θ hθ
    have hr0θ := hr0 θ
    have hcθ := W.rank_lower θ hθ
    have hrS : S.r = ‖bendP (W.q θ W.τE)‖ / ‖K.Z₀‖ := rfl
    have hrot : Complex.exp ((S.ω * t : ℝ) * Complex.I) * S.zstar = (S.r : ℂ) * S.Z₀ := by
      rw [ht]
      exact rot_ph K.Z₀_ne hω.ne' (W.phase θ hθ) n
    have hz0 : ∀ v ∈ S.D, |v 4| ≤ μz → σ₁ ≤ v 5 → ‖S.z0 v - S.zstar‖ ≤ ‖S.zstar‖ / 40 := by
      intro v hv h4 h5
      show ‖bendP (State.ofVec (ptE (UEq W K sL v s θ, (zTp W sL v s θ).2))) -
        bendP (W.q θ W.τE)‖ ≤ ‖bendP (W.q θ W.τE)‖ / 40
      rw [bendP_ptE]
      exact (Hz θ hθ s hs v hv h4 h5).trans (by linarith)
    have htr : ∀ v ∈ S.D, |v 4| ≤ μT →
        |S.δ v - S.c * v 4| ≤ |S.c| / 4 * |v 4| + S.Cβ * Real.exp (-S.β * v 5) := by
      intro v hv h4
      have h := HtrT θ hθ s hs v hv h4
      have h' : W.cφ / 4 * |v 4| ≤ |cpar W θ| / 4 * |v 4| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      show |W.φ θ ((zTp W sL v s θ).1 - ΨE (zTp W sL v s θ).2) - cpar W θ * v 4| ≤
        |cpar W θ| / 4 * |v 4| + Cβ * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)
      linarith
    have hx := Real.exp_pos
    have hc0 : W.cφ * μ₀ / 4 ≤ |S.c| * μ₀ / 4 := by
      have : W.cφ ≤ |S.c| := hcθ
      have := mul_le_mul_of_nonneg_right this hμ₀pos.le
      linarith
    have hfaces := S.faces (t := t) (ξ₀ := ξ₀) (μ₀ := μ₀) (ξ₁ := ξ₁) (μ₁' := μ₁') (μ₁ := μz)
      (σ₁ := σ₁) (μT := μT) (mΛ := mΛ) hrot hz0 htr hξ₀pos hξ₀max hξ₀1 hξ₀b hmΛpos hmΛ1 hmΛ2
      hμ₀pos hμ₀max hμ₀1' hμ₀1 hμ₀T
      (by show T₀ ≤ t - Real.pi / (2 * RestMargins.omega); exact c1)
      (by show S₀ ≤ (vE * t - (H + vE * (Real.pi / (2 * RestMargins.omega)) + 1)) / √6
          exact c2a)
      (by show σ₁ ≤ (vE * t - (H + vE * (Real.pi / (2 * RestMargins.omega)) + 1)) / √6
          exact c2b)
      (by show 2 * S.r * Real.exp (-(vE / 4 * t + -(vE / 4 * (Real.pi /
            (2 * RestMargins.omega))))) < K.xmax
          rw [hrS]
          exact lt_of_bound (by linarith) (hx _).le c3 le_rfl)
      c4
      (by show K.LΛ * (2 * S.r) * Real.exp (-(vE / 4 * t + -(vE / 4 * (Real.pi /
            (2 * RestMargins.omega))))) < mΛ / 3
          rw [hrS]
          exact lt_of_bound (mul_le_mul_of_nonneg_left (by linarith) K.LΛ_nonneg) (hx _).le
            c5 le_rfl)
      c6
      (by show 2 * ρE * Real.exp (-((vE / 4 - 2 * ℓE) * t + -((vE / 4 - 2 * ℓE) * (Real.pi /
            (2 * RestMargins.omega))))) < mΛ / 3
          exact c7)
      (by show K.Cb * Real.exp (-(((vE / 4 + vE / 2) / 2 - vE / 4) * t + -(vE / 4 * (Real.pi /
            (2 * RestMargins.omega))))) < ‖bendP (W.q θ W.τE)‖ / 40
          exact lt_of_bound le_rfl (hx _).le c8 (by linarith))
      (by show K.Cb * (4 * S.r ^ 2) * Real.exp (-(vE / 4 * t + -(vE / 4 * (Real.pi /
            (2 * RestMargins.omega))))) < ‖bendP (W.q θ W.τE)‖ / 40
          rw [hrS]
          exact lt_of_bound (mul_le_mul_of_nonneg_left (by nlinarith) hCb) (hx _).le c9
            (by linarith))
      (by show ‖bendP (W.q θ W.τE)‖ * Real.exp (Kb * ρE) *
            Real.exp (-((vE / 2 - (vE / 4 + vE / 2) / 2) * t + -(vE / 2 * (Real.pi /
            (2 * RestMargins.omega))))) < K.g₀ / 3
          exact lt_of_bound (mul_le_mul_of_nonneg_right hzm (hx _).le) (hx _).le c10 le_rfl)
      (by show Cβ * Real.exp (-((LagrangeFrame.bL - 2 * ℓL) * vE / √6 * t +
            -((LagrangeFrame.bL - 2 * ℓL) *
              (H + vE * (Real.pi / (2 * RestMargins.omega)) + 1) / √6))) < |S.c| * μ₀ / 4
          exact lt_of_bound le_rfl (hx _).le c11 hc0)
      (by show 2 * ρE * Real.exp (-((vE - 2 * ℓE) * t + -((vE - 2 * ℓE) * (Real.pi /
            (2 * RestMargins.omega))))) < |S.c| * μ₀ / 4
          exact lt_of_bound le_rfl (hx _).le c12 hc0)
      (by show K.Cℓ * (4 * S.r ^ 2) * Real.exp (-((2 * (vE / 4) - (vE / 4 + vE / 2) / 2) * t +
            -(2 * (vE / 4) * (Real.pi / (2 * RestMargins.omega))))) < K.g₀ / 3
          rw [hrS]
          exact lt_of_bound (mul_le_mul_of_nonneg_left (by nlinarith) K.Cℓ_nonneg) (hx _).le
            c13 le_rfl)
      c14
    exact hfaces X hX
  -- controls and residuals
  refine ⟨fun X _ θ => ctrl ξ₀ μ₀ Wc r (fun θ => tn θ n) X θ,
    fun X s θ => resid W K sL (ctrl ξ₀ μ₀ Wc r (fun θ => tn θ n) X θ) s θ, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_ctrl (P := P) hrc (htc n)
  · have hcube : ∀ X ∈ Icc (-1 : MatchingScheme.V) 1, X ∈ Brouwer.cube 6 := fun X hX =>
      Brouwer.mem_cube.mpr fun i => ⟨by simpa using hX.1 i, by simpa using hX.2 i⟩
    refine continuousOn_F W K sL hrc (htc n)
      (T := {p | p.2.1 ∈ Sb ∧ p.2.2 ∈ Icc θ₀ θ₁ ∧
        p.1 ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀})
      (HR _ (fun p hp => ⟨mem_univ _, hp.1, hp.2.1⟩) fun p hp => ?_) fun z hz => ?_
    · obtain ⟨hs, hθ, hv⟩ := hp
      obtain ⟨d1, d2, -, d4, -, -, d7, d8, -, -, -, d12⟩ := Hd p.2.2 hθ p.2.1 hs p.1 hv
      have hreg := (d12 W.τE ⟨W.hτ, le_rfl⟩).2.1
      have hpt : ptE (zTp W sL p.1 p.2.1 p.2.2) =
          transitSol W.τL W.τE (zLp W sL p.1 p.2.1 p.2.2) W.τE := ptE_cE _
      rw [← hpt] at hreg
      exact ⟨hv.1, hv.2.1, hv.2.2.1, hT₀.trans hv.2.2.2.1, hS₀.trans hv.2.2.2.2.2, d1, d4, d2,
        hreg, d7, d8⟩
    · obtain ⟨hX, hs, hθ⟩ := hz
      exact ⟨hs, hθ, (hface z.2.1 hs z.2.2 hθ z.1 (hcube z.1 hX)).1.1⟩
  · intro X hX s hs θ hθ i
    have hc : X ∈ Brouwer.cube 6 :=
      Brouwer.mem_cube.mpr fun i => ⟨by simpa using hX.1 i, by simpa using hX.2 i⟩
    have h := hface s hs θ hθ X hc
    exact ⟨h.2.1 i, h.2.2.1 i⟩
  · intro X hX s hs θ hθ h0
    have hc : X ∈ Brouwer.cube 6 :=
      Brouwer.mem_cube.mpr fun i => ⟨by simpa using hX.1 i, by simpa using hX.2 i⟩
    obtain ⟨⟨hvD, b0, bx1, bx2, by2, bτ, bμ, bσ⟩, -, -, hz⟩ := hface s hs θ hθ X hc
    obtain ⟨h1, h2, h3, h4, h5⟩ := hz h0
    set v : MatchingScheme.V := ctrl ξ₀ μ₀ Wc r (fun θ => tn θ n) X θ with hvd
    have hv : v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀ := hvD
    show SchemeZero K (W.q θ) W.τL W.τE (W.e θ) (sL s) μmax T₀ S₀ (r θ) Wc Cq (tn θ n) ξ₁ μ₁' v
    have b0' : |v 0| ≤ ξ₁ := b0
    have bx1' : r θ / 4 * Real.exp (-(vE / 4) * v 3) ≤ v 1 := bx1
    have bx2' : v 1 ≤ 2 * r θ * Real.exp (-(vE / 4) * v 3) := bx2
    have by2' : |v 2| ≤ Real.exp (-((vE / 4 + vE / 2) / 2) * tn θ n) := by2
    have bτ' : |v 3 - tn θ n| ≤ Real.pi / (2 * RestMargins.omega) := bτ
    have bμ' : |v 4| ≤ μ₁' := bμ
    have bσ' : |v 5 - vE * tn θ n / √6| ≤ Wc / √6 := bσ
    obtain ⟨dκ, dadm, dzC, -, -, -, -, -, -, dinj, dst, dtr⟩ := Hd θ hθ s hs v hv
    have hu1 : ‖u1v K.chart v‖ + ℓE * ρE / vE ≤ ρE := K.adm (v 0) (v 1) (v 2) hv.1 hv.2.1 hv.2.2.1
    -- E6 and E5 (of `MatchingScheme.lean`) give one entrance point
    have h5' : W.φ θ (UEq W K sL v s θ - ΨE (zTp W sL v s θ).2) =
        W.φ θ ((zTp W sL v s θ).1 - ΨE (zTp W sL v s θ).2) := h5
    rw [map_sub, map_sub] at h5'
    have hUE : UEq W K sL v s θ = (zTp W sL v s θ).1 := dinj (by linarith only [h5']) h4
    -- E1 to E4 give the chart point as the exit point
    have hpt : ptE (u1v K.chart v, (cE (K.chart (v 0) (v 1) (v 2))).2) =
        K.chart (v 0) (v 1) (v 2) := by
      show ptE ((cE (K.chart (v 0) (v 1) (v 2))).1, (cE (K.chart (v 0) (v 1) (v 2))).2) = _
      rw [Prod.mk.eta]; exact ptE_cE _
    have hb : bendP (State.ofVec (ptE (u1v K.chart v, SEq W K sL v s θ))) =
        bendP (State.ofVec (ptE (u1v K.chart v, (cE (K.chart (v 0) (v 1) (v 2))).2))) := by
      rw [hpt]; exact h2.symm
    have h1' : ((cE (K.chart (v 0) (v 1) (v 2))).2 - ΦE (u1v K.chart v)) 3 =
        (SEq W K sL v s θ - ΦE (u1v K.chart v)) 3 := h1
    rw [PiLp.sub_apply, PiLp.sub_apply] at h1'
    have hl : ellE (u1v K.chart v, SEq W K sL v s θ) =
        ellE (u1v K.chart v, (cE (K.chart (v 0) (v 1) (v 2))).2) := by
      show _ = (State.ofVec (ptE (u1v K.chart v, (cE (K.chart (v 0) (v 1) (v 2))).2))).ell
      rw [hpt]; exact h3.symm
    have hSE := stable_eq_of_data hb (by linarith only [h1']) hl
    exact ⟨hv, b0', bx1', bx2', by2', bτ', bμ', bσ', dκ, dadm, hu1, dzC, hUE,
      by show ptE (u1v K.chart v, SEq W K sL v s θ) = _; rw [hSE]; exact hpt, dst, dtr⟩

end

end CollinearScattering.ParamScheme
