import CollinearScattering.ParamSchemeSpec
import CollinearScattering.UniformCompact

/-!
# The parametric matching residuals and their joint continuity

Part of the proof of `ParamSchemeSpec.ParamSchemeStatement'`. For a window family `W`, an
incoming chart `K` and a family `sL` of entrance stable coordinates over `Sb`:

* `transit_uniform`: one radius `δ > 0` and one Lipschitz constant `C` for the transit map
  around `baseL (W.q θ) W.τL`, for all `θ` of the window (compactness, `uniform_of_local`, from
  `TransitDefect.transit_lipschitz` at each `θ`; the transit map does not depend on `θ`);
* `resid W K sL v s θ`: the six residuals of `MatchingScheme.Scheme.exists_solution`
  (`G v` there), with the real maps of `AccumulationFinal.exists_scheme_solution_unif`, for the
  orbit `W.q θ`, the direction `W.e θ`, the functional `W.φ θ` and the entrance data `sL s`;
* `ctrl`: the normalized controls of `exists_solution` (`vX` there), with the winding time
  `t θ` and the amplitude `r θ` as functions of `θ`;
* `continuousOn_resid`: `resid` is jointly continuous in `(v, s, θ)` on every set where the
  admissibility facts of `scheme_data` hold and the transit data lie within the uniform radius;
* `continuousOn_F`: `F X s θ = resid (ctrl X θ) s θ` is jointly continuous on
  `[-1, 1]^6 × Sb × [θ₀, θ₁]` as soon as `ctrl` maps it into such a set.
-/

open Set Filter Topology Metric

namespace CollinearScattering.ParamScheme

open CollinearScattering CollinearScattering.Reduced CollinearScattering.ConnectingData
open CollinearScattering.PassageBVP CollinearScattering.Reduced.EulerBendingNative
open CollinearScattering.PassageData CollinearScattering.TransitDefect
open CollinearScattering.EnergyCoordinate CollinearScattering.ReducedShadow
open CollinearScattering.ChainFamily CollinearScattering.UniformCompact

noncomputable section

/-! ## Linear maps depending continuously on a parameter -/

/-- A family of linear maps on a finite dimensional space, continuous in the parameter at every
fixed vector, applied to a continuous family of vectors. -/
lemma continuousOn_linear_apply {α E F : Type*} [TopologicalSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F]
    {S : Set α} (f : α → E →ₗ[ℝ] F) (hf : ∀ κ, ContinuousOn (fun a => f a κ) S)
    {e : α → E} (he : ContinuousOn e S) : ContinuousOn (fun a => f a (e a)) S := by
  obtain ⟨n, b⟩ : Σ n, Module.Basis (Fin n) ℝ E := ⟨_, Module.finBasis ℝ E⟩
  have hrep : (fun a => f a (e a)) = fun a => ∑ i, (b.coord i (e a)) • f a (b i) := by
    funext a
    conv_lhs => rw [← b.sum_repr (e a)]
    rw [map_sum]
    simp [map_smul]
  rw [hrep]
  refine continuousOn_finsetSum _ fun i _ => ?_
  have hc : Continuous fun x : E => b.coord i x := (b.coord i).continuous_of_finiteDimensional
  exact (hc.comp_continuousOn he).smul (hf (b i))

variable {θ₀ θ₁ ℓL LL ρL ℓE LE ρE : ℝ} {ΦL : LagrangeFrame.E3 → LagrangeFrame.E3}
  {ΨE : EulerFrame.E4 → EulerFrame.E2}

/-! ## Continuity of the base data in `θ` -/

lemma continuousOn_orbit_at
    (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE)
      (ρE := ρE) ΨE) (t : ℝ) :
    ContinuousOn (fun θ => (W.q θ t).toVec) (Icc θ₀ θ₁) :=
  W.cont.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hθ => ⟨hθ, mem_univ _⟩)

lemma continuousOn_baseL
    (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE)
      (ρE := ρE) ΨE) :
    ContinuousOn (fun θ => baseL (W.q θ) W.τL) (Icc θ₀ θ₁) :=
  LagrangeFrame.frame.continuous.comp_continuousOn
    ((continuousOn_orbit_at W W.τL).sub continuousOn_const)

/-- The amplitude `r θ = |z*(θ)| / |Z₀|` is continuous. -/
lemma continuousOn_norm_bend
    (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE)
      (ρE := ρE) ΨE) :
    ContinuousOn (fun θ => ‖bendP (W.q θ W.τE)‖) (Icc θ₀ θ₁) := by
  have h : (fun θ => ‖bendP (W.q θ W.τE)‖) =
      fun θ => ‖bendP (State.ofVec (W.q θ W.τE).toVec)‖ := by
    funext θ; rw [State.ofVec_toVec]
  rw [h]
  exact continuous_norm.comp_continuousOn
    (continuous_bendP_ofVec.comp_continuousOn (continuousOn_orbit_at W W.τE))

/-! ## The transit with uniform constants -/

/-- **The transit map with one radius and one Lipschitz constant over the window.** -/
theorem transit_uniform
    (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE)
      (ρE := ρE) ΨE) :
    ∃ δ > 0, ∃ C : ℝ, ∀ θ ∈ Icc θ₀ θ₁, 0 ≤ C ∧
      ∀ z z' : LagrangeFrame.E3 × LagrangeFrame.E3,
        ‖z - baseL (W.q θ) W.τL‖ ≤ δ → ‖z' - baseL (W.q θ) W.τL‖ ≤ δ →
        IsTransitSol W.τL W.τE z (transitSol W.τL W.τE z) ∧
        (∀ t ∈ Icc W.τL W.τE,
          ‖transitSol W.τL W.τE z' t - transitSol W.τL W.τE z t‖ ≤ C * ‖z' - z‖) ∧
        ‖transitMap W.τL W.τE z' - transitMap W.τL W.τE z‖ ≤ C * ‖z' - z‖ := by
  refine uniform_of_local isCompact_Icc
    (fun δ C θ => 0 ≤ C ∧ ∀ z z' : LagrangeFrame.E3 × LagrangeFrame.E3,
        ‖z - baseL (W.q θ) W.τL‖ ≤ δ → ‖z' - baseL (W.q θ) W.τL‖ ≤ δ →
        IsTransitSol W.τL W.τE z (transitSol W.τL W.τE z) ∧
        (∀ t ∈ Icc W.τL W.τE,
          ‖transitSol W.τL W.τE z' t - transitSol W.τL W.τE z t‖ ≤ C * ‖z' - z‖) ∧
        ‖transitMap W.τL W.τE z' - transitMap W.τL W.τE z‖ ≤ C * ‖z' - z‖)
    ?_ ?_
  · intro δ δ' C C' θ _ hδ hC ⟨hC0, H⟩
    refine ⟨hC0.trans hC, fun z z' hz hz' => ?_⟩
    obtain ⟨h1, h2, h3⟩ := H z z' (hz.trans hδ) (hz'.trans hδ)
    exact ⟨h1, fun t ht => (h2 t ht).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _)),
      h3.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))⟩
  · intro θ hθ
    obtain ⟨δ₁, hδ₁, C, hC, H1, H2, -⟩ := transit_lipschitz (W.conn θ hθ).sol W.hτ
    refine ⟨δ₁ / 2, by positivity, C, ?_⟩
    have hev : ∀ᶠ θ' in 𝓝[Icc θ₀ θ₁] θ,
        dist (baseL (W.q θ') W.τL) (baseL (W.q θ) W.τL) < δ₁ / 2 :=
      Metric.tendsto_nhds.mp (continuousOn_baseL W θ hθ) (δ₁ / 2) (by positivity)
    filter_upwards [hev] with θ' h'
    rw [dist_eq_norm] at h'
    refine ⟨hC, fun z z' hz hz' => ?_⟩
    have tri : ∀ x : LagrangeFrame.E3 × LagrangeFrame.E3,
        ‖x - baseL (W.q θ') W.τL‖ ≤ δ₁ / 2 → ‖x - baseL (W.q θ) W.τL‖ ≤ δ₁ := by
      intro x hx
      have e : x - baseL (W.q θ) W.τL =
          (x - baseL (W.q θ') W.τL) + (baseL (W.q θ') W.τL - baseL (W.q θ) W.τL) := by abel
      rw [e]
      exact (norm_add_le _ _).trans (by linarith)
    have e1 := tri z hz
    have e2 := tri z' hz'
    exact ⟨(H1 z e1).1, (H2 z z' e1 e2).1, (H2 z z' e1 e2).2⟩

/-! ## The residuals -/

variable (W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL (ℓE := ℓE) (LE := LE)
    (ρE := ρE) ΨE)
  {ΦE : EulerFrame.E2 → EulerFrame.E4} (K : ChartData ℓE ρE ΦE) {P : Type*}
  (sL : P → LagrangeFrame.E3)

/-- The composite entrance data at `Eplus`. -/
abbrev zTp (v : MatchingScheme.V) (s : P) (θ : ℝ) : EulerFrame.E2 × EulerFrame.E4 :=
  zTv (W.q θ) W.τL W.τE ρL (W.e θ) (sL s) v

/-- The transit data at `Lminus`. -/
abbrev zLp (v : MatchingScheme.V) (s : P) (θ : ℝ) : LagrangeFrame.E3 × LagrangeFrame.E3 :=
  zLv (W.q θ) W.τL ρL (W.e θ) (sL s) v

/-- The entrance unstable value of the passage at `Eplus`. -/
abbrev UEq (v : MatchingScheme.V) (s : P) (θ : ℝ) : EulerFrame.E2 :=
  UEp ρE (v 3) (zTp W sL v s θ).2 (u1v K.chart v)

/-- The exit stable value of the passage at `Eplus`. -/
abbrev SEq (v : MatchingScheme.V) (s : P) (θ : ℝ) : EulerFrame.E4 :=
  SEp ρE (v 3) (zTp W sL v s θ).2 (u1v K.chart v)

/-- The transversality coefficient `c θ = φ θ (Λ θ (e θ))`. -/
abbrev cpar (θ : ℝ) : ℝ := W.φ θ (W.Λ θ (W.e θ))

/-- The normalized bending residual `e^{ν τ} (zB - zS) / Z₀`. -/
def Nres (v : MatchingScheme.V) (s : P) (θ : ℝ) : ℂ :=
  (Real.exp (vE / 4 * v 3) : ℂ) * (bendP (State.ofVec (K.chart (v 0) (v 1) (v 2))) -
    bendP (State.ofVec (ptE (u1v K.chart v, SEq W K sL v s θ)))) / K.Z₀

/-- **The six residuals** (`G v` of `MatchingScheme.Scheme.exists_solution` for the scheme of
`AccumulationFinal.exists_scheme_solution_unif` at the parameters `(s, θ)`). -/
def resid (v : MatchingScheme.V) (s : P) (θ : ℝ) : MatchingScheme.V :=
  ![lam3 ΦE (K.chart (v 0) (v 1) (v 2)) - (SEq W K sL v s θ - ΦE (u1v K.chart v)) 3,
    (Nres W K sL v s θ).re, -(Nres W K sL v s θ).im,
    (State.ofVec (K.chart (v 0) (v 1) (v 2))).ell - ellE (u1v K.chart v, SEq W K sL v s θ),
    (W.φ θ ((zTp W sL v s θ).1 - ΨE (zTp W sL v s θ).2) -
      W.φ θ (UEq W K sL v s θ - ΨE (zTp W sL v s θ).2)) / cpar W θ,
    Real.log (gam (UEq W K sL v s θ, (zTp W sL v s θ).2)) - Real.log (gam (zTp W sL v s θ))]

omit W K sL in
/-- **The normalized controls** (`vX` of `exists_solution`), with winding time `t θ` and
amplitude `r θ`. -/
def ctrl (ξ₀ μ₀ Wc : ℝ) (r t : ℝ → ℝ) (X : MatchingScheme.V) (θ : ℝ) : MatchingScheme.V :=
  ![ξ₀ * X 0,
    Real.exp (-(vE / 4) * (t θ + Real.arcsin (X 2 / 2) / RestMargins.omega)) *
      BeamMatchSystem.amplitude (r θ) (X 1),
    Real.exp (-((vE / 4 + vE / 2) / 2) * t θ) * X 3,
    t θ + Real.arcsin (X 2 / 2) / RestMargins.omega, μ₀ * X 4, (vE * t θ + Wc * X 5) / √6]

/-! ## Joint continuity -/

/-- **Joint continuity of the residuals** on every set of `(v, s, θ)` on which the admissibility
facts of `scheme_data` hold and the transit data lie within the uniform radius `δT`. -/
theorem continuousOn_resid {ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hB : Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE) [TopologicalSpace P] {Sb : Set P}
    (hsLc : ContinuousOn sL Sb) (hsL : ∀ s ∈ Sb, ‖sL s‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL) :
    ∃ δT > 0, ∀ T : Set (MatchingScheme.V × P × ℝ), T ⊆ univ ×ˢ Sb ×ˢ Icc θ₀ θ₁ →
      (∀ p ∈ T, |p.1 0| ≤ K.ξmax ∧ |p.1 1| ≤ K.xmax ∧ |p.1 2| ≤ K.ymax ∧ 0 ≤ p.1 3 ∧
        0 ≤ p.1 5 ∧
        ‖(baseL (W.q p.2.2) W.τL).1 + p.1 4 • W.e p.2.2‖ + ℓL * ρL / (√6 / 2) ≤ ρL ∧
        ‖zLp W sL p.1 p.2.1 p.2.2 - baseL (W.q p.2.2) W.τL‖ ≤ δT ∧
        ‖(zTp W sL p.1 p.2.1 p.2.2).2‖ + ℓE * ρE / (vE / 4) ≤ ρE ∧
        (State.ofVec (ptE (zTp W sL p.1 p.2.1 p.2.2))).Regular ∧
        0 < gam (UEq W K sL p.1 p.2.1 p.2.2, (zTp W sL p.1 p.2.1 p.2.2).2) ∧
        0 < gam (zTp W sL p.1 p.2.1 p.2.2)) →
      ContinuousOn (fun p : MatchingScheme.V × P × ℝ => resid W K sL p.1 p.2.1 p.2.2) T := by
  obtain ⟨δ, hδ, C, HT⟩ := transit_uniform W
  refine ⟨δ / 2, by positivity, fun T hT hP => ?_⟩
  have hBL := hB.hBL
  have hBE := hB.hBE
  have hθT : MapsTo (fun p : MatchingScheme.V × P × ℝ => p.2.2) T (Icc θ₀ θ₁) :=
    fun p hp => (hT hp).2.2
  have hθc : ContinuousOn (fun p : MatchingScheme.V × P × ℝ => p.2.2) T :=
    continuous_snd.snd.continuousOn
  have hvc : ∀ i : Fin 6, ContinuousOn (fun p : MatchingScheme.V × P × ℝ => p.1 i) T :=
    fun i => ((continuous_apply i).comp continuous_fst).continuousOn
  -- the data at `Lminus`
  have hbase : ContinuousOn (fun p : MatchingScheme.V × P × ℝ => baseL (W.q p.2.2) W.τL) T :=
    (continuousOn_baseL W).comp hθc hθT
  have he : ContinuousOn (fun p : MatchingScheme.V × P × ℝ => W.e p.2.2) T :=
    W.e_cont.comp hθc hθT
  have hκ : ContinuousOn (fun p : MatchingScheme.V × P × ℝ =>
      (baseL (W.q p.2.2) W.τL).1 + p.1 4 • W.e p.2.2) T :=
    (continuous_fst.comp_continuousOn hbase).add ((hvc 4).smul he)
  have hsl : ContinuousOn (fun p : MatchingScheme.V × P × ℝ => sL p.2.1) T :=
    hsLc.comp continuous_snd.fst.continuousOn (fun p hp => (hT hp).2.1)
  have hSL : ContinuousOn (fun p : MatchingScheme.V × P × ℝ => SL ρL (p.1 5) (sL p.2.1)
      ((baseL (W.q p.2.2) W.τL).1 + p.1 4 • W.e p.2.2)) T :=
    continuousOn_passS_comp hBL (hvc 5) hsl hκ (fun p hp =>
      ⟨(hP p hp).2.2.2.2.1, hsL _ (hT hp).2.1, (hP p hp).2.2.2.2.2.1⟩)
  have hzL : ContinuousOn (fun p : MatchingScheme.V × P × ℝ => zLp W sL p.1 p.2.1 p.2.2) T :=
    hκ.prodMk hSL
  -- the transit
  have hzT : ContinuousOn (fun p : MatchingScheme.V × P × ℝ => zTp W sL p.1 p.2.1 p.2.2) T := by
    intro p₀ hp₀
    have hθ₀ := hθT hp₀
    obtain ⟨hC, H⟩ := HT p₀.2.2 hθ₀
    show Tendsto (fun p : MatchingScheme.V × P × ℝ =>
      transitMap W.τL W.τE (zLp W sL p.1 p.2.1 p.2.2)) (𝓝[T] p₀)
      (𝓝 (transitMap W.τL W.τE (zLp W sL p₀.1 p₀.2.1 p₀.2.2)))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzLt := tendsto_iff_norm_sub_tendsto_zero.mp (hzL p₀ hp₀)
    have hbev : ∀ᶠ p in 𝓝[T] p₀,
        dist (baseL (W.q p.2.2) W.τL) (baseL (W.q p₀.2.2) W.τL) < δ / 2 :=
      Metric.tendsto_nhds.mp (hbase p₀ hp₀) (δ / 2) (by positivity)
    have h0 : ‖zLp W sL p₀.1 p₀.2.1 p₀.2.2 - baseL (W.q p₀.2.2) W.τL‖ ≤ δ := by
      linarith [(hP p₀ hp₀).2.2.2.2.2.2.1]
    have hlim : Tendsto (fun p : MatchingScheme.V × P × ℝ =>
        C * ‖zLp W sL p.1 p.2.1 p.2.2 - zLp W sL p₀.1 p₀.2.1 p₀.2.2‖) (𝓝[T] p₀) (𝓝 0) := by
      simpa using hzLt.const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [hbev, self_mem_nhdsWithin] with p hp hpT
    rw [dist_eq_norm] at hp
    have h1 : ‖zLp W sL p.1 p.2.1 p.2.2 - baseL (W.q p₀.2.2) W.τL‖ ≤ δ := by
      have e : zLp W sL p.1 p.2.1 p.2.2 - baseL (W.q p₀.2.2) W.τL =
          (zLp W sL p.1 p.2.1 p.2.2 - baseL (W.q p.2.2) W.τL) +
            (baseL (W.q p.2.2) W.τL - baseL (W.q p₀.2.2) W.τL) := by abel
      rw [e]
      exact (norm_add_le _ _).trans (by linarith [(hP p hpT).2.2.2.2.2.2.1])
    exact (H _ _ h0 h1).2.2
  have hzT1 : ContinuousOn (fun p : MatchingScheme.V × P × ℝ =>
      (zTp W sL p.1 p.2.1 p.2.2).1) T := continuous_fst.comp_continuousOn hzT
  have hzT2 : ContinuousOn (fun p : MatchingScheme.V × P × ℝ =>
      (zTp W sL p.1 p.2.1 p.2.2).2) T := continuous_snd.comp_continuousOn hzT
  -- the chart
  have hchart : ContinuousOn (fun p : MatchingScheme.V × P × ℝ =>
      K.chart (p.1 0) (p.1 1) (p.1 2)) T := by
    have hm : Continuous fun p : MatchingScheme.V × P × ℝ => (p.1 0, p.1 1, p.1 2) :=
      ((continuous_apply 0).comp continuous_fst).prodMk
        (((continuous_apply 1).comp continuous_fst).prodMk
          ((continuous_apply 2).comp continuous_fst))
    exact ContinuousOn.comp (g := fun x : ℝ × ℝ × ℝ => K.chart x.1 x.2.1 x.2.2)
      (f := fun p : MatchingScheme.V × P × ℝ => (p.1 0, p.1 1, p.1 2)) K.cont hm.continuousOn
      (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1, (hP p hp).2.2.1⟩)
  have hcE : Continuous cE :=
    EulerFrame.frame.continuous.comp (continuous_id.sub continuous_const)
  have hu1 : ContinuousOn (fun p : MatchingScheme.V × P × ℝ => u1v K.chart p.1) T :=
    continuous_fst.comp_continuousOn (hcE.comp_continuousOn hchart)
  have hu1a : ∀ p ∈ T, ‖u1v K.chart p.1‖ + ℓE * ρE / vE ≤ ρE := fun p hp =>
    K.adm _ _ _ (hP p hp).1 (hP p hp).2.1 (hP p hp).2.2.1
  have hadm3 : ∀ p ∈ T, 0 ≤ p.1 3 ∧ ‖(zTp W sL p.1 p.2.1 p.2.2).2‖ + ℓE * ρE / (vE / 4) ≤ ρE ∧
      ‖u1v K.chart p.1‖ + ℓE * ρE / vE ≤ ρE := fun p hp =>
    ⟨(hP p hp).2.2.2.1, (hP p hp).2.2.2.2.2.2.2.1, hu1a p hp⟩
  have hSE : ContinuousOn (fun p : MatchingScheme.V × P × ℝ => SEq W K sL p.1 p.2.1 p.2.2) T :=
    continuousOn_passS_comp hBE (hvc 3) hzT2 hu1 hadm3
  have hUE : ContinuousOn (fun p : MatchingScheme.V × P × ℝ => UEq W K sL p.1 p.2.1 p.2.2) T :=
    continuousOn_passU_comp hBE (hvc 3) hzT2 hu1 hadm3
  have hΦc : ContinuousOn ΦE {x | ‖x‖ + ℓE * ρE / vE ≤ ρE} :=
    continuousOn_of_lip hBE.hL.le fun x hx y hy => hBE.Φlip x y hx hy
  have hΨc : ContinuousOn ΨE {y | ‖y‖ + ℓE * ρE / (vE / 4) ≤ ρE} :=
    continuousOn_of_lip hBE.hL.le fun x hx y hy => hBE.Ψlip x y hx hy
  have hΦu : ContinuousOn (fun p : MatchingScheme.V × P × ℝ => ΦE (u1v K.chart p.1)) T :=
    hΦc.comp hu1 hu1a
  have hΨs : ContinuousOn (fun p : MatchingScheme.V × P × ℝ =>
      ΨE (zTp W sL p.1 p.2.1 p.2.2).2) T :=
    hΨc.comp hzT2 (fun p hp => (hadm3 p hp).2.1)
  -- the functional and the coefficient
  have hφ : ∀ g : MatchingScheme.V × P × ℝ → EulerFrame.E2, ContinuousOn g T →
      ContinuousOn (fun p => W.φ p.2.2 (g p)) T := fun g hg =>
    continuousOn_linear_apply (fun p => (W.φ p.2.2 : EulerFrame.E2 →ₗ[ℝ] ℝ))
      (fun κ => ContinuousOn.comp (f := fun p : MatchingScheme.V × P × ℝ => p.2.2) (W.φ_cont κ) hθc hθT) hg
  have hWv : ContinuousOn (fun p : MatchingScheme.V × P × ℝ => W.Wv p.2.2 (W.e p.2.2) W.τE) T :=
    continuousOn_linear_apply
      (fun p : MatchingScheme.V × P × ℝ =>
        (LinearMap.proj (R := ℝ) (φ := fun _ : ℝ => Fin 6 → ℝ) W.τE).comp (W.Wv p.2.2))
      (fun κ => ContinuousOn.comp (f := fun p : MatchingScheme.V × P × ℝ => p.2.2) (W.Wv_cont κ W.τE) hθc hθT) he
  have hfr : ContinuousOn (fun p : MatchingScheme.V × P × ℝ =>
      EulerFrame.frame (W.Wv p.2.2 (W.e p.2.2) W.τE)) T :=
    EulerFrame.frame.continuous.comp_continuousOn hWv
  have hB0 : ContinuousOn (fun p : MatchingScheme.V × P × ℝ =>
      W.B₀ p.2.2 (EulerFrame.frame (W.Wv p.2.2 (W.e p.2.2) W.τE)).2) T :=
    continuousOn_linear_apply (fun p => (W.B₀ p.2.2 : EulerFrame.E4 →ₗ[ℝ] EulerFrame.E2))
      (fun κ => ContinuousOn.comp (f := fun p : MatchingScheme.V × P × ℝ => p.2.2) (W.B₀_cont κ) hθc hθT) (continuous_snd.comp_continuousOn hfr)
  have hc : ContinuousOn (fun p : MatchingScheme.V × P × ℝ => cpar W p.2.2) T := by
    refine (hφ _ ((continuous_fst.comp_continuousOn hfr).sub hB0)).congr fun p hp => ?_
    show W.φ p.2.2 (W.Λ p.2.2 (W.e p.2.2)) = _
    rw [W.hΛ p.2.2 (hθT hp)]
    rfl
  have hc0 : ∀ p ∈ T, cpar W p.2.2 ≠ 0 := fun p hp h => by
    have h1 := W.rank_lower p.2.2 (hθT hp)
    have h2 := W.cφ_pos
    rw [show cpar W p.2.2 = W.φ p.2.2 (W.Λ p.2.2 (W.e p.2.2)) from rfl] at h
    rw [h, abs_zero] at h1
    linarith
  -- the six components
  have c_Λ : ContinuousOn (fun p : MatchingScheme.V × P × ℝ =>
      lam3 ΦE (K.chart (p.1 0) (p.1 1) (p.1 2))) T :=
    continuous_proj3.comp_continuousOn ((continuous_snd.comp_continuousOn
      (hcE.comp_continuousOn hchart)).sub hΦu)
  have c_eK : ContinuousOn (fun p : MatchingScheme.V × P × ℝ =>
      (SEq W K sL p.1 p.2.1 p.2.2 - ΦE (u1v K.chart p.1)) 3) T :=
    continuous_proj3.comp_continuousOn (hSE.sub hΦu)
  have c_N : ContinuousOn (fun p : MatchingScheme.V × P × ℝ => Nres W K sL p.1 p.2.1 p.2.2) T :=
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_apply 3).comp continuous_fst)))).continuousOn.mul
      ((continuous_bendP_ofVec.comp_continuousOn hchart).sub
        ((continuous_bendP_ofVec.comp continuous_ptE).comp_continuousOn
          (hu1.prodMk hSE)))).div_const K.Z₀
  have c_ℓ : ContinuousOn (fun p : MatchingScheme.V × P × ℝ =>
      (State.ofVec (K.chart (p.1 0) (p.1 1) (p.1 2))).ell -
        ellE (u1v K.chart p.1, SEq W K sL p.1 p.2.1 p.2.2)) T :=
    (contDiff_ell.continuous.comp_continuousOn hchart).sub
      (continuous_ell_ptE.comp_continuousOn (hu1.prodMk hSE))
  have c_δ : ContinuousOn (fun p : MatchingScheme.V × P × ℝ =>
      (W.φ p.2.2 ((zTp W sL p.1 p.2.1 p.2.2).1 - ΨE (zTp W sL p.1 p.2.1 p.2.2).2) -
        W.φ p.2.2 (UEq W K sL p.1 p.2.1 p.2.2 - ΨE (zTp W sL p.1 p.2.1 p.2.2).2)) /
        cpar W p.2.2) T :=
    ((hφ _ (hzT1.sub hΨs)).sub (hφ _ (hUE.sub hΨs))).div hc hc0
  have c_enE : ContinuousOn (fun p : MatchingScheme.V × P × ℝ =>
      gam (UEq W K sL p.1 p.2.1 p.2.2, (zTp W sL p.1 p.2.1 p.2.2).2)) T := by
    intro p hp
    obtain ⟨hv3, hadm, hu⟩ := hadm3 p hp
    obtain ⟨y, -, hym, hy0, -, -⟩ := (euler_passage hBE hB.regE).choose_spec.2 hv3 hadm hu
    have hmem := (hym 0 ⟨le_rfl, hv3⟩).1
    rw [hy0, frame_ptE] at hmem
    exact ContinuousAt.comp_continuousWithinAt (g := gam)
      ((contDiffAt_gam (hB.regE _ hmem)).continuousAt) ((hUE p hp).prodMk (hzT2 p hp))
  have c_enL : ContinuousOn (fun p : MatchingScheme.V × P × ℝ =>
      gam (zTp W sL p.1 p.2.1 p.2.2)) T := by
    intro p hp
    exact ContinuousAt.comp_continuousWithinAt (g := gam)
      ((contDiffAt_gam (hP p hp).2.2.2.2.2.2.2.2.1).continuousAt) (hzT p hp)
  have c_log : ContinuousOn (fun p : MatchingScheme.V × P × ℝ =>
      Real.log (gam (UEq W K sL p.1 p.2.1 p.2.2, (zTp W sL p.1 p.2.1 p.2.2).2)) -
        Real.log (gam (zTp W sL p.1 p.2.1 p.2.2))) T :=
    (c_enE.log fun p hp => (hP p hp).2.2.2.2.2.2.2.2.2.1.ne').sub
      (c_enL.log fun p hp => (hP p hp).2.2.2.2.2.2.2.2.2.2.ne')
  exact (c_Λ.sub c_eK).matrixVecCons
    ((Complex.continuous_re.comp_continuousOn c_N).matrixVecCons
    ((Complex.continuous_im.comp_continuousOn c_N).neg.matrixVecCons
    (c_ℓ.matrixVecCons (c_δ.matrixVecCons (c_log.matrixVecCons continuousOn_const)))))

/-- The normalized controls are jointly continuous. -/
theorem continuousOn_ctrl [TopologicalSpace P] {Sb : Set P} {ξ₀ μ₀ Wc : ℝ} {r t : ℝ → ℝ}
    (hr : ContinuousOn r (Icc θ₀ θ₁)) (ht : ContinuousOn t (Icc θ₀ θ₁)) :
    ContinuousOn (fun z : MatchingScheme.V × P × ℝ => ctrl ξ₀ μ₀ Wc r t z.1 z.2.2)
      (Icc (-1) 1 ×ˢ Sb ×ˢ Icc θ₀ θ₁) := by
  have hθT : MapsTo (fun z : MatchingScheme.V × P × ℝ => z.2.2) (Icc (-1) 1 ×ˢ Sb ×ˢ Icc θ₀ θ₁)
      (Icc θ₀ θ₁) := fun z hz => hz.2.2
  have hθc : ContinuousOn (fun z : MatchingScheme.V × P × ℝ => z.2.2)
      (Icc (-1) 1 ×ˢ Sb ×ˢ Icc θ₀ θ₁) := continuous_snd.snd.continuousOn
  have htc := ht.comp hθc hθT
  have hrc := hr.comp hθc hθT
  have hX : ∀ i : Fin 6, Continuous fun z : MatchingScheme.V × P × ℝ => z.1 i :=
    fun i => (continuous_apply i).comp continuous_fst
  have has : Continuous fun z : MatchingScheme.V × P × ℝ =>
      Real.arcsin (z.1 2 / 2) / RestMargins.omega :=
    (Real.continuous_arcsin.comp ((hX 2).div_const 2)).div_const _
  have hτ : ContinuousOn (fun z : MatchingScheme.V × P × ℝ =>
      t z.2.2 + Real.arcsin (z.1 2 / 2) / RestMargins.omega) (Icc (-1) 1 ×ˢ Sb ×ˢ Icc θ₀ θ₁) :=
    htc.add has.continuousOn
  have hamp : ContinuousOn (fun z : MatchingScheme.V × P × ℝ =>
      BeamMatchSystem.amplitude (r z.2.2) (z.1 1)) (Icc (-1) 1 ×ˢ Sb ×ˢ Icc θ₀ θ₁) := by
    unfold BeamMatchSystem.amplitude
    exact hrc.mul ((((continuous_const.add (continuous_const.mul (hX 1))).div_const _)).continuousOn)
  exact ((continuous_const.mul (hX 0)).continuousOn).matrixVecCons
    (((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hτ)).mul hamp).matrixVecCons
    (((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul htc)).mul
      (hX 3).continuousOn).matrixVecCons
    (hτ.matrixVecCons (((continuous_const.mul (hX 4)).continuousOn).matrixVecCons
    ((((continuousOn_const.mul htc).add (continuous_const.mul (hX 5)).continuousOn).div_const
      _).matrixVecCons continuousOn_const)))))

/-- **Joint continuity of the parametric residual `F X s θ = resid (ctrl X θ) s θ`** on
`[-1, 1]^6 × Sb × [θ₀, θ₁]`, as soon as the controls map it into a set on which `resid` is
continuous. -/
theorem continuousOn_F [TopologicalSpace P] {Sb : Set P} {ξ₀ μ₀ Wc : ℝ} {r t : ℝ → ℝ}
    (hr : ContinuousOn r (Icc θ₀ θ₁)) (ht : ContinuousOn t (Icc θ₀ θ₁))
    {T : Set (MatchingScheme.V × P × ℝ)}
    (hres : ContinuousOn (fun p : MatchingScheme.V × P × ℝ => resid W K sL p.1 p.2.1 p.2.2) T)
    (hmaps : ∀ z ∈ Icc (-1 : MatchingScheme.V) 1 ×ˢ Sb ×ˢ Icc θ₀ θ₁,
      (ctrl ξ₀ μ₀ Wc r t z.1 z.2.2, z.2.1, z.2.2) ∈ T) :
    ContinuousOn (fun z : MatchingScheme.V × P × ℝ =>
      resid W K sL (ctrl ξ₀ μ₀ Wc r t z.1 z.2.2) z.2.1 z.2.2)
      (Icc (-1) 1 ×ˢ Sb ×ˢ Icc θ₀ θ₁) :=
  ContinuousOn.comp (g := fun p : MatchingScheme.V × P × ℝ => resid W K sL p.1 p.2.1 p.2.2)
    (f := fun z : MatchingScheme.V × P × ℝ => (ctrl ξ₀ μ₀ Wc r t z.1 z.2.2, z.2.1, z.2.2))
    hres ((continuousOn_ctrl hr ht).prodMk continuous_snd.continuousOn) hmaps

end

end CollinearScattering.ParamScheme
