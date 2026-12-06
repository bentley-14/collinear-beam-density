import CollinearScattering.MatchingScheme
import CollinearScattering.PassageData
import CollinearScattering.EnergyCoordinate
import CollinearScattering.SlowBending
import CollinearScattering.OrbitGluing

/-!
# The reduced shadowing orbit: instantiation of the matching scheme

The abstract six-equation matching theorem `MatchingScheme.Scheme.exists_solution` is
instantiated with the real maps: the passage at `Lminus`, the transit along the connecting orbit
`q`, the passage at `Eplus`, and an incoming three-parameter chart at the exit of the box at
`Eplus` (`ChartData`, given as hypotheses).

* `Boxes`: the two boxes with all smallness facts; `exists_boxes`: they exist for all small radii.
* `ChartData`: the incoming chart, abstractly.
* The scheme maps as functions of the six unknowns `v = (ξ, x, y, τ, μ, σ)`.
* `exists_reduced_shadow`: for every large winding index there is one solution of
  `y' = fieldVec y` on a compact time interval from the box at `Lminus` (with prescribed stable
  coordinates) to a point of the chart.
-/

namespace CollinearScattering.ReducedShadow

open Set Filter Topology Metric
open CollinearScattering.Reduced CollinearScattering.ConnectingData CollinearScattering.PassageBVP
open CollinearScattering.Reduced.EulerBendingNative
open CollinearScattering.PassageData CollinearScattering.TransitDefect
open CollinearScattering.EnergyCoordinate

noncomputable section

/-! ## Abbreviations -/

/-- The remainder of the unstable equation at `Eplus`. -/
abbrev NuE : EulerFrame.E2 × EulerFrame.E4 → EulerFrame.E2 := fun z =>
  adaptedU fieldVec Eplus.toVec EulerFrame.frame z - EulerFrame.A z.1

/-- The remainder of the stable equation at `Eplus`. -/
abbrev NsE : EulerFrame.E2 × EulerFrame.E4 → EulerFrame.E4 := fun z =>
  adaptedS fieldVec Eplus.toVec EulerFrame.frame z - EulerFrame.D z.2

/-- The remainder of the unstable equation at `Lminus`. -/
abbrev NuL : LagrangeFrame.E3 × LagrangeFrame.E3 → LagrangeFrame.E3 := fun z =>
  adaptedU fieldVec Lminus.toVec LagrangeFrame.frame z - LagrangeFrame.A z.1

/-- The remainder of the stable equation at `Lminus`. -/
abbrev NsL : LagrangeFrame.E3 × LagrangeFrame.E3 → LagrangeFrame.E3 := fun z =>
  adaptedS fieldVec Lminus.toVec LagrangeFrame.frame z - LagrangeFrame.D z.2

/-- Entrance unstable value of the passage at `Eplus`. -/
abbrev UEp (ρE τ : ℝ) (s₀ : EulerFrame.E4) (u₁ : EulerFrame.E2) : EulerFrame.E2 :=
  passU EulerFrame.A EulerFrame.D NuE NsE ρE τ s₀ u₁

/-- Exit stable value of the passage at `Eplus`. -/
abbrev SEp (ρE τ : ℝ) (s₀ : EulerFrame.E4) (u₁ : EulerFrame.E2) : EulerFrame.E4 :=
  passS EulerFrame.A EulerFrame.D NuE NsE ρE τ s₀ u₁

/-- Entrance unstable value of the passage at `Lminus`. -/
abbrev ULp (ρL σ : ℝ) (s₀ κ : LagrangeFrame.E3) : LagrangeFrame.E3 :=
  passU LagrangeFrame.A LagrangeFrame.D NuL NsL ρL σ s₀ κ

/-- The angular momentum of the point with adapted coordinates `z` at `Eplus`. -/
abbrev ellE (z : EulerFrame.E2 × EulerFrame.E4) : ℝ := (State.ofVec (ptE z)).ell

/-! ## The two boxes -/

/-- **The two boxes with all smallness facts.** The box at `Lminus` (radius `ρL`) and the box at
`Eplus` (radius `ρE`), without collisions of body 2, with the factor of the energy law and the
transverse derivative of `gam` at least `vE / 2` on the ball at `Eplus`, Lipschitz constants at
most `1`, and the conclusions of `bend_exit_E` (with `ε = 1/200`), `ell_exit_E` and `ell_lip_E`
for these boxes. -/
structure Boxes (ℓL LL ρL : ℝ) (ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3)
    (ℓE LE ρE : ℝ) (ΦE : EulerFrame.E2 → EulerFrame.E4) (ΨE : EulerFrame.E4 → EulerFrame.E2) :
    Prop where
  hBL : ConnectingData.Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A
    LagrangeFrame.D (√6 / 2) LagrangeFrame.bL ℓL LL ρL ΦL ΨL
  hBE : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
    vE (vE / 4) ℓE LE ρE ΦE ΨE
  regL : ∀ z ∈ closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL,
    (State.ofVec (Lminus.toVec + LagrangeFrame.frame.symm z)).Regular
  regE : ∀ z ∈ closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE,
    (State.ofVec (Eplus.toVec + EulerFrame.frame.symm z)).Regular
  cE : ∀ z ∈ closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE,
    vE / 2 ≤ cvec (Eplus.toVec + EulerFrame.frame.symm z)
  dE : ∀ z ∈ closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE,
    vE / 2 ≤ fderiv ℝ gam z (EuclideanSpace.single 0 1, 0)
  LL1 : LL ≤ 1
  LE1 : LE ≤ 1
  bend : ∀ {τ : ℝ} {s₀ : EulerFrame.E4} {u₁ : EulerFrame.E2}, 0 ≤ τ →
    ‖s₀‖ + ℓE * ρE / (vE / 4) ≤ ρE → ‖u₁‖ + ℓE * ρE / vE ≤ ρE →
    ‖bendP (State.ofVec (ptE (u₁, SEp ρE τ s₀ u₁)))
      - (Real.exp (-(vE / 4) * τ) : ℂ) * Complex.exp ((RestMargins.omega * τ : ℝ) * Complex.I)
        * bendP (State.ofVec (ptE (UEp ρE τ s₀ u₁, s₀)))‖
    ≤ (1 / 200) * Real.exp (-(vE / 4) * τ) *
      (‖bendP (State.ofVec (ptE (UEp ρE τ s₀ u₁, s₀)))‖ + |ellE (UEp ρE τ s₀ u₁, s₀)|)
  ell : ∃ K ≥ 0, ∀ {τ : ℝ} {s₀ : EulerFrame.E4} {u₁ : EulerFrame.E2}, 0 ≤ τ →
    ‖s₀‖ + ℓE * ρE / (vE / 4) ≤ ρE → ‖u₁‖ + ℓE * ρE / vE ≤ ρE →
    |ellE (u₁, SEp ρE τ s₀ u₁)| ≤
      |ellE (UEp ρE τ s₀ u₁, s₀)| * Real.exp (-(vE / 2) * τ) * Real.exp (K * ρE)
  ellLip : ∃ C ≥ 0, ∀ z z' : EulerFrame.E2 × EulerFrame.E4, ‖z‖ ≤ ρE → ‖z'‖ ≤ ρE →
    |ellE z - ellE z'| ≤ C * ‖z - z'‖

/-- **Boxes with all smallness facts exist for all small radii.** -/
theorem exists_boxes :
    ∃ ℓL LL ℓE LE : ℝ, ∃ ρ₁ > 0, ∀ ρL ρE : ℝ, 0 < ρL → ρL ≤ ρ₁ → 0 < ρE → ρE ≤ ρ₁ →
      ∃ (ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3) (ΦE : EulerFrame.E2 → EulerFrame.E4)
        (ΨE : EulerFrame.E4 → EulerFrame.E2), Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE := by
  obtain ⟨ℓL, LL, -, -, hLL, ρL₁, hρL₁, HL⟩ := setup_Lminus (L₀ := 1) one_pos
  obtain ⟨ℓE, LE, -, -, hLE, ρE₁, hρE₁, HE⟩ := setup_Eplus (L₀ := 1) one_pos
  obtain ⟨ρb, hρb, Hb⟩ := bend_exit_E (ε := 1 / 200) (by norm_num)
  obtain ⟨ρe, hρe, K, hK, He⟩ := ell_exit_E
  obtain ⟨ρl, hρl, C, hC, Hl⟩ := ell_lip_E
  obtain ⟨ρc, hρc, Hc⟩ := exists_radius_Eplus
  obtain ⟨ρd, hρd, Hd⟩ := exists_radius_transverse
  obtain ⟨ρ₁, hρ₁⟩ : ∃ ρ₁, ρ₁ = min (min (min ρL₁ ρE₁) (min ρb ρe)) (min ρl (min ρc ρd)) :=
    ⟨_, rfl⟩
  have hpos : 0 < ρ₁ := by
    rw [hρ₁]
    exact lt_min (lt_min (lt_min hρL₁ hρE₁) (lt_min hρb hρe)) (lt_min hρl (lt_min hρc hρd))
  refine ⟨ℓL, LL, ℓE, LE, ρ₁, hpos, fun ρL ρE h0L hL h0E hE => ?_⟩
  have h1 : ρ₁ ≤ ρL₁ := by rw [hρ₁]; exact (min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _))
  have h2 : ρ₁ ≤ ρE₁ := by rw [hρ₁]; exact (min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _))
  have h3 : ρ₁ ≤ ρb := by rw [hρ₁]; exact (min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _))
  have h4 : ρ₁ ≤ ρe := by rw [hρ₁]; exact (min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _))
  have h5 : ρ₁ ≤ ρl := by rw [hρ₁]; exact (min_le_right _ _).trans (min_le_left _ _)
  have h6 : ρ₁ ≤ ρc := by rw [hρ₁]; exact (min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _))
  have h7 : ρ₁ ≤ ρd := by rw [hρ₁]; exact (min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _))
  obtain ⟨hregL, ΦL, ΨL, hBL⟩ := HL ρL h0L (hL.trans h1)
  obtain ⟨hregE, ΦE, ΨE, hBE⟩ := HE ρE h0E (hE.trans h2)
  have hsub : ∀ ρ', ρE ≤ ρ' → ∀ z ∈ closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE,
      z ∈ closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ' := fun ρ' h z hz =>
    closedBall_subset_closedBall h hz
  refine ⟨ΦL, ΨL, ΦE, ΨE, hBL, hBE, hregL, hregE,
    fun z hz => Hc z (hsub ρc (hE.trans h6) z hz),
    fun z hz => Hd z (hsub ρd (hE.trans h7) z hz), hLL, hLE, ?_, ⟨K, hK, ?_⟩,
    ⟨C, hC, fun z z' hz hz' => (Hl z z' (hz.trans (hE.trans h5))
      (hz'.trans (hE.trans h5))).1⟩⟩
  · intro τ s₀ u₁ hτ hs hu
    exact Hb hBE (hE.trans h3) hτ hs hu
  · intro τ s₀ u₁ hτ hs hu
    exact He hBE (hE.trans h4) hτ hs hu

/-! ## The incoming chart -/

/-- The adapted coordinates at `Eplus` of a vector of `ℝ⁶`. -/
abbrev cE (w : Fin 6 → ℝ) : EulerFrame.E2 × EulerFrame.E4 := EulerFrame.frame (w - Eplus.toVec)

/-- The longitudinal coordinate of a point relative to the unstable graph `ΦE` at `Eplus`. -/
abbrev lam3 (ΦE : EulerFrame.E2 → EulerFrame.E4) (w : Fin 6 → ℝ) : ℝ :=
  ((cE w).2 - ΦE (cE w).1) 3

/-- The parameter box of the chart. -/
def pbox (ξmax xmax ymax : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | |p.1| ≤ ξmax ∧ |p.2.1| ≤ xmax ∧ |p.2.2| ≤ ymax}

/-- **The incoming chart at the exit of the box at `Eplus`, abstractly.** -/
structure ChartData (ℓE ρE : ℝ) (ΦE : EulerFrame.E2 → EulerFrame.E4) where
  chart : ℝ → ℝ → ℝ → (Fin 6 → ℝ)
  ξmax : ℝ
  xmax : ℝ
  ymax : ℝ
  ξmax_pos : 0 < ξmax
  xmax_pos : 0 < xmax
  ymax_pos : 0 < ymax
  cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => chart p.1 p.2.1 p.2.2) (pbox ξmax xmax ymax)
  /-- Admissibility of the unstable coordinates for the box at `Eplus`. -/
  adm : ∀ ξ x y, |ξ| ≤ ξmax → |x| ≤ xmax → |y| ≤ ymax →
    ‖(cE (chart ξ x y)).1‖ + ℓE * ρE / vE ≤ ρE
  LΛ : ℝ
  LΛ_nonneg : 0 ≤ LΛ
  long_pos : ∀ ξ, 0 < ξ → ξ ≤ ξmax → 0 < lam3 ΦE (chart ξ 0 0)
  long_neg : ∀ ξ, -ξmax ≤ ξ → ξ < 0 → lam3 ΦE (chart ξ 0 0) < 0
  long_lip : ∀ ξ x y, |ξ| ≤ ξmax → |x| ≤ xmax → |y| ≤ ymax →
    |lam3 ΦE (chart ξ x y) - lam3 ΦE (chart ξ 0 0)| ≤ LΛ * (|x| + |y|)
  Z₀ : ℂ
  Z₀_ne : Z₀ ≠ 0
  Cb : ℝ
  Cb_nonneg : 0 ≤ Cb
  bend : ∀ ξ x y, |ξ| ≤ ξmax → |x| ≤ xmax → |y| ≤ ymax →
    ‖bendP (State.ofVec (chart ξ x y)) - (x : ℂ) * Z₀‖ ≤ Cb * (|ξ| * |x| + |y| + x ^ 2)
  gB : ℝ → ℝ → ℝ → ℝ
  g₀ : ℝ
  g₀_pos : 0 < g₀
  gB_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => gB p.1 p.2.1 p.2.2) (pbox ξmax xmax ymax)
  gB_ge : ∀ ξ x y, |ξ| ≤ ξmax → |x| ≤ xmax → |y| ≤ ymax → g₀ ≤ gB ξ x y
  Cℓ : ℝ
  Cℓ_nonneg : 0 ≤ Cℓ
  ell : ∀ ξ x y, |ξ| ≤ ξmax → |x| ≤ xmax → |y| ≤ ymax →
    |(State.ofVec (chart ξ x y)).ell - y * gB ξ x y| ≤ Cℓ * (x ^ 2 + y ^ 2)
  /-- Energy on the unstable graph over the chart's unstable coordinates. -/
  gmin : ℝ
  gmin_pos : 0 < gmin
  energy : ∀ ξ x y, |ξ| ≤ ξmax → |x| ≤ xmax → |y| ≤ ymax →
    gmin ≤ gam ((cE (chart ξ x y)).1, ΦE (cE (chart ξ x y)).1)

/-! ## Generic helper lemmas -/

lemma continuousOn_of_lip {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {f : X → Y} {S : Set X} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ L * ‖x - y‖) : ContinuousOn f S := by
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal L) fun x hx y hy => ?_).continuousOn
  rw [Real.coe_toNNReal _ hL, dist_eq_norm, dist_eq_norm]
  exact h x hx y hy

lemma ptE_cE (w : Fin 6 → ℝ) : ptE (cE w) = w := by
  rw [ptE, cE, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]

/-- `gam` is Lipschitz and bounded on a ball of regular states. -/
lemma gam_lip {ρE : ℝ}
    (hreg : ∀ z ∈ closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE,
      (State.ofVec (Eplus.toVec + EulerFrame.frame.symm z)).Regular) :
    ∃ K ≥ 0, ∃ M, ∀ z ∈ closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE,
      |gam z| ≤ M ∧ ∀ z' ∈ closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE,
      |gam z - gam z'| ≤ K * ‖z - z'‖ := by
  have hc : ContinuousOn (fderiv ℝ gam) (closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE) :=
    fun z hz => ((contDiffAt_gam (hreg z hz)).fderiv_right (m := 1)
      (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE
    ).exists_bound_of_continuousOn hc
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE
    ).exists_bound_of_continuousOn (continuousOn_G_ball hreg)
  refine ⟨max K 0, le_max_right _ _, M, fun z hz => ⟨?_, fun z' hz' => ?_⟩⟩
  · have := hM z hz
    rwa [Real.norm_eq_abs] at this
  · have h := (convex_closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE
      ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := gam)
      (fun x hx => (contDiffAt_gam (hreg x hx)).differentiableAt (by norm_num))
      (fun x hx => (hK x hx).trans (le_max_left K 0)) hz' hz
    rwa [Real.norm_eq_abs] at h

/-- **Gluing two solutions** defined on adjacent closed intervals. -/
lemma glue_sol {F : (Fin 6 → ℝ) → (Fin 6 → ℝ)} {f g : ℝ → Fin 6 → ℝ} {a b c : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (F (f t)) t)
    (hg : ∀ t ∈ Icc b c, HasDerivAt g (F (g t)) t) (hfg : f b = g b) :
    ∀ t ∈ Icc a c, HasDerivAt (fun t => if t ≤ b then f t else g t)
      (F (if t ≤ b then f t else g t)) t := by
  intro t ht
  rcases lt_trichotomy t b with hlt | heq | hgt
  · rw [if_pos hlt.le]
    have hev : (fun τ => if τ ≤ b then f τ else g τ) =ᶠ[𝓝 t] f := by
      filter_upwards [Iio_mem_nhds hlt] with τ hτ
      exact if_pos (le_of_lt hτ)
    exact (hf t ⟨ht.1, hlt.le⟩).congr_of_eventuallyEq hev
  · subst heq
    rw [if_pos le_rfl]
    have hA : HasDerivWithinAt (fun τ => if τ ≤ t then f τ else g τ) (F (f t)) (Iic t) t :=
      (hf t ⟨ht.1, le_rfl⟩).hasDerivWithinAt.congr (fun τ hτ => if_pos (mem_Iic.mp hτ))
        (if_pos le_rfl)
    have hB : HasDerivWithinAt (fun τ => if τ ≤ t then f τ else g τ) (F (f t)) (Ici t) t := by
      have h4 := (hg t ⟨le_rfl, ht.2⟩).hasDerivWithinAt (s := Ici t)
      rw [← hfg] at h4
      refine h4.congr (fun τ hτ => ?_) ?_
      · by_cases hle : τ ≤ t
        · have hτt : τ = t := le_antisymm hle (mem_Ici.mp hτ)
          rw [if_pos hle, hτt, hfg]
        · rw [if_neg hle]
      · rw [if_pos le_rfl, hfg]
    have h := hA.union hB
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at h
    exact h
  · rw [if_neg (not_le.mpr hgt)]
    have hev : (fun τ => if τ ≤ b then f τ else g τ) =ᶠ[𝓝 t] g := by
      filter_upwards [Ioi_mem_nhds hgt] with τ hτ
      exact if_neg (not_le.mpr hτ)
    exact (hg t ⟨hgt.le, ht.2⟩).congr_of_eventuallyEq hev

/-- A solution shifted in time. -/
lemma shift_sol {F : (Fin 6 → ℝ) → (Fin 6 → ℝ)} {f : ℝ → Fin 6 → ℝ} {a b c : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (F (f t)) t) :
    ∀ t ∈ Icc (a - c) (b - c), HasDerivAt (fun t => f (t + c)) (F (f (t + c))) t := by
  intro t ht
  exact HasDerivAt.comp_add_const t c (hf (t + c) ⟨by linarith [ht.1], by linarith [ht.2]⟩)

/-- A forward orbit stays a forward orbit when started later. -/
lemma forwardOrbit_shift {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {gu : X × Y → X} {gs : X × Y → Y}
    {B : Set (X × Y)}
    {f : ℝ → X} {g : ℝ → Y} {a d : ℝ} (hd : 0 ≤ d)
    (o : Cone.ForwardOrbit gu gs B (fun τ => f (τ + a)) (fun τ => g (τ + a)) 0) :
    Cone.ForwardOrbit gu gs B (fun τ => f (τ + (d + a))) (fun τ => g (τ + (d + a))) 0 := by
  have e : ∀ τ : ℝ, τ + (d + a) = τ + d + a := fun τ => by ring
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have h := HasDerivAt.comp_add_const t d (o.du (t + d) (by linarith))
    simp only [e]
    exact h
  · have h := HasDerivAt.comp_add_const t d (o.ds (t + d) (by linarith))
    simp only [e]
    exact h
  · have h := o.mem (t + d) (by linarith)
    simp only [e]
    exact h

/-! ## The two passages: orbits and energy -/

/-- **The passage at `Eplus`**: the orbit, its ball and regularity, its ends, and the energy
transport (the sign of `G` at the exit determines the sign at the entrance, linear law). -/
theorem euler_passage {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4}
    {ΨE : EulerFrame.E4 → EulerFrame.E2}
    (hBE : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      vE (vE / 4) ℓE LE ρE ΦE ΨE)
    (hreg : ∀ z ∈ closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE,
      (State.ofVec (Eplus.toVec + EulerFrame.frame.symm z)).Regular) :
    ∃ HE ≥ 0, ∀ {τ : ℝ} {s₀ : EulerFrame.E4} {u₁ : EulerFrame.E2}, 0 ≤ τ →
      ‖s₀‖ + ℓE * ρE / (vE / 4) ≤ ρE → ‖u₁‖ + ℓE * ρE / vE ≤ ρE →
      ∃ y : ℝ → Fin 6 → ℝ, (∀ t ∈ Icc 0 τ, HasDerivAt y (fieldVec (y t)) t) ∧
        (∀ t ∈ Icc 0 τ, EulerFrame.frame (y t - Eplus.toVec) ∈
          closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE ∧ (State.ofVec (y t)).Regular) ∧
        y 0 = ptE (UEp ρE τ s₀ u₁, s₀) ∧ y τ = ptE (u₁, SEp ρE τ s₀ u₁) ∧
        (0 < gam (u₁, SEp ρE τ s₀ u₁) → 0 < gam (UEp ρE τ s₀ u₁, s₀) ∧
          |Real.log (gam (u₁, SEp ρE τ s₀ u₁)) - Real.log (gam (UEp ρE τ s₀ u₁, s₀))
            - vE * τ| ≤ HE) := by
  obtain ⟨K, hK, H⟩ := passage_log_G_Eplus hBE hreg
  have ha : 0 < vE - 2 * ℓE := by linarith [hBE.gapa]
  have hb : 0 < vE / 4 - 2 * ℓE := by linarith [hBE.gapb]
  have hρ := hBE.hρ
  refine ⟨K * ρE * (1 / (vE - 2 * ℓE) + 1 / (vE / 4 - 2 * ℓE)), by positivity, ?_⟩
  intro τ s₀ u₁ hτ hs₀ hu₁
  obtain ⟨u, s, hu, hs, hm, h0, hT1, eU, eS⟩ := passage_spec hBE.hyp hτ hs₀ hu₁
  have HO := orbit_of_passage (F := fieldVec) (p := Eplus.toVec) (W := EulerFrame.frame)
    (A := EulerFrame.A) (D := EulerFrame.D) (u := u) (s := s) hu hs
  have eU' : UEp ρE τ s₀ u₁ = u 0 := eU
  have eS' : SEp ρE τ s₀ u₁ = s τ := eS
  have hy0 : ptE (UEp ρE τ s₀ u₁, s₀) = Eplus.toVec + EulerFrame.frame.symm (u 0, s 0) := by
    rw [eU', h0]; rfl
  have hyT : ptE (u₁, SEp ρE τ s₀ u₁) = Eplus.toVec + EulerFrame.frame.symm (u τ, s τ) := by
    rw [eS', hT1]; rfl
  have hregt : ∀ t ∈ Icc 0 τ,
      (State.ofVec (Eplus.toVec + EulerFrame.frame.symm (u t, s t))).Regular :=
    fun t ht => hreg _ (hm t ht)
  refine ⟨fun t => Eplus.toVec + EulerFrame.frame.symm (u t, s t), fun t ht => (HO t ht).1,
    fun t ht => ⟨by rw [(HO t ht).2]; exact hm t ht, hregt t ht⟩, hy0.symm, hyT.symm,
    fun hpos => ?_⟩
  have hG := Gv_eq_mul_exp (y := fun t => Eplus.toVec + EulerFrame.frame.symm (u t, s t)) hτ
    (fun t ht => (HO t ht).1) hregt
  have g1 : gam (u₁, SEp ρE τ s₀ u₁) =
      Gv (Eplus.toVec + EulerFrame.frame.symm (u τ, s τ)) := by
    rw [← hyT]; rfl
  have g0 : gam (UEp ρE τ s₀ u₁, s₀) =
      Gv (Eplus.toVec + EulerFrame.frame.symm (u 0, s 0)) := by
    rw [← hy0]; rfl
  have hp0 : 0 < gam (UEp ρE τ s₀ u₁, s₀) := by
    rw [g1] at hpos
    rw [g0]
    have := hG ▸ hpos
    exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp this
  refine ⟨hp0, ?_⟩
  have hL := (H hτ hu hs hm (by rw [g0] at hp0; exact hp0)).2
  rw [g1, g0]
  exact hL

/-- **The passage at `Lminus`**: the orbit, its ball and regularity, its ends, and the energy
transport. -/
theorem lagrange_passage {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hBL : ConnectingData.Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A
      LagrangeFrame.D (√6 / 2) LagrangeFrame.bL ℓL LL ρL ΦL ΨL)
    (hreg : ∀ z ∈ closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL,
      (State.ofVec (Lminus.toVec + LagrangeFrame.frame.symm z)).Regular) :
    ∃ HL ≥ 0, ∀ {σ : ℝ} {s₀ κ : LagrangeFrame.E3}, 0 ≤ σ →
      ‖s₀‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL → ‖κ‖ + ℓL * ρL / (√6 / 2) ≤ ρL →
      ∃ y : ℝ → Fin 6 → ℝ, (∀ t ∈ Icc 0 σ, HasDerivAt y (fieldVec (y t)) t) ∧
        (∀ t ∈ Icc 0 σ, LagrangeFrame.frame (y t - Lminus.toVec) ∈
          closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL ∧
            (State.ofVec (y t)).Regular) ∧
        y 0 = Lminus.toVec + LagrangeFrame.frame.symm (ULp ρL σ s₀ κ, s₀) ∧
        y σ = dataVec (κ, SL ρL σ s₀ κ) ∧
        (0 < Gvec (Lminus.toVec + LagrangeFrame.frame.symm (ULp ρL σ s₀ κ, s₀)) →
          0 < Gv (dataVec (κ, SL ρL σ s₀ κ)) ∧
          |Real.log (Gv (dataVec (κ, SL ρL σ s₀ κ)))
            - Real.log (Gvec (Lminus.toVec + LagrangeFrame.frame.symm (ULp ρL σ s₀ κ, s₀)))
            + √6 * σ| ≤ HL) := by
  obtain ⟨K, hK, H⟩ := passage_log_G_Lminus hBL hreg
  have ha : 0 < √6 / 2 - 2 * ℓL := by linarith [hBL.gapa]
  have hb : 0 < LagrangeFrame.bL - 2 * ℓL := by linarith [hBL.gapb]
  have hρ := hBL.hρ
  refine ⟨K * ρL * (1 / (√6 / 2 - 2 * ℓL) + 1 / (LagrangeFrame.bL - 2 * ℓL)), by positivity, ?_⟩
  intro σ s₀ κ hσ hs₀ hκ
  obtain ⟨u, s, hu, hs, hm, h0, hT1, eU, eS⟩ := passage_spec hBL.hyp hσ hs₀ hκ
  have HO := orbit_of_passage (F := fieldVec) (p := Lminus.toVec) (W := LagrangeFrame.frame)
    (A := LagrangeFrame.A) (D := LagrangeFrame.D) (u := u) (s := s) hu hs
  have eU' : ULp ρL σ s₀ κ = u 0 := eU
  have eS' : SL ρL σ s₀ κ = s σ := eS
  have hy0 : Lminus.toVec + LagrangeFrame.frame.symm (ULp ρL σ s₀ κ, s₀) =
      Lminus.toVec + LagrangeFrame.frame.symm (u 0, s 0) := by
    rw [eU', h0]
  have hyT : dataVec (κ, SL ρL σ s₀ κ) =
      Lminus.toVec + LagrangeFrame.frame.symm (u σ, s σ) := by
    rw [eS', hT1]; rfl
  have hregt : ∀ t ∈ Icc 0 σ,
      (State.ofVec (Lminus.toVec + LagrangeFrame.frame.symm (u t, s t))).Regular :=
    fun t ht => hreg _ (hm t ht)
  refine ⟨fun t => Lminus.toVec + LagrangeFrame.frame.symm (u t, s t), fun t ht => (HO t ht).1,
    fun t ht => ⟨by rw [(HO t ht).2]; exact hm t ht, hregt t ht⟩, hy0.symm, hyT.symm,
    fun hpos => ?_⟩
  rw [hy0] at hpos ⊢
  rw [hyT]
  have h := H hσ hu hs hm hpos
  refine ⟨h.1, ?_⟩
  have e : Real.log (Gvec (Lminus.toVec + LagrangeFrame.frame.symm (u σ, s σ)))
      - Real.log (Gvec (Lminus.toVec + LagrangeFrame.frame.symm (u 0, s 0))) - (-√6) * σ =
      Real.log (Gv (Lminus.toVec + LagrangeFrame.frame.symm (u σ, s σ)))
      - Real.log (Gvec (Lminus.toVec + LagrangeFrame.frame.symm (u 0, s 0))) + √6 * σ := by
    unfold Gv Gvec; ring
  rw [← e]
  exact h.2

/-! ## The connecting orbit: late entrance time and rank data -/

/-- **The connecting orbit in the two boxes, with a late entrance time at `Eplus`.** The past
end at `τL`, the future end at a time `τE ≥ τL` so late that the bending `z* = bendP (q τE)` is
nonzero and dominates the angular momentum, and the rank data at `(τL, τE)`. -/
theorem connection_setup {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (hq : IsConnecting q ψ Δ)
    (htr : Transversal q) (hslow : SlowApproach q)
    {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hBL : ConnectingData.Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A
      LagrangeFrame.D (√6 / 2) LagrangeFrame.bL ℓL LL ρL ΦL ΨL)
    {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}
    (hBE : ConnectingData.Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      vE (vE / 4) ℓE LE ρE ΦE ΨE) :
    ∃ (τL τE : ℝ) (A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3)
      (B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2), τL ≤ τE ∧
      PastEnd fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame
        (√6 / 2) ℓL ρL LL ΦL τL A₀ ∧
      FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
        (vE / 4) ℓE ρE LE ΨE τE B₀ ∧
      RankStatement q τL τE A₀ B₀ ∧
      bendP (q τE) ≠ 0 ∧ |(q τE).ell| ≤ (1 / 2) * ‖bendP (q τE)‖ := by
  obtain ⟨τL, τE₀, hτL, hτE, oL, oE⟩ := OrbitsInBalls.connecting_in_balls hq
    (inner_pos hBL.rest.ha hBL.rest.hℓa hBL.hρ) (inner_pos hBE.rest.hb hBE.rest.hℓb hBE.hρ)
  obtain ⟨A₀, hP⟩ := hBL.pastEnd (y := fun t => (q t).toVec) (τ₁ := τL) oL
  obtain ⟨τ, hτ⟩ := (((SlowBending.slow_connecting_bending_shift hq hslow τE₀
    (η := 1 / 2) (by norm_num)).1).and (eventually_ge_atTop 0)).exists
  obtain ⟨⟨hz, hl⟩, hτ0⟩ := hτ
  have o' := forwardOrbit_shift (X := EulerFrame.E2) (Y := EulerFrame.E4)
    (f := fun t => (EulerFrame.frame ((q t).toVec - Eplus.toVec)).1)
    (g := fun t => (EulerFrame.frame ((q t).toVec - Eplus.toVec)).2) (a := τE₀) (d := τ) hτ0 oE
  obtain ⟨B₀, hF⟩ := hBE.futureEnd (y := fun t => (q t).toVec) (τ₁ := τ + τE₀) o'
  refine ⟨τL, τ + τE₀, A₀, B₀, by linarith, hP, hF,
    TransitRank.transit_rank hq htr hP.data hF.data, hz, hl⟩

/-! ## The real maps as functions of the six unknowns -/

open MatchingScheme in
/-- The composite entrance data at `Eplus` as a function of the unknowns (`σ = v 5`, `μ = v 4`). -/
abbrev zTv (q : ℝ → State) (τL τE ρL : ℝ) (e sL : LagrangeFrame.E3) (v : V) :
    EulerFrame.E2 × EulerFrame.E4 :=
  zT q τL τE ρL e sL (v 5) (v 4)

open MatchingScheme in
/-- The unstable coordinates of the chart point as a function of the unknowns. -/
abbrev u1v (chart : ℝ → ℝ → ℝ → (Fin 6 → ℝ)) (v : V) : EulerFrame.E2 :=
  (cE (chart (v 0) (v 1) (v 2))).1

/-- `gam` at the adapted coordinates of a vector is `Gvec` of the vector. -/
lemma gam_cE (w : Fin 6 → ℝ) : gam (cE w) = Gvec w := by
  show Gvec (ptE (cE w)) = Gvec w
  rw [ptE_cE]

lemma norm_pair_zero_left {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (y : Y) : ‖((0 : X), y)‖ = ‖y‖ := by
  rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]

lemma norm_pair_zero_right {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (x : X) : ‖(x, (0 : Y))‖ = ‖x‖ := by
  rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]

lemma abs_log_le_of_mem {a b x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    |Real.log x| ≤ |Real.log a| + |Real.log b| := by
  have h1 := Real.log_le_log ha hax
  have h2 := Real.log_le_log (ha.trans_le hax) hxb
  rw [abs_le]
  constructor <;> cases abs_cases (Real.log a) <;> cases abs_cases (Real.log b) <;> linarith

open MatchingScheme in
/-- The transit data at `Lminus` (exit of the passage at `Lminus`) as a function of the
unknowns. -/
abbrev zLv (q : ℝ → State) (τL ρL : ℝ) (e sL : LagrangeFrame.E3) (v : V) :
    LagrangeFrame.E3 × LagrangeFrame.E3 :=
  ((baseL q τL).1 + v 4 • e, SL ρL (v 5) sL ((baseL q τL).1 + v 4 • e))

/-! ## The estimates on the control region -/

set_option maxHeartbeats 2000000 in
/-- **All estimates of the real maps on a control region.** After the choice of the entrance
time `τE` (`connection_setup`), there are `μmax`, `T₀`, `S₀` and constants such that on the
control region `dom ξmax xmax ymax μmax T₀ S₀` the composite data is continuous, admissible and
near the connecting orbit, the entrance bending and angular momentum at `Eplus` are bounded by
`2 |z*|` and `|z*|`, the two energies are positive with logarithmic difference within `H` of
`√6 σ - vE τ`, the entrance unstable coordinate is determined by `φ` and the energy, the
transversality estimate holds, and the transit solution exists, is regular and stays near `q`. -/
theorem scheme_data {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (hq : IsConnecting q ψ Δ)
    {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}
    (hB : Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE) (K : ChartData ℓE ρE ΦE)
    {sL : LagrangeFrame.E3} (hsL : ‖sL‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL)
    (hGL : 0 < Gvec (Lminus.toVec + LagrangeFrame.frame.symm (ΨL sL, sL)))
    {τL τE : ℝ} (hτ : τL ≤ τE) {A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3}
    {B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2}
    (hP : PastEnd fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame
      (√6 / 2) ℓL ρL LL ΦL τL A₀)
    (hF : FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
      (vE / 4) ℓE ρE LE ΨE τE B₀)
    {Wv : LagrangeFrame.E3 →ₗ[ℝ] (ℝ → Fin 6 → ℝ)} {Λ : LagrangeFrame.E3 →ₗ[ℝ] EulerFrame.E2}
    (hWv : ∀ κ, IsVariation q (Wv κ)) (hWL : ∀ κ, LagrangeFrame.frame (Wv κ τL) = (κ, A₀ κ))
    (hpast : ∀ κ, Tendsto (Wv κ) atBot (𝓝 0))
    (hΛ : ∀ κ, Λ κ = (EulerFrame.frame (Wv κ τE)).1 - B₀ (EulerFrame.frame (Wv κ τE)).2)
    {e : LagrangeFrame.E3} (he : ‖e‖ = 1) {φ : EulerFrame.E2 →L[ℝ] ℝ} (hφ : ‖φ‖ ≤ 1)
    (hφe : φ (Λ e) ≠ 0) (hz : bendP (q τE) ≠ 0)
    (hl : |(q τE).ell| ≤ (1 / 2) * ‖bendP (q τE)‖) :
    ∃ μmax > 0, ∃ T₀ ≥ 0, ∃ S₀ ≥ 0, ∃ C1 ≥ 0, ∃ Cβ ≥ 0, ∃ H ≥ 0, ∃ Cq ≥ 0,
      ContinuousOn (zTv q τL τE ρL e sL) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) ∧
      (∀ ε' > 0, ∃ μ₁ > 0, ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀,
        |v 4| ≤ μ₁ →
        |φ ((zTv q τL τE ρL e sL v).1 - ΨE (zTv q τL τE ρL e sL v).2) - φ (Λ e) * v 4| ≤
          ε' * |v 4| + Cβ * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) ∧
      ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀,
        ‖(baseL q τL).1 + v 4 • e‖ + ℓL * ρL / (√6 / 2) ≤ ρL ∧
        ‖(zTv q τL τE ρL e sL v).2‖ + ℓE * ρE / (vE / 4) ≤ ρE ∧
        ‖zTv q τL τE ρL e sL v - baseE q τE‖ ≤
          C1 * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) ∧
        ‖bendE (zTv q τL τE ρL e sL v).2‖ ≤ 2 * ‖bendP (q τE)‖ ∧
        |ellE (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v),
          (zTv q τL τE ρL e sL v).2)| ≤ ‖bendP (q τE)‖ ∧
        0 < gam (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v),
          (zTv q τL τE ρL e sL v).2) ∧
        0 < gam (zTv q τL τE ρL e sL v) ∧
        |Real.log (gam (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v),
          (zTv q τL τE ρL e sL v).2)) - Real.log (gam (zTv q τL τE ρL e sL v))
          - (√6 * v 5 - vE * v 3)| ≤ H ∧
        (φ (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v)) =
            φ (zTv q τL τE ρL e sL v).1 →
          gam (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v),
            (zTv q τL τE ρL e sL v).2) = gam (zTv q τL τE ρL e sL v) →
          UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) =
            (zTv q τL τE ρL e sL v).1) ∧
        transitSol τL τE (zLv q τL ρL e sL v) τL = dataVec (zLv q τL ρL e sL v) ∧
        (∀ t ∈ Icc τL τE, HasDerivAt (transitSol τL τE (zLv q τL ρL e sL v))
            (fieldVec (transitSol τL τE (zLv q τL ρL e sL v) t)) t ∧
          (State.ofVec (transitSol τL τE (zLv q τL ρL e sL v) t)).Regular ∧
          ‖transitSol τL τE (zLv q τL ρL e sL v) t - (q t).toVec‖ ≤
            Cq * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5))) := by
  have hBL := hB.hBL
  have hBE := hB.hBE
  obtain ⟨C1, hC1, μa1, hμa1, σa1, hσa1, hcont, H1⟩ :=
    composite_entrance hq.sol hτ hBL hP hF he hsL
  obtain ⟨Cβ, hCβ, σa2, hσa2, Htr⟩ :=
    composite_transversal hq.sol hτ hBL hP hBE hF hWv hWL hΛ he hφ hsL
  obtain ⟨r, hr, Hinj⟩ := matching_injective hq hBE hB.regE hB.cE hB.dE hF (hWv e) (hpast e) φ
    (by rw [← hΛ e]; exact hφe)
  obtain ⟨-, δ₃, hδ₃, C3, hC3, HT3⟩ := transit_energy hq.sol hτ
  obtain ⟨δ₁, hδ₁, Ct, hCt, HT1, -, -⟩ := transit_lipschitz hq.sol hτ
  obtain ⟨μa3, hμa3, σa3, hσa3, H3⟩ := composite_core hBL hP he hsL (lt_min hδ₃ hδ₁)
  obtain ⟨HE, hHE, HEp⟩ := euler_passage hBE hB.regE
  obtain ⟨HL, hHL, HLp⟩ := lagrange_passage hBL hB.regL
  obtain ⟨KG, hKG, MG, HG⟩ := gam_lip hB.regE
  obtain ⟨Cℓ, hCℓ, Hℓ⟩ := hB.ellLip
  have hρL := hBL.hρ
  have hρE := hBE.hρ
  have hLL1 := hB.LL1
  have hLE1 := hB.LE1
  have hLL0 := hBL.hL
  have hLE0 := hBE.hL
  have hv := vE_pos
  -- the entrance point at `Lminus`
  have hbL0 : 0 < LagrangeFrame.bL := by linarith [hBL.gapb, hBL.hℓ]
  have hℓLρ : 0 ≤ ℓL * ρL / LagrangeFrame.bL :=
    div_nonneg (mul_nonneg hBL.hℓ.le hρL.le) hbL0.le
  have hsLρ : ‖sL‖ ≤ ρL := by linarith
  have h0adm : ‖(0 : LagrangeFrame.E3)‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL := by
    rw [norm_zero]; linarith [norm_nonneg sL]
  have hΨsL : ‖ΨL sL‖ ≤ ‖sL‖ := by
    have h := hBL.Ψlip sL 0 hsL h0adm
    rw [hBL.Ψzero, sub_zero, sub_zero] at h
    nlinarith [norm_nonneg sL]
  have hp0mem : (ΨL sL, sL) ∈ closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL := by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    exact ⟨hΨsL.trans hsLρ, hsLρ⟩
  obtain ⟨G0, hG0⟩ : ∃ G0, G0 = Gvec (Lminus.toVec + LagrangeFrame.frame.symm (ΨL sL, sL)) :=
    ⟨_, rfl⟩
  have hG0pos : 0 < G0 := by rw [hG0]; exact hGL
  have hGc : ContinuousAt Gvec (Lminus.toVec + LagrangeFrame.frame.symm (ΨL sL, sL)) :=
    (contDiffAt_Gvec (hB.regL _ hp0mem)).continuousAt
  obtain ⟨δG, hδG, HδG⟩ := Metric.continuousAt_iff.mp hGc (G0 / 2) (by linarith)
  obtain ⟨NL, hNL⟩ : ∃ N, N = ‖(LagrangeFrame.frame.symm :
      LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ))‖ := ⟨_, rfl⟩
  have hNL0 : 0 ≤ NL := hNL ▸ norm_nonneg _
  have hNLv : ∀ w, ‖LagrangeFrame.frame.symm w‖ ≤ NL * ‖w‖ := fun w => by
    rw [hNL]; exact ContinuousLinearMap.le_opNorm
      (LagrangeFrame.frame.symm : LagrangeFrame.E3 × LagrangeFrame.E3 →L[ℝ] (Fin 6 → ℝ)) w
  -- rates and smallness
  have hβ : 0 < LagrangeFrame.bL - 2 * ℓL := by linarith [hBL.gapb]
  have hβ' : 0 < √6 / 2 - 2 * ℓL := by linarith [hBL.gapa]
  have hα : 0 < vE - 2 * ℓE := by linarith [hBE.gapa]
  have hbK : 0 < vE / 4 - 2 * ℓE := by linarith [hBE.gapb]
  have hzn : 0 < ‖bendP (q τE)‖ := norm_pos_iff.mpr hz
  obtain ⟨η₀, hη₀⟩ : ∃ η, η = min ‖bendP (q τE)‖
      (min (‖bendP (q τE)‖ / (8 * (Cℓ + 1))) (r / 4)) := ⟨_, rfl⟩
  have hη₀pos : 0 < η₀ := by
    rw [hη₀]; exact lt_min hzn (lt_min (by positivity) (by positivity))
  have hη1 : η₀ ≤ ‖bendP (q τE)‖ := by rw [hη₀]; exact min_le_left _ _
  have hη2 : η₀ * (8 * (Cℓ + 1)) ≤ ‖bendP (q τE)‖ := by
    have h : η₀ ≤ ‖bendP (q τE)‖ / (8 * (Cℓ + 1)) := by
      rw [hη₀]; exact (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity)] at h
  have hη3 : η₀ ≤ r / 4 := by rw [hη₀]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨σE, hσE, HσE⟩ := exists_exp_small (K := C1) hβ (half_pos hη₀pos)
  obtain ⟨σG, hσG, HσG⟩ := exists_exp_small (K := NL * (2 * ρL)) hβ' (half_pos hδG)
  obtain ⟨T1, hT1, HT1'⟩ := exists_exp_small (K := 2 * ρE) hα hη₀pos
  obtain ⟨T2, hT2, HT2⟩ := exists_exp_small (K := KG * (2 * ρE)) hbK (half_pos K.gmin_pos)
  obtain ⟨μmax, hμmax⟩ : ∃ m, m = min (min μa1 μa3) (η₀ / (2 * (C1 + 1))) := ⟨_, rfl⟩
  have hμpos : 0 < μmax := by
    rw [hμmax]; exact lt_min (lt_min hμa1 hμa3) (by positivity)
  have hμ1 : μmax ≤ μa1 := by rw [hμmax]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hμ3 : μmax ≤ μa3 := by rw [hμmax]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hμη : μmax ≤ η₀ / (2 * (C1 + 1)) := by rw [hμmax]; exact min_le_right _ _
  obtain ⟨S₀, hS₀⟩ : ∃ S, S = max (max σa1 (max σa2 σa3)) (max σE σG) := ⟨_, rfl⟩
  have hS1 : σa1 ≤ S₀ := by rw [hS₀]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hS2 : σa2 ≤ S₀ := by
    rw [hS₀]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hS3 : σa3 ≤ S₀ := by
    rw [hS₀]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hSE : σE ≤ S₀ := by rw [hS₀]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hSG : σG ≤ S₀ := by rw [hS₀]; exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨T₀, hT₀⟩ : ∃ T, T = max T1 T2 := ⟨_, rfl⟩
  have hT01 : T1 ≤ T₀ := by rw [hT₀]; exact le_max_left _ _
  have hT02 : T2 ≤ T₀ := by rw [hT₀]; exact le_max_right _ _
  obtain ⟨I₀, hI₀⟩ : ∃ I, I = ∫ t in τL..τE, lam (q t).toVec := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = HE + HL + (|Real.log (K.gmin / 2)| + |Real.log MG|) +
      (|Real.log (G0 / 2)| + |Real.log (3 * G0 / 2)|) + (|I₀| + C3 * δ₃) := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := by rw [hH]; positivity
  refine ⟨μmax, hμpos, T₀, hT1.trans hT01, S₀, hσa1.trans hS1, C1, hC1, Cβ, hCβ, H, hH0,
    Ct * (1 + LL + 2 * ρL), by positivity, ?_, ?_, ?_⟩
  · -- continuity
    have hmap : Continuous fun v : MatchingScheme.V => (v 5, v 4) :=
      (continuous_apply 5).prodMk (continuous_apply 4)
    have hmaps : MapsTo (fun v : MatchingScheme.V => (v 5, v 4))
        (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) {p : ℝ × ℝ | σa1 ≤ p.1 ∧ |p.2| ≤ μa1} :=
      fun v hv => ⟨hS1.trans hv.2.2.2.2.2, hv.2.2.2.2.1.trans hμ1⟩
    exact ContinuousOn.comp (g := fun p : ℝ × ℝ => zT q τL τE ρL e sL p.1 p.2)
      (f := fun v : MatchingScheme.V => (v 5, v 4)) hcont hmap.continuousOn hmaps
  · -- transversality
    intro ε' hε'
    obtain ⟨μ₁, hμ₁, Hμ⟩ := Htr ε' hε'
    refine ⟨μ₁, hμ₁, fun v hv hv4 => ?_⟩
    rw [mul_comm (φ (Λ e))]
    exact Hμ (v 5) (v 4) (hS2.trans hv.2.2.2.2.2) hv4
  intro v hv
  obtain ⟨hv0, hv1, hv2, hv3, hv4, hv5⟩ := hv
  have hτ0 : 0 ≤ v 3 := (hT1.trans hT01).trans hv3
  have hσ0 : 0 ≤ v 5 := (hσa1.trans hS1).trans hv5
  obtain ⟨hκ, hzC, hadm, hbend⟩ := H1 (v 5) (v 4) (hS1.trans hv5) (hv4.trans hμ1)
  obtain ⟨-, -, hzL, hzLδ, -⟩ := H3 (v 5) (v 4) (hS3.trans hv5) (hv4.trans hμ3)
  -- the distance of the composite data to the base point
  have hd : C1 * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) ≤ η₀ := by
    have h1 : C1 * |v 4| ≤ η₀ / 2 := by
      calc C1 * |v 4| ≤ C1 * (η₀ / (2 * (C1 + 1))) :=
            mul_le_mul_of_nonneg_left (hv4.trans hμη) hC1
        _ ≤ η₀ / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith only [hη₀pos]
    have h2 := HσE (v 5) (hSE.trans hv5)
    have e1 := mul_add C1 |v 4| (Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5))
    linarith only [h1, h2, e1]
  have hZb := hzC.trans hd
  have hu1 : ‖u1v K.chart v‖ + ℓE * ρE / vE ≤ ρE := K.adm (v 0) (v 1) (v 2) hv0 hv1 hv2
  -- the passage at `Eplus`
  obtain ⟨yE, -, hyEm, hyE0, hyET, hyEG⟩ := HEp hτ0 hadm hu1
  have hmem0 : (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v),
      (zTv q τL τE ρL e sL v).2) ∈ closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE := by
    have h := (hyEm 0 ⟨le_rfl, hτ0⟩).1
    rwa [hyE0, frame_ptE] at h
  have hmemT : (u1v K.chart v, SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v)) ∈
      closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE := by
    have h := (hyEm (v 3) ⟨hτ0, le_rfl⟩).1
    rwa [hyET, frame_ptE] at h
  have hbmem : baseE q τE ∈ closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE := by
    have h := hF.orbit.mem 0 (le_refl 0)
    simp only [zero_add, Prod.mk.eta] at h
    exact h
  have hbg : (baseE q τE).1 = ΨE (baseE q τE).2 := hF.graph
  have hbs : ‖(baseE q τE).2‖ + ℓE * ρE / (vE / 4) < ρE := hF.strict
  have hUΨ := (entr_unstable_E hBE hτ0 hadm hu1 hφ).1
  have hEα := HT1' (v 3) (hT01.trans hv3)
  have hΨl := hBE.Ψlip _ _ hadm hbs.le
  have hs0b : ‖(zTv q τL τE ρL e sL v).2 - (baseE q τE).2‖ ≤ η₀ :=
    (norm_snd_le (zTv q τL τE ρL e sL v - baseE q τE)).trans hZb
  have hs1b : ‖(zTv q τL τE ρL e sL v).1 - (baseE q τE).1‖ ≤ η₀ :=
    (norm_fst_le (zTv q τL τE ρL e sL v - baseE q τE)).trans hZb
  have hUb : ‖UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) - (baseE q τE).1‖ ≤
      2 * η₀ := by
    rw [hbg]
    have h := norm_sub_le_norm_sub_add_norm_sub
      (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v))
      (ΨE (zTv q τL τE ρL e sL v).2) (ΨE (baseE q τE).2)
    have h2 : LE * ‖(zTv q τL τE ρL e sL v).2 - (baseE q τE).2‖ ≤ η₀ := by
      have := mul_le_mul_of_nonneg_right hLE1
        (norm_nonneg ((zTv q τL τE ρL e sL v).2 - (baseE q τE).2))
      linarith only [this, hs0b]
    have h3 : ‖UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) -
        ΨE (zTv q τL τE ρL e sL v).2‖ ≤ η₀ := hUΨ.trans hEα
    linarith only [h, h2, h3, hΨl]
  -- bending and angular momentum at the entrance of `Eplus`
  have hz0 : ‖bendE (zTv q τL τE ρL e sL v).2‖ ≤ 2 * ‖bendP (q τE)‖ := by
    have h := norm_le_insert' (bendE (zTv q τL τE ρL e sL v).2) (bendP (q τE))
    linarith only [h, hbend.trans hd, hη1]
  have hell : |ellE (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v),
      (zTv q τL τE ρL e sL v).2)| ≤ ‖bendP (q τE)‖ := by
    have hbe : ellE (baseE q τE) = (q τE).ell := by
      show (State.ofVec (ptE (cE (q τE).toVec))).ell = _
      rw [ptE_cE]; rfl
    have hdist : ‖(UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v),
        (zTv q τL τE ρL e sL v).2) - baseE q τE‖ ≤ 2 * η₀ := by
      rw [Prod.norm_def, max_le_iff]
      exact ⟨hUb, by
        show ‖(zTv q τL τE ρL e sL v).2 - (baseE q τE).2‖ ≤ _; linarith only [hs0b, hη₀pos]⟩
    have h := Hℓ _ _ (mem_closedBall_zero_iff.mp hmem0) (mem_closedBall_zero_iff.mp hbmem)
    rw [hbe] at h
    have h2 := mul_le_mul_of_nonneg_left hdist hCℓ
    have h3 := abs_sub_abs_le_abs_sub (ellE (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2
      (u1v K.chart v), (zTv q τL τE ρL e sL v).2)) (q τE).ell
    have h4 : Cℓ * (2 * η₀) ≤ ‖bendP (q τE)‖ / 4 := by nlinarith only [hη2, hη₀pos]
    linarith only [h, h2, h3, hl, h4, hzn]
  -- injectivity
  have hinj : φ (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v)) =
        φ (zTv q τL τE ρL e sL v).1 →
      gam (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v),
        (zTv q τL τE ρL e sL v).2) = gam (zTv q τL τE ρL e sL v) →
      UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) =
        (zTv q τL τE ρL e sL v).1 := fun h1 h2 =>
    Hinj _ (by show ‖_ - (baseE q τE).2‖ < r; linarith only [hs0b, hη3, hr]) _ _
      (by show ‖_ - (baseE q τE).1‖ < r; linarith only [hUb, hη3, hr])
      (by show ‖_ - (baseE q τE).1‖ < r; linarith only [hs1b, hη3, hr]) h1
      (h2.trans (congrArg gam (Prod.mk.eta).symm))
  -- the energy at the exit of `Eplus`
  have h0u : ‖(0 : EulerFrame.E2)‖ + ℓE * ρE / vE ≤ ρE := by
    rw [norm_zero]; linarith only [norm_nonneg (u1v K.chart v), hu1]
  have hΦu : ‖ΦE (u1v K.chart v)‖ ≤ ‖u1v K.chart v‖ := by
    have h := hBE.Φlip _ 0 hu1 h0u
    rw [hBE.Φzero, sub_zero, sub_zero] at h
    have := mul_le_mul_of_nonneg_right hLE1 (norm_nonneg (u1v K.chart v))
    linarith only [h, this]
  have hℓEρ : 0 ≤ ℓE * ρE / vE := div_nonneg (mul_nonneg hBE.hℓ.le hρE.le) hv.le
  have hgmem : (u1v K.chart v, ΦE (u1v K.chart v)) ∈
      closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE := by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    exact ⟨by linarith only [hu1, hℓEρ], by linarith only [hΦu, hu1, hℓEρ]⟩
  have hlong := (long_exit_E hBE hτ0 hadm hu1).1
  have hgK := HT2 (v 3) (hT02.trans hv3)
  obtain ⟨hgabs, hglip⟩ := HG _ hmemT
  have hgl := hglip _ hgmem
  have hdiffn : ‖(u1v K.chart v, SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v)) -
      (u1v K.chart v, ΦE (u1v K.chart v))‖ =
      ‖SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) - ΦE (u1v K.chart v)‖ := by
    rw [Prod.mk_sub_mk, sub_self, norm_pair_zero_left]
  rw [hdiffn] at hgl
  have hgmin := K.energy (v 0) (v 1) (v 2) hv0 hv1 hv2
  have hgl2 := mul_le_mul_of_nonneg_left hlong hKG
  have hgex_lo : K.gmin / 2 ≤
      gam (u1v K.chart v, SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v)) := by
    have := (abs_le.mp hgl).1
    have hgmin' : K.gmin ≤ gam (u1v K.chart v, ΦE (u1v K.chart v)) := hgmin
    linarith only [this, hgl2, hgK, hgmin']
  have hgex_hi : gam (u1v K.chart v, SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v))
      ≤ MG := (le_abs_self _).trans hgabs
  have hgmin2 : 0 < K.gmin / 2 := half_pos K.gmin_pos
  obtain ⟨hEpos, hElog⟩ := hyEG (hgmin2.trans_le hgex_lo)
  have hlogEx := abs_log_le_of_mem hgmin2 hgex_lo hgex_hi
  -- the passage at `Lminus`
  obtain ⟨yL, -, -, -, -, hyLG⟩ := HLp (s₀ := sL) (κ := (baseL q τL).1 + v 4 • e) hσ0 hsL hκ
  have hLen := lagrange_entrance hBL hσ0 hsL hκ
  have hσG' := HσG (v 5) (hSG.trans hv5)
  have hdistL : dist (Lminus.toVec + LagrangeFrame.frame.symm
      (ULp ρL (v 5) sL ((baseL q τL).1 + v 4 • e), sL))
      (Lminus.toVec + LagrangeFrame.frame.symm (ΨL sL, sL)) < δG := by
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, Prod.mk_sub_mk, sub_self]
    refine lt_of_le_of_lt (hNLv _) ?_
    rw [norm_pair_zero_right]
    have h := mul_le_mul_of_nonneg_left hLen hNL0
    have e1 : NL * (2 * ρL * Real.exp (-(√6 / 2 - 2 * ℓL) * v 5)) =
        NL * (2 * ρL) * Real.exp (-(√6 / 2 - 2 * ℓL) * v 5) := by ring
    linarith only [h, e1, hσG', hδG]
  have hGLen := HδG hdistL
  rw [Real.dist_eq, ← hG0] at hGLen
  have hGLen' := abs_lt.mp hGLen
  have hGlo : G0 / 2 ≤ Gvec (Lminus.toVec + LagrangeFrame.frame.symm
      (ULp ρL (v 5) sL ((baseL q τL).1 + v 4 • e), sL)) := by linarith only [hGLen'.1]
  have hGhi : Gvec (Lminus.toVec + LagrangeFrame.frame.symm
      (ULp ρL (v 5) sL ((baseL q τL).1 + v 4 • e), sL)) ≤ 3 * G0 / 2 := by
    linarith only [hGLen'.2]
  obtain ⟨hLpos, hLlog⟩ := hyLG ((half_pos hG0pos).trans_le hGlo)
  have hlogLen := abs_log_le_of_mem (half_pos hG0pos) hGlo hGhi
  -- the transit
  have hzδ3 : ‖zLv q τL ρL e sL v - baseL q τL‖ ≤ δ₃ :=
    (hzL.trans hzLδ).trans (min_le_left _ _)
  have hzδ1 : ‖zLv q τL ρL e sL v - baseL q τL‖ ≤ δ₁ :=
    (hzL.trans hzLδ).trans (min_le_right _ _)
  obtain ⟨hreg3, hG3, hI3, -⟩ := HT3 _ hzδ3
  obtain ⟨⟨hst, hsd⟩, -, hbd, -⟩ := HT1 _ hzδ1
  have hgZ : gam (zTv q τL τE ρL e sL v) =
      Gv (transitSol τL τE (zLv q τL ρL e sL v) τE) := gam_cE _
  rw [← hI₀] at hI3
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ t in τL..τE, lam (transitSol τL τE (zLv q τL ρL e sL v) t) :=
    ⟨_, rfl⟩
  rw [← hI] at hG3 hI3
  have hLpos' : 0 < Gv (dataVec (zLv q τL ρL e sL v)) := hLpos
  have hZpos : 0 < gam (zTv q τL τE ρL e sL v) := by
    rw [hgZ, hG3]; exact mul_pos hLpos' (Real.exp_pos _)
  have hlogZ : Real.log (gam (zTv q τL τE ρL e sL v)) =
      Real.log (Gv (dataVec (zLv q τL ρL e sL v))) + I := by
    rw [hgZ, hG3, Real.log_mul hLpos'.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hIb : |I| ≤ |I₀| + C3 * δ₃ := by
    have h1 := mul_le_mul_of_nonneg_left hzδ3 hC3
    have h2 := abs_sub_abs_le_abs_sub I I₀
    linarith only [h1, h2, hI3]
  refine ⟨hκ, hadm, hzC, hz0, hell, hEpos, hZpos, ?_, hinj, hst, fun t ht => ⟨hsd t ht,
    hreg3 t ht, ?_⟩⟩
  · rw [hlogZ, hH]
    have hEl := abs_le.mp hElog
    have hLl := abs_le.mp hLlog
    have hx1 := abs_le.mp hlogEx
    have hx2 := abs_le.mp hlogLen
    have hx3 := abs_le.mp hIb
    have hLl' : |Real.log (Gv (dataVec (zLv q τL ρL e sL v))) - Real.log (Gvec
        (Lminus.toVec + LagrangeFrame.frame.symm (ULp ρL (v 5) sL ((baseL q τL).1 + v 4 • e),
          sL))) + √6 * v 5| ≤ HL := hLlog
    have hLl2 := abs_le.mp hLl'
    rw [abs_le]
    constructor
    · linarith only [hEl.1, hEl.2, hLl2.1, hLl2.2, hx1.1, hx1.2, hx2.1, hx2.2, hx3.1, hx3.2]
    · linarith only [hEl.1, hEl.2, hLl2.1, hLl2.2, hx1.1, hx1.2, hx2.1, hx2.2, hx3.1, hx3.2]
  · have h1 := (hbd t ht).trans (mul_le_mul_of_nonneg_left hzL hCt)
    have hμ0 := abs_nonneg (v 4)
    have hex := Real.exp_pos (-(LagrangeFrame.bL - 2 * ℓL) * v 5)
    have e1 : Ct * (1 + LL + 2 * ρL) * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) =
        Ct * ((1 + LL) * |v 4| + 2 * ρL * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) +
        Ct * (2 * ρL * |v 4| + (1 + LL) * Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) := by
      ring
    have e2 : 0 ≤ Ct * (2 * ρL * |v 4| + (1 + LL) *
        Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) := by positivity
    linarith only [h1, e1, e2]

/-- `bendP` of a vector of `ℝ⁶` is continuous. -/
lemma continuous_bendP_ofVec : Continuous fun w : Fin 6 → ℝ => bendP (State.ofVec w) := by
  have h : (fun w : Fin 6 → ℝ => bendP (State.ofVec w)) =
      fun w => bendE (EulerFrame.frame (w - Eplus.toVec)).2 := by
    funext w
    rw [bendP_eq_bendE, EulerBendingNative.toVec_ofVec]
  rw [h]
  exact continuous_bendE.comp (continuous_snd.comp
    (EulerFrame.frame.continuous.comp (continuous_id.sub continuous_const)))

lemma continuous_proj3 : Continuous fun s : EulerFrame.E4 => s 3 :=
  (EuclideanSpace.proj (3 : Fin 4) : EulerFrame.E4 →L[ℝ] ℝ).continuous

lemma continuous_ptE : Continuous ptE := continuous_const.add EulerFrame.frame.symm.continuous

/-! ## The scheme and its solution -/

set_option maxHeartbeats 4000000 in
/-- **The matching scheme with the real maps, and its solution for every large winding index.**
For every large `n` there are unknowns `v = (ξ, x, y, τ, μ, σ)` in the control region solving
the six matching equations; for them the entrance point of the passage at `Eplus` is the end of
the transit (`UE = zT.1`) and the exit point of that passage is the chart point. -/
theorem exists_scheme_solution {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (hq : IsConnecting q ψ Δ)
    (htr : Transversal q) (hslow : SlowApproach q)
    {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}
    (hB : Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE) (K : ChartData ℓE ρE ΦE)
    {sL : LagrangeFrame.E3} (hsL : ‖sL‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL)
    (hGL : 0 < Gvec (Lminus.toVec + LagrangeFrame.frame.symm (ΨL sL, sL)))
    {ξ₁ μ₁ : ℝ} (hξ₁ : 0 < ξ₁) (hμ₁ : 0 < μ₁) :
    ∃ (τL τE : ℝ) (A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3)
      (B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2) (e : LagrangeFrame.E3) (μmax T₀ S₀ r W Cq : ℝ)
      (tn : ℕ → ℝ),
      τL ≤ τE ∧
      PastEnd fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame
        (√6 / 2) ℓL ρL LL ΦL τL A₀ ∧
      FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
        (vE / 4) ℓE ρE LE ΨE τE B₀ ∧
      ‖e‖ = 1 ∧ 0 ≤ T₀ ∧ 0 ≤ S₀ ∧ 0 < r ∧ 0 ≤ Cq ∧ Tendsto tn atTop atTop ∧
      ∃ N : ℕ, ∀ n ≥ N, ∃ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀,
        |v 0| ≤ ξ₁ ∧ r / 4 * Real.exp (-(vE / 4) * v 3) ≤ v 1 ∧
        v 1 ≤ 2 * r * Real.exp (-(vE / 4) * v 3) ∧
        |v 2| ≤ Real.exp (-((vE / 4 + vE / 2) / 2) * tn n) ∧
        |v 3 - tn n| ≤ Real.pi / (2 * RestMargins.omega) ∧ |v 4| ≤ μ₁ ∧
        |v 5 - vE * tn n / √6| ≤ W / √6 ∧
        ‖(baseL q τL).1 + v 4 • e‖ + ℓL * ρL / (√6 / 2) ≤ ρL ∧
        ‖(zTv q τL τE ρL e sL v).2‖ + ℓE * ρE / (vE / 4) ≤ ρE ∧ ‖u1v K.chart v‖ + ℓE * ρE / vE ≤ ρE ∧
        ‖zTv q τL τE ρL e sL v - baseE q τE‖ ≤ Cq * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) ∧
        UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) = (zTv q τL τE ρL e sL v).1 ∧
        ptE (u1v K.chart v, SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v)) = K.chart (v 0) (v 1) (v 2) ∧
        transitSol τL τE (zLv q τL ρL e sL v) τL = dataVec (zLv q τL ρL e sL v) ∧
        (∀ t ∈ Icc τL τE, HasDerivAt (transitSol τL τE (zLv q τL ρL e sL v))
            (fieldVec (transitSol τL τE (zLv q τL ρL e sL v) t)) t ∧
          (State.ofVec (transitSol τL τE (zLv q τL ρL e sL v) t)).Regular ∧
          ‖transitSol τL τE (zLv q τL ρL e sL v) t - (q t).toVec‖ ≤
            Cq * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5))) := by
  have hBL := hB.hBL
  have hBE := hB.hBE
  obtain ⟨τL, τE, A₀, B₀, hτ, hP, hF, hR, hz, hl⟩ := connection_setup hq htr hslow hBL hBE
  obtain ⟨Wv, Λ, hWv, hWL, hpast, hΛ, -, -, -, -, e, φ, he, hφ, hφe, -⟩ := hR
  obtain ⟨μmax, hμmax, T₀, hT₀, S₀, hS₀, C1, hC1, Cβ, hCβ, H, hH, Cq, hCq, hzc, htrv, Hd⟩ :=
    scheme_data hq hB K hsL hGL hτ hP hF hWv hWL hpast hΛ he hφ hφe hz hl
  obtain ⟨Kb, hKb, Hb⟩ := hB.ell
  have hv := vE_pos
  have hρE := hBE.hρ
  have hα : 0 < vE - 2 * ℓE := by linarith [hBE.gapa]
  have hbK : 0 < vE / 4 - 2 * ℓE := by linarith [hBE.gapb]
  have hβ : 0 < LagrangeFrame.bL - 2 * ℓL := by linarith [hBL.gapb]
  have hzn : 0 < ‖bendP (q τE)‖ := norm_pos_iff.mpr hz
  -- membership helpers
  have hT : ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀, 0 ≤ v 3 := fun v hv => hT₀.trans hv.2.2.2.1
  have hadm : ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀, ‖(zTv q τL τE ρL e sL v).2‖ + ℓE * ρE / (vE / 4) ≤ ρE :=
    fun v hv => (Hd v hv).2.1
  have hu1 : ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀, ‖u1v K.chart v‖ + ℓE * ρE / vE ≤ ρE :=
    fun v hv => K.adm (v 0) (v 1) (v 2) hv.1 hv.2.1 hv.2.2.1
  -- continuity of the basic pieces
  have hchart : ContinuousOn (fun v : MatchingScheme.V => K.chart (v 0) (v 1) (v 2)) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) := by
    have hm : Continuous fun v : MatchingScheme.V => (v 0, v 1, v 2) :=
      (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))
    exact ContinuousOn.comp (g := fun p : ℝ × ℝ × ℝ => K.chart p.1 p.2.1 p.2.2)
      (f := fun v : MatchingScheme.V => (v 0, v 1, v 2)) K.cont hm.continuousOn
      (fun v hv => ⟨hv.1, hv.2.1, hv.2.2.1⟩)
  have hgBc : ContinuousOn (fun v : MatchingScheme.V => K.gB (v 0) (v 1) (v 2)) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) := by
    have hm : Continuous fun v : MatchingScheme.V => (v 0, v 1, v 2) :=
      (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))
    exact ContinuousOn.comp (g := fun p : ℝ × ℝ × ℝ => K.gB p.1 p.2.1 p.2.2)
      (f := fun v : MatchingScheme.V => (v 0, v 1, v 2)) K.gB_cont hm.continuousOn
      (fun v hv => ⟨hv.1, hv.2.1, hv.2.2.1⟩)
  have hcE : Continuous cE := EulerFrame.frame.continuous.comp (continuous_id.sub continuous_const)
  have hu1c : ContinuousOn (fun v : MatchingScheme.V => u1v K.chart v) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    continuous_fst.comp_continuousOn (hcE.comp_continuousOn hchart)
  have hs0c : ContinuousOn (fun v : MatchingScheme.V => (zTv q τL τE ρL e sL v).2) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    continuous_snd.comp_continuousOn hzc
  have hT3c : ContinuousOn (fun v : MatchingScheme.V => v 3) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    (continuous_apply 3).continuousOn
  have hadm3 : ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀, 0 ≤ v 3 ∧ ‖(zTv q τL τE ρL e sL v).2‖ + ℓE * ρE / (vE / 4) ≤ ρE ∧
      ‖u1v K.chart v‖ + ℓE * ρE / vE ≤ ρE := fun v hv => ⟨hT v hv, hadm v hv, hu1 v hv⟩
  have hSEc : ContinuousOn (fun v : MatchingScheme.V => SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v)) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    continuousOn_passS_comp hBE hT3c hs0c hu1c hadm3
  have hUEc : ContinuousOn (fun v : MatchingScheme.V => UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v)) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    continuousOn_passU_comp hBE hT3c hs0c hu1c hadm3
  have hΦc : ContinuousOn ΦE {x | ‖x‖ + ℓE * ρE / vE ≤ ρE} :=
    continuousOn_of_lip hBE.hL.le fun x hx y hy => hBE.Φlip x y hx hy
  have hΨc : ContinuousOn ΨE {y | ‖y‖ + ℓE * ρE / (vE / 4) ≤ ρE} :=
    continuousOn_of_lip hBE.hL.le fun x hx y hy => hBE.Ψlip x y hx hy
  have hΦu : ContinuousOn (fun v : MatchingScheme.V => ΦE (u1v K.chart v)) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    hΦc.comp hu1c (fun v hv => hu1 v hv)
  have hΨs : ContinuousOn (fun v : MatchingScheme.V => ΨE (zTv q τL τE ρL e sL v).2) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    hΨc.comp hs0c (fun v hv => hadm v hv)
  -- the continuity fields
  have c_zB : ContinuousOn (fun v : MatchingScheme.V =>
      bendP (State.ofVec (K.chart (v 0) (v 1) (v 2)))) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    continuous_bendP_ofVec.comp_continuousOn hchart
  have c_ℓB : ContinuousOn (fun v : MatchingScheme.V =>
      (State.ofVec (K.chart (v 0) (v 1) (v 2))).ell) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    contDiff_ell.continuous.comp_continuousOn hchart
  have c_Λ : ContinuousOn (fun v : MatchingScheme.V => lam3 ΦE (K.chart (v 0) (v 1) (v 2))) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    continuous_proj3.comp_continuousOn ((continuous_snd.comp_continuousOn
      (hcE.comp_continuousOn hchart)).sub hΦu)
  have c_zS : ContinuousOn (fun v : MatchingScheme.V =>
      bendP (State.ofVec (ptE (u1v K.chart v, SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v))))) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    (continuous_bendP_ofVec.comp continuous_ptE).comp_continuousOn (hu1c.prodMk hSEc)
  have c_ℓS : ContinuousOn (fun v : MatchingScheme.V => ellE (u1v K.chart v, SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v))) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    continuous_ell_ptE.comp_continuousOn (hu1c.prodMk hSEc)
  have c_eK : ContinuousOn (fun v : MatchingScheme.V => (SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) - ΦE (u1v K.chart v)) 3) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    continuous_proj3.comp_continuousOn (hSEc.sub hΦu)
  have c_eU : ContinuousOn (fun v : MatchingScheme.V => φ (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) - ΨE (zTv q τL τE ρL e sL v).2)) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    φ.continuous.comp_continuousOn (hUEc.sub hΨs)
  have c_δ : ContinuousOn (fun v : MatchingScheme.V => φ ((zTv q τL τE ρL e sL v).1 - ΨE (zTv q τL τE ρL e sL v).2)) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) :=
    φ.continuous.comp_continuousOn ((continuous_fst.comp_continuousOn hzc).sub hΨs)
  have c_enE : ContinuousOn (fun v : MatchingScheme.V => gam (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2)) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) := by
    intro v hv
    obtain ⟨y, -, hym, hy0, -, -⟩ := (euler_passage hBE hB.regE).choose_spec.2 (hT v hv)
      (hadm v hv) (hu1 v hv)
    have hmem := (hym 0 ⟨le_rfl, hT v hv⟩).1
    rw [hy0, frame_ptE] at hmem
    exact ContinuousAt.comp_continuousWithinAt (g := gam)
      (f := fun v : MatchingScheme.V => (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2))
      ((contDiffAt_gam (hB.regE _ hmem)).continuousAt) ((hUEc v hv).prodMk (hs0c v hv))
  have c_enL : ContinuousOn (fun v : MatchingScheme.V => gam (zTv q τL τE ρL e sL v)) (MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀) := by
    intro v hv
    have hreg := ((Hd v hv).2.2.2.2.2.2.2.2.2.2 τE ⟨hτ, le_rfl⟩).2.1
    have hpt : ptE (zTv q τL τE ρL e sL v) = transitSol τL τE (zLv q τL ρL e sL v) τE := ptE_cE _
    rw [← hpt] at hreg
    exact ContinuousAt.comp_continuousWithinAt (g := gam)
      (f := fun v : MatchingScheme.V => zTv q τL τE ρL e sL v) ((contDiffAt_gam hreg).continuousAt) (hzc v hv)
  -- the estimate fields
  have f_bend : ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀,
      ‖bendP (State.ofVec (ptE (u1v K.chart v, SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v)))) - (Real.exp (-(vE / 4) * v 3) : ℂ) *
        Complex.exp ((RestMargins.omega * v 3 : ℝ) * Complex.I) *
        bendP (State.ofVec (ptE (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2)))‖ ≤
      1 / 200 * Real.exp (-(vE / 4) * v 3) *
        (‖bendP (State.ofVec (ptE (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2)))‖ + |ellE (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2)|) :=
    fun v hv => hB.bend (hT v hv) (hadm v hv) (hu1 v hv)
  have f_z0 : ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀,
      ‖bendP (State.ofVec (ptE (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2)))‖ ≤ 2 * ‖bendP (q τE)‖ := fun v hv => by
    rw [bendP_ptE]; exact (Hd v hv).2.2.2.1
  have f_ℓ0 : ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀, |ellE (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2)| ≤ ‖bendP (q τE)‖ :=
    fun v hv => (Hd v hv).2.2.2.2.1
  have f_near : ∀ η > 0, ∃ μ₁ > 0, ∃ σ₁ : ℝ, ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀, |v 4| ≤ μ₁ → σ₁ ≤ v 5 →
      ‖bendP (State.ofVec (ptE (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2))) - bendP (q τE)‖ ≤ η := by
    intro η hη
    obtain ⟨μ₂, hμ₂, σ₁, H'⟩ := composite_z0_near hq.sol hτ hBL hP hF he hsL η hη
    exact ⟨μ₂, hμ₂, σ₁, fun v hv h4 h5 => by rw [bendP_ptE]; exact H' (v 5) (v 4) h4 h5⟩
  have f_ell : ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀, |ellE (u1v K.chart v, SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v))| ≤
      |ellE (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2)| * Real.exp (-(vE / 2) * v 3) * Real.exp (Kb * ρE) :=
    fun v hv => Hb (hT v hv) (hadm v hv) (hu1 v hv)
  have f_long : ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀, |(SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) - ΦE (u1v K.chart v)) 3| ≤
      2 * ρE * Real.exp (-(vE / 4 - 2 * ℓE) * v 3) :=
    fun v hv => (long_exit_E hBE (hT v hv) (hadm v hv) (hu1 v hv)).2
  have f_entr : ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀, |φ (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) - ΨE (zTv q τL τE ρL e sL v).2)| ≤
      2 * ρE * Real.exp (-(vE - 2 * ℓE) * v 3) :=
    fun v hv => (entr_unstable_E hBE (hT v hv) (hadm v hv) (hu1 v hv) hφ).2
  have f_enE : ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀, 0 < gam (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2) := fun v hv => (Hd v hv).2.2.2.2.2.1
  have f_enL : ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀, 0 < gam (zTv q τL τE ρL e sL v) := fun v hv => (Hd v hv).2.2.2.2.2.2.1
  have f_en : ∀ v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀, |Real.log (gam (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2)) - Real.log (gam (zTv q τL τE ρL e sL v))
      - (√6 * v 5 - vE * v 3)| ≤ H := fun v hv => (Hd v hv).2.2.2.2.2.2.2.1
  have f_budget : 1 / 200 * (2 * ‖bendP (q τE)‖ + ‖bendP (q τE)‖) ≤ ‖bendP (q τE)‖ / 40 := by
    linarith only [hzn]
  -- the scheme
  let S : MatchingScheme.Scheme :=
    { ν := vE / 4, ω := RestMargins.omega, ρ := vE / 2, bK := vE / 4 - 2 * ℓE,
      α := vE - 2 * ℓE, β := LagrangeFrame.bL - 2 * ℓL, γE := vE, γL := √6, H := H,
      ε := 1 / 200, Mz := 2 * ‖bendP (q τE)‖, Mℓ := ‖bendP (q τE)‖, Cb := K.Cb, Cℓ := K.Cℓ,
      LΛ := K.LΛ, CK := 2 * ρE, Cα := 2 * ρE, Cβ := Cβ, Kℓ := Kb * ρE, c := φ (Λ e),
      g₀ := K.g₀, zstar := bendP (q τE), Z₀ := K.Z₀, ξmax := K.ξmax, xmax := K.xmax,
      ymax := K.ymax, μmax := μmax, T₀ := T₀, S₀ := S₀,
      zB := fun ξ x y => bendP (State.ofVec (K.chart ξ x y)), gB := K.gB,
      ℓB := fun ξ x y => (State.ofVec (K.chart ξ x y)).ell,
      Λ := fun ξ x y => lam3 ΦE (K.chart ξ x y),
      zS := fun v => bendP (State.ofVec (ptE (u1v K.chart v, SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v)))),
      ℓS := fun v => ellE (u1v K.chart v, SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v)),
      eK := fun v => (SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) - ΦE (u1v K.chart v)) 3,
      z0 := fun v => bendP (State.ofVec (ptE (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2))),
      ℓ0 := fun v => ellE (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2),
      eU := fun v => φ (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) - ΨE (zTv q τL τE ρL e sL v).2),
      δ := fun v => φ ((zTv q τL τE ρL e sL v).1 - ΨE (zTv q τL τE ρL e sL v).2),
      enE := fun v => gam (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v), (zTv q τL τE ρL e sL v).2),
      enL := fun v => gam (zTv q τL τE ρL e sL v),
      ν_pos := by linarith only [hv], ω_pos := RestMargins.omega_pos,
      ν_lt_ρ := by linarith only [hv], ρ_le_two_ν := by linarith only [hv],
      bK_pos := hbK, α_pos := hα, β_pos := hβ, γE_pos := hv,
      γL_pos := LagrangeFrame.sqrt_six_pos, H_nonneg := hH, ε_nonneg := by norm_num,
      Mℓ_nonneg := norm_nonneg _, Cb_nonneg := K.Cb_nonneg, Cℓ_nonneg := K.Cℓ_nonneg,
      LΛ_nonneg := K.LΛ_nonneg, CK_nonneg := by linarith only [hρE],
      Cα_nonneg := by linarith only [hρE], Cβ_nonneg := hCβ, c_ne := hφe, g₀_pos := K.g₀_pos,
      zstar_ne := hz, Z₀_ne := K.Z₀_ne, ξmax_pos := K.ξmax_pos, xmax_pos := K.xmax_pos,
      ymax_pos := K.ymax_pos, μmax_pos := hμmax,
      cont_zB := c_zB, cont_gB := hgBc, cont_ℓB := c_ℓB, cont_Λ := c_Λ, cont_zS := c_zS,
      cont_ℓS := c_ℓS, cont_eK := c_eK, cont_eU := c_eU, cont_δ := c_δ, cont_enE := c_enE,
      cont_enL := c_enL, bend_exit := f_bend, z0_bound := f_z0, ℓ0_bound := f_ℓ0,
      bend_budget := f_budget, z0_near := f_near, ell_exit := f_ell, long_exit := f_long,
      bend_family := fun v hv => K.bend _ _ _ hv.1 hv.2.1 hv.2.2.1,
      ell_family := fun v hv => K.gB_ge _ _ _ hv.1 hv.2.1 hv.2.2.1,
      ell_expand := fun v hv => K.ell _ _ _ hv.1 hv.2.1 hv.2.2.1,
      long_pos := K.long_pos, long_neg := K.long_neg,
      long_lip := fun v hv => K.long_lip _ _ _ hv.1 hv.2.1 hv.2.2.1,
      entr_unstable := f_entr, transversal := htrv, enE_pos := f_enE, enL_pos := f_enL,
      energy := f_en }
  obtain ⟨N, hN⟩ := S.exists_solution hξ₁ hμ₁
  refine ⟨τL, τE, A₀, B₀, e, μmax, T₀, S₀, S.r, S.W, C1 + Cq, S.tau, hτ, hP, hF, he, hT₀, hS₀,
    S.r_pos,
    by positivity, S.tendsto_tau, N, fun n hn => ?_⟩
  obtain ⟨v, hvD, h1, h2, h3, h4, h5, b0, bx1, bx2, by2, bτ, bμ, bσ⟩ := hN n hn
  have hv : v ∈ MatchingScheme.dom K.ξmax K.xmax K.ymax μmax T₀ S₀ := hvD
  obtain ⟨dκ, dadm, dzC, -, -, -, -, -, dinj, dst, dtr⟩ := Hd v hv
  -- the equations E6 and E5 of `MatchingScheme.lean` give one entrance point
  have h5' : φ (UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) - ΨE (zTv q τL τE ρL e sL v).2) = φ ((zTv q τL τE ρL e sL v).1 - ΨE (zTv q τL τE ρL e sL v).2) := h5
  rw [map_sub, map_sub] at h5'
  have hUE : UEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) = (zTv q τL τE ρL e sL v).1 := dinj (by linarith only [h5']) h4
  -- E1 to E4 give the chart point as the exit point
  have hpt : ptE (u1v K.chart v, (cE (K.chart (v 0) (v 1) (v 2))).2) = K.chart (v 0) (v 1) (v 2) := by
    show ptE ((cE (K.chart (v 0) (v 1) (v 2))).1, (cE (K.chart (v 0) (v 1) (v 2))).2) = _
    rw [Prod.mk.eta]; exact ptE_cE _
  have hb : bendP (State.ofVec (ptE (u1v K.chart v, SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v)))) =
      bendP (State.ofVec (ptE (u1v K.chart v, (cE (K.chart (v 0) (v 1) (v 2))).2))) := by
    rw [hpt]; exact h2.symm
  have h1' : ((cE (K.chart (v 0) (v 1) (v 2))).2 - ΦE (u1v K.chart v)) 3 = (SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v) - ΦE (u1v K.chart v)) 3 := h1
  rw [PiLp.sub_apply, PiLp.sub_apply] at h1'
  have hl : ellE (u1v K.chart v, SEp ρE (v 3) (zTv q τL τE ρL e sL v).2 (u1v K.chart v)) = ellE (u1v K.chart v, (cE (K.chart (v 0) (v 1) (v 2))).2) := by
    show _ = (State.ofVec (ptE (u1v K.chart v, (cE (K.chart (v 0) (v 1) (v 2))).2))).ell
    rw [hpt]; exact h3.symm
  have hSE := stable_eq_of_data hb (by linarith only [h1']) hl
  have hX : 0 ≤ |v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5) := by positivity
  have hCX : C1 * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) ≤
      (C1 + Cq) * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) := by nlinarith only [hX, hCq]
  have hCX' : Cq * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) ≤
      (C1 + Cq) * (|v 4| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * v 5)) := by nlinarith only [hX, hC1]
  refine ⟨v, hv, b0, bx1, bx2, by2, bτ, bμ, bσ, dκ, dadm, hu1 v hv, dzC.trans hCX, hUE,
    by rw [hSE]; exact hpt, dst, fun t ht => ⟨(dtr t ht).1, (dtr t ht).2.1,
      (dtr t ht).2.2.trans hCX'⟩⟩

lemma ite_ge {α : Type*} {f g : ℝ → α} {b t : ℝ} (hfg : f b = g b) (ht : b ≤ t) :
    (if t ≤ b then f t else g t) = g t := by
  split_ifs with h
  · rw [le_antisymm h ht, hfg]
  · rfl

/-! ## The reduced shadowing orbit -/

/-- **The reduced shadowing orbit.** For a transversal connecting orbit `q` with slow approach to
`Eplus`, boxes with all smallness facts (`Boxes`, which exist for all small radii by
`exists_boxes`), an incoming chart at the exit of the box at `Eplus` (`ChartData`), and entrance
stable coordinates `sL` at `Lminus` with positive energy on the stable graph: for every large
winding index `n` there is one solution `Y` of `y' = fieldVec y` on `[0, σ + (τE - τL) + τ]`,
through regular states, which starts in the box at `Lminus` with stable coordinates `sL`
(exponentially close to the stable graph), follows the connecting orbit during the transit, and
ends exactly at the chart point with parameters `(ξ, x, y)`. -/
theorem exists_reduced_shadow' {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (hq : IsConnecting q ψ Δ)
    (htr : Transversal q) (hslow : SlowApproach q)
    {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}
    (hB : Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE) (K : ChartData ℓE ρE ΦE)
    {sL : LagrangeFrame.E3} (hsL : ‖sL‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL)
    (hGL : 0 < Gvec (Lminus.toVec + LagrangeFrame.frame.symm (ΨL sL, sL)))
    {ξ₁ μ₁ : ℝ} (hξ₁ : 0 < ξ₁) (hμ₁ : 0 < μ₁) :
    ∃ (τL τE : ℝ) (A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3)
      (B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2) (e : LagrangeFrame.E3) (r W C : ℝ)
      (tn : ℕ → ℝ),
      τL ≤ τE ∧
      PastEnd fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame
        (√6 / 2) ℓL ρL LL ΦL τL A₀ ∧
      FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
        (vE / 4) ℓE ρE LE ΨE τE B₀ ∧
      (∃ (uS sS : ℝ → LagrangeFrame.E3), Cone.ForwardOrbit
        (fun z => LagrangeFrame.A z.1 + (adaptedU fieldVec Lminus.toVec LagrangeFrame.frame z
          - LagrangeFrame.A z.1))
        (fun z => LagrangeFrame.D z.2 + (adaptedS fieldVec Lminus.toVec LagrangeFrame.frame z
          - LagrangeFrame.D z.2))
        (closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL) uS sS 0 ∧ sS 0 = sL ∧
        uS 0 = ΨL sL) ∧
      ‖e‖ = 1 ∧ 0 < r ∧ 0 ≤ C ∧ Tendsto tn atTop atTop ∧
      ∃ N : ℕ, ∀ n ≥ N, ∃ (ξ x y τ μ σ : ℝ) (Y : ℝ → Fin 6 → ℝ),
        -- the parameters
        |ξ| ≤ ξ₁ ∧ |ξ| ≤ K.ξmax ∧ |x| ≤ K.xmax ∧ |y| ≤ K.ymax ∧
        r / 4 * Real.exp (-(vE / 4) * τ) ≤ x ∧ x ≤ 2 * r * Real.exp (-(vE / 4) * τ) ∧
        |y| ≤ Real.exp (-((vE / 4 + vE / 2) / 2) * tn n) ∧
        |τ - tn n| ≤ Real.pi / (2 * RestMargins.omega) ∧ |μ| ≤ μ₁ ∧
        |σ - vE * tn n / √6| ≤ W / √6 ∧ 0 ≤ τ ∧ 0 ≤ σ ∧
        -- (i) one solution through regular states
        (∀ t ∈ Icc 0 (σ + (τE - τL) + τ),
          HasDerivAt Y (fieldVec (Y t)) t ∧ (State.ofVec (Y t)).Regular) ∧
        -- (ii) it ends at the chart point
        Y (σ + (τE - τL) + τ) = K.chart ξ x y ∧
        -- (iii) it starts with stable coordinates `sL`, near the stable graph at `Lminus`
        LagrangeFrame.frame (Y 0 - Lminus.toVec) = (ULp ρL σ sL ((baseL q τL).1 + μ • e), sL) ∧
        ‖ULp ρL σ sL ((baseL q τL).1 + μ • e) - ΨL sL‖ ≤
          2 * ρL * Real.exp (-(√6 / 2 - 2 * ℓL) * σ) ∧
        -- (v) the three pieces
        (∀ t ∈ Icc 0 σ, LagrangeFrame.frame (Y t - Lminus.toVec) ∈
          closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL) ∧
        LagrangeFrame.frame (Y σ - Lminus.toVec) =
          ((baseL q τL).1 + μ • e, SL ρL σ sL ((baseL q τL).1 + μ • e)) ∧
        (∀ t ∈ Icc σ (σ + (τE - τL)), ‖Y t - (q (t + (τL - σ))).toVec‖ ≤
          C * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ))) ∧
        EulerFrame.frame (Y (σ + (τE - τL)) - Eplus.toVec) = zT q τL τE ρL e sL σ μ ∧
        ‖zT q τL τE ρL e sL σ μ - baseE q τE‖ ≤ C * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ)) ∧
        (∀ t ∈ Icc (σ + (τE - τL)) (σ + (τE - τL) + τ), EulerFrame.frame (Y t - Eplus.toVec) ∈
          closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE) ∧
        -- additional facts for the rotation bookkeeping
        ((LagrangeFrame.frame (Y σ - Lminus.toVec)).1 = (baseL q τL).1 + μ • e ∧
        ‖EulerFrame.frame (Y (σ + (τE - τL)) - Eplus.toVec) - baseE q τE‖ ≤
          C * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ)) ∧
        ‖(EulerFrame.frame (Y (σ + (τE - τL) + τ) - Eplus.toVec)).1‖ + ℓE * ρE / vE ≤ ρE ∧
        ‖(baseL q τL).1 + μ • e‖ + ℓL * ρL / (√6 / 2) ≤ ρL ∧
        ‖(zT q τL τE ρL e sL σ μ).2‖ + ℓE * ρE / (vE / 4) ≤ ρE) := by
  obtain ⟨τL, τE, A₀, B₀, e, μmax, T₀, S₀, r, W, C, tn, hτ, hP, hF, he, hT₀, hS₀, hr, hC, htn,
    N, hN⟩ := exists_scheme_solution hq htr hslow hB K hsL hGL hξ₁ hμ₁
  obtain ⟨HL, -, HLp⟩ := lagrange_passage hB.hBL hB.regL
  obtain ⟨HE, -, HEp⟩ := euler_passage hB.hBE hB.regE
  obtain ⟨uS, sS, oS, hsS, huS⟩ := hB.hBL.entrance_ex sL hsL
  refine ⟨τL, τE, A₀, B₀, e, r, W, C, tn, hτ, hP, hF, ⟨uS, sS, oS, hsS, huS⟩, he, hr, hC, htn,
    N, fun n hn => ?_⟩
  obtain ⟨v, hv, b0, bx1, bx2, by2, bτ, bμ, bσ, dκ, dadm, du1, dz, hUE, hpt, dst, dtr⟩ :=
    hN n hn
  have hτ0 : 0 ≤ v 3 := hT₀.trans hv.2.2.2.1
  have hσ0 : 0 ≤ v 5 := hS₀.trans hv.2.2.2.2.2
  obtain ⟨yL, hyL, hyLm, hyL0, hyLσ, -⟩ :=
    HLp (s₀ := sL) (κ := (baseL q τL).1 + v 4 • e) hσ0 hsL dκ
  obtain ⟨yE, hyE, hyEm, hyE0, hyEτ, -⟩ := HEp hτ0 dadm du1
  obtain ⟨tB, htB⟩ : ∃ t, t = v 5 + (τE - τL) := ⟨_, rfl⟩
  have hσB : v 5 ≤ tB := by rw [htB]; linarith only [hτ]
  -- the transit piece
  obtain ⟨f2, hf2d⟩ : ∃ f : ℝ → Fin 6 → ℝ, f = fun t => transitSol τL τE (zLv q τL ρL e sL v) (t + (τL - v 5)) := ⟨_, rfl⟩
  have hf2 : ∀ t ∈ Icc (v 5) tB, HasDerivAt f2 (fieldVec (f2 t)) t := by
    intro t ht
    rw [hf2d]
    exact shift_sol (c := τL - v 5) (fun t ht => (dtr t ht).1) t
      ⟨by linarith only [ht.1], by linarith only [ht.2, htB]⟩
  -- the passage at `Eplus`
  obtain ⟨f3, hf3d⟩ : ∃ f : ℝ → Fin 6 → ℝ, f = fun t => yE (t + -tB) := ⟨_, rfl⟩
  have hf3 : ∀ t ∈ Icc tB (tB + v 3), HasDerivAt f3 (fieldVec (f3 t)) t := by
    intro t ht
    rw [hf3d]
    exact shift_sol (c := -tB) hyE t ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  have hTE : tB + (τL - v 5) = τE := by rw [htB]; ring
  have J23 : f2 tB = f3 tB := by
    rw [hf2d, hf3d]
    show transitSol τL τE (zLv q τL ρL e sL v) (tB + (τL - v 5)) = yE (tB + -tB)
    rw [hTE, show tB + -tB = 0 by ring, hyE0, hUE, Prod.mk.eta]
    exact (ptE_cE (transitSol τL τE (zLv q τL ρL e sL v) τE)).symm
  obtain ⟨g, hgd⟩ : ∃ g : ℝ → Fin 6 → ℝ, g = fun t => if t ≤ tB then f2 t else f3 t :=
    ⟨_, rfl⟩
  have hg : ∀ t ∈ Icc (v 5) (tB + v 3), HasDerivAt g (fieldVec (g t)) t := by
    rw [hgd]; exact glue_sol hf2 hf3 J23
  have J1 : yL (v 5) = g (v 5) := by
    rw [hgd]
    show yL (v 5) = if v 5 ≤ tB then f2 (v 5) else f3 (v 5)
    rw [if_pos hσB, hf2d]
    show yL (v 5) = transitSol τL τE (zLv q τL ρL e sL v) (v 5 + (τL - v 5))
    rw [show v 5 + (τL - v 5) = τL by ring, dst, hyLσ]
  obtain ⟨Y, hYd⟩ : ∃ Y : ℝ → Fin 6 → ℝ, Y = fun t => if t ≤ v 5 then yL t else g t :=
    ⟨_, rfl⟩
  have hY : ∀ t ∈ Icc 0 (tB + v 3), HasDerivAt Y (fieldVec (Y t)) t := by
    rw [hYd]; exact glue_sol hyL hg J1
  -- the values of `Y` on the three pieces
  have hYL : ∀ t, t ≤ v 5 → Y t = yL t := fun t ht => by rw [hYd]; exact if_pos ht
  have hYM : ∀ t, v 5 ≤ t → t ≤ tB → Y t = transitSol τL τE (zLv q τL ρL e sL v) (t + (τL - v 5)) := fun t h1 h2 => by
    rw [hYd]
    show (if t ≤ v 5 then yL t else g t) = _
    rw [ite_ge J1 h1, hgd]
    show (if t ≤ tB then f2 t else f3 t) = _
    rw [if_pos h2, hf2d]
  have hYR : ∀ t, tB ≤ t → Y t = yE (t + -tB) := fun t h1 => by
    rw [hYd]
    show (if t ≤ v 5 then yL t else g t) = _
    rw [ite_ge J1 (hσB.trans h1), hgd]
    show (if t ≤ tB then f2 t else f3 t) = _
    rw [ite_ge J23 h1, hf3d]
  have hreg : ∀ t ∈ Icc 0 (tB + v 3), (State.ofVec (Y t)).Regular := by
    intro t ht
    by_cases h1 : t ≤ v 5
    · rw [hYL t h1]; exact (hyLm t ⟨ht.1, h1⟩).2
    by_cases h2 : t ≤ tB
    · rw [hYM t (le_of_not_ge h1) h2]
      exact (dtr _ ⟨by linarith only [h1, le_of_not_ge h1],
        by linarith only [h2, htB]⟩).2.1
    · rw [hYR t (le_of_not_ge h2)]
      exact (hyEm _ ⟨by linarith only [le_of_not_ge h2],
        by linarith only [ht.2]⟩).2
  subst htB
  have hend : Y (v 5 + (τE - τL) + v 3) = K.chart (v 0) (v 1) (v 2) := by
    rw [hYR _ (by linarith only [hτ0]),
      show v 5 + (τE - τL) + v 3 + -(v 5 + (τE - τL)) = v 3 by ring, hyEτ]
    exact hpt
  have hσfr : LagrangeFrame.frame (Y (v 5) - Lminus.toVec) = zLv q τL ρL e sL v := by
    rw [hYL _ le_rfl, hyLσ]
    show LagrangeFrame.frame (Lminus.toVec + LagrangeFrame.frame.symm (zLv q τL ρL e sL v) - Lminus.toVec) = _
    rw [add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply]
  have hBfr : EulerFrame.frame (Y (v 5 + (τE - τL)) - Eplus.toVec) = zT q τL τE ρL e sL (v 5) (v 4) := by
    rw [hYM _ hσB le_rfl, hTE]
    rfl
  refine ⟨v 0, v 1, v 2, v 3, v 4, v 5, Y, b0, hv.1, hv.2.1, hv.2.2.1, bx1, bx2, by2, bτ, bμ, bσ,
    hτ0, hσ0, fun t ht => ⟨hY t ht, hreg t ht⟩, ?_, ?_,
    lagrange_entrance hB.hBL hσ0 hsL dκ, ?_, hσfr, ?_, hBfr, dz, ?_,
    by rw [hσfr], by rw [hBfr]; exact dz,
    by rw [hend]; exact K.adm _ _ _ hv.1 hv.2.1 hv.2.2.1, dκ, dadm⟩
  · exact hend
  · rw [hYL 0 hσ0, hyL0, add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply]
  · intro t ht
    rw [hYL t ht.2]
    exact (hyLm t ht).1
  · intro t ht
    rw [hYM t ht.1 ht.2]
    exact (dtr _ ⟨by linarith only [ht.1], by linarith only [ht.2]⟩).2.2
  · intro t ht
    rw [hYR t ht.1]
    exact (hyEm _ ⟨by linarith only [ht.1], by linarith only [ht.2]⟩).1


/-- **The reduced shadowing orbit** (the form without the additional bookkeeping facts of
`exists_reduced_shadow'`). -/
theorem exists_reduced_shadow {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (hq : IsConnecting q ψ Δ)
    (htr : Transversal q) (hslow : SlowApproach q)
    {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}
    (hB : Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE) (K : ChartData ℓE ρE ΦE)
    {sL : LagrangeFrame.E3} (hsL : ‖sL‖ + ℓL * ρL / LagrangeFrame.bL ≤ ρL)
    (hGL : 0 < Gvec (Lminus.toVec + LagrangeFrame.frame.symm (ΨL sL, sL)))
    {ξ₁ μ₁ : ℝ} (hξ₁ : 0 < ξ₁) (hμ₁ : 0 < μ₁) :
    ∃ (τL τE : ℝ) (e : LagrangeFrame.E3) (r W C : ℝ) (tn : ℕ → ℝ),
      τL ≤ τE ∧ ‖e‖ = 1 ∧ 0 < r ∧ 0 ≤ C ∧ Tendsto tn atTop atTop ∧
      ∃ N : ℕ, ∀ n ≥ N, ∃ (ξ x y τ μ σ : ℝ) (Y : ℝ → Fin 6 → ℝ),
        -- the parameters
        |ξ| ≤ ξ₁ ∧ |ξ| ≤ K.ξmax ∧ |x| ≤ K.xmax ∧ |y| ≤ K.ymax ∧
        r / 4 * Real.exp (-(vE / 4) * τ) ≤ x ∧ x ≤ 2 * r * Real.exp (-(vE / 4) * τ) ∧
        |y| ≤ Real.exp (-((vE / 4 + vE / 2) / 2) * tn n) ∧
        |τ - tn n| ≤ Real.pi / (2 * RestMargins.omega) ∧ |μ| ≤ μ₁ ∧
        |σ - vE * tn n / √6| ≤ W / √6 ∧ 0 ≤ τ ∧ 0 ≤ σ ∧
        -- (i) one solution through regular states
        (∀ t ∈ Icc 0 (σ + (τE - τL) + τ),
          HasDerivAt Y (fieldVec (Y t)) t ∧ (State.ofVec (Y t)).Regular) ∧
        -- (ii) it ends at the chart point
        Y (σ + (τE - τL) + τ) = K.chart ξ x y ∧
        -- (iii) it starts with stable coordinates `sL`, near the stable graph at `Lminus`
        LagrangeFrame.frame (Y 0 - Lminus.toVec) = (ULp ρL σ sL ((baseL q τL).1 + μ • e), sL) ∧
        ‖ULp ρL σ sL ((baseL q τL).1 + μ • e) - ΨL sL‖ ≤
          2 * ρL * Real.exp (-(√6 / 2 - 2 * ℓL) * σ) ∧
        -- (v) the three pieces
        (∀ t ∈ Icc 0 σ, LagrangeFrame.frame (Y t - Lminus.toVec) ∈
          closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL) ∧
        LagrangeFrame.frame (Y σ - Lminus.toVec) =
          ((baseL q τL).1 + μ • e, SL ρL σ sL ((baseL q τL).1 + μ • e)) ∧
        (∀ t ∈ Icc σ (σ + (τE - τL)), ‖Y t - (q (t + (τL - σ))).toVec‖ ≤
          C * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ))) ∧
        EulerFrame.frame (Y (σ + (τE - τL)) - Eplus.toVec) = zT q τL τE ρL e sL σ μ ∧
        ‖zT q τL τE ρL e sL σ μ - baseE q τE‖ ≤ C * (|μ| + Real.exp (-(LagrangeFrame.bL - 2 * ℓL) * σ)) ∧
        (∀ t ∈ Icc (σ + (τE - τL)) (σ + (τE - τL) + τ), EulerFrame.frame (Y t - Eplus.toVec) ∈
          closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE) := by
  obtain ⟨τL, τE, -, -, e, r, W, C, tn, hτ, -, -, -, he, hr, hC, htn, N, hN⟩ :=
    exists_reduced_shadow' hq htr hslow hB K hsL hGL hξ₁ hμ₁
  refine ⟨τL, τE, e, r, W, C, tn, hτ, he, hr, hC, htn, N, fun n hn => ?_⟩
  obtain ⟨ξ, x, y, τ, μ, σ, Y, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, -⟩ := hN n hn
  exact ⟨ξ, x, y, τ, μ, σ, Y, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22⟩

end

end CollinearScattering.ReducedShadow
