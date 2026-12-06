import CollinearScattering.TransitRank
import CollinearScattering.ManifoldInterface
import CollinearScattering.PassageMaps
import CollinearScattering.LagrangeRestData
import CollinearScattering.CollinearSign

/-!
# The connecting orbit in the two adapted boxes, with its tangent data

`Box F p W A D a b ℓ L ρ Φ Ψ` collects, for the rest point `p` of `y' = F y` in the adapted
coordinates `W`, everything that the passage maps, the manifold derivative theorems and the
transit rank need on the closed ball of radius `ρ`: the rest data, the gap inequalities, the
continuity of the blocks `DuOf`, `DsOf` of the derivative, the unstable graph `s = Φ u` and the
stable graph `u = Ψ s` with their existence, uniqueness and Lipschitz properties (Lipschitz
constant `L`).

* `box_of_restData`: the abstract constructor.
* `setup_Lminus`, `setup_Eplus`: for every prescribed `L₀ > 0` there are `ℓ` and `L ≤ L₀` and a
  radius `ρ₁ > 0` such that a box exists on every ball of radius `0 < ρ ≤ ρ₁`.
* `PastEnd`, `FutureEnd`: an orbit `y` after the shift `τ₁` as a backward (forward) orbit in a
  box, with base point strictly inside the open base, on the graph, with the derivative of the
  graph there and `PastData` (`FutureData`).
* `connecting_data`: for a connecting orbit and two boxes, the two ends.
* `transit_rank_of_boxes`: the rank statement of `TransitRank.transit_rank` for a transversal
  connecting orbit, in two given boxes.
* `transit_rank_connecting`: the same with the boxes produced by `setup_Lminus`, `setup_Eplus`.
-/

namespace CollinearScattering.ConnectingData

open Set Filter Topology Module
open CollinearScattering.TransitRank
open CollinearScattering.Reduced
open scoped RealInnerProductSpace

/-! ### The gap inequalities -/

/-- With `ℓ = min a b * L / 4` and `0 < L ≤ 1` all the gap inequalities hold. -/
lemma gap_choice {a b L ℓ : ℝ} (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (hL1 : L ≤ 1)
    (hℓ : ℓ = min a b * L / 4) :
    0 < ℓ ∧ 4 * ℓ ≤ a + b ∧ 2 * ℓ < a ∧ 2 * ℓ < b ∧
      ℓ < (b - ℓ) * L ∧ ℓ * L < a - ℓ ∧ ℓ < (a - ℓ) * L ∧ ℓ * L < b - ℓ := by
  have hm : 0 < min a b := lt_min ha hb
  have hma : min a b ≤ a := min_le_left _ _
  have hmb : min a b ≤ b := min_le_right _ _
  have hmL : 0 < min a b * L := mul_pos hm hL
  have hmL1 : min a b * L ≤ min a b := by
    have := mul_le_mul_of_nonneg_left hL1 hm.le
    linarith
  have hmLL : min a b * L * L ≤ min a b * L := by
    have := mul_le_mul_of_nonneg_left hL1 hmL.le
    linarith
  have haL : min a b * L ≤ a * L := mul_le_mul_of_nonneg_right hma hL.le
  have hbL : min a b * L ≤ b * L := mul_le_mul_of_nonneg_right hmb hL.le
  subst hℓ
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · have e : (b - min a b * L / 4) * L = b * L - min a b * L * L / 4 := by ring
    rw [e]; linarith
  · have e : min a b * L / 4 * L = min a b * L * L / 4 := by ring
    rw [e]; linarith
  · have e : (a - min a b * L / 4) * L = a * L - min a b * L * L / 4 := by ring
    rw [e]; linarith
  · have e : min a b * L / 4 * L = min a b * L * L / 4 := by ring
    rw [e]; linarith

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-! ### Continuity of the blocks of the derivative -/

/-- If the derivative of the field is continuous at `p + W⁻¹ z`, the two blocks of the derivative
of the adapted field are continuous at `z`. -/
lemma continuousAt_DuOf_DsOf {F : E → E} {p : E} {W : E ≃L[ℝ] X × Y} {z : X × Y}
    (h : ContinuousAt (fderiv ℝ F) (p + W.symm z)) :
    ContinuousAt (DuOf F p W) z ∧ ContinuousAt (DsOf F p W) z := by
  have hg : ContinuousAt (fun z : X × Y => p + W.symm z) z :=
    (continuous_const.add W.symm.continuous).continuousAt
  have hM : ContinuousAt (fun z : X × Y => fderiv ℝ F (p + W.symm z)) z :=
    ContinuousAt.comp (g := fderiv ℝ F) (f := fun z : X × Y => p + W.symm z) h hg
  have hu : Continuous fun M : E →L[ℝ] E => (ContinuousLinearMap.fst ℝ X Y).comp
      ((W : E →L[ℝ] X × Y).comp (M.comp (W.symm : X × Y →L[ℝ] E))) :=
    ((continuous_id.clm_comp_const _).const_clm_comp _).const_clm_comp _
  have hs : Continuous fun M : E →L[ℝ] E => (ContinuousLinearMap.snd ℝ X Y).comp
      ((W : E →L[ℝ] X × Y).comp (M.comp (W.symm : X × Y →L[ℝ] E))) :=
    ((continuous_id.clm_comp_const _).const_clm_comp _).const_clm_comp _
  exact ⟨hu.continuousAt.comp hM, hs.continuousAt.comp hM⟩

lemma continuousOn_DuOf_DsOf {F : E → E} {p : E} {W : E ≃L[ℝ] X × Y} {S : Set (X × Y)}
    (h : ∀ z ∈ S, ContinuousAt (fderiv ℝ F) (p + W.symm z)) :
    ContinuousOn (DuOf F p W) S ∧ ContinuousOn (DsOf F p W) S :=
  ⟨fun z hz => (continuousAt_DuOf_DsOf (h z hz)).1.continuousWithinAt,
    fun z hz => (continuousAt_DuOf_DsOf (h z hz)).2.continuousWithinAt⟩

/-! ### The box at a rest point -/

/-- **The box at a rest point.** Everything used near the rest point `p` (adapted coordinates
`W`, reference blocks `A`, `D` with rates `a`, `b`, remainder `ℓ`) on the closed ball of radius
`ρ`: rest data, gap inequalities, continuity of the derivative blocks, the unstable graph
`s = Φ u` and the stable graph `u = Ψ s` with Lipschitz constant `L`, in the forms of the manifold
theorems (`Perron.exists_unstable_manifold_of_fderiv`, `Perron.exists_stable_manifold_of_fderiv`).
The forms needed by `PassageBVP.passage_exit_near_graph` and `passage_entrance_near_graph` are
`Box.exit_ex`, `Box.entrance_ex`; the passage hypothesis is `Box.hyp`. -/
structure Box (F : E → E) (p : E) (W : E ≃L[ℝ] X × Y) (A : X →L[ℝ] X) (D : Y →L[ℝ] Y)
    (a b ℓ L ρ : ℝ) (Φ : X → Y) (Ψ : Y → X) : Prop where
  rest : RestData (adaptedU F p W) (adaptedS F p W) A D (DuOf F p W) (DsOf F p W) a b ℓ ρ
  hρ : 0 < ρ
  hℓ : 0 < ℓ
  gap4 : 4 * ℓ ≤ a + b
  gapa : 2 * ℓ < a
  gapb : 2 * ℓ < b
  hL : 0 < L
  hLu1 : ℓ < (b - ℓ) * L
  hLu2 : ℓ * L < a - ℓ
  hLs1 : ℓ < (a - ℓ) * L
  hLs2 : ℓ * L < b - ℓ
  hDu : ContinuousOn (DuOf F p W) (Metric.closedBall (0 : X × Y) ρ)
  hDs : ContinuousOn (DsOf F p W) (Metric.closedBall (0 : X × Y) ρ)
  Φex : ∀ x : X, ‖x‖ + ℓ * ρ / a ≤ ρ → ∃ (u : ℝ → X) (s : ℝ → Y),
    Cone.BackwardOrbit (adaptedU F p W) (adaptedS F p W) (Metric.closedBall (0 : X × Y) ρ)
      u s 0 ∧ u 0 = x ∧ s 0 = Φ x
  Φuniq : ∀ (u : ℝ → X) (s : ℝ → Y),
    Cone.BackwardOrbit (adaptedU F p W) (adaptedS F p W) (Metric.closedBall (0 : X × Y) ρ)
      u s 0 → ‖u 0‖ + ℓ * ρ / a ≤ ρ →
    s 0 = Φ (u 0) ∧ (∀ t ≤ 0, ‖s t‖ ≤ L * ‖u t‖) ∧
      ∀ t ≤ 0, ‖u t‖ ≤ ‖u 0‖ * Real.exp ((a - ℓ - ℓ * L) * (t - 0))
  Φlip : ∀ x x' : X, ‖x‖ + ℓ * ρ / a ≤ ρ → ‖x'‖ + ℓ * ρ / a ≤ ρ →
    ‖Φ x - Φ x'‖ ≤ L * ‖x - x'‖
  Φzero : Φ 0 = 0
  Ψex : ∀ y : Y, ‖y‖ + ℓ * ρ / b ≤ ρ → ∃ (u : ℝ → X) (s : ℝ → Y),
    Cone.ForwardOrbit (adaptedU F p W) (adaptedS F p W) (Metric.closedBall (0 : X × Y) ρ)
      u s 0 ∧ s 0 = y ∧ u 0 = Ψ y
  Ψuniq : ∀ (u : ℝ → X) (s : ℝ → Y),
    Cone.ForwardOrbit (adaptedU F p W) (adaptedS F p W) (Metric.closedBall (0 : X × Y) ρ)
      u s 0 → ‖s 0‖ + ℓ * ρ / b ≤ ρ →
    u 0 = Ψ (s 0) ∧ (∀ t ≥ 0, ‖u t‖ ≤ L * ‖s t‖) ∧
      ∀ t ≥ 0, ‖s t‖ ≤ ‖s 0‖ * Real.exp (-(b - ℓ - ℓ * L) * t)
  Ψlip : ∀ y y' : Y, ‖y‖ + ℓ * ρ / b ≤ ρ → ‖y'‖ + ℓ * ρ / b ≤ ρ →
    ‖Ψ y - Ψ y'‖ ≤ L * ‖y - y'‖
  Ψzero : Ψ 0 = 0

variable {F : E → E} {p : E} {W : E ≃L[ℝ] X × Y} {A : X →L[ℝ] X} {D : Y →L[ℝ] Y}
  {a b ℓ L ρ : ℝ} {Φ : X → Y} {Ψ : Y → X}

/-- The passage hypothesis (`Perron.Hyp`, the `Hyp` of `PassageBVP` and `PassageMaps`) with the
remainders `Nu z = adaptedU F p W z - A z.1`, `Ns z = adaptedS F p W z - D z.2`. -/
theorem Box.hyp [CompleteSpace X] [CompleteSpace Y] (h : Box F p W A D a b ℓ L ρ Φ Ψ) :
    Perron.Hyp A D (fun z => adaptedU F p W z - A z.1) (fun z => adaptedS F p W z - D z.2)
      a b ℓ ρ :=
  h.rest.hyp

/-- The existence clause of the unstable graph in the form of `passage_exit_near_graph`. -/
theorem Box.exit_ex [CompleteSpace X] [CompleteSpace Y] (h : Box F p W A D a b ℓ L ρ Φ Ψ) :
    ∀ u₀ : X, ‖u₀‖ + ℓ * ρ / a ≤ ρ → ∃ (u : ℝ → X) (s : ℝ → Y),
      Cone.BackwardOrbit (fun z => A z.1 + (adaptedU F p W z - A z.1))
        (fun z => D z.2 + (adaptedS F p W z - D z.2))
        (Metric.closedBall (0 : X × Y) ρ) u s 0 ∧ u 0 = u₀ ∧ s 0 = Φ u₀ := by
  rw [Perron.field_eq_u, Perron.field_eq_s]
  exact h.Φex

/-- The existence clause of the stable graph in the form of `passage_entrance_near_graph`. -/
theorem Box.entrance_ex [CompleteSpace X] [CompleteSpace Y] (h : Box F p W A D a b ℓ L ρ Φ Ψ) :
    ∀ s₀ : Y, ‖s₀‖ + ℓ * ρ / b ≤ ρ → ∃ (u : ℝ → X) (s : ℝ → Y),
      Cone.ForwardOrbit (fun z => A z.1 + (adaptedU F p W z - A z.1))
        (fun z => D z.2 + (adaptedS F p W z - D z.2))
        (Metric.closedBall (0 : X × Y) ρ) u s 0 ∧ s 0 = s₀ ∧ u 0 = Ψ s₀ := by
  rw [Perron.field_eq_u, Perron.field_eq_s]
  exact h.Ψex

/-- **Exit estimate in the box.** A passage of duration `T` leaves within
`2 ρ exp(-(b - 2ℓ) T)` of the unstable graph. -/
theorem Box.exit_near_graph [CompleteSpace X] [CompleteSpace Y]
    (h : Box F p W A D a b ℓ L ρ Φ Ψ) {T : ℝ} (hT : 0 ≤ T) {u : ℝ → X} {s : ℝ → Y}
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (A (u t) + (adaptedU F p W (u t, s t) - A (u t, s t).1)) t)
    (hs : ∀ t ∈ Icc 0 T, HasDerivAt s (D (s t) + (adaptedS F p W (u t, s t) - D (u t, s t).2)) t)
    (hm : ∀ t ∈ Icc 0 T, (u t, s t) ∈ Metric.closedBall (0 : X × Y) ρ)
    (huT : ‖u T‖ + ℓ * ρ / a ≤ ρ) :
    ‖s T - Φ (u T)‖ ≤ 2 * ρ * Real.exp (-(b - 2 * ℓ) * T) :=
  PassageBVP.passage_exit_near_graph h.hyp h.gap4 hT h.exit_ex hu hs hm huT

/-- **Entrance estimate in the box.** A passage of duration `T` enters within
`2 ρ exp(-(a - 2ℓ) T)` of the stable graph. -/
theorem Box.entrance_near_graph [CompleteSpace X] [CompleteSpace Y]
    (h : Box F p W A D a b ℓ L ρ Φ Ψ) {T : ℝ} (hT : 0 ≤ T) {u : ℝ → X} {s : ℝ → Y}
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (A (u t) + (adaptedU F p W (u t, s t) - A (u t, s t).1)) t)
    (hs : ∀ t ∈ Icc 0 T, HasDerivAt s (D (s t) + (adaptedS F p W (u t, s t) - D (u t, s t).2)) t)
    (hm : ∀ t ∈ Icc 0 T, (u t, s t) ∈ Metric.closedBall (0 : X × Y) ρ)
    (hs0 : ‖s 0‖ + ℓ * ρ / b ≤ ρ) :
    ‖u 0 - Ψ (s 0)‖ ≤ 2 * ρ * Real.exp (-(a - 2 * ℓ) * T) :=
  PassageBVP.passage_entrance_near_graph h.hyp h.gap4 hT h.entrance_ex hu hs hm hs0

/-- **Constructing a box** from rest data, the gap inequalities, and continuity of the
derivative of the field over the ball. -/
theorem box_of_restData [CompleteSpace X] [CompleteSpace Y]
    (hrest : RestData (adaptedU F p W) (adaptedS F p W) A D (DuOf F p W) (DsOf F p W) a b ℓ ρ)
    (hρ : 0 < ρ) (hℓ : 0 < ℓ) (g4 : 4 * ℓ ≤ a + b) (ga : 2 * ℓ < a) (gb : 2 * ℓ < b)
    (hL : 0 < L) (hu1 : ℓ < (b - ℓ) * L) (hu2 : ℓ * L < a - ℓ) (hs1 : ℓ < (a - ℓ) * L)
    (hs2 : ℓ * L < b - ℓ)
    (hcont : ∀ z ∈ Metric.closedBall (0 : X × Y) ρ, ContinuousAt (fderiv ℝ F) (p + W.symm z)) :
    ∃ (Φ : X → Y) (Ψ : Y → X), Box F p W A D a b ℓ L ρ Φ Ψ := by
  obtain ⟨Φ, hex, huniq, hlip, h0⟩ := Perron.exists_unstable_manifold_of_fderiv
    (gu := adaptedU F p W) (gs := adaptedS F p W) (A := A) (D := D) hrest.hyp hL hu1 hu2
  obtain ⟨Ψ, hex', huniq', hlip', h0'⟩ := Perron.exists_stable_manifold_of_fderiv
    (gu := adaptedU F p W) (gs := adaptedS F p W) (A := A) (D := D) hrest.hyp hL hs1 hs2
  obtain ⟨hDu, hDs⟩ := continuousOn_DuOf_DsOf hcont
  exact ⟨Φ, Ψ, hrest, hρ, hℓ, g4, ga, gb, hL, hu1, hu2, hs1, hs2, hDu, hDs, hex, huniq, hlip, h0,
    hex', huniq', hlip', h0'⟩

/-! ### The two ends of an orbit in a box -/

/-- **The past end.** After the shift `τ₁` the curve `y` is a backward orbit in the box, its
base point is strictly inside the open base and on the unstable graph, `A₀` is the derivative of
the graph there (norm at most `L`), and `PastData` holds. -/
structure PastEnd (F : E → E) (y : ℝ → E) (p : E) (W : E ≃L[ℝ] X × Y) (a ℓ ρ L : ℝ)
    (Φ : X → Y) (τ₁ : ℝ) (A₀ : X →L[ℝ] Y) : Prop where
  orbit : Cone.BackwardOrbit (adaptedU F p W) (adaptedS F p W)
    (Metric.closedBall (0 : X × Y) ρ)
    (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2) 0
  strict : ‖(W (y τ₁ - p)).1‖ + ℓ * ρ / a < ρ
  graph : (W (y τ₁ - p)).2 = Φ (W (y τ₁ - p)).1
  deriv : HasFDerivAt Φ A₀ (W (y τ₁ - p)).1
  norm : ‖A₀‖ ≤ L
  data : PastData F y p W τ₁ A₀

/-- **The future end.** After the shift `τ₁` the curve `y` is a forward orbit in the box, its
base point is strictly inside the open base and on the stable graph, `B₀` is the derivative of
the graph there (norm at most `L`), and `FutureData` holds. -/
structure FutureEnd (F : E → E) (y : ℝ → E) (p : E) (W : E ≃L[ℝ] X × Y) (b ℓ ρ L : ℝ)
    (Ψ : Y → X) (τ₁ : ℝ) (B₀ : Y →L[ℝ] X) : Prop where
  orbit : Cone.ForwardOrbit (adaptedU F p W) (adaptedS F p W)
    (Metric.closedBall (0 : X × Y) ρ)
    (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2) 0
  strict : ‖(W (y τ₁ - p)).2‖ + ℓ * ρ / b < ρ
  graph : (W (y τ₁ - p)).1 = Ψ (W (y τ₁ - p)).2
  deriv : HasFDerivAt Ψ B₀ (W (y τ₁ - p)).2
  norm : ‖B₀‖ ≤ L
  data : FutureData F y p W τ₁ B₀

/-- The inner ℝ radius `(ρ - ℓ ρ / a) / 2` is positive. -/
lemma inner_pos {a ℓ ρ : ℝ} (ha : 0 < a) (hℓa : ℓ < a) (hρ : 0 < ρ) :
    0 < (ρ - ℓ * ρ / a) / 2 := by
  have h : ℓ * ρ / a < ρ := by
    rw [div_lt_iff₀ ha]
    nlinarith
  linarith

/-- A point of the inner ℝ ball is strictly inside the open base. -/
lemma strict_of_inner {a ℓ ρ x : ℝ} (ha : 0 < a) (hℓa : ℓ < a) (hρ : 0 < ρ)
    (hx : x ≤ (ρ - ℓ * ρ / a) / 2) : x + ℓ * ρ / a < ρ := by
  have h : ℓ * ρ / a < ρ := by
    rw [div_lt_iff₀ ha]
    nlinarith
  linarith

/-- **The past end from an orbit in the inner ℝ ball.** -/
theorem Box.pastEnd [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (h : Box F p W A D a b ℓ L ρ Φ Ψ) {y : ℝ → E} {τ₁ : ℝ}
    (o : Cone.BackwardOrbit (adaptedU F p W) (adaptedS F p W)
      (Metric.closedBall (0 : X × Y) ((ρ - ℓ * ρ / a) / 2))
      (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2) 0) :
    ∃ A₀ : X →L[ℝ] Y, PastEnd F y p W a ℓ ρ L Φ τ₁ A₀ := by
  have hsub : Metric.closedBall (0 : X × Y) ((ρ - ℓ * ρ / a) / 2)
      ⊆ Metric.closedBall (0 : X × Y) ρ := by
    refine Metric.closedBall_subset_closedBall ?_
    have := strict_of_inner (x := (ρ - ℓ * ρ / a) / 2) h.rest.ha h.rest.hℓa h.hρ le_rfl
    have h2 : 0 ≤ ℓ * ρ / a := div_nonneg (mul_nonneg h.hℓ.le h.hρ.le) h.rest.ha.le
    linarith
  have o' : Cone.BackwardOrbit (adaptedU F p W) (adaptedS F p W)
      (Metric.closedBall (0 : X × Y) ρ)
      (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2) 0 :=
    ⟨o.du, o.ds, fun t ht => hsub (o.mem t ht)⟩
  have hm0 := o.mem 0 le_rfl
  simp only [zero_add, mem_closedBall_zero_iff] at hm0
  have hn : ‖(W (y τ₁ - p)).1‖ ≤ (ρ - ℓ * ρ / a) / 2 := (norm_fst_le _).trans hm0
  have hstrict : ‖(W (y τ₁ - p)).1‖ + ℓ * ρ / a < ρ :=
    strict_of_inner h.rest.ha h.rest.hℓa h.hρ hn
  have hstrict' : ‖(W (y (0 + τ₁) - p)).1‖ + ℓ * ρ / a < ρ := by
    rw [zero_add]; exact hstrict
  obtain ⟨A₀, hFD, hnorm, hP⟩ := exists_pastData (F := F) (y := y) (Φ := Φ) (τ₁ := τ₁)
    (hd := h.rest) (hDu := h.hDu) (hDs := h.hDs) (hL := h.hL) (hL1 := h.hLu1) (hL2 := h.hLu2)
    (hex := h.Φex) (huniq := h.Φuniq) (hlip := h.Φlip) (o₀ := o') (hu₀ := hstrict')
  rw [zero_add] at hFD
  have hg := (h.Φuniq _ _ o' (by simp only [zero_add]; exact hstrict.le)).1
  simp only [zero_add] at hg
  exact ⟨A₀, o', hstrict, hg, hFD, hnorm, hP⟩

/-- **The future end from an orbit in the inner ℝ ball.** -/
theorem Box.futureEnd [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (h : Box F p W A D a b ℓ L ρ Φ Ψ) {y : ℝ → E} {τ₁ : ℝ}
    (o : Cone.ForwardOrbit (adaptedU F p W) (adaptedS F p W)
      (Metric.closedBall (0 : X × Y) ((ρ - ℓ * ρ / b) / 2))
      (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2) 0) :
    ∃ B₀ : Y →L[ℝ] X, FutureEnd F y p W b ℓ ρ L Ψ τ₁ B₀ := by
  have hsub : Metric.closedBall (0 : X × Y) ((ρ - ℓ * ρ / b) / 2)
      ⊆ Metric.closedBall (0 : X × Y) ρ := by
    refine Metric.closedBall_subset_closedBall ?_
    have := strict_of_inner (x := (ρ - ℓ * ρ / b) / 2) h.rest.hb h.rest.hℓb h.hρ le_rfl
    have h2 : 0 ≤ ℓ * ρ / b := div_nonneg (mul_nonneg h.hℓ.le h.hρ.le) h.rest.hb.le
    linarith
  have o' : Cone.ForwardOrbit (adaptedU F p W) (adaptedS F p W)
      (Metric.closedBall (0 : X × Y) ρ)
      (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2) 0 :=
    ⟨o.du, o.ds, fun t ht => hsub (o.mem t ht)⟩
  have hm0 := o.mem 0 le_rfl
  simp only [zero_add, mem_closedBall_zero_iff] at hm0
  have hn : ‖(W (y τ₁ - p)).2‖ ≤ (ρ - ℓ * ρ / b) / 2 := (norm_snd_le _).trans hm0
  have hstrict : ‖(W (y τ₁ - p)).2‖ + ℓ * ρ / b < ρ :=
    strict_of_inner h.rest.hb h.rest.hℓb h.hρ hn
  have hstrict' : ‖(W (y (0 + τ₁) - p)).2‖ + ℓ * ρ / b < ρ := by
    rw [zero_add]; exact hstrict
  obtain ⟨B₀, hFD, hnorm, hF⟩ := exists_futureData (F := F) (y := y) (Ψ := Ψ) (τ₁ := τ₁)
    (hd := h.rest) (hDu := h.hDu) (hDs := h.hDs) (hL := h.hL) (hL1 := h.hLs1) (hL2 := h.hLs2)
    (hex := h.Ψex) (huniq := h.Ψuniq) (hlip := h.Ψlip) (o₀ := o') (hs₀ := hstrict')
  rw [zero_add] at hFD
  have hg := (h.Ψuniq _ _ o' (by simp only [zero_add]; exact hstrict.le)).1
  simp only [zero_add] at hg
  exact ⟨B₀, o', hstrict, hg, hFD, hnorm, hF⟩

end Abstract

/-! ### The two rest points -/

/-- **The box at the Lagrange collision point.** For every prescribed `L₀ > 0` there are a
remainder `ℓ > 0` and a Lipschitz constant `0 < L ≤ L₀`, and a radius `ρ₁ > 0`, such that on every
ball of radius `0 < ρ ≤ ρ₁` there are no collisions of body 2 and a box exists, with rates
`a = √6/2`, `b = bL`. -/
theorem setup_Lminus {L₀ : ℝ} (hL₀ : 0 < L₀) :
    ∃ ℓ L : ℝ, 0 < ℓ ∧ 0 < L ∧ L ≤ L₀ ∧ ∃ ρ₁ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₁ →
      (∀ z ∈ Metric.closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρ,
        (State.ofVec (Lminus.toVec + LagrangeFrame.frame.symm z)).Regular) ∧
      ∃ (Φ : LagrangeFrame.E3 → LagrangeFrame.E3) (Ψ : LagrangeFrame.E3 → LagrangeFrame.E3),
        Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A LagrangeFrame.D
          (√6 / 2) LagrangeFrame.bL ℓ L ρ Φ Ψ := by
  have h6 := LagrangeFrame.sqrt_six_pos
  have hb := LagrangeFrame.half_lt_bL
  obtain ⟨L, hL⟩ : ∃ L, L = min L₀ 1 := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; exact lt_min hL₀ one_pos
  have hL1 : L ≤ 1 := by rw [hL]; exact min_le_right _ _
  have hLL : L ≤ L₀ := by rw [hL]; exact min_le_left _ _
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = min (√6 / 2) LagrangeFrame.bL * L / 4 := ⟨_, rfl⟩
  obtain ⟨hℓ0, g4, ga, gb, hu1, hu2, hs1, hs2⟩ :=
    gap_choice (by positivity) (by linarith) hL0 hL1 hℓ
  obtain ⟨ρ₀, hρ₀, H⟩ := LagrangeFrame.exists_restData_Lminus hℓ0 (by linarith)
  refine ⟨ℓ, L, hℓ0, hL0, hLL, ρ₀, hρ₀, fun ρ hρ hρρ => ?_⟩
  obtain ⟨hrest, hreg⟩ := H ρ hρ.le hρρ
  refine ⟨hreg, box_of_restData hrest hρ hℓ0 g4 ga gb hL0 hu1 hu2 hs1 hs2 (fun z hz => ?_)⟩
  exact ((contDiffAt_fieldVec (hreg z hz)).fderiv_right (m := 0) (by norm_num)).continuousAt

/-- **The box at the Euler ejection point.** The same with `a = v_E`, `b = v_E / 4`. -/
theorem setup_Eplus {L₀ : ℝ} (hL₀ : 0 < L₀) :
    ∃ ℓ L : ℝ, 0 < ℓ ∧ 0 < L ∧ L ≤ L₀ ∧ ∃ ρ₁ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₁ →
      (∀ z ∈ Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρ,
        (State.ofVec (Eplus.toVec + EulerFrame.frame.symm z)).Regular) ∧
      ∃ (Φ : EulerFrame.E2 → EulerFrame.E4) (Ψ : EulerFrame.E4 → EulerFrame.E2),
        Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
          vE (vE / 4) ℓ L ρ Φ Ψ := by
  have hv := vE_pos
  obtain ⟨L, hL⟩ : ∃ L, L = min L₀ 1 := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; exact lt_min hL₀ one_pos
  have hL1 : L ≤ 1 := by rw [hL]; exact min_le_right _ _
  have hLL : L ≤ L₀ := by rw [hL]; exact min_le_left _ _
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = min vE (vE / 4) * L / 4 := ⟨_, rfl⟩
  obtain ⟨hℓ0, g4, ga, gb, hu1, hu2, hs1, hs2⟩ :=
    gap_choice hv (by linarith) hL0 hL1 hℓ
  obtain ⟨ρ₀, hρ₀, H⟩ := EulerFrame.exists_restData_Eplus hℓ0 (by linarith)
  refine ⟨ℓ, L, hℓ0, hL0, hLL, ρ₀, hρ₀, fun ρ hρ hρρ => ?_⟩
  obtain ⟨hrest, hreg⟩ := H ρ hρ.le hρρ
  refine ⟨hreg, box_of_restData hrest hρ hℓ0 g4 ga gb hL0 hu1 hu2 hs1 hs2 (fun z hz => ?_)⟩
  exact ((contDiffAt_fieldVec (hreg z hz)).fderiv_right (m := 0) (by norm_num)).continuousAt

/-! ### The connecting orbit -/

/-- **A connecting orbit in two boxes.** There are times `τL ≤ 0 ≤ τE` such that the orbit
is, after the shift `τL`, a backward orbit in the box at `L⁻` with base point strictly inside the
open base, on the unstable graph `ΦL`, with derivative `A₀` of `ΦL` there and `PastData`; and,
after the shift `τE`, a forward orbit in the box at `E⁺` with base point strictly inside the open
base, on the stable graph `ΨE`, with derivative `B₀` of `ΨE` there and `FutureData`. -/
theorem connecting_data {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (hq : IsConnecting q ψ Δ)
    {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hBL : Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A LagrangeFrame.D
      (√6 / 2) LagrangeFrame.bL ℓL LL ρL ΦL ΨL)
    {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}
    (hBE : Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      vE (vE / 4) ℓE LE ρE ΦE ΨE) :
    ∃ (τL τE : ℝ) (A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3)
      (B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2), τL ≤ 0 ∧ 0 ≤ τE ∧
      PastEnd fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame
        (√6 / 2) ℓL ρL LL ΦL τL A₀ ∧
      FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
        (vE / 4) ℓE ρE LE ΨE τE B₀ := by
  obtain ⟨τL, τE, hτL, hτE, oL, oE⟩ := OrbitsInBalls.connecting_in_balls hq
    (inner_pos hBL.rest.ha hBL.rest.hℓa hBL.hρ) (inner_pos hBE.rest.hb hBE.rest.hℓb hBE.hρ)
  obtain ⟨A₀, hP⟩ := hBL.pastEnd (y := fun t => (q t).toVec) (τ₁ := τL) oL
  obtain ⟨B₀, hF⟩ := hBE.futureEnd (y := fun t => (q t).toVec) (τ₁ := τE) oE
  exact ⟨τL, τE, A₀, B₀, hτL, hτE, hP, hF⟩

/-- The conclusion of `TransitRank.transit_rank` for the orbit `q`, the shifts `τL`, `τE` and the
derivatives `A₀`, `B₀` of the two graphs. -/
abbrev RankStatement (q : ℝ → State) (τL τE : ℝ)
    (A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3) (B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2) :
    Prop :=
  ∃ (Wv : LagrangeFrame.E3 →ₗ[ℝ] (ℝ → Fin 6 → ℝ))
    (Λ : LagrangeFrame.E3 →ₗ[ℝ] EulerFrame.E2),
    (∀ κ, IsVariation q (Wv κ)) ∧ (∀ κ, LagrangeFrame.frame (Wv κ τL) = (κ, A₀ κ)) ∧
    (∀ κ, Tendsto (Wv κ) atBot (𝓝 0)) ∧
    (∀ κ, Λ κ = (EulerFrame.frame (Wv κ τE)).1 - B₀ (EulerFrame.frame (Wv κ τE)).2) ∧
    (∀ κ, Λ κ = 0 ↔ DecayingVariation q (Wv κ)) ∧
    (∀ w, DecayingVariation q w → Λ (LagrangeFrame.frame (w τL)).1 = 0 ∧
      w = Wv (LagrangeFrame.frame (w τL)).1) ∧
    finrank ℝ (LinearMap.ker Λ) ≤ 2 ∧
    (∀ w₁ w₂, DecayingVariation q w₁ → DecayingVariation q w₂ →
      LinearIndependent ℝ ![w₁, w₂] → finrank ℝ (LinearMap.ker Λ) = 2) ∧
    ∃ (e : LagrangeFrame.E3) (φ : EulerFrame.E2 →L[ℝ] ℝ), ‖e‖ = 1 ∧ ‖φ‖ ≤ 1 ∧
      φ (Λ e) ≠ 0 ∧
      (∃ f₁ f₂ : LagrangeFrame.E3, φ (Λ f₁) = 0 ∧ φ (Λ f₂) = 0 ∧
        LinearIndependent ℝ ![e, f₁, f₂]) ∧
      (finrank ℝ (LinearMap.ker Λ) = 2 → ∃ f₁ f₂ : LagrangeFrame.E3, Λ f₁ = 0 ∧ Λ f₂ = 0 ∧
        LinearIndependent ℝ ![e, f₁, f₂])

/-- **Transit rank in two given boxes.** For a transversal connecting orbit and boxes at
`L⁻` and `E⁺`: the two ends of `connecting_data` and the rank statement of
`TransitRank.transit_rank` for the same shifts and derivatives. -/
theorem transit_rank_of_boxes {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (hq : IsConnecting q ψ Δ)
    (htr : Transversal q)
    {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    (hBL : Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A LagrangeFrame.D
      (√6 / 2) LagrangeFrame.bL ℓL LL ρL ΦL ΨL)
    {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}
    (hBE : Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
      vE (vE / 4) ℓE LE ρE ΦE ΨE) :
    ∃ (τL τE : ℝ) (A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3)
      (B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2), τL ≤ 0 ∧ 0 ≤ τE ∧
      PastEnd fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame
        (√6 / 2) ℓL ρL LL ΦL τL A₀ ∧
      FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
        (vE / 4) ℓE ρE LE ΨE τE B₀ ∧
      RankStatement q τL τE A₀ B₀ := by
  obtain ⟨τL, τE, A₀, B₀, hτL, hτE, hP, hF⟩ := connecting_data hq hBL hBE
  exact ⟨τL, τE, A₀, B₀, hτL, hτE, hP, hF, transit_rank hq htr hP.data hF.data⟩

/-- **Transit rank, closed form.** For a transversal connecting orbit and every prescribed
`L₀ > 0`: remainders `ℓL, ℓE > 0`, Lipschitz constants `LL, LE ≤ L₀` and a radius `ρ₁ > 0` such
that for all radii `0 < ρL, ρE ≤ ρ₁` there are boxes at `L⁻` (radius `ρL`) and `E⁺` (radius `ρE`)
without collisions of body 2, and the conclusion of `transit_rank_of_boxes` holds in them. -/
theorem transit_rank_connecting {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (hq : IsConnecting q ψ Δ)
    (htr : Transversal q) {L₀ : ℝ} (hL₀ : 0 < L₀) :
    ∃ ℓL LL ℓE LE : ℝ, 0 < ℓL ∧ 0 < LL ∧ LL ≤ L₀ ∧ 0 < ℓE ∧ 0 < LE ∧ LE ≤ L₀ ∧
      ∃ ρ₁ > 0, ∀ ρL ρE : ℝ, 0 < ρL → ρL ≤ ρ₁ → 0 < ρE → ρE ≤ ρ₁ →
        (∀ z ∈ Metric.closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL,
          (State.ofVec (Lminus.toVec + LagrangeFrame.frame.symm z)).Regular) ∧
        (∀ z ∈ Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE,
          (State.ofVec (Eplus.toVec + EulerFrame.frame.symm z)).Regular) ∧
        ∃ (ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3) (ΦE : EulerFrame.E2 → EulerFrame.E4)
          (ΨE : EulerFrame.E4 → EulerFrame.E2),
          Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A LagrangeFrame.D
            (√6 / 2) LagrangeFrame.bL ℓL LL ρL ΦL ΨL ∧
          Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
            vE (vE / 4) ℓE LE ρE ΦE ΨE ∧
          ∃ (τL τE : ℝ) (A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3)
            (B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2), τL ≤ 0 ∧ 0 ≤ τE ∧
            PastEnd fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame
              (√6 / 2) ℓL ρL LL ΦL τL A₀ ∧
            FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
              (vE / 4) ℓE ρE LE ΨE τE B₀ ∧
            RankStatement q τL τE A₀ B₀ := by
  obtain ⟨ℓL, LL, hℓL, hLL, hLL₀, ρL₁, hρL₁, HL⟩ := setup_Lminus hL₀
  obtain ⟨ℓE, LE, hℓE, hLE, hLE₀, ρE₁, hρE₁, HE⟩ := setup_Eplus hL₀
  refine ⟨ℓL, LL, ℓE, LE, hℓL, hLL, hLL₀, hℓE, hLE, hLE₀, min ρL₁ ρE₁, lt_min hρL₁ hρE₁,
    fun ρL ρE h0L hL h0E hE => ?_⟩
  obtain ⟨hregL, ΦL, ΨL, hBL⟩ := HL ρL h0L (hL.trans (min_le_left _ _))
  obtain ⟨hregE, ΦE, ΨE, hBE⟩ := HE ρE h0E (hE.trans (min_le_right _ _))
  exact ⟨hregL, hregE, ΦL, ΨL, ΦE, ΨE, hBL, hBE, transit_rank_of_boxes hq htr hBL hBE⟩

/-- **With the cone condition at `E⁺`.** The closed form with `L₀ = 1 / (4 coneK)`: the
Lipschitz constant `LE` of the unstable graph `ΦE` at `E⁺` satisfies `LE * (2 * coneK) < 1`, as
`CollinearSign.above_graph` requires. -/
theorem transit_rank_connecting_cone {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ}
    (hq : IsConnecting q ψ Δ) (htr : Transversal q) :
    ∃ ℓL LL ℓE LE : ℝ, 0 < ℓL ∧ 0 < LL ∧ 0 < ℓE ∧ 0 < LE ∧
      LE * (2 * CollinearSign.coneK) < 1 ∧
      ∃ ρ₁ > 0, ∀ ρL ρE : ℝ, 0 < ρL → ρL ≤ ρ₁ → 0 < ρE → ρE ≤ ρ₁ →
        (∀ z ∈ Metric.closedBall (0 : LagrangeFrame.E3 × LagrangeFrame.E3) ρL,
          (State.ofVec (Lminus.toVec + LagrangeFrame.frame.symm z)).Regular) ∧
        (∀ z ∈ Metric.closedBall (0 : EulerFrame.E2 × EulerFrame.E4) ρE,
          (State.ofVec (Eplus.toVec + EulerFrame.frame.symm z)).Regular) ∧
        ∃ (ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3) (ΦE : EulerFrame.E2 → EulerFrame.E4)
          (ΨE : EulerFrame.E4 → EulerFrame.E2),
          Box fieldVec Lminus.toVec LagrangeFrame.frame LagrangeFrame.A LagrangeFrame.D
            (√6 / 2) LagrangeFrame.bL ℓL LL ρL ΦL ΨL ∧
          Box fieldVec Eplus.toVec EulerFrame.frame EulerFrame.A EulerFrame.D
            vE (vE / 4) ℓE LE ρE ΦE ΨE ∧
          ∃ (τL τE : ℝ) (A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3)
            (B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2), τL ≤ 0 ∧ 0 ≤ τE ∧
            PastEnd fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame
              (√6 / 2) ℓL ρL LL ΦL τL A₀ ∧
            FutureEnd fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame
              (vE / 4) ℓE ρE LE ΨE τE B₀ ∧
            RankStatement q τL τE A₀ B₀ := by
  have hK := CollinearSign.coneK_pos
  have hL₀ : 0 < 1 / (4 * CollinearSign.coneK) := by positivity
  obtain ⟨ℓL, LL, ℓE, LE, hℓL, hLL, -, hℓE, hLE, hLE₀, H⟩ := transit_rank_connecting hq htr hL₀
  refine ⟨ℓL, LL, ℓE, LE, hℓL, hLL, hℓE, hLE, ?_, H⟩
  rw [le_div_iff₀ (by positivity)] at hLE₀
  nlinarith

end CollinearScattering.ConnectingData
