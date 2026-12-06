import CollinearScattering.ManifoldDerivative
import CollinearScattering.OrbitsInBalls
import CollinearScattering.EulerRestData
import CollinearScattering.DensityStatement
import CollinearScattering.Variations
import CollinearScattering.RestPointsC1

/-!
# Transversality as a rank statement in the adapted coordinates

Along a solution `y` of `y' = F y` the variations are the solutions of `w' = DF(y t) w`
(`IsVar`). In the adapted coordinates `W (x - p)` of a rest point `p`, shifted in time by `τ₁`,
a variation becomes a `BackwardVariation` / `ForwardVariation` of `ManifoldDerivative.lean` for
the derivatives `DuOf F p W`, `DsOf F p W` of the adapted field (`IsVar.backwardVariation`,
`IsVar.forwardVariation`), and conversely such a half-line variation extends to a global one
(`exists_isVar_of_backwardVariation`, `exists_isVar_of_forwardVariation`).

`PastData` and `FutureData` collect what the manifold theorems give at the two ends: decay of
the variations that are bounded in the coordinates, and the derivative `A₀` of the unstable
graph `s = Φ u` (resp. `B₀` of the stable graph `u = Ψ s`), characterized by the bounded
variations. `pastData_of_restData`, `futureData_of_restData` produce them from `RestData`, and
`exists_pastData`, `exists_futureData` directly from the hypotheses of
`unstable_manifold_hasFDerivAt`, `stable_manifold_hasFDerivAt`.

`transit_rank_abstract`: the variations `Wv κ` that start on the tangent space of the unstable
manifold (`W_L (Wv κ τL) = (κ, A₀ κ)`) form a linear family; the defect
`Λ κ = (W_E (Wv κ τE)).1 - B₀ (W_E (Wv κ τE)).2` is linear, `Λ κ = 0` exactly when `Wv κ`
decays in the future, every decaying variation is some `Wv κ`, and under transversality
`ker Λ` has dimension at most two (exactly two if the two generators are independent), so
`Λ ≠ 0` when the unstable space has dimension three.

`transit_rank`: the same for a connecting orbit of the reduced flow, from `Lminus` to `Eplus`,
with a normalized vector `e`, a functional `φ` of norm at most one with `φ (Λ e) ≠ 0`, and
`f₁, f₂` with `φ (Λ fᵢ) = 0` completing `e` to a basis.
-/

namespace CollinearScattering.TransitRank

open Set Filter Topology Module
open scoped RealInnerProductSpace

/-! ### Linear equations: uniqueness on half-lines, boundedness -/

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Forward uniqueness for a linear equation with bounded coefficients. -/
lemma eq_zero_forward {M : ℝ → E →L[ℝ] E} {K t₀ : ℝ} (hMK : ∀ t, ‖M t‖ ≤ K) {d : ℝ → E}
    (hd : ∀ t ≥ t₀, HasDerivAt d (M t (d t)) t) (h0 : d t₀ = 0) : ∀ t ≥ t₀, d t = 0 := by
  intro t ht
  have hlip : ∀ s, LipschitzWith (Real.toNNReal K) (fun x => M s x) := fun s =>
    LipschitzWith.of_dist_le_mul fun x x' => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, Real.coe_toNNReal']
      exact ((M s).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((hMK s).trans (le_max_left _ _)) (norm_nonneg _))
  have h := ODE_solution_unique (v := fun s x => M s x) (f := d) (g := fun _ => (0 : E))
    (a := t₀) (b := t) hlip
    (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hd s hs.1).hasDerivWithinAt)
    continuousOn_const
    (fun s _ => by simp only [map_zero]; exact hasDerivWithinAt_const _ _ _)
    h0
  exact h ⟨ht, le_rfl⟩

/-- Backward uniqueness for a linear equation with bounded coefficients. -/
lemma eq_zero_backward {M : ℝ → E →L[ℝ] E} {K t₀ : ℝ} (hMK : ∀ t, ‖M t‖ ≤ K) {d : ℝ → E}
    (hd : ∀ t ≤ t₀, HasDerivAt d (M t (d t)) t) (h0 : d t₀ = 0) : ∀ t ≤ t₀, d t = 0 := by
  have h := eq_zero_forward (M := fun s => -M (-s)) (K := K) (t₀ := -t₀)
    (d := fun s => d (-s)) (fun s => by rw [norm_neg]; exact hMK _)
    (fun s hs => by
      have h1 := Cone.hasDerivAt_comp_neg (hd (-s) (by linarith))
      simpa using h1)
    (by simpa using h0)
  intro t ht
  have := h (-t) (by linarith)
  simpa using this

lemma eq_forward {M : ℝ → E →L[ℝ] E} {K t₀ : ℝ} (hMK : ∀ t, ‖M t‖ ≤ K) {f g : ℝ → E}
    (hf : ∀ t ≥ t₀, HasDerivAt f (M t (f t)) t) (hg : ∀ t ≥ t₀, HasDerivAt g (M t (g t)) t)
    (h0 : f t₀ = g t₀) : ∀ t ≥ t₀, f t = g t := by
  intro t ht
  refine sub_eq_zero.mp (eq_zero_forward hMK (d := fun t => f t - g t) (fun s hs => ?_)
    (sub_eq_zero.mpr h0) t ht)
  rw [map_sub]; exact (hf s hs).sub (hg s hs)

lemma eq_backward {M : ℝ → E →L[ℝ] E} {K t₀ : ℝ} (hMK : ∀ t, ‖M t‖ ≤ K) {f g : ℝ → E}
    (hf : ∀ t ≤ t₀, HasDerivAt f (M t (f t)) t) (hg : ∀ t ≤ t₀, HasDerivAt g (M t (g t)) t)
    (h0 : f t₀ = g t₀) : ∀ t ≤ t₀, f t = g t := by
  intro t ht
  refine sub_eq_zero.mp (eq_zero_backward hMK (d := fun t => f t - g t) (fun s hs => ?_)
    (sub_eq_zero.mpr h0) t ht)
  rw [map_sub]; exact (hf s hs).sub (hg s hs)

/-- A continuous curve with a limit at `-∞` is bounded on every half-line `(-∞, s]`. -/
lemma exists_bound_Iic {F : Type*} [NormedAddCommGroup F] {f : ℝ → F} (hf : Continuous f)
    {c : F} (h : Tendsto f atBot (𝓝 c)) (s : ℝ) : ∃ R, ∀ t ≤ s, ‖f t‖ ≤ R := by
  obtain ⟨T, hT⟩ := eventually_atBot.mp
    (h.norm.eventually (eventually_le_nhds (lt_add_one ‖c‖)))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := T) (b := s)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max (‖c‖ + 1) C, fun t ht => ?_⟩
  by_cases htT : t ≤ T
  · exact (hT t htT).trans (le_max_left _ _)
  · exact (hC t ⟨(not_le.mp htT).le, ht⟩).trans (le_max_right _ _)

/-- A continuous curve with a limit at `+∞` is bounded on every half-line `[s, ∞)`. -/
lemma exists_bound_Ici {F : Type*} [NormedAddCommGroup F] {f : ℝ → F} (hf : Continuous f)
    {c : F} (h : Tendsto f atTop (𝓝 c)) (s : ℝ) : ∃ R, ∀ t ≥ s, ‖f t‖ ≤ R := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (h.norm.eventually (eventually_le_nhds (lt_add_one ‖c‖)))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := s) (b := T)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max (‖c‖ + 1) C, fun t ht => ?_⟩
  by_cases htT : T ≤ t
  · exact (hT t htT).trans (le_max_left _ _)
  · exact (hC t ⟨ht, (not_le.mp htT).le⟩).trans (le_max_right _ _)

/-- A continuous curve with limits at both ends is bounded. -/
lemma exists_bound_of_tendsto {F : Type*} [NormedAddCommGroup F] {f : ℝ → F}
    (hf : Continuous f) {c₁ c₂ : F} (h₁ : Tendsto f atBot (𝓝 c₁))
    (h₂ : Tendsto f atTop (𝓝 c₂)) : ∃ K, 0 < K ∧ ∀ t, ‖f t‖ ≤ K := by
  obtain ⟨R₁, hR₁⟩ := exists_bound_Iic hf h₁ 0
  obtain ⟨R₂, hR₂⟩ := exists_bound_Ici hf h₂ 0
  refine ⟨max (max R₁ R₂) 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun t => ?_⟩
  rcases le_total t 0 with ht | ht
  · exact (hR₁ t ht).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hR₂ t ht).trans ((le_max_right _ _).trans (le_max_left _ _))

end Linear

/-! ### Variations along a solution -/

section Var

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A solution of the linearized equation `w' = DF(y t) w` along the curve `y`. For the reduced
flow, `IsVar fieldVec (fun t => (q t).toVec) w` is `Reduced.IsVariation q w`. -/
def IsVar (F : E → E) (y : ℝ → E) (w : ℝ → E) : Prop :=
  ∀ t, HasDerivAt w (fderiv ℝ F (y t) (w t)) t

/-- A variation tending to zero at both ends. -/
def DecayingVar (F : E → E) (y : ℝ → E) (w : ℝ → E) : Prop :=
  IsVar F y w ∧ Tendsto w atBot (𝓝 0) ∧ Tendsto w atTop (𝓝 0)

/-- The decaying variations are spanned by two of them. -/
def TransversalVar (F : E → E) (y : ℝ → E) : Prop :=
  ∃ w₁ w₂, DecayingVar F y w₁ ∧ DecayingVar F y w₂ ∧
    ∀ w, DecayingVar F y w → ∃ c₁ c₂ : ℝ, ∀ t, w t = c₁ • w₁ t + c₂ • w₂ t

variable {F : E → E} {y : ℝ → E}

lemma IsVar.add {w₁ w₂ : ℝ → E} (h₁ : IsVar F y w₁) (h₂ : IsVar F y w₂) :
    IsVar F y (w₁ + w₂) := fun t => by
  show HasDerivAt (fun t => w₁ t + w₂ t) (fderiv ℝ F (y t) (w₁ t + w₂ t)) t
  rw [map_add]; exact (h₁ t).add (h₂ t)

lemma IsVar.smul {w : ℝ → E} (h : IsVar F y w) (c : ℝ) : IsVar F y (c • w) := fun t => by
  show HasDerivAt (fun t => c • w t) (fderiv ℝ F (y t) (c • w t)) t
  rw [map_smul]; exact (h t).const_smul c

lemma IsVar.continuous {w : ℝ → E} (h : IsVar F y w) : Continuous w :=
  continuous_iff_continuousAt.mpr fun t => (h t).continuousAt

lemma IsVar.shift {w : ℝ → E} (h : IsVar F y w) (τ₁ τ : ℝ) :
    HasDerivAt (fun τ => w (τ + τ₁)) (fderiv ℝ F (y (τ + τ₁)) (w (τ + τ₁))) τ :=
  (h (τ + τ₁)).comp_add_const τ τ₁

/-- Two variations that agree at one time agree everywhere. -/
lemma IsVar.eq_of_eq {K : ℝ} (hK : ∀ t, ‖fderiv ℝ F (y t)‖ ≤ K) {w₁ w₂ : ℝ → E}
    (h₁ : IsVar F y w₁) (h₂ : IsVar F y w₂) {t₀ : ℝ} (h : w₁ t₀ = w₂ t₀) : w₁ = w₂ := by
  funext t
  rcases le_total t₀ t with ht | ht
  · exact eq_forward (M := fun t => fderiv ℝ F (y t)) hK (fun s _ => h₁ s) (fun s _ => h₂ s) h
      t ht
  · exact eq_backward (M := fun t => fderiv ℝ F (y t)) hK (fun s _ => h₁ s) (fun s _ => h₂ s) h
      t ht

/-- Global existence of variations with a given value at a given time. -/
lemma IsVar.exists [CompleteSpace E] (hc : Continuous fun t => fderiv ℝ F (y t)) {K : ℝ}
    (hK0 : 0 < K) (hK : ∀ t, ‖fderiv ℝ F (y t)‖ ≤ K) (t₀ : ℝ) (x₀ : E) :
    ∃ w, IsVar F y w ∧ w t₀ = x₀ := by
  obtain ⟨x, hx0, hx⟩ := exists_global_linear_solution
    (M := fun t => fderiv ℝ F (y (t + t₀))) (hc.comp (continuous_add_right t₀)) hK0
    (fun t => hK _) x₀
  refine ⟨fun t => x (t - t₀), fun t => ?_, by simpa using hx0⟩
  have h := (hx (t - t₀)).comp_sub_const t t₀
  simpa using h

end Var

/-! ### The dictionary with the adapted coordinates -/

section Coords

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {F : E → E} {y : ℝ → E}

/-- The derivative of the unstable component of the adapted field, as in the rest data
theorems `exists_restData_Lminus`, `exists_restData_Eplus`. -/
noncomputable abbrev DuOf (F : E → E) (p : E) (W : E ≃L[ℝ] X × Y) : X × Y → (X × Y →L[ℝ] X) :=
  fun z => (ContinuousLinearMap.fst ℝ X Y).comp (adaptedD F p W z)

/-- The derivative of the stable component of the adapted field. -/
noncomputable abbrev DsOf (F : E → E) (p : E) (W : E ≃L[ℝ] X × Y) : X × Y → (X × Y →L[ℝ] Y) :=
  fun z => (ContinuousLinearMap.snd ℝ X Y).comp (adaptedD F p W z)

lemma adaptedD_coord (F : E → E) (p : E) (W : E ≃L[ℝ] X × Y) (x v : E) :
    adaptedD F p W (W (x - p)) (W v) = W (fderiv ℝ F x v) := by
  simp [adaptedD]

lemma coord_hasDerivAt {w : ℝ → E} (hw : IsVar F y w) (p : E) (W : E ≃L[ℝ] X × Y)
    (τ₁ τ : ℝ) :
    HasDerivAt (fun τ => (W (w (τ + τ₁))).1)
      (DuOf F p W ((W (y (τ + τ₁) - p)).1, (W (y (τ + τ₁) - p)).2)
        ((W (w (τ + τ₁))).1, (W (w (τ + τ₁))).2)) τ ∧
    HasDerivAt (fun τ => (W (w (τ + τ₁))).2)
      (DsOf F p W ((W (y (τ + τ₁) - p)).1, (W (y (τ + τ₁) - p)).2)
        ((W (w (τ + τ₁))).1, (W (w (τ + τ₁))).2)) τ := by
  have h1 := (W : E →L[ℝ] X × Y).hasFDerivAt.comp_hasDerivAt τ (hw.shift τ₁ τ)
  have e : adaptedD F p W ((W (y (τ + τ₁) - p)).1, (W (y (τ + τ₁) - p)).2)
      ((W (w (τ + τ₁))).1, (W (w (τ + τ₁))).2) = W (fderiv ℝ F (y (τ + τ₁)) (w (τ + τ₁))) := by
    simp only [Prod.mk.eta]; exact adaptedD_coord F p W _ _
  refine ⟨?_, ?_⟩
  · have h2 := (ContinuousLinearMap.fst ℝ X Y).hasFDerivAt.comp_hasDerivAt τ h1
    show HasDerivAt _ ((adaptedD F p W ((W (y (τ + τ₁) - p)).1, (W (y (τ + τ₁) - p)).2)
        ((W (w (τ + τ₁))).1, (W (w (τ + τ₁))).2)).1) τ
    rw [e]; exact h2
  · have h2 := (ContinuousLinearMap.snd ℝ X Y).hasFDerivAt.comp_hasDerivAt τ h1
    show HasDerivAt _ ((adaptedD F p W ((W (y (τ + τ₁) - p)).1, (W (y (τ + τ₁) - p)).2)
        ((W (w (τ + τ₁))).1, (W (w (τ + τ₁))).2)).2) τ
    rw [e]; exact h2

/-- **(R1a)** A variation, in the coordinates `W (w (τ + τ₁))`, is a backward variation along
the orbit `W (y (τ + τ₁) - p)`. -/
theorem IsVar.backwardVariation {w : ℝ → E} (hw : IsVar F y w) (p : E) (W : E ≃L[ℝ] X × Y)
    (τ₁ : ℝ) :
    BackwardVariation (DuOf F p W) (DsOf F p W)
      (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2)
      (fun τ => (W (w (τ + τ₁))).1) (fun τ => (W (w (τ + τ₁))).2) :=
  ⟨fun τ _ => (coord_hasDerivAt hw p W τ₁ τ).1, fun τ _ => (coord_hasDerivAt hw p W τ₁ τ).2⟩

/-- **(R1c)** The same as a forward variation. -/
theorem IsVar.forwardVariation {w : ℝ → E} (hw : IsVar F y w) (p : E) (W : E ≃L[ℝ] X × Y)
    (τ₁ : ℝ) :
    ForwardVariation (DuOf F p W) (DsOf F p W)
      (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2)
      (fun τ => (W (w (τ + τ₁))).1) (fun τ => (W (w (τ + τ₁))).2) :=
  ⟨fun τ _ => (coord_hasDerivAt hw p W τ₁ τ).1, fun τ _ => (coord_hasDerivAt hw p W τ₁ τ).2⟩

/-- A pair of curves in the coordinates that solves the coordinate equation at `τ` gives, back in
`E`, a solution of the linearized equation at `τ`. -/
lemma lift_hasDerivAt {wu : ℝ → X} {ws : ℝ → Y} (p : E) (W : E ≃L[ℝ] X × Y) (τ₁ τ : ℝ)
    (hu : HasDerivAt wu (DuOf F p W ((W (y (τ + τ₁) - p)).1, (W (y (τ + τ₁) - p)).2)
      (wu τ, ws τ)) τ)
    (hs : HasDerivAt ws (DsOf F p W ((W (y (τ + τ₁) - p)).1, (W (y (τ + τ₁) - p)).2)
      (wu τ, ws τ)) τ) :
    HasDerivAt (fun τ => W.symm (wu τ, ws τ))
      (fderiv ℝ F (y (τ + τ₁)) (W.symm (wu τ, ws τ))) τ := by
  have h1 := (W.symm : X × Y →L[ℝ] E).hasFDerivAt.comp_hasDerivAt τ (hu.prodMk hs)
  obtain ⟨v, hv⟩ : ∃ v, v = W.symm (wu τ, ws τ) := ⟨_, rfl⟩
  have e2 : ((wu τ, ws τ) : X × Y) = W v := by rw [hv, W.apply_symm_apply]
  have e : (W.symm : X × Y →L[ℝ] E)
      (DuOf F p W ((W (y (τ + τ₁) - p)).1, (W (y (τ + τ₁) - p)).2) (wu τ, ws τ),
        DsOf F p W ((W (y (τ + τ₁) - p)).1, (W (y (τ + τ₁) - p)).2) (wu τ, ws τ))
      = fderiv ℝ F (y (τ + τ₁)) (W.symm (wu τ, ws τ)) := by
    have e3 : ((DuOf F p W ((W (y (τ + τ₁) - p)).1, (W (y (τ + τ₁) - p)).2) (wu τ, ws τ),
        DsOf F p W ((W (y (τ + τ₁) - p)).1, (W (y (τ + τ₁) - p)).2) (wu τ, ws τ)) : X × Y)
        = adaptedD F p W (W (y (τ + τ₁) - p)) (W v) := by
      rw [← e2]; rfl
    rw [e3, adaptedD_coord, ← hv]
    simp
  rw [e] at h1
  exact h1

/-- **(R1a, converse)** A backward variation in the coordinates is, back in `E`, a solution of
the linearized equation for `τ ≤ 0`. -/
theorem backward_lift {wu : ℝ → X} {ws : ℝ → Y} {p : E} {W : E ≃L[ℝ] X × Y} {τ₁ : ℝ}
    (hv : BackwardVariation (DuOf F p W) (DsOf F p W)
      (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2) wu ws) :
    ∀ τ ≤ 0, HasDerivAt (fun τ => W.symm (wu τ, ws τ))
      (fderiv ℝ F (y (τ + τ₁)) (W.symm (wu τ, ws τ))) τ := fun τ hτ =>
  lift_hasDerivAt p W τ₁ τ (hv.du τ hτ) (hv.ds τ hτ)

/-- **(R1c, converse)** A forward variation in the coordinates is, back in `E`, a solution of
the linearized equation for `τ ≥ 0`. -/
theorem forward_lift {wu : ℝ → X} {ws : ℝ → Y} {p : E} {W : E ≃L[ℝ] X × Y} {τ₁ : ℝ}
    (hv : ForwardVariation (DuOf F p W) (DsOf F p W)
      (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2) wu ws) :
    ∀ τ ≥ 0, HasDerivAt (fun τ => W.symm (wu τ, ws τ))
      (fderiv ℝ F (y (τ + τ₁)) (W.symm (wu τ, ws τ))) τ := fun τ hτ =>
  lift_hasDerivAt p W τ₁ τ (hv.du τ hτ) (hv.ds τ hτ)

/-- A global variation and a backward variation in the coordinates with the same value at
`τ = 0` agree for `τ ≤ 0`. -/
theorem coords_eq_backward {K : ℝ} (hK : ∀ t, ‖fderiv ℝ F (y t)‖ ≤ K) {w : ℝ → E}
    (hw : IsVar F y w) {wu : ℝ → X} {ws : ℝ → Y} {p : E} {W : E ≃L[ℝ] X × Y} {τ₁ : ℝ}
    (hv : BackwardVariation (DuOf F p W) (DsOf F p W)
      (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2) wu ws)
    (h0 : W (w τ₁) = (wu 0, ws 0)) : ∀ τ ≤ 0, W (w (τ + τ₁)) = (wu τ, ws τ) := by
  intro τ hτ
  have h := eq_backward (M := fun τ => fderiv ℝ F (y (τ + τ₁))) (fun t => hK _)
    (f := fun τ => w (τ + τ₁)) (g := fun τ => W.symm (wu τ, ws τ)) (t₀ := 0)
    (fun s _ => hw.shift τ₁ s) (backward_lift hv) (by simp [← h0]) τ hτ
  try simp only at h
  rw [h, W.apply_symm_apply]

/-- A global variation and a forward variation in the coordinates with the same value at
`τ = 0` agree for `τ ≥ 0`. -/
theorem coords_eq_forward {K : ℝ} (hK : ∀ t, ‖fderiv ℝ F (y t)‖ ≤ K) {w : ℝ → E}
    (hw : IsVar F y w) {wu : ℝ → X} {ws : ℝ → Y} {p : E} {W : E ≃L[ℝ] X × Y} {τ₁ : ℝ}
    (hv : ForwardVariation (DuOf F p W) (DsOf F p W)
      (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2) wu ws)
    (h0 : W (w τ₁) = (wu 0, ws 0)) : ∀ τ ≥ 0, W (w (τ + τ₁)) = (wu τ, ws τ) := by
  intro τ hτ
  have h := eq_forward (M := fun τ => fderiv ℝ F (y (τ + τ₁))) (fun t => hK _)
    (f := fun τ => w (τ + τ₁)) (g := fun τ => W.symm (wu τ, ws τ)) (t₀ := 0)
    (fun s _ => hw.shift τ₁ s) (forward_lift hv) (by simp [← h0]) τ hτ
  try simp only at h
  rw [h, W.apply_symm_apply]

/-- **(R1a, extension)** A backward variation in the coordinates extends to a global
variation. -/
theorem exists_isVar_of_backwardVariation [CompleteSpace E]
    (hc : Continuous fun t => fderiv ℝ F (y t)) {K : ℝ} (hK0 : 0 < K)
    (hK : ∀ t, ‖fderiv ℝ F (y t)‖ ≤ K) {wu : ℝ → X} {ws : ℝ → Y} {p : E}
    {W : E ≃L[ℝ] X × Y} {τ₁ : ℝ}
    (hv : BackwardVariation (DuOf F p W) (DsOf F p W)
      (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2) wu ws) :
    ∃ w, IsVar F y w ∧ ∀ τ ≤ 0, W (w (τ + τ₁)) = (wu τ, ws τ) := by
  obtain ⟨w, hw, hw0⟩ := IsVar.exists hc hK0 hK τ₁ (W.symm (wu 0, ws 0))
  exact ⟨w, hw, coords_eq_backward hK hw hv (by rw [hw0, W.apply_symm_apply])⟩

/-- **(R1c, extension)** A forward variation in the coordinates extends to a global
variation. -/
theorem exists_isVar_of_forwardVariation [CompleteSpace E]
    (hc : Continuous fun t => fderiv ℝ F (y t)) {K : ℝ} (hK0 : 0 < K)
    (hK : ∀ t, ‖fderiv ℝ F (y t)‖ ≤ K) {wu : ℝ → X} {ws : ℝ → Y} {p : E}
    {W : E ≃L[ℝ] X × Y} {τ₁ : ℝ}
    (hv : ForwardVariation (DuOf F p W) (DsOf F p W)
      (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2) wu ws) :
    ∃ w, IsVar F y w ∧ ∀ τ ≥ 0, W (w (τ + τ₁)) = (wu τ, ws τ) := by
  obtain ⟨w, hw, hw0⟩ := IsVar.exists hc hK0 hK τ₁ (W.symm (wu 0, ws 0))
  exact ⟨w, hw, coords_eq_forward hK hw hv (by rw [hw0, W.apply_symm_apply])⟩

/-- **(R1b)** A variation that tends to `0` at `-∞` is bounded in the past in the
coordinates. -/
theorem boundedPast_of_tendsto {w : ℝ → E} (hw : IsVar F y w) (hlim : Tendsto w atBot (𝓝 0))
    (W : E ≃L[ℝ] X × Y) (τ₁ : ℝ) :
    BoundedPast (fun τ => (W (w (τ + τ₁))).1) (fun τ => (W (w (τ + τ₁))).2) := by
  obtain ⟨R, hR⟩ := exists_bound_Iic hw.continuous hlim τ₁
  refine ⟨‖(W : E →L[ℝ] X × Y)‖ * R, fun τ hτ => ?_⟩
  have h1 : ‖W (w (τ + τ₁))‖ ≤ ‖(W : E →L[ℝ] X × Y)‖ * R :=
    ((W : E →L[ℝ] X × Y).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hR _ (by linarith)) (norm_nonneg _))
  exact ⟨(norm_fst_le _).trans h1, (norm_snd_le _).trans h1⟩

/-- **(R1c)** A variation that tends to `0` at `+∞` is bounded in the future in the
coordinates. -/
theorem boundedFuture_of_tendsto {w : ℝ → E} (hw : IsVar F y w)
    (hlim : Tendsto w atTop (𝓝 0)) (W : E ≃L[ℝ] X × Y) (τ₁ : ℝ) :
    BoundedFuture (fun τ => (W (w (τ + τ₁))).1) (fun τ => (W (w (τ + τ₁))).2) := by
  obtain ⟨R, hR⟩ := exists_bound_Ici hw.continuous hlim τ₁
  refine ⟨‖(W : E →L[ℝ] X × Y)‖ * R, fun τ hτ => ?_⟩
  have h1 : ‖W (w (τ + τ₁))‖ ≤ ‖(W : E →L[ℝ] X × Y)‖ * R :=
    ((W : E →L[ℝ] X × Y).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hR _ (by linarith)) (norm_nonneg _))
  exact ⟨(norm_fst_le _).trans h1, (norm_snd_le _).trans h1⟩

/-- From the shifted coordinates back to the curve. -/
lemma tendsto_of_coords {l : Filter ℝ} (hl : ∀ τ₁ : ℝ, Tendsto (fun t => t - τ₁) l l)
    {w : ℝ → E} {W : E ≃L[ℝ] X × Y} {τ₁ : ℝ}
    (h : Tendsto (fun τ => W (w (τ + τ₁))) l (𝓝 0)) : Tendsto w l (𝓝 0) := by
  have h3 := ((W.symm.continuous.tendsto 0).comp h).comp (hl τ₁)
  rw [map_zero] at h3
  refine h3.congr fun t => ?_
  simp

/-- **(R1b)** With the rest data at the left end, a variation bounded in the past in the
coordinates tends to `0` at `-∞`. -/
theorem tendsto_atBot_of_boundedPast {gu : X × Y → X} {gs : X × Y → Y} {A : X →L[ℝ] X}
    {D : Y →L[ℝ] Y} {a b ℓ ρ L : ℝ} {p : E} {W : E ≃L[ℝ] X × Y} {τ₁ : ℝ}
    (hd : RestData gu gs A D (DuOf F p W) (DsOf F p W) a b ℓ ρ) (hL : 0 < L)
    (hL1 : ℓ < (b - ℓ) * L) (hL2 : ℓ * L < a - ℓ)
    (hmem : ∀ τ ≤ 0, ((W (y (τ + τ₁) - p)).1, (W (y (τ + τ₁) - p)).2)
      ∈ Metric.closedBall (0 : X × Y) ρ)
    {w : ℝ → E} (hw : IsVar F y w)
    (hb : BoundedPast (fun τ => (W (w (τ + τ₁))).1) (fun τ => (W (w (τ + τ₁))).2)) :
    Tendsto w atBot (𝓝 0) := by
  have hv := hw.backwardVariation p W τ₁
  have hdec := variation_decay hd hL hL1 hL2 hmem hv hb
  have hcone := variation_in_cone hd hL hL1 hL2 hmem hv hb
  have hc : 0 < a - ℓ - ℓ * L := by linarith
  obtain ⟨C, hC⟩ : ∃ C, C = ‖(W (w (0 + τ₁))).1‖ := ⟨_, rfl⟩
  have hexp : Tendsto (fun τ => (1 + L) * (C * Real.exp ((a - ℓ - ℓ * L) * τ))) atBot
      (𝓝 0) := by
    have h1 := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hc)
    have h2 := (h1.const_mul C).const_mul (1 + L)
    simpa using h2
  have hW : Tendsto (fun τ => W (w (τ + τ₁))) atBot (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards [eventually_le_atBot 0] with τ hτ
    have h1 := hdec τ hτ
    have h2 := hcone τ hτ
    rw [← hC] at h1
    have h3 : 0 ≤ C * Real.exp ((a - ℓ - ℓ * L) * τ) := by rw [hC]; positivity
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · nlinarith
    · nlinarith [norm_nonneg (W (w (τ + τ₁))).1]
  exact tendsto_of_coords (fun τ₁ => tendsto_atBot_add_const_right _ _ tendsto_id) hW

/-- **(R1c)** With the rest data at the right end, a variation bounded in the future in the
coordinates tends to `0` at `+∞`. -/
theorem tendsto_atTop_of_boundedFuture {gu : X × Y → X} {gs : X × Y → Y} {A : X →L[ℝ] X}
    {D : Y →L[ℝ] Y} {a b ℓ ρ L : ℝ} {p : E} {W : E ≃L[ℝ] X × Y} {τ₁ : ℝ}
    (hd : RestData gu gs A D (DuOf F p W) (DsOf F p W) a b ℓ ρ) (hL : 0 < L)
    (hL1 : ℓ < (a - ℓ) * L) (hL2 : ℓ * L < b - ℓ)
    (hmem : ∀ τ ≥ 0, ((W (y (τ + τ₁) - p)).1, (W (y (τ + τ₁) - p)).2)
      ∈ Metric.closedBall (0 : X × Y) ρ)
    {w : ℝ → E} (hw : IsVar F y w)
    (hb : BoundedFuture (fun τ => (W (w (τ + τ₁))).1) (fun τ => (W (w (τ + τ₁))).2)) :
    Tendsto w atTop (𝓝 0) := by
  have hv := hw.forwardVariation p W τ₁
  have hcone := forward_variation_in_cone hd hL hL1 hL2 hmem hv hb
  have hdec := variation_decay hd.reverse hL hL1 hL2
    (u₀ := fun t => (W (y (-t + τ₁) - p)).2) (s₀ := fun t => (W (y (-t + τ₁) - p)).1)
    (fun τ hτ => Perron.swap_mem_closedBall.mp (hmem (-τ) (by linarith))) hv.reverse
    hb.reverse
  have hc : 0 < b - ℓ - ℓ * L := by linarith
  obtain ⟨C, hC⟩ : ∃ C, C = ‖(W (w (-0 + τ₁))).2‖ := ⟨_, rfl⟩
  have hexp : Tendsto (fun τ => (1 + L) * (C * Real.exp ((b - ℓ - ℓ * L) * -τ))) atTop
      (𝓝 0) := by
    have h1 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.const_mul_atBot hc)
    have h2 := (h1.const_mul C).const_mul (1 + L)
    simpa using h2
  have hW : Tendsto (fun τ => W (w (τ + τ₁))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards [eventually_ge_atTop 0] with τ hτ
    have h1 := hdec (-τ) (by linarith)
    have h2 := hcone τ hτ
    simp only [neg_neg] at h1 h2
    rw [← hC] at h1
    have h3 : 0 ≤ C * Real.exp ((b - ℓ - ℓ * L) * -τ) := by rw [hC]; positivity
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · nlinarith [norm_nonneg (W (w (τ + τ₁))).2]
    · nlinarith
  exact tendsto_of_coords (fun τ₁ => tendsto_atTop_add_const_right _ _ tendsto_id) hW

end Coords

/-! ### The data at the two ends -/

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {F : E → E} {y : ℝ → E}

/-- What is used at the left end (the rest point `p` with coordinates `W`, reached for
`τ ≤ 0` after the shift `τ₁`): variations bounded in the past decay, and `A₀` is the derivative
of the unstable graph, characterized by the variations bounded in the past. -/
structure PastData (F : E → E) (y : ℝ → E) (p : E) (W : E ≃L[ℝ] X × Y) (τ₁ : ℝ)
    (A₀ : X →L[ℝ] Y) : Prop where
  decay : ∀ w, IsVar F y w →
    BoundedPast (fun τ => (W (w (τ + τ₁))).1) (fun τ => (W (w (τ + τ₁))).2) →
    Tendsto w atBot (𝓝 0)
  tangent : ∀ (wu : ℝ → X) (ws : ℝ → Y), BackwardVariation (DuOf F p W) (DsOf F p W)
    (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2) wu ws →
    BoundedPast wu ws → ws 0 = A₀ (wu 0)
  ex : ∀ d : X, ∃ (wu : ℝ → X) (ws : ℝ → Y), BackwardVariation (DuOf F p W) (DsOf F p W)
    (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2) wu ws ∧
    BoundedPast wu ws ∧ wu 0 = d ∧ ws 0 = A₀ d

/-- What is used at the right end: variations bounded in the future decay, and `B₀` is the
derivative of the stable graph `u = Ψ s`, characterized by the variations bounded in the
future. -/
structure FutureData (F : E → E) (y : ℝ → E) (p : E) (W : E ≃L[ℝ] X × Y) (τ₁ : ℝ)
    (B₀ : Y →L[ℝ] X) : Prop where
  decay : ∀ w, IsVar F y w →
    BoundedFuture (fun τ => (W (w (τ + τ₁))).1) (fun τ => (W (w (τ + τ₁))).2) →
    Tendsto w atTop (𝓝 0)
  tangent : ∀ (wu : ℝ → X) (ws : ℝ → Y), ForwardVariation (DuOf F p W) (DsOf F p W)
    (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2) wu ws →
    BoundedFuture wu ws → wu 0 = B₀ (ws 0)
  ex : ∀ d : Y, ∃ (wu : ℝ → X) (ws : ℝ → Y), ForwardVariation (DuOf F p W) (DsOf F p W)
    (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2) wu ws ∧
    BoundedFuture wu ws ∧ ws 0 = d ∧ wu 0 = B₀ d

theorem pastData_of_restData {gu : X × Y → X} {gs : X × Y → Y} {A : X →L[ℝ] X}
    {D : Y →L[ℝ] Y} {a b ℓ ρ L : ℝ} {p : E} {W : E ≃L[ℝ] X × Y} {τ₁ : ℝ} {A₀ : X →L[ℝ] Y}
    (hd : RestData gu gs A D (DuOf F p W) (DsOf F p W) a b ℓ ρ) (hL : 0 < L)
    (hL1 : ℓ < (b - ℓ) * L) (hL2 : ℓ * L < a - ℓ)
    (hmem : ∀ τ ≤ 0, ((W (y (τ + τ₁) - p)).1, (W (y (τ + τ₁) - p)).2)
      ∈ Metric.closedBall (0 : X × Y) ρ)
    (hA₀ : ∀ (wu : ℝ → X) (ws : ℝ → Y), BackwardVariation (DuOf F p W) (DsOf F p W)
      (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2) wu ws →
      BoundedPast wu ws → ws 0 = A₀ (wu 0))
    (hA₀ex : ∀ d : X, ∃ (wu : ℝ → X) (ws : ℝ → Y), BackwardVariation (DuOf F p W)
      (DsOf F p W) (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2) wu ws ∧
      BoundedPast wu ws ∧ wu 0 = d ∧ ws 0 = A₀ d) :
    PastData F y p W τ₁ A₀ :=
  ⟨fun _ hw hb => tendsto_atBot_of_boundedPast hd hL hL1 hL2 hmem hw hb, hA₀, hA₀ex⟩

theorem futureData_of_restData {gu : X × Y → X} {gs : X × Y → Y} {A : X →L[ℝ] X}
    {D : Y →L[ℝ] Y} {a b ℓ ρ L : ℝ} {p : E} {W : E ≃L[ℝ] X × Y} {τ₁ : ℝ} {B₀ : Y →L[ℝ] X}
    (hd : RestData gu gs A D (DuOf F p W) (DsOf F p W) a b ℓ ρ) (hL : 0 < L)
    (hL1 : ℓ < (a - ℓ) * L) (hL2 : ℓ * L < b - ℓ)
    (hmem : ∀ τ ≥ 0, ((W (y (τ + τ₁) - p)).1, (W (y (τ + τ₁) - p)).2)
      ∈ Metric.closedBall (0 : X × Y) ρ)
    (hB₀ : ∀ (wu : ℝ → X) (ws : ℝ → Y), ForwardVariation (DuOf F p W) (DsOf F p W)
      (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2) wu ws →
      BoundedFuture wu ws → wu 0 = B₀ (ws 0))
    (hB₀ex : ∀ d : Y, ∃ (wu : ℝ → X) (ws : ℝ → Y), ForwardVariation (DuOf F p W)
      (DsOf F p W) (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2) wu ws ∧
      BoundedFuture wu ws ∧ ws 0 = d ∧ wu 0 = B₀ d) :
    FutureData F y p W τ₁ B₀ :=
  ⟨fun _ hw hb => tendsto_atTop_of_boundedFuture hd hL hL1 hL2 hmem hw hb, hB₀, hB₀ex⟩

/-- **The left end from the unstable manifold.** With the hypotheses of
`unstable_manifold_hasFDerivAt` for the adapted field and the backward orbit of `y` in the
ball, the derivative `A₀` of the graph exists and `PastData` holds. -/
theorem exists_pastData [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {gu : X × Y → X} {gs : X × Y → Y} {A : X →L[ℝ] X}
    {D : Y →L[ℝ] Y} {a b ℓ ρ L : ℝ} {p : E} {W : E ≃L[ℝ] X × Y} {τ₁ : ℝ} {Φ : X → Y}
    (hd : RestData gu gs A D (DuOf F p W) (DsOf F p W) a b ℓ ρ)
    (hDu : ContinuousOn (DuOf F p W) (Metric.closedBall (0 : X × Y) ρ))
    (hDs : ContinuousOn (DsOf F p W) (Metric.closedBall (0 : X × Y) ρ))
    (hL : 0 < L) (hL1 : ℓ < (b - ℓ) * L) (hL2 : ℓ * L < a - ℓ)
    (hex : ∀ x : X, ‖x‖ + ℓ * ρ / a ≤ ρ → ∃ (u : ℝ → X) (s : ℝ → Y),
      Cone.BackwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u s 0 ∧ u 0 = x ∧ s 0 = Φ x)
    (huniq : ∀ (u : ℝ → X) (s : ℝ → Y),
      Cone.BackwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u s 0 →
      ‖u 0‖ + ℓ * ρ / a ≤ ρ →
      s 0 = Φ (u 0) ∧ (∀ t ≤ 0, ‖s t‖ ≤ L * ‖u t‖) ∧
        ∀ t ≤ 0, ‖u t‖ ≤ ‖u 0‖ * Real.exp ((a - ℓ - ℓ * L) * (t - 0)))
    (hlip : ∀ x x' : X, ‖x‖ + ℓ * ρ / a ≤ ρ → ‖x'‖ + ℓ * ρ / a ≤ ρ →
      ‖Φ x - Φ x'‖ ≤ L * ‖x - x'‖)
    (o₀ : Cone.BackwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ)
      (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2) 0)
    (hu₀ : ‖(W (y (0 + τ₁) - p)).1‖ + ℓ * ρ / a < ρ) :
    ∃ A₀ : X →L[ℝ] Y, HasFDerivAt Φ A₀ (W (y (0 + τ₁) - p)).1 ∧ ‖A₀‖ ≤ L ∧
      PastData F y p W τ₁ A₀ := by
  obtain ⟨A₀, hFD, hn, hA₀, hA₀ex⟩ := unstable_manifold_hasFDerivAt (Φ := Φ) hd hDu hDs hL hL1
    hL2 hex huniq hlip o₀ hu₀
  exact ⟨A₀, hFD, hn, pastData_of_restData hd hL hL1 hL2 o₀.mem hA₀ hA₀ex⟩

/-- **The right end from the stable manifold.** -/
theorem exists_futureData [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {gu : X × Y → X} {gs : X × Y → Y} {A : X →L[ℝ] X}
    {D : Y →L[ℝ] Y} {a b ℓ ρ L : ℝ} {p : E} {W : E ≃L[ℝ] X × Y} {τ₁ : ℝ} {Ψ : Y → X}
    (hd : RestData gu gs A D (DuOf F p W) (DsOf F p W) a b ℓ ρ)
    (hDu : ContinuousOn (DuOf F p W) (Metric.closedBall (0 : X × Y) ρ))
    (hDs : ContinuousOn (DsOf F p W) (Metric.closedBall (0 : X × Y) ρ))
    (hL : 0 < L) (hL1 : ℓ < (a - ℓ) * L) (hL2 : ℓ * L < b - ℓ)
    (hex : ∀ y : Y, ‖y‖ + ℓ * ρ / b ≤ ρ → ∃ (u : ℝ → X) (s : ℝ → Y),
      Cone.ForwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u s 0 ∧ s 0 = y ∧ u 0 = Ψ y)
    (huniq : ∀ (u : ℝ → X) (s : ℝ → Y),
      Cone.ForwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ) u s 0 →
      ‖s 0‖ + ℓ * ρ / b ≤ ρ →
      u 0 = Ψ (s 0) ∧ (∀ t ≥ 0, ‖u t‖ ≤ L * ‖s t‖) ∧
        ∀ t ≥ 0, ‖s t‖ ≤ ‖s 0‖ * Real.exp (-(b - ℓ - ℓ * L) * t))
    (hlip : ∀ y y' : Y, ‖y‖ + ℓ * ρ / b ≤ ρ → ‖y'‖ + ℓ * ρ / b ≤ ρ →
      ‖Ψ y - Ψ y'‖ ≤ L * ‖y - y'‖)
    (o₀ : Cone.ForwardOrbit gu gs (Metric.closedBall (0 : X × Y) ρ)
      (fun τ => (W (y (τ + τ₁) - p)).1) (fun τ => (W (y (τ + τ₁) - p)).2) 0)
    (hs₀ : ‖(W (y (0 + τ₁) - p)).2‖ + ℓ * ρ / b < ρ) :
    ∃ B₀ : Y →L[ℝ] X, HasFDerivAt Ψ B₀ (W (y (0 + τ₁) - p)).2 ∧ ‖B₀‖ ≤ L ∧
      FutureData F y p W τ₁ B₀ := by
  obtain ⟨B₀, hFD, hn, hB₀, hB₀ex⟩ := stable_manifold_hasFDerivAt (Ψ := Ψ) hd hDu hDs hL hL1
    hL2 hex huniq hlip o₀ hs₀
  exact ⟨B₀, hFD, hn, futureData_of_restData hd hL hL1 hL2 o₀.mem hB₀ hB₀ex⟩

end Ends


/-! ### The defect map and the dimension count -/

section Rank

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {X₁ Y₁ : Type*} [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁]
  [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁]
  {X₂ Y₂ : Type*} [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂]
  [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂]
  {F : E → E} {y : ℝ → E}

/-- **(R2) The defect map.** Along `y`, with `PastData` at `(pL, WL, τL)` and `FutureData` at
`(pE, WE, τE)`: there is a linear family `Wv κ` of global variations starting on the tangent
space of the unstable manifold, `WL (Wv κ τL) = (κ, A₀ κ)`, all tending to `0` at `-∞`, and a
linear map `Λ κ = (WE (Wv κ τE)).1 - B₀ (WE (Wv κ τE)).2` such that `Λ κ = 0` exactly when
`Wv κ` tends to `0` at `+∞`; every decaying variation is `Wv κ` for the unique
`κ = (WL (w τL)).1`, and this `κ` lies in `ker Λ`. -/
theorem transit_defect (hc : Continuous fun t => fderiv ℝ F (y t)) {K : ℝ} (hK0 : 0 < K)
    (hK : ∀ t, ‖fderiv ℝ F (y t)‖ ≤ K)
    {pL : E} {WL : E ≃L[ℝ] X₁ × Y₁} {τL : ℝ} {A₀ : X₁ →L[ℝ] Y₁}
    {pE : E} {WE : E ≃L[ℝ] X₂ × Y₂} {τE : ℝ} {B₀ : Y₂ →L[ℝ] X₂}
    (hP : PastData F y pL WL τL A₀) (hF : FutureData F y pE WE τE B₀) :
    ∃ (Wv : X₁ →ₗ[ℝ] (ℝ → E)) (Λ : X₁ →ₗ[ℝ] X₂),
      (∀ κ, IsVar F y (Wv κ)) ∧ (∀ κ, WL (Wv κ τL) = (κ, A₀ κ)) ∧
      (∀ κ, Tendsto (Wv κ) atBot (𝓝 0)) ∧
      (∀ κ, Λ κ = (WE (Wv κ τE)).1 - B₀ (WE (Wv κ τE)).2) ∧
      (∀ κ, Λ κ = 0 ↔ Tendsto (Wv κ) atTop (𝓝 0)) ∧
      (∀ κ, Λ κ = 0 ↔ DecayingVar F y (Wv κ)) ∧
      (∀ w, DecayingVar F y w → Λ (WL (w τL)).1 = 0 ∧ w = Wv (WL (w τL)).1) := by
  -- the solution operator
  choose S hSv hS0 using fun x : E => IsVar.exists hc hK0 hK τL x
  have hSadd : ∀ x x', S (x + x') = S x + S x' := fun x x' =>
    IsVar.eq_of_eq hK (hSv _) ((hSv x).add (hSv x')) (t₀ := τL)
      (by rw [hS0, Pi.add_apply, hS0, hS0])
  have hSsmul : ∀ (c : ℝ) x, S (c • x) = c • S x := fun c x =>
    IsVar.eq_of_eq hK (hSv _) ((hSv x).smul c) (t₀ := τL)
      (by rw [hS0, Pi.smul_apply, hS0])
  obtain ⟨Wv, hWv⟩ : ∃ Wv : X₁ →ₗ[ℝ] (ℝ → E), ∀ κ, Wv κ = S (WL.symm (κ, A₀ κ)) := by
    refine ⟨{ toFun := fun κ => S (WL.symm (κ, A₀ κ))
              map_add' := fun κ κ' => ?_
              map_smul' := fun c κ => ?_ }, fun _ => rfl⟩
    · have e : ((κ + κ', A₀ (κ + κ')) : X₁ × Y₁) = (κ, A₀ κ) + (κ', A₀ κ') := by simp
      rw [e, map_add, hSadd]
    · have e : ((c • κ, A₀ (c • κ)) : X₁ × Y₁) = c • (κ, A₀ κ) := by simp
      simp only [RingHom.id_apply]
      rw [e, map_smul, hSsmul]
  have hWvar : ∀ κ, IsVar F y (Wv κ) := fun κ => by rw [hWv]; exact hSv _
  have hWL : ∀ κ, WL (Wv κ τL) = (κ, A₀ κ) := fun κ => by
    rw [hWv, hS0, WL.apply_symm_apply]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : X₁ →ₗ[ℝ] X₂,
      ∀ κ, Λ κ = (WE (Wv κ τE)).1 - B₀ (WE (Wv κ τE)).2 := by
    refine ⟨{ toFun := fun κ => (WE (Wv κ τE)).1 - B₀ (WE (Wv κ τE)).2
              map_add' := fun κ κ' => ?_
              map_smul' := fun c κ => ?_ }, fun _ => rfl⟩
    · simp only [map_add, Pi.add_apply, Prod.fst_add, Prod.snd_add]; abel
    · simp only [map_smul, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
        smul_sub]
  -- every `Wv κ` decays in the past
  have hpast : ∀ κ, Tendsto (Wv κ) atBot (𝓝 0) := by
    intro κ
    obtain ⟨wu, ws, hv, hb, h0u, h0s⟩ := hP.ex κ
    have heq := coords_eq_backward hK (hWvar κ) hv (by rw [hWL, h0u, h0s])
    refine hP.decay _ (hWvar κ) ?_
    obtain ⟨R, hR⟩ := hb
    exact ⟨R, fun t ht => by beta_reduce; rw [heq t ht]; exact hR t ht⟩
  -- the defect vanishes exactly for the variations decaying in the future
  have hfut : ∀ κ, Λ κ = 0 ↔ Tendsto (Wv κ) atTop (𝓝 0) := by
    intro κ
    constructor
    · intro h0
      rw [hΛ, sub_eq_zero] at h0
      obtain ⟨vu, vs, hv, hb, h0s, h0u⟩ := hF.ex (WE (Wv κ τE)).2
      have heq := coords_eq_forward hK (hWvar κ) hv (by rw [h0s, h0u, ← h0])
      refine hF.decay _ (hWvar κ) ?_
      obtain ⟨R, hR⟩ := hb
      exact ⟨R, fun t ht => by beta_reduce; rw [heq t ht]; exact hR t ht⟩
    · intro hlim
      have h := hF.tangent _ _ ((hWvar κ).forwardVariation pE WE τE)
        (boundedFuture_of_tendsto (hWvar κ) hlim WE τE)
      simp only [zero_add] at h
      rw [hΛ, h, sub_self]
  have hdec : ∀ κ, Λ κ = 0 ↔ DecayingVar F y (Wv κ) := fun κ =>
    ⟨fun h => ⟨hWvar κ, hpast κ, (hfut κ).mp h⟩, fun h => (hfut κ).mpr h.2.2⟩
  refine ⟨Wv, Λ, hWvar, hWL, hpast, hΛ, hfut, hdec, fun w hw => ?_⟩
  have htan := hP.tangent _ _ (hw.1.backwardVariation pL WL τL)
    (boundedPast_of_tendsto hw.1 hw.2.1 WL τL)
  simp only [zero_add] at htan
  have hweq : w = Wv (WL (w τL)).1 := by
    refine IsVar.eq_of_eq hK hw.1 (hWvar _) (t₀ := τL) (WL.injective ?_)
    rw [hWL]
    exact Prod.ext rfl htan
  refine ⟨(hfut _).mpr ?_, hweq⟩
  rw [← hweq]; exact hw.2.2

/-- **(R2) The dimension count.** Under transversality the kernel of the defect map has
dimension at most two; if the unstable space has dimension three, the defect map is not zero.
If moreover two decaying variations are linearly independent, the kernel has dimension exactly
two. -/
theorem transit_rank_abstract [FiniteDimensional ℝ X₁]
    (hc : Continuous fun t => fderiv ℝ F (y t)) {K : ℝ} (hK0 : 0 < K)
    (hK : ∀ t, ‖fderiv ℝ F (y t)‖ ≤ K)
    {pL : E} {WL : E ≃L[ℝ] X₁ × Y₁} {τL : ℝ} {A₀ : X₁ →L[ℝ] Y₁}
    {pE : E} {WE : E ≃L[ℝ] X₂ × Y₂} {τE : ℝ} {B₀ : Y₂ →L[ℝ] X₂}
    (hP : PastData F y pL WL τL A₀) (hF : FutureData F y pE WE τE B₀)
    (htr : TransversalVar F y) :
    ∃ (Wv : X₁ →ₗ[ℝ] (ℝ → E)) (Λ : X₁ →ₗ[ℝ] X₂),
      (∀ κ, IsVar F y (Wv κ)) ∧ (∀ κ, WL (Wv κ τL) = (κ, A₀ κ)) ∧
      (∀ κ, Tendsto (Wv κ) atBot (𝓝 0)) ∧
      (∀ κ, Λ κ = (WE (Wv κ τE)).1 - B₀ (WE (Wv κ τE)).2) ∧
      (∀ κ, Λ κ = 0 ↔ DecayingVar F y (Wv κ)) ∧
      (∀ w, DecayingVar F y w → Λ (WL (w τL)).1 = 0 ∧ w = Wv (WL (w τL)).1) ∧
      finrank ℝ (LinearMap.ker Λ) ≤ 2 ∧
      (finrank ℝ X₁ = 3 → ∃ κ₀, Λ κ₀ ≠ 0) ∧
      (∀ w₁ w₂, DecayingVar F y w₁ → DecayingVar F y w₂ → LinearIndependent ℝ ![w₁, w₂] →
        finrank ℝ (LinearMap.ker Λ) = 2) := by
  obtain ⟨Wv, Λ, hWvar, hWL, hpast, hΛ, -, hdec, hall⟩ := transit_defect hc hK0 hK hP hF
  have hle : finrank ℝ (LinearMap.ker Λ) ≤ 2 := by
    obtain ⟨w₁, w₂, -, -, hspan⟩ := htr
    have hsub : LinearMap.ker Λ ≤ Submodule.span ℝ (Set.range ![(WL (w₁ τL)).1, (WL (w₂ τL)).1]) := by
      intro κ hκ
      obtain ⟨c₁, c₂, hc⟩ := hspan _ ((hdec κ).mp (LinearMap.mem_ker.mp hκ))
      have h := congrArg Prod.fst (hWL κ)
      rw [hc τL, map_add, map_smul, map_smul] at h
      simp only [Prod.fst_add, Prod.smul_fst] at h
      rw [← h]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    have h2 : finrank ℝ (Submodule.span ℝ
        (Set.range ![(WL (w₁ τL)).1, (WL (w₂ τL)).1])) ≤ 2 :=
      (finrank_range_le_card (R := ℝ) ![(WL (w₁ τL)).1, (WL (w₂ τL)).1]).trans_eq
        (Fintype.card_fin 2)
    exact (Submodule.finrank_mono hsub).trans h2
  refine ⟨Wv, Λ, hWvar, hWL, hpast, hΛ, hdec, hall, hle, fun h3 => ?_, fun w₁ w₂ h₁ h₂ hli => ?_⟩
  · by_contra hcon
    push_neg at hcon
    have htop : LinearMap.ker Λ = ⊤ := LinearMap.ker_eq_top.mpr (LinearMap.ext hcon)
    rw [htop, finrank_top, h3] at hle
    omega
  · refine le_antisymm hle ?_
    obtain ⟨hk₁, he₁⟩ := hall w₁ h₁
    obtain ⟨hk₂, he₂⟩ := hall w₂ h₂
    have hli' : LinearIndependent ℝ ![(WL (w₁ τL)).1, (WL (w₂ τL)).1] := by
      refine LinearIndependent.of_comp Wv ?_
      have e : Wv ∘ ![(WL (w₁ τL)).1, (WL (w₂ τL)).1] = ![w₁, w₂] := by
        funext i
        fin_cases i
        · exact he₁.symm
        · exact he₂.symm
      rw [e]; exact hli
    have hsub : Submodule.span ℝ (Set.range ![(WL (w₁ τL)).1, (WL (w₂ τL)).1])
        ≤ LinearMap.ker Λ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hk₁
      · exact hk₂
    have h2 := finrank_span_eq_card hli'
    have h3 := Submodule.finrank_mono hsub
    rw [h2] at h3
    exact h3

end Rank

/-! ### The normalized form -/

section Normal

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁]
  [FiniteDimensional ℝ X₁] [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂]

/-- A vector `e` outside the kernel of a functional `g`, together with two independent vectors of
a two-dimensional subspace of the kernel, is a basis. -/
lemma exists_triple (g : X₁ →ₗ[ℝ] ℝ) {e : X₁} (hge : g e ≠ 0) (S : Submodule ℝ X₁)
    (hS : S ≤ LinearMap.ker g) (h2 : finrank ℝ S = 2) :
    ∃ f₁ f₂ : X₁, f₁ ∈ S ∧ f₂ ∈ S ∧ LinearIndependent ℝ ![e, f₁, f₂] := by
  let bas := Module.finBasisOfFinrankEq ℝ S h2
  refine ⟨bas 0, bas 1, (bas 0).2, (bas 1).2, ?_⟩
  have hpair : LinearIndependent ℝ ![(bas 0 : X₁), (bas 1 : X₁)] := by
    have h := bas.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
    have e : ![(bas 0 : X₁), (bas 1 : X₁)] = S.subtype ∘ bas := by
      funext i
      fin_cases i <;> rfl
    rw [e]; exact h
  refine linearIndependent_fin_cons.mpr ⟨hpair, fun hmem => hge ?_⟩
  have hsp : Submodule.span ℝ (Set.range ![(bas 0 : X₁), (bas 1 : X₁)]) ≤ LinearMap.ker g := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hS (bas 0).2
    · exact hS (bas 1).2
  exact LinearMap.mem_ker.mp (hsp hmem)

/-- **(R3) The normalized form.** A linear map `Λ` on a three-dimensional space with
`Λ κ₀ ≠ 0` has a unit vector `e` and a functional `φ` of norm at most one with
`φ (Λ e) ≠ 0`, and `f₁, f₂` with `φ (Λ fᵢ) = 0` completing `e` to a basis. If `ker Λ` has
dimension two, `f₁, f₂` can be taken in `ker Λ`. -/
theorem normal_form (Λ : X₁ →ₗ[ℝ] X₂) (h3 : finrank ℝ X₁ = 3) {κ₀ : X₁} (hκ₀ : Λ κ₀ ≠ 0) :
    ∃ (e : X₁) (φ : X₂ →L[ℝ] ℝ), ‖e‖ = 1 ∧ ‖φ‖ ≤ 1 ∧ φ (Λ e) ≠ 0 ∧
      (∃ f₁ f₂ : X₁, φ (Λ f₁) = 0 ∧ φ (Λ f₂) = 0 ∧ LinearIndependent ℝ ![e, f₁, f₂]) ∧
      (finrank ℝ (LinearMap.ker Λ) = 2 →
        ∃ f₁ f₂ : X₁, Λ f₁ = 0 ∧ Λ f₂ = 0 ∧ LinearIndependent ℝ ![e, f₁, f₂]) := by
  have hκ0 : κ₀ ≠ 0 := fun h => hκ₀ (by rw [h, map_zero])
  have hn : 0 < ‖κ₀‖ := norm_pos_iff.mpr hκ0
  obtain ⟨e, he⟩ : ∃ e, e = ‖κ₀‖⁻¹ • κ₀ := ⟨_, rfl⟩
  have hΛe : Λ e ≠ 0 := by
    rw [he, map_smul]
    exact smul_ne_zero (inv_ne_zero hn.ne') hκ₀
  have hun : 0 < ‖Λ e‖ := norm_pos_iff.mpr hΛe
  obtain ⟨φ, hφ⟩ : ∃ φ : X₂ →L[ℝ] ℝ, φ = innerSL ℝ (‖Λ e‖⁻¹ • Λ e) := ⟨_, rfl⟩
  have hφn : ‖φ‖ ≤ 1 := by
    rw [hφ, innerSL_apply_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hun.ne']
  have hφe : φ (Λ e) ≠ 0 := by
    rw [hφ, innerSL_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have : ‖Λ e‖⁻¹ * ‖Λ e‖ ^ 2 = ‖Λ e‖ := by field_simp; try ring
    rw [this]; exact hun.ne'
  have heu : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  let g : X₁ →ₗ[ℝ] ℝ := (φ : X₂ →ₗ[ℝ] ℝ).comp Λ
  have hge : g e ≠ 0 := hφe
  -- the kernel of `g` has dimension two
  have hrange : LinearMap.range g = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun r => ⟨(r / g e) • e, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hge]
  have hker : finrank ℝ (LinearMap.ker g) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker g
    rw [hrange, finrank_top, Module.finrank_self, h3] at h
    omega
  obtain ⟨f₁, f₂, hf₁, hf₂, hli⟩ := exists_triple g hge _ le_rfl hker
  refine ⟨e, φ, heu, hφn, hφe, ⟨f₁, f₂, hf₁, hf₂, hli⟩, fun hk => ?_⟩
  have hsub : LinearMap.ker Λ ≤ LinearMap.ker g := fun κ hκ => by
    rw [LinearMap.mem_ker] at hκ ⊢
    show φ (Λ κ) = 0
    rw [hκ, map_zero]
  obtain ⟨f₁, f₂, hf₁, hf₂, hli⟩ := exists_triple g hge _ hsub hk
  exact ⟨f₁, f₂, hf₁, hf₂, hli⟩

end Normal

/-! ### The connecting orbit of the reduced flow -/

section Reduced

open Reduced

/-- The coefficient of the variational equation along a solution is continuous. -/
lemma continuous_fderiv_along {q : ℝ → State} (hq : IsSol q) :
    Continuous fun t => fderiv ℝ fieldVec (q t).toVec := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hc : ContinuousAt (fderiv ℝ fieldVec) (q t).toVec :=
    ((contDiffAt_fieldVec (w := (q t).toVec) (hq.reg t)).fderiv_right (m := 0)
      (by norm_num)).continuousAt
  exact ContinuousAt.comp (g := fderiv ℝ fieldVec) (f := fun t => (q t).toVec) hc
    (hq.hasDerivAt_toVec t).continuousAt

/-- Along a connecting orbit the coefficient of the variational equation is bounded. -/
lemma exists_bound_fderiv_along {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ}
    (hq : IsConnecting q ψ Δ) :
    ∃ K, 0 < K ∧ ∀ t, ‖fderiv ℝ fieldVec (q t).toVec‖ ≤ K := by
  have hL : ContinuousAt (fderiv ℝ fieldVec) Lminus.toVec :=
    ((contDiffAt_fieldVec (w := Lminus.toVec)
      (show (State.ofVec Lminus.toVec).Regular from Lminus_regular)).fderiv_right (m := 0)
      (by norm_num)).continuousAt
  have hE : ContinuousAt (fderiv ℝ fieldVec) Eplus.toVec :=
    ((contDiffAt_fieldVec (w := Eplus.toVec)
      (show (State.ofVec Eplus.toVec).Regular from Eplus_regular)).fderiv_right (m := 0)
      (by norm_num)).continuousAt
  exact exists_bound_of_tendsto (continuous_fderiv_along hq.sol)
    (hL.tendsto.comp hq.left.tendsto_toVec) (hE.tendsto.comp hq.right.tendsto_toVec)

/-- **Transit rank for a connecting orbit.** Let `q` be a transversal connecting orbit from
`Lminus` to `Eplus`, with `PastData` in the Lagrange frame after the shift `τL` (derivative `A₀`
of the unstable graph) and `FutureData` in the Euler frame after the shift `τE` (derivative `B₀`
of the stable graph `u = Ψ s`). Then the variations `Wv κ` with
`LagrangeFrame.frame (Wv κ τL) = (κ, A₀ κ)` are linear in `κ` and tend to `0` at `-∞`; the defect
`Λ κ = (EulerFrame.frame (Wv κ τE)).1 - B₀ (EulerFrame.frame (Wv κ τE)).2` is linear and vanishes
exactly when `Wv κ` is a decaying variation; every decaying variation is such a `Wv κ`;
`ker Λ` has dimension at most two (exactly two for two independent decaying variations); and
there are a unit vector `e`, a functional `φ` of norm at most one with `φ (Λ e) ≠ 0`, and
`f₁, f₂` with `φ (Λ fᵢ) = 0` completing `e` to a basis of `E3` (with `Λ fᵢ = 0` when
`ker Λ` has dimension two). -/
theorem transit_rank {q : ℝ → State} {ψ : ℝ → ℝ} {Δ : ℝ} (hq : IsConnecting q ψ Δ)
    (htr : Transversal q) {τL τE : ℝ}
    {A₀ : LagrangeFrame.E3 →L[ℝ] LagrangeFrame.E3} {B₀ : EulerFrame.E4 →L[ℝ] EulerFrame.E2}
    (hP : PastData fieldVec (fun t => (q t).toVec) Lminus.toVec LagrangeFrame.frame τL A₀)
    (hF : FutureData fieldVec (fun t => (q t).toVec) Eplus.toVec EulerFrame.frame τE B₀) :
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
          LinearIndependent ℝ ![e, f₁, f₂]) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_fderiv_along hq
  have h3 : finrank ℝ LagrangeFrame.E3 = 3 := finrank_euclideanSpace_fin
  obtain ⟨Wv, Λ, hWvar, hWL, hpast, hΛ, hdec, hall, hle, hne, hex2⟩ :=
    transit_rank_abstract (F := fieldVec) (y := fun t => (q t).toVec)
      (continuous_fderiv_along hq.sol) hK0 hK hP hF htr
  obtain ⟨κ₀, hκ₀⟩ := hne h3
  exact ⟨Wv, Λ, hWvar, hWL, hpast, hΛ, hdec, hall, hle, hex2, normal_form Λ h3 hκ₀⟩

end Reduced

end CollinearScattering.TransitRank
