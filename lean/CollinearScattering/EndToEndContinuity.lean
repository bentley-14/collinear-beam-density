import CollinearScattering.EndToEnd

/-!
# The continuity fields `hxc` and `hentry` of `ExplicitCertifiedInterval` from the Krawczyk test

`EndToEnd.ExplicitCertifiedInterval` has two continuity fields, `hxc` (the nodes `x σ i` are
continuous in `σ`) and `hentry` (the regular node at the entry of each Levi-Civita excursion is
continuous in `σ`). This file derives both from what the Krawczyk test certifies:
for each `σ` the certified node vector is the unique zero, in a compact box, of a shooting system
whose zero set is closed; continuity of the shooting maps is proved here.

## General results

* `continuousOn_of_unique`, `continuousOn_unique_zero`, `exists_continuousOn_unique_zero`
  (closed graph selection): `X` compact, `Z` closed relative to `I × X` (for instance the zero set
  of a map continuous on `I ×ˢ X`), and for each `σ ∈ I` exactly one `p ∈ X` with `(σ, p) ∈ Z`;
  then the selection is continuous on `I`.
* `exists_lipschitzOnWith_of_contDiffOn`: a `C¹` map is Lipschitz on each compact subset of its
  open domain.
* `solOn_unique`: uniqueness of solutions (derivatives within `[0, d]`, as in `Glue.SolOn`) of a
  `C¹` field inside its open domain.
* `flowMap`, `flowRel_iff`, `continuousOn_flowMap`: if from every point of a set `B` a solution
  exists on `[0, d]` and stays in a compact `S ⊆ U`, the time-`d` map is Lipschitz on `B`
  (Gronwall, `dist_le_of_trajectories_ODE_of_mem`), and "reached in time `d` inside `U`" is its
  graph.

## The shooting system (`Sys`) and the result

* `continuousAt_fromLC`, `continuousAt_GLC`, `relClosed_endL`, `relClosed_endE`: the chart map,
  the regular-chart energy and the two end conditions (graphs of the Lipschitz manifold
  functions of `Perron.exists_unstable_manifold_of_fderiv` and
  `Perron.exists_stable_manifold_of_fderiv`) are continuous, resp. closed.
* `relClosed_sys`: the zero set of `Sys` is closed relative to `I × (product of the boxes)`.
* `hxc_hentry_of_krawczyk`: the fields `hxc` and `hentry` in their exact form.
  Use: `hxc := (hxc_hentry_of_krawczyk ...).1, hentry := (hxc_hentry_of_krawczyk ...).2`.
* `eq_of_isSol`, `orbit_eq_of_x_zero`: two global collision free solutions with the same value at
  time `0` are equal; hence two certificates whose first nodes agree have the same orbit (used for
  the joins of `ComputedCertificate.ComputedChain`).

## Hypotheses of `hxc_hentry_of_krawczyk` and their kind

(F) fields of `ExplicitCertifiedInterval` already present: `h0 hN hsegR hregR hLC hG0 hLp hxLC`,
the first half of `hLL`, the radii and slopes, `o₁ hbase₁ hx₀ o₂ hbase₂ hxN`. They give the
segment equations and the end conditions of `Sys` at the certified nodes (nothing assumed).

(V) computational, certified by `family.py`, `krawczyk_fam` (called from `verify_chain.py`) for
the interval:
* `hBR`, `hBL`: each stored box of a red node is collision free, each box of a regular node avoids
  `L± = 0`, `ξ = 0`, `E1 = 0` (interval evaluation on the box);
* `hexR`, `hexL`: on each segment the flow from every point of the stored box of its first node
  exists for the duration and stays in a compact subset of the domain (`seg_sig` on the hulls
  `xh ± (w |th| + w² |t2h| + rad)`, the union of the step enclosures);
* `hin`, `hGR`, `hph`, `hfam`: the certified node vector lies in the boxes and solves the energy,
  phase and family equations (the existence half of the test);
* `huniq`: uniqueness in the family box `xh + σ th + σ² t2h ± rad` of the zero of `Sys` (the
  uniqueness half of the test).

No other hypothesis is used: the continuity of the shooting maps (flows, chart map, energies,
manifold graphs, phase, family) is proved. `huniq` is stated for the Lean system `Sys`; it
follows from the uniqueness certified for the code's system because a zero of `Sys` is a zero
of the code's system: full flow equations imply the five imposed coordinates, `fromLC q = z`
implies `to_lc z = q` on the box (branch fixed by the reference number), and a point of the Lean
local manifold in the ball of radius `ρ` satisfies the code's end rows with `Φ`. This is the same
correspondence between the code's equations and the Lean objects that `hsegR`, `hxLC`, `o₁`, `o₂`
state (kind L of `EndToEnd`), not an additional analytic input.
-/

open Set Filter Topology Metric
open scoped NNReal

set_option linter.unusedSectionVars false

namespace CollinearScattering.EndToEndContinuity

/-! ## Relatively closed sets and the closed graph selection lemma -/

section Selection

variable {α : Type*} [TopologicalSpace α]

/-- `Z` is closed relative to `A`: it agrees on `A` with a closed set. -/
def RelClosed (A Z : Set α) : Prop := ∃ C, IsClosed C ∧ A ∩ Z = A ∩ C

lemma relClosed_of_isClosed {A Z : Set α} (h : IsClosed Z) : RelClosed A Z := ⟨Z, h, rfl⟩

lemma relClosed_univ (A : Set α) : RelClosed A univ := relClosed_of_isClosed isClosed_univ

lemma RelClosed.congr {A Z Z' : Set α} (h : RelClosed A Z') (e : ∀ p ∈ A, p ∈ Z ↔ p ∈ Z') :
    RelClosed A Z := by
  obtain ⟨C, hC, hAC⟩ := h
  refine ⟨C, hC, ?_⟩
  rw [← hAC]
  ext p
  exact ⟨fun hp => ⟨hp.1, (e p hp.1).1 hp.2⟩, fun hp => ⟨hp.1, (e p hp.1).2 hp.2⟩⟩

lemma RelClosed.inter {A Z Z' : Set α} (h : RelClosed A Z) (h' : RelClosed A Z') :
    RelClosed A (Z ∩ Z') := by
  obtain ⟨C, hC, hAC⟩ := h
  obtain ⟨C', hC', hAC'⟩ := h'
  refine ⟨C ∩ C', hC.inter hC', ?_⟩
  ext p
  constructor
  · rintro ⟨hA, hZ, hZ'⟩
    have h1 : p ∈ A ∩ C := hAC ▸ ⟨hA, hZ⟩
    have h2 : p ∈ A ∩ C' := hAC' ▸ ⟨hA, hZ'⟩
    exact ⟨hA, h1.2, h2.2⟩
  · rintro ⟨hA, hC1, hC2⟩
    have h1 : p ∈ A ∩ Z := hAC ▸ ⟨hA, hC1⟩
    have h2 : p ∈ A ∩ Z' := hAC' ▸ ⟨hA, hC2⟩
    exact ⟨hA, h1.2, h2.2⟩

/-- A condition imposed only on the part `R` of `A` on which its functions are continuous. -/
lemma RelClosed.inter_of_restrict {A R Z : Set α} (hR : RelClosed A R)
    (hZ : RelClosed (A ∩ R) Z) : RelClosed A (R ∩ Z) := by
  obtain ⟨C, hC, hAC⟩ := hR
  obtain ⟨C', hC', hAC'⟩ := hZ
  refine ⟨C ∩ C', hC.inter hC', ?_⟩
  rw [← inter_assoc, hAC', hAC]
  ext p
  simp only [mem_inter_iff]
  tauto

lemma relClosed_iInter {ι : Sort*} {A : Set α} {Z : ι → Set α} (h : ∀ i, RelClosed A (Z i)) :
    RelClosed A (⋂ i, Z i) := by
  choose C hC hAC using h
  refine ⟨⋂ i, C i, isClosed_iInter hC, ?_⟩
  ext p
  simp only [mem_inter_iff, mem_iInter]
  constructor
  · rintro ⟨hA, hZ⟩
    exact ⟨hA, fun i => (show p ∈ A ∩ C i from hAC i ▸ ⟨hA, hZ i⟩).2⟩
  · rintro ⟨hA, hCi⟩
    exact ⟨hA, fun i => (show p ∈ A ∩ Z i from (hAC i).symm ▸ ⟨hA, hCi i⟩).2⟩

lemma relClosed_imp {A : Set α} {Z : Set α} (P : Prop) (h : P → RelClosed A Z) :
    RelClosed A {p | P → p ∈ Z} := by
  by_cases hP : P
  · exact (h hP).congr fun p _ => ⟨fun hp => hp hP, fun hp _ => hp⟩
  · exact (relClosed_univ A).congr fun p _ => ⟨fun _ => trivial, fun _ h => absurd h hP⟩

lemma relClosed_eq {β : Type*} [TopologicalSpace β] [T2Space β] {A : Set α} {f g : α → β}
    (hf : ContinuousOn f A) (hg : ContinuousOn g A) : RelClosed A {p | f p = g p} := by
  obtain ⟨C, hC, hAC⟩ := (continuousOn_iff_isClosed.mp (hf.prodMk hg)) _ isClosed_diagonal
  refine ⟨C, hC, ?_⟩
  rw [inter_comm A C, ← hAC]
  ext p
  simp [and_comm]

lemma relClosed_le {A : Set α} {f g : α → ℝ} (hf : ContinuousOn f A) (hg : ContinuousOn g A) :
    RelClosed A {p | f p ≤ g p} := by
  obtain ⟨C, hC, hAC⟩ := (continuousOn_iff_isClosed.mp (hf.prodMk hg)) _
    (isClosed_le continuous_fst continuous_snd)
  refine ⟨C, hC, ?_⟩
  rw [inter_comm A C, ← hAC]
  ext p
  simp [and_comm]

/-- **Closed graph selection.** Let `X` be compact and `Z ⊆ S × P` closed relative to `I × X`.
If for every `σ ∈ I` the point `ξ σ ∈ X` is the only `p ∈ X` with `(σ, p) ∈ Z`, then `ξ` is
continuous on `I`. -/
theorem continuousOn_of_unique {S P : Type*} [TopologicalSpace S] [TopologicalSpace P]
    {I : Set S} {X : Set P} (hX : IsCompact X) {Z : Set (S × P)} (hZ : RelClosed (I ×ˢ X) Z)
    {ξ : S → P} (hmem : ∀ σ ∈ I, ξ σ ∈ X) (hzero : ∀ σ ∈ I, (σ, ξ σ) ∈ Z)
    (huniq : ∀ σ ∈ I, ∀ p ∈ X, (σ, p) ∈ Z → p = ξ σ) : ContinuousOn ξ I := by
  intro σ₀ hσ₀
  obtain ⟨C, hC, hAC⟩ := hZ
  have himg : (fun σ => (σ, ξ σ)) '' I ⊆ C := by
    rintro _ ⟨σ, hσ, rfl⟩
    have : (σ, ξ σ) ∈ I ×ˢ X ∩ C := hAC ▸ ⟨⟨hσ, hmem σ hσ⟩, hzero σ hσ⟩
    exact this.2
  refine hX.tendsto_nhds_of_unique_mapClusterPt (eventually_nhdsWithin_of_forall hmem) ?_
  intro x hxX hcl
  have hcl' : (σ₀, x) ∈ closure ((fun σ => (σ, ξ σ)) '' I) := by
    rw [mem_closure_iff_nhds]
    intro t ht
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp ht
    have hfreq := mapClusterPt_iff_frequently.mp hcl v hv
    have hev : ∀ᶠ σ in 𝓝[I] σ₀, σ ∈ u ∧ σ ∈ I :=
      Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds hu) self_mem_nhdsWithin
    obtain ⟨σ, hσv, hσu, hσI⟩ := (hfreq.and_eventually hev).exists
    exact ⟨(σ, ξ σ), huv ⟨hσu, hσv⟩, σ, hσI, rfl⟩
  have hxC : (σ₀, x) ∈ C := hC.closure_subset_iff.mpr himg hcl'
  have : (σ₀, x) ∈ I ×ˢ X ∩ Z := hAC.symm ▸ ⟨⟨hσ₀, hxX⟩, hxC⟩
  exact huniq σ₀ hσ₀ x hxX this.2

/-- **The selection lemma for the zeros of a continuous map**: `F` continuous on `I ×ˢ X` with
`X` compact, and for each `σ ∈ I` exactly one zero `ξ σ` of `F (σ, ·)` in `X`. Then `ξ` is
continuous on `I`. -/
theorem continuousOn_unique_zero {S P Q : Type*} [TopologicalSpace S] [TopologicalSpace P]
    [TopologicalSpace Q] [T2Space Q] [Zero Q] {I : Set S} {X : Set P} (hX : IsCompact X)
    {F : S × P → Q} (hF : ContinuousOn F (I ×ˢ X)) {ξ : S → P}
    (hξ : ∀ σ ∈ I, ξ σ ∈ X ∧ F (σ, ξ σ) = 0)
    (huniq : ∀ σ ∈ I, ∀ p ∈ X, F (σ, p) = 0 → p = ξ σ) : ContinuousOn ξ I :=
  continuousOn_of_unique hX (relClosed_eq hF continuousOn_const) (fun σ hσ => (hξ σ hσ).1)
    (fun σ hσ => (hξ σ hσ).2) huniq

/-- The same with the zero only asserted to exist and be unique (`∃!`): some selection of the
zeros is continuous. -/
theorem exists_continuousOn_unique_zero {S P Q : Type*} [TopologicalSpace S] [TopologicalSpace P]
    [Nonempty P] [TopologicalSpace Q] [T2Space Q] [Zero Q] {I : Set S} {X : Set P}
    (hX : IsCompact X) {F : S × P → Q} (hF : ContinuousOn F (I ×ˢ X))
    (h : ∀ σ ∈ I, ∃! p, p ∈ X ∧ F (σ, p) = 0) :
    ∃ ξ : S → P, ContinuousOn ξ I ∧ ∀ σ ∈ I, ξ σ ∈ X ∧ F (σ, ξ σ) = 0 := by
  have h' : ∀ σ, ∃ p : P, σ ∈ I → p ∈ X ∧ F (σ, p) = 0 := fun σ => by
    by_cases hσ : σ ∈ I
    · obtain ⟨p, hp, -⟩ := h σ hσ
      exact ⟨p, fun _ => hp⟩
    · exact ⟨Classical.arbitrary P, fun h => absurd h hσ⟩
  choose ξ hξ using h'
  refine ⟨ξ, continuousOn_unique_zero hX hF hξ fun σ hσ p hp hF0 => ?_, hξ⟩
  obtain ⟨q, -, hq⟩ := h σ hσ
  exact (hq p ⟨hp, hF0⟩).trans (hq (ξ σ) (hξ σ hσ)).symm

end Selection

/-! ## A `C¹` map is Lipschitz on every compact subset of its open domain -/

section Lipschitz

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_lipschitzOnWith_of_contDiffOn {f : E → F} {U K : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ≥0, LipschitzOnWith C f K := by
  obtain ⟨ρ, hρ, hρU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hCc : IsCompact (cthickening ρ K) := hK.cthickening
  have hfd : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨C₁, hC₁⟩ := hCc.exists_bound_of_continuousOn (hfd.mono hρU)
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hKU)
  set C := max (max C₁ (2 * C₀ / ρ)) 0 with hCdef
  have hC0 : 0 ≤ C := le_max_right _ _
  refine ⟨Real.toNNReal C, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [Real.coe_toNNReal _ hC0, dist_eq_norm, dist_eq_norm]
  rcases le_or_gt ‖x - y‖ ρ with h | h
  · have hball : closedBall y ρ ⊆ cthickening ρ K := closedBall_subset_cthickening hy ρ
    have hxb : x ∈ closedBall y ρ := by rw [mem_closedBall, dist_eq_norm]; exact h
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := f) (C := C₁)
      (fun z hz => (hf.contDiffAt (hU.mem_nhds (hρU (hball hz)))).differentiableAt one_ne_zero)
      (fun z hz => hC₁ z (hball hz)) (convex_closedBall y ρ) (mem_closedBall_self hρ.le) hxb
    exact hmv.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (norm_nonneg _))
  · have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ x hx)
    calc ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ 2 * C₀ := by linarith [hC₀ x hx, hC₀ y hy]
      _ = (2 * C₀ / ρ) * ρ := by field_simp
      _ ≤ (2 * C₀ / ρ) * ‖x - y‖ := mul_le_mul_of_nonneg_left h.le (by positivity)
      _ ≤ C * ‖x - y‖ := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg _)

end Lipschitz

/-! ## The time-`d` flow map on a box, its continuity, and uniqueness of solutions -/

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- `γ` solves `γ' = F γ` on `[0, d]` (derivatives within `[0, d]`), starts at `p`, and stays in
`S` (the form in which the validated integrator certifies the flow on a box: `S` is the union of
the step enclosures). -/
def FlowSpec (F : E → E) (d : ℝ) (S : Set E) (p : E) (γ : ℝ → E) : Prop :=
  Glue.SolOn F γ (Icc 0 d) ∧ γ 0 = p ∧ ∀ t ∈ Icc 0 d, γ t ∈ S

/-- A chosen solution from `p` (meaningful when one exists). -/
noncomputable def flowSol (F : E → E) (d : ℝ) (S : Set E) (p : E) : ℝ → E :=
  Classical.epsilon (FlowSpec F d S p)

/-- **The time-`d` map of the flow** (through the chosen solution). -/
noncomputable def flowMap (F : E → E) (d : ℝ) (S : Set E) (p : E) : E := flowSol F d S p d

/-- `q` is reached from `p` in time `d` by a solution of `F` that stays in `U`. -/
def FlowRel (F : E → E) (U : Set E) (d : ℝ) (p q : E) : Prop :=
  ∃ γ : ℝ → E, Glue.SolOn F γ (Icc 0 d) ∧ γ 0 = p ∧ γ d = q ∧ ∀ t ∈ Icc 0 d, γ t ∈ U

lemma flowSol_spec {F : E → E} {d : ℝ} {S : Set E} {p : E} (h : ∃ γ, FlowSpec F d S p γ) :
    FlowSpec F d S p (flowSol F d S p) :=
  Classical.epsilon_spec h

lemma solOn_continuousOn {F : E → E} {γ : ℝ → E} {d : ℝ} (h : Glue.SolOn F γ (Icc 0 d)) :
    ContinuousOn γ (Icc 0 d) :=
  fun t ht => (h t ht).continuousWithinAt

lemma solOn_Ici {F : E → E} {γ : ℝ → E} {d : ℝ}
    (h : Glue.SolOn F γ (Icc 0 d)) {t : ℝ} (ht : t ∈ Ico 0 d) :
    HasDerivWithinAt γ (F (γ t)) (Ici t) t :=
  (h t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-- **Uniqueness of solutions** of a `C¹` field inside its open domain. -/
theorem solOn_unique {F : E → E} {U : Set E} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) {d : ℝ}
    (hd : 0 ≤ d) {γ₁ γ₂ : ℝ → E} (h₁ : Glue.SolOn F γ₁ (Icc 0 d))
    (h₂ : Glue.SolOn F γ₂ (Icc 0 d)) (hU₁ : ∀ t ∈ Icc 0 d, γ₁ t ∈ U)
    (hU₂ : ∀ t ∈ Icc 0 d, γ₂ t ∈ U) (h0 : γ₁ 0 = γ₂ 0) : γ₁ d = γ₂ d := by
  set K := γ₁ '' Icc 0 d ∪ γ₂ '' Icc 0 d with hKdef
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn (solOn_continuousOn h₁)).union
    (isCompact_Icc.image_of_continuousOn (solOn_continuousOn h₂))
  have hKU : K ⊆ U := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    exacts [hU₁ t ht, hU₂ t ht]
  obtain ⟨C, hC⟩ := exists_lipschitzOnWith_of_contDiffOn hU hF hK hKU
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => K)
    (fun _ _ => hC) (solOn_continuousOn h₁) (fun t ht => solOn_Ici h₁ ht)
    (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩) (solOn_continuousOn h₂)
    (fun t ht => solOn_Ici h₂ ht)
    (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) h0 ⟨hd, le_rfl⟩

/-- On the box where the flow is certified, the relation "reached in time `d` inside `U`" is the
graph of the time-`d` map. -/
theorem flowRel_iff {F : E → E} {U S : Set E} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hSU : S ⊆ U) {d : ℝ} (hd : 0 ≤ d) {p : E} (hex : ∃ γ, FlowSpec F d S p γ) (q : E) :
    FlowRel F U d p q ↔ q = flowMap F d S p := by
  have hs := flowSol_spec hex
  constructor
  · rintro ⟨γ, hγ, h0, hγd, hγU⟩
    rw [← hγd]
    exact solOn_unique hU hF hd hγ hs.1 hγU (fun t ht => hSU (hs.2.2 t ht))
      (h0.trans hs.2.1.symm)
  · rintro rfl
    exact ⟨_, hs.1, hs.2.1, rfl, fun t ht => hSU (hs.2.2 t ht)⟩

/-- **Continuous (Lipschitz) dependence of the time-`d` map on the initial point**, on a set `B`
from every point of which a solution staying in the compact `S ⊆ U` exists (Gronwall). -/
theorem continuousOn_flowMap {F : E → E} {U S B : Set E} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) (hS : IsCompact S) (hSU : S ⊆ U) {d : ℝ} (hd : 0 ≤ d)
    (hex : ∀ p ∈ B, ∃ γ, FlowSpec F d S p γ) : ContinuousOn (flowMap F d S) B := by
  obtain ⟨C, hC⟩ := exists_lipschitzOnWith_of_contDiffOn hU hF hS hSU
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (Real.exp (C * d)))
    fun p hp q hq => ?_).continuousOn
  have hsp := flowSol_spec (hex p hp)
  have hsq := flowSol_spec (hex q hq)
  have h := dist_le_of_trajectories_ODE_of_mem (v := fun _ => F) (s := fun _ => S) (K := C)
    (fun _ _ => hC) (solOn_continuousOn hsp.1) (fun t ht => solOn_Ici hsp.1 ht)
    (fun t ht => hsp.2.2 t (Ico_subset_Icc_self ht)) (solOn_continuousOn hsq.1)
    (fun t ht => solOn_Ici hsq.1 ht)
    (fun t ht => hsq.2.2 t (Ico_subset_Icc_self ht))
    (le_of_eq (by rw [hsp.2.1, hsq.2.1])) d ⟨hd, le_rfl⟩
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
  simpa [flowMap] using h

end Flow

/-! ## The shooting system of the verifier and the continuity of its solution -/

section Shooting

open CollinearScattering.Reduced CollinearScattering.CertificateChart
  CollinearScattering.BranchInteger

/-- The open set of regular states (no collision of body 2), the domain of `fieldVec`. -/
def UR : Set (Fin 6 → ℝ) := {w | (State.ofVec w).Regular}

/-- The open set of the regular chart on which the Levi-Civita segments are certified:
`L+ ≠ 0`, `L- ≠ 0` (the denominators of `fieldLC`), `ξ ≠ 0`, `E1 ≠ 0` (the chart map). -/
def UL : Set (Fin 6 → ℝ) := {y | Lp y ≠ 0 ∧ Lm y ≠ 0 ∧ xi y ≠ 0 ∧ E1 pair23 y ≠ 0}

lemma continuous_xi : Continuous xi := LCFlowContinuity.contDiff_xi.continuous
lemma continuous_om : Continuous om := LCFlowContinuity.contDiff_om.continuous
lemma continuous_nu : Continuous nu := LCFlowContinuity.contDiff_nu.continuous

lemma continuous_Lp : Continuous Lp := by
  unfold Lp; exact continuous_const.add (continuous_const.mul (continuous_xi.pow 2))

lemma continuous_Lm : Continuous Lm := by
  unfold Lm; exact continuous_const.sub (continuous_const.mul (continuous_xi.pow 2))

lemma continuous_E1 (c : PairMatrix) : Continuous (E1 c) := by
  unfold E1; exact (continuous_const.mul (continuous_xi.pow 2)).add continuous_const

lemma continuous_E2 (c : PairMatrix) : Continuous (E2 c) := by
  unfold E2; exact (continuous_const.mul (continuous_xi.pow 2)).add continuous_const

lemma isOpen_UR : IsOpen UR := FlowTaylor.isOpen_regular

lemma isOpen_UL : IsOpen UL :=
  (isOpen_ne_fun continuous_Lp continuous_const).inter
    ((isOpen_ne_fun continuous_Lm continuous_const).inter
      ((isOpen_ne_fun continuous_xi continuous_const).inter
        (isOpen_ne_fun (continuous_E1 pair23) continuous_const)))

lemma contDiffOn_fieldVec_UR : ContDiffOn ℝ 1 fieldVec UR :=
  FlowTaylor.contDiffOn_two_fieldVec.of_le (by norm_num)

lemma contDiffOn_fieldLC_UL : ContDiffOn ℝ 1 fieldLC UL :=
  LCFlowContinuity.contDiffOn_fieldLC.mono fun _ hy => ⟨hy.1, hy.2.1⟩

lemma continuousAt_vecC {u v w : (Fin 6 → ℝ) → ℂ} {y : Fin 6 → ℝ} (hu : ContinuousAt u y)
    (hv : ContinuousAt v y) (hw : ContinuousAt w y) :
    ContinuousAt (fun y => vecC (u y) (v y) (w y)) y := by
  rw [continuousAt_pi]
  intro i
  fin_cases i
  · exact Complex.continuous_re.continuousAt.comp hu
  · exact Complex.continuous_im.continuousAt.comp hu
  · exact Complex.continuous_re.continuousAt.comp hv
  · exact Complex.continuous_im.continuousAt.comp hv
  · exact Complex.continuous_re.continuousAt.comp hw
  · exact Complex.continuous_im.continuousAt.comp hw

/-- **The chart map `fromLC` is continuous where `ξ ≠ 0` and `E1 ≠ 0`.** -/
lemma continuousAt_fromLC (c : PairMatrix) {y : Fin 6 → ℝ} (hxi : xi y ≠ 0)
    (hE : E1 c y ≠ 0) : ContinuousAt (fromLC c) y := by
  have cm : Continuous fun y => ((mPrime y : ℝ) : ℂ) := by
    refine Complex.continuous_ofReal.comp ?_
    unfold mPrime
    exact (continuous_const.add ((Complex.continuous_normSq.comp continuous_xi).pow 2)).rpow_const
      fun _ => Or.inr (by norm_num)
  have ccx : Continuous fun y => (starRingEnd ℂ) (xi y) :=
    Complex.continuous_conj.comp continuous_xi
  have hcx : (starRingEnd ℂ) (xi y) ≠ 0 := by rwa [map_ne_zero]
  have hE1 : ContinuousAt (E1 c) y := (continuous_E1 c).continuousAt
  unfold fromLC
  apply continuousAt_vecC
  · exact (continuous_E2 c).continuousAt.div hE1 hE
  · exact (cm.continuousAt.mul (((continuous_const.mul continuous_om).continuousAt.div
      ccx.continuousAt hcx).add (continuous_const.mul continuous_nu).continuousAt)).div hE1 hE
  · exact (cm.continuousAt.mul (((continuous_const.mul continuous_om).continuousAt.div
      ccx.continuousAt hcx).add (continuous_const.mul continuous_nu).continuousAt)).div hE1 hE

/-- `GLC` is continuous where `L+ ≠ 0` and `L- ≠ 0`. -/
lemma continuousAt_GLC {y : Fin 6 → ℝ} (hp : Lp y ≠ 0) (hm : Lm y ≠ 0) :
    ContinuousAt GLC y := by
  have hAp : ‖Lp y‖ ≠ 0 := by simpa using hp
  have hAm : ‖Lm y‖ ≠ 0 := by simpa using hm
  have cW : ContinuousAt Wlc y := by
    unfold Wlc
    exact (((continuousAt_const.div (continuous_norm.comp continuous_Lp).continuousAt
      hAp).add (continuousAt_const.div (continuous_norm.comp continuous_Lm).continuousAt
      hAm)).div_const 2).sub ((Complex.continuous_normSq.comp continuous_nu).continuousAt.div_const 4)
  unfold GLC
  exact ((Complex.continuous_normSq.comp continuous_om).continuousAt.sub continuousAt_const).sub
    ((Complex.continuous_normSq.comp continuous_xi).continuousAt.mul cW)

/-- The phase condition of `krawczyk.v_jet`: `v = (x₂ + x₀ x₄ + x₁ x₅) / (1 + x₀² + x₁²)`. -/
noncomputable def phaseV (z : Fin 6 → ℝ) : ℝ :=
  (z 2 + z 0 * z 4 + z 1 * z 5) / (1 + z 0 ^ 2 + z 1 ^ 2)

lemma continuous_phaseV : Continuous phaseV := by
  unfold phaseV
  exact Continuous.div (by fun_prop) (by fun_prop) fun z => by positivity

/-- The family coordinate `dvec · x` of `krawczyk.assemble`. -/
def familyV (dvec : Fin 6 → ℝ) (z : Fin 6 → ℝ) : ℝ := ∑ c, dvec c * z c

lemma continuous_familyV (dvec : Fin 6 → ℝ) : Continuous (familyV dvec) := by
  unfold familyV
  exact continuous_finsetSum _ fun c _ => continuous_const.mul (continuous_apply c)

/-- The node of index `j` in its own chart: the regular-chart values on a Levi-Civita node, the
reduced values otherwise (the unknowns of the verifier). -/
def node (lc : ℕ → Bool) (x ynode : ℝ → ℕ → Fin 6 → ℝ) (σ : ℝ) (j : ℕ) : Fin 6 → ℝ :=
  if lc j = true then ynode σ j else x σ j

/-- The product of the stored boxes `[blo j, bhi j]`, `j ≤ N` (the hulls
`xh ± (w |th| + w² |t2h| + rad)` of the family boxes, on which `family.assemble_sig` and
`family.seg_sig` enclose the segment maps; `big` in `family.krawczyk_fam`, `hull` in
`lean_radii.py`). -/
def nodeBox (N : ℕ) (blo bhi : ℕ → Fin 6 → ℝ) : Set (Fin (N + 1) → Fin 6 → ℝ) :=
  Set.pi univ fun j => Icc (blo j) (bhi j)

lemma isCompact_nodeBox (N : ℕ) (blo bhi : ℕ → Fin 6 → ℝ) : IsCompact (nodeBox N blo bhi) :=
  isCompact_univ_pi fun _ => isCompact_Icc

/-- The end condition at `L⁻`: the point lies on the local unstable manifold in the ball of radius
`ρ` (it is the value at time `0` of a backward orbit in that ball, with the base condition). -/
def EndL (ρ : ℝ) (p : Fin 6 → ℝ) : Prop :=
  ∃ (u s : ℝ → RadiusLminus.E3),
    Cone.BackwardOrbit (adaptedU fieldVec Lminus.toVec RadiusLminus.frame)
      (adaptedS fieldVec Lminus.toVec RadiusLminus.frame)
      (Metric.closedBall (0 : RadiusLminus.E3 × RadiusLminus.E3) ρ) u s 0 ∧
    ‖u 0‖ + CertificateExplicit.ellL ρ * ρ / RadiusLminus.aL ≤ ρ ∧
    p = Lminus.toVec + RadiusLminus.frame.symm (u 0, s 0)

/-- The end condition at `E⁺`: the point lies on the local stable manifold in the ball of radius
`ρ`. -/
def EndE (ρ : ℝ) (p : Fin 6 → ℝ) : Prop :=
  ∃ (u : ℝ → RadiusEplus.E2) (s : ℝ → RadiusEplus.E4),
    Cone.ForwardOrbit (adaptedU fieldVec Eplus.toVec RadiusEplus.frame)
      (adaptedS fieldVec Eplus.toVec RadiusEplus.frame)
      (Metric.closedBall (0 : RadiusEplus.E2 × RadiusEplus.E4) ρ) u s 0 ∧
    ‖s 0‖ + CertificateExplicit.ellE ρ * ρ / RadiusEplus.bE ≤ ρ ∧
    p = Eplus.toVec + RadiusEplus.frame.symm (u 0, s 0)

/-- The equations of segment `i` between the node values `p` (node `i`) and `q` (node `i + 1`),
each in its own chart: the flow of `fieldVec` for the tick `dR i` on a segment of red.py, the flow
of `fieldLC` for the regularized time `T i` on a regular segment, followed by the chart map
`fromLC pair23` where the chart changes. -/
def SegRel (lc : ℕ → Bool) (dR T : ℕ → ℝ) (i : ℕ) (p q : Fin 6 → ℝ) : Prop :=
  (lc i = false → lc (i + 1) = false → FlowRel fieldVec UR (dR i) p q) ∧
  (lc i = false → lc (i + 1) = true → FlowRel fieldVec UR (dR i) p (fromLC pair23 q)) ∧
  (lc i = true → lc (i + 1) = true → FlowRel fieldLC UL (T i) p q) ∧
  (lc i = true → lc (i + 1) = false →
    ∃ z, FlowRel fieldLC UL (T i) p z ∧ q = fromLC pair23 z)

/-- **The shooting system at the parameter `σ`** for the unknown node vector `ξ` (node `j` in the
chart `lc j`): `ξ` lies in the family box `xh + σ th + σ² t2h ± rad` (the box `c(σ) ± rad` of
`family.krawczyk_fam`, with `t2h` half the second derivative along the family); consecutive
nodes satisfy the
segment equations; every node satisfies the energy relation of its chart; the first node is on
the local unstable manifold at `L⁻`, the last on the local stable manifold at `E⁺`; the phase
condition and the family equation hold at the middle node. -/
def Sys (N : ℕ) (lc : ℕ → Bool) (dR T : ℕ → ℝ) (ρ₁ ρ₂ : ℝ) (xh th t2h rad : ℕ → Fin 6 → ℝ)
    (mid : Fin (N + 1)) (vhat sval : ℝ) (dvec : Fin 6 → ℝ) (σ : ℝ)
    (ξ : Fin (N + 1) → Fin 6 → ℝ) : Prop :=
  (∀ j : Fin (N + 1), ∀ c : Fin 6,
    |ξ j c - (xh (j : ℕ) c + σ * th (j : ℕ) c + σ ^ 2 * t2h (j : ℕ) c)| ≤ rad (j : ℕ) c) ∧
  (∀ i : Fin N, SegRel lc dR T (i : ℕ) (ξ i.castSucc) (ξ i.succ)) ∧
  (∀ j : Fin (N + 1), (lc (j : ℕ) = false → Gvec (ξ j) = 0) ∧
    (lc (j : ℕ) = true → GLC (ξ j) = 0)) ∧
  EndL ρ₁ (ξ 0) ∧ EndE ρ₂ (ξ (Fin.last N)) ∧
  phaseV (ξ mid) = vhat ∧ familyV dvec (ξ mid) = sval + σ


lemma continuousOn_comp_of_at {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {A : Set α} {B : Set β} {g : α → β} {h : β → γ} (hg : Continuous g)
    (hAB : ∀ q ∈ A, g q ∈ B) (hh : ∀ z ∈ B, ContinuousAt h z) :
    ContinuousOn (fun q => h (g q)) A :=
  fun q hq => (hh _ (hAB q hq)).comp_continuousWithinAt hg.continuousWithinAt

/-- The end condition at `L⁻` is a closed condition (the local unstable manifold is the graph of
the Lipschitz function `Φ` of `Perron.exists_unstable_manifold_of_fderiv` over a closed set). -/
lemma relClosed_endL {α : Type*} [TopologicalSpace α] {A : Set α} {g : α → Fin 6 → ℝ}
    (hg : Continuous g) {ρ L : ℝ} (hρ : 0 ≤ ρ) (hR : ρ ≤ 1 / 1000000)
    (hLlo : (63 / 100) * CertificateExplicit.ellL ρ ≤ L) (hLhi : L ≤ 1) :
    RelClosed A {q | EndL ρ (g q)} := by
  have h₁ : Perron.Hyp RadiusLminus.A RadiusLminus.D
      (fun z => adaptedU fieldVec Lminus.toVec RadiusLminus.frame z - RadiusLminus.A z.1)
      (fun z => adaptedS fieldVec Lminus.toVec RadiusLminus.frame z - RadiusLminus.D z.2)
      RadiusLminus.aL RadiusLminus.bL (CertificateExplicit.ellL ρ) ρ :=
    (RadiusLminus.restData_Lminus_explicit hρ hR).1.hyp
  obtain ⟨hL, hL1, hL2⟩ := CertificateExplicit.slope_Lminus (CertificateExplicit.ellL_pos hρ)
    (CertificateExplicit.ellL_le hR) hLlo hLhi
  obtain ⟨Φ, hex, hall, hlip, -⟩ := Perron.exists_unstable_manifold_of_fderiv h₁ hL hL1 hL2
  set c := CertificateExplicit.ellL ρ * ρ / RadiusLminus.aL with hc
  set w : α → RadiusLminus.E3 × RadiusLminus.E3 :=
    fun q => RadiusLminus.frame (g q - Lminus.toVec) with hw
  have cw : Continuous w := RadiusLminus.frame.continuous.comp (hg.sub continuous_const)
  have hRc : RelClosed A {q | ‖(w q).1‖ + c ≤ ρ} :=
    relClosed_of_isClosed (isClosed_le ((continuous_fst.comp cw).norm.add continuous_const)
      continuous_const)
  have hΦ : ContinuousOn Φ {u | ‖u‖ + c ≤ ρ} :=
    (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal L) fun a ha b hb => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL.le]
      exact hlip a b ha hb).continuousOn
  have hE : RelClosed (A ∩ {q | ‖(w q).1‖ + c ≤ ρ}) {q | (w q).2 = Φ (w q).1} :=
    relClosed_eq (continuous_snd.comp cw).continuousOn
      (hΦ.comp (continuous_fst.comp cw).continuousOn fun q hq => hq.2)
  refine (hRc.inter_of_restrict hE).congr fun q _ => ?_
  constructor
  · rintro ⟨u, s, ho, hb, hp⟩
    have hwq : w q = (u 0, s 0) := by
      simp only [hw, hp, add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply]
    refine ⟨?_, ?_⟩
    · show ‖(w q).1‖ + c ≤ ρ
      rw [hwq]; exact hb
    · show (w q).2 = Φ (w q).1
      rw [hwq]; exact (hall u s ho hb).1
  · rintro ⟨hb, he⟩
    have hb' : ‖(w q).1‖ + c ≤ ρ := hb
    have he' : (w q).2 = Φ (w q).1 := he
    obtain ⟨u, s, ho, hu0, hs0⟩ := hex (w q).1 hb'
    refine ⟨u, s, ho, by rw [hu0]; exact hb', ?_⟩
    have h2 : (u 0, s 0) = w q := by rw [hu0, hs0, ← he']
    rw [h2]
    simp only [hw, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]

/-- The end condition at `E⁺` is a closed condition (graph of the Lipschitz function `Ψ` of
`Perron.exists_stable_manifold_of_fderiv`). -/
lemma relClosed_endE {α : Type*} [TopologicalSpace α] {A : Set α} {g : α → Fin 6 → ℝ}
    (hg : Continuous g) {ρ L : ℝ} (hρ : 0 ≤ ρ) (hR : ρ ≤ 1 / 1000000)
    (hLlo : (377 / 1000) * CertificateExplicit.ellE ρ ≤ L) (hLhi : L ≤ 1) :
    RelClosed A {q | EndE ρ (g q)} := by
  have h₂ : Perron.Hyp RadiusEplus.A RadiusEplus.D
      (fun z => adaptedU fieldVec Eplus.toVec RadiusEplus.frame z - RadiusEplus.A z.1)
      (fun z => adaptedS fieldVec Eplus.toVec RadiusEplus.frame z - RadiusEplus.D z.2)
      RadiusEplus.aE RadiusEplus.bE (CertificateExplicit.ellE ρ) ρ :=
    (RadiusEplus.restData_Eplus_explicit hρ hR).1.hyp
  obtain ⟨hL, hL1, hL2⟩ := CertificateExplicit.slope_Eplus (CertificateExplicit.ellE_pos hρ)
    (CertificateExplicit.ellE_le hR) hLlo hLhi
  obtain ⟨Ψ, hex, hall, hlip, -⟩ := Perron.exists_stable_manifold_of_fderiv h₂ hL hL1 hL2
  set c := CertificateExplicit.ellE ρ * ρ / RadiusEplus.bE with hc
  set w : α → RadiusEplus.E2 × RadiusEplus.E4 :=
    fun q => RadiusEplus.frame (g q - Eplus.toVec) with hw
  have cw : Continuous w := RadiusEplus.frame.continuous.comp (hg.sub continuous_const)
  have hRc : RelClosed A {q | ‖(w q).2‖ + c ≤ ρ} :=
    relClosed_of_isClosed (isClosed_le ((continuous_snd.comp cw).norm.add continuous_const)
      continuous_const)
  have hΨ : ContinuousOn Ψ {s | ‖s‖ + c ≤ ρ} :=
    (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal L) fun a ha b hb => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL.le]
      exact hlip a b ha hb).continuousOn
  have hE : RelClosed (A ∩ {q | ‖(w q).2‖ + c ≤ ρ}) {q | (w q).1 = Ψ (w q).2} :=
    relClosed_eq (continuous_fst.comp cw).continuousOn
      (hΨ.comp (continuous_snd.comp cw).continuousOn fun q hq => hq.2)
  refine (hRc.inter_of_restrict hE).congr fun q _ => ?_
  constructor
  · rintro ⟨u, s, ho, hb, hp⟩
    have hwq : w q = (u 0, s 0) := by
      simp only [hw, hp, add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply]
    refine ⟨?_, ?_⟩
    · show ‖(w q).2‖ + c ≤ ρ
      rw [hwq]; exact hb
    · show (w q).1 = Ψ (w q).2
      rw [hwq]; exact (hall u s ho hb).1
  · rintro ⟨hb, he⟩
    have hb' : ‖(w q).2‖ + c ≤ ρ := hb
    have he' : (w q).1 = Ψ (w q).2 := he
    obtain ⟨u, s, ho, hs0, hu0⟩ := hex (w q).2 hb'
    refine ⟨u, s, ho, by rw [hs0]; exact hb', ?_⟩
    have h2 : (u 0, s 0) = w q := by rw [hu0, hs0, ← he']
    rw [h2]
    simp only [hw, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]


/-- **The zero set of the shooting system is closed** relative to `I × (product of the boxes)`.
Inputs: the durations are nonnegative; the boxes of the red nodes are collision free and those
of the regular nodes lie in `UL`; and on each segment, from every point of the box of its first
node, a solution exists for the segment's duration and stays in a compact subset of the field's
domain. -/
theorem relClosed_sys {I : Set ℝ} {N : ℕ} {lc : ℕ → Bool} {dR T : ℕ → ℝ} {ρ₁ ρ₂ L₁ L₂ : ℝ}
    (hρ₁ : 0 ≤ ρ₁) (hR₁ : ρ₁ ≤ 1 / 1000000)
    (hL₁lo : (63 / 100) * CertificateExplicit.ellL ρ₁ ≤ L₁) (hL₁hi : L₁ ≤ 1)
    (hρ₂ : 0 ≤ ρ₂) (hR₂ : ρ₂ ≤ 1 / 1000000)
    (hL₂lo : (377 / 1000) * CertificateExplicit.ellE ρ₂ ≤ L₂) (hL₂hi : L₂ ≤ 1)
    {blo bhi xh th t2h rad : ℕ → Fin 6 → ℝ} {mid : Fin (N + 1)} {vhat sval : ℝ}
    {dvec : Fin 6 → ℝ}
    (hdR : ∀ i < N, lc i = false → 0 ≤ dR i) (hT : ∀ i < N, lc i = true → 0 ≤ T i)
    (hBR : ∀ j ≤ N, lc j = false → Icc (blo j) (bhi j) ⊆ UR)
    (hBL : ∀ j ≤ N, lc j = true → Icc (blo j) (bhi j) ⊆ UL)
    (hexR : ∀ i < N, lc i = false → ∃ S, IsCompact S ∧ S ⊆ UR ∧
      ∀ p ∈ Icc (blo i) (bhi i), ∃ γ, FlowSpec fieldVec (dR i) S p γ)
    (hexL : ∀ i < N, lc i = true → ∃ S, IsCompact S ∧ S ⊆ UL ∧
      ∀ p ∈ Icc (blo i) (bhi i), ∃ γ, FlowSpec fieldLC (T i) S p γ) :
    RelClosed (I ×ˢ nodeBox N blo bhi)
      {q | Sys N lc dR T ρ₁ ρ₂ xh th t2h rad mid vhat sval dvec q.1 q.2} := by
  set A := I ×ˢ nodeBox N blo bhi with hAdef
  have hA : ∀ q ∈ A, ∀ j : Fin (N + 1), q.2 j ∈ Icc (blo j) (bhi j) :=
    fun q hq j => hq.2 j (mem_univ _)
  have cnode : ∀ j : Fin (N + 1),
      Continuous fun q : ℝ × (Fin (N + 1) → Fin 6 → ℝ) => q.2 j :=
    fun j => (continuous_apply j).comp continuous_snd
  -- the family box
  have h1 : RelClosed A {q | ∀ j : Fin (N + 1), ∀ c : Fin 6,
      |q.2 j c - (xh (j : ℕ) c + q.1 * th (j : ℕ) c + q.1 ^ 2 * t2h (j : ℕ) c)| ≤ rad (j : ℕ) c} := by
    refine (relClosed_iInter fun j : Fin (N + 1) => relClosed_iInter fun c : Fin 6 =>
      relClosed_le (A := A)
        (f := fun q : ℝ × (Fin (N + 1) → Fin 6 → ℝ) =>
          |q.2 j c - (xh j c + q.1 * th j c + q.1 ^ 2 * t2h j c)|)
        (g := fun _ => rad j c) (Continuous.continuousOn ?_) continuousOn_const).congr
      fun q _ => by simp only [mem_setOf_eq, mem_iInter]
    exact (((continuous_apply c).comp (cnode j)).sub
      ((continuous_const.add (continuous_fst.mul continuous_const)).add
        ((continuous_fst.pow 2).mul continuous_const))).abs
  -- the segments
  have h2 : RelClosed A {q | ∀ i : Fin N, SegRel lc dR T (i : ℕ) (q.2 i.castSucc) (q.2 i.succ)} := by
    refine (relClosed_iInter (Z := fun i : Fin N =>
        {q : ℝ × (Fin (N + 1) → Fin 6 → ℝ) | SegRel lc dR T (i : ℕ) (q.2 i.castSucc) (q.2 i.succ)})
        fun i => ?_).congr fun q _ => by simp only [mem_setOf_eq, mem_iInter]
    have hi : (i : ℕ) < N := i.2
    have hp : ∀ q ∈ A, q.2 i.castSucc ∈ Icc (blo i) (bhi i) := fun q hq => hA q hq i.castSucc
    have hq' : ∀ q ∈ A, q.2 i.succ ∈ Icc (blo ((i : ℕ) + 1)) (bhi ((i : ℕ) + 1)) :=
      fun q hq => hA q hq i.succ
    have hi1 : (i : ℕ) + 1 ≤ N := hi
    refine RelClosed.inter ?_ (RelClosed.inter ?_ (RelClosed.inter ?_ ?_))
    · refine relClosed_imp _ fun h1 => relClosed_imp _ fun _ => ?_
      obtain ⟨S, hS, hSU, hex⟩ := hexR i hi h1
      refine (relClosed_eq (cnode i.succ).continuousOn
        ((continuousOn_flowMap isOpen_UR contDiffOn_fieldVec_UR hS hSU (hdR i hi h1) hex).comp
          (cnode i.castSucc).continuousOn hp)).congr fun q hq => ?_
      exact flowRel_iff isOpen_UR contDiffOn_fieldVec_UR hSU (hdR i hi h1) (hex _ (hp q hq)) _
    · refine relClosed_imp _ fun h1 => relClosed_imp _ fun h2 => ?_
      obtain ⟨S, hS, hSU, hex⟩ := hexR i hi h1
      refine (relClosed_eq (continuousOn_comp_of_at (cnode i.succ) hq' fun z hz =>
          continuousAt_fromLC pair23 (hBL _ hi1 h2 hz).2.2.1 (hBL _ hi1 h2 hz).2.2.2)
        ((continuousOn_flowMap isOpen_UR contDiffOn_fieldVec_UR hS hSU (hdR i hi h1) hex).comp
          (cnode i.castSucc).continuousOn hp)).congr fun q hq => ?_
      exact flowRel_iff isOpen_UR contDiffOn_fieldVec_UR hSU (hdR i hi h1) (hex _ (hp q hq)) _
    · refine relClosed_imp _ fun h1 => relClosed_imp _ fun _ => ?_
      obtain ⟨S, hS, hSU, hex⟩ := hexL i hi h1
      refine (relClosed_eq (cnode i.succ).continuousOn
        ((continuousOn_flowMap isOpen_UL contDiffOn_fieldLC_UL hS hSU (hT i hi h1) hex).comp
          (cnode i.castSucc).continuousOn hp)).congr fun q hq => ?_
      exact flowRel_iff isOpen_UL contDiffOn_fieldLC_UL hSU (hT i hi h1) (hex _ (hp q hq)) _
    · refine relClosed_imp _ fun h1 => relClosed_imp _ fun _ => ?_
      obtain ⟨S, hS, hSU, hex⟩ := hexL i hi h1
      have hfm := continuousOn_flowMap isOpen_UL contDiffOn_fieldLC_UL hS hSU (hT i hi h1) hex
      have hin : ∀ p ∈ Icc (blo i) (bhi i), flowMap fieldLC (T i) S p ∈ UL := fun p hp' =>
        hSU ((flowSol_spec (hex p hp')).2.2 (T i) ⟨hT i hi h1, le_rfl⟩)
      have hg : ContinuousOn
          (fun q : ℝ × (Fin (N + 1) → Fin 6 → ℝ) =>
            fromLC pair23 (flowMap fieldLC (T i) S (q.2 i.castSucc))) A := fun q hq =>
        ContinuousAt.comp_continuousWithinAt (g := fromLC pair23)
          (f := fun q : ℝ × (Fin (N + 1) → Fin 6 → ℝ) => flowMap fieldLC (T i) S (q.2 i.castSucc))
          (continuousAt_fromLC pair23 (hin _ (hp q hq)).2.2.1 (hin _ (hp q hq)).2.2.2)
          (hfm.comp (cnode i.castSucc).continuousOn hp q hq)
      refine (relClosed_eq (cnode i.succ).continuousOn hg).congr fun q hq => ?_
      have hiff := flowRel_iff isOpen_UL contDiffOn_fieldLC_UL hSU (hT i hi h1) (hex _ (hp q hq))
      constructor
      · rintro ⟨z, hz, hqz⟩
        show q.2 i.succ = fromLC pair23 (flowMap fieldLC (T i) S (q.2 i.castSucc))
        rw [hqz, (hiff z).1 hz]
      · intro h
        exact ⟨_, (hiff _).2 rfl, h⟩
  -- the energy relations
  have h3 : RelClosed A {q | ∀ j : Fin (N + 1), (lc (j : ℕ) = false → Gvec (q.2 j) = 0) ∧
      (lc (j : ℕ) = true → GLC (q.2 j) = 0)} := by
    refine (relClosed_iInter (Z := fun j : Fin (N + 1) =>
        {q : ℝ × (Fin (N + 1) → Fin 6 → ℝ) | (lc (j : ℕ) = false → Gvec (q.2 j) = 0) ∧
          (lc (j : ℕ) = true → GLC (q.2 j) = 0)}) fun j => ?_).congr
      fun q _ => by simp only [mem_setOf_eq, mem_iInter]
    have hj : (j : ℕ) ≤ N := Nat.le_of_lt_succ j.2
    refine RelClosed.inter (relClosed_imp _ fun h => ?_) (relClosed_imp _ fun h => ?_)
    · exact relClosed_eq (continuousOn_comp_of_at (cnode j) (fun q hq => hA q hq j)
        fun z hz => (contDiffAt_Gvec (hBR j hj h hz)).continuousAt) continuousOn_const
    · exact relClosed_eq (continuousOn_comp_of_at (cnode j) (fun q hq => hA q hq j)
        fun z hz => continuousAt_GLC (hBL j hj h hz).1 (hBL j hj h hz).2.1) continuousOn_const
  -- the ends, the phase condition and the family equation
  have h4 : RelClosed A {q | EndL ρ₁ (q.2 0)} := relClosed_endL (cnode 0) hρ₁ hR₁ hL₁lo hL₁hi
  have h5 : RelClosed A {q | EndE ρ₂ (q.2 (Fin.last N))} :=
    relClosed_endE (cnode (Fin.last N)) hρ₂ hR₂ hL₂lo hL₂hi
  have h6 : RelClosed A {q | phaseV (q.2 mid) = vhat} :=
    relClosed_eq (continuous_phaseV.comp (cnode mid)).continuousOn continuousOn_const
  have h7 : RelClosed A {q | familyV dvec (q.2 mid) = sval + q.1} :=
    relClosed_eq ((continuous_familyV dvec).comp (cnode mid)).continuousOn
      (continuous_const.add continuous_fst).continuousOn
  exact (h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter h7)))))).congr
    fun q _ => Iff.rfl


lemma node_false {lc : ℕ → Bool} {x ynode : ℝ → ℕ → Fin 6 → ℝ} {σ : ℝ} {j : ℕ}
    (h : lc j = false) : node lc x ynode σ j = x σ j := by
  simp [node, h]

lemma node_true {lc : ℕ → Bool} {x ynode : ℝ → ℕ → Fin 6 → ℝ} {σ : ℝ} {j : ℕ}
    (h : lc j = true) : node lc x ynode σ j = ynode σ j := by
  simp [node, h]

lemma lt_of_lc_true {N : ℕ} {lc : ℕ → Bool} (hN : lc N = false) {j : ℕ} (hj : j ≤ N)
    (h : lc j = true) : j < N := by
  rcases Nat.lt_or_ge j N with h' | h'
  · exact h'
  · have e : j = N := le_antisymm hj h'
    rw [e, hN] at h
    exact absurd h (by decide)

/-- **`hxc` and `hentry` of `ExplicitCertifiedInterval` from the Krawczyk test.**

The arguments in the first group are fields of `EndToEnd.ExplicitCertifiedInterval` with the
same names (`hLL` is the first half of that field). The remaining arguments are what the
interval verifier (`family.krawczyk_fam`) certifies for the interval, with the stored boxes
`[blo j, bhi j]` (the hulls `xh ± (w |th| + w² |t2h| + rad)`, rounded outward), the family boxes
`xh + σ th + σ² t2h ± rad`, the middle node `mid` and the numbers `vhat`, `sval`, `dvec` of the
phase and family equations:

* `hBR`, `hBL`: the boxes of red nodes are collision free, those of regular nodes lie in `UL`;
* `hexR`, `hexL`: on each segment, from every point of the box of its first node, the flow
  exists for the segment's duration and stays in a compact subset of the field's domain (the
  union of the validated step enclosures of `seg_box`);
* `hin`, `hGR`, `hph`, `hfam`: at each parameter the certified node vector lies in the boxes and
  satisfies the energy relations of red nodes, the phase condition and the family equation
  (equations of the Krawczyk system);
* `huniq`: at each parameter, every node vector in the boxes solving the shooting system `Sys`
  is the certified one (the uniqueness half of the Krawczyk test).

The conclusion is the pair of fields `hxc` and `hentry`, in their exact form. -/
theorem hxc_hentry_of_krawczyk {I : Set ℝ} {N : ℕ} {lc : ℕ → Bool} (h0 : lc 0 = false)
    (hN : lc N = false) {T : ℕ → ℝ} {x ynode : ℝ → ℕ → Fin 6 → ℝ}
    -- fields of `ExplicitCertifiedInterval`
    {dR : ℕ → ℝ} {γR : ℝ → ℕ → ℝ → Fin 6 → ℝ}
    (hsegR : ∀ σ ∈ I, ∀ i < N, lc i = false →
      0 ≤ dR i ∧ Glue.SolOn fieldVec (γR σ i) (Icc 0 (dR i)) ∧ γR σ i 0 = x σ i ∧
        γR σ i (dR i) = x σ (i + 1))
    (hregR : ∀ σ ∈ I, ∀ i < N, lc i = false → ∀ t ∈ Icc 0 (dR i),
      (State.ofVec (γR σ i t)).Regular)
    {y : ℝ → ℕ → ℝ → Fin 6 → ℝ} {J : ℝ → ℕ → Set ℝ}
    (hLC : ∀ σ ∈ I, ∀ i < N, lc i = true →
      LCFlow pair23 (y σ i) (J σ i) (T i) ∧ y σ i 0 = ynode σ i)
    (hG0 : ∀ σ ∈ I, ∀ i < N, lc i = true → GLC (y σ i 0) = 0)
    (hLp : ∀ σ ∈ I, ∀ i < N, lc i = true → ∀ s ∈ J σ i, Lp (y σ i s) ≠ 0)
    (hxLC : ∀ σ ∈ I, ∀ i < N, lc i = true →
      x σ i = fromLC pair23 (y σ i 0) ∧ x σ (i + 1) = fromLC pair23 (y σ i (T i)))
    (hLL : ∀ σ ∈ I, ∀ i < N, lc i = true → lc (i + 1) = true → y σ i (T i) = ynode σ (i + 1))
    {ρ₁ L₁ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hR₁ : ρ₁ ≤ 1 / 1000000)
    (hL₁lo : (63 / 100) * CertificateExplicit.ellL ρ₁ ≤ L₁) (hL₁hi : L₁ ≤ 1)
    {u₁ s₁ : ℝ → ℝ → RadiusLminus.E3}
    (o₁ : ∀ σ ∈ I, Cone.BackwardOrbit (adaptedU fieldVec Lminus.toVec RadiusLminus.frame)
      (adaptedS fieldVec Lminus.toVec RadiusLminus.frame)
      (Metric.closedBall (0 : RadiusLminus.E3 × RadiusLminus.E3) ρ₁) (u₁ σ) (s₁ σ) 0)
    (hbase₁ : ∀ σ ∈ I, ‖u₁ σ 0‖ + CertificateExplicit.ellL ρ₁ * ρ₁ / RadiusLminus.aL ≤ ρ₁)
    (hx₀ : ∀ σ ∈ I, x σ 0 = Lminus.toVec + RadiusLminus.frame.symm (u₁ σ 0, s₁ σ 0))
    {ρ₂ L₂ : ℝ} (hρ₂ : 0 ≤ ρ₂) (hR₂ : ρ₂ ≤ 1 / 1000000)
    (hL₂lo : (377 / 1000) * CertificateExplicit.ellE ρ₂ ≤ L₂) (hL₂hi : L₂ ≤ 1)
    {u₂ : ℝ → ℝ → RadiusEplus.E2} {s₂ : ℝ → ℝ → RadiusEplus.E4}
    (o₂ : ∀ σ ∈ I, Cone.ForwardOrbit (adaptedU fieldVec Eplus.toVec RadiusEplus.frame)
      (adaptedS fieldVec Eplus.toVec RadiusEplus.frame)
      (Metric.closedBall (0 : RadiusEplus.E2 × RadiusEplus.E4) ρ₂) (u₂ σ) (s₂ σ) 0)
    (hbase₂ : ∀ σ ∈ I, ‖s₂ σ 0‖ + CertificateExplicit.ellE ρ₂ * ρ₂ / RadiusEplus.bE ≤ ρ₂)
    (hxN : ∀ σ ∈ I, x σ N = Eplus.toVec + RadiusEplus.frame.symm (u₂ σ 0, s₂ σ 0))
    -- the verifier's boxes and the equations of its system
    {blo bhi xh th t2h rad : ℕ → Fin 6 → ℝ} {mid : Fin (N + 1)} {vhat sval : ℝ}
    {dvec : Fin 6 → ℝ}
    (hBR : ∀ j ≤ N, lc j = false → Icc (blo j) (bhi j) ⊆ UR)
    (hBL : ∀ j ≤ N, lc j = true → Icc (blo j) (bhi j) ⊆ UL)
    (hexR : ∀ i < N, lc i = false → ∃ S, IsCompact S ∧ S ⊆ UR ∧
      ∀ p ∈ Icc (blo i) (bhi i), ∃ γ, FlowSpec fieldVec (dR i) S p γ)
    (hexL : ∀ i < N, lc i = true → ∃ S, IsCompact S ∧ S ⊆ UL ∧
      ∀ p ∈ Icc (blo i) (bhi i), ∃ γ, FlowSpec fieldLC (T i) S p γ)
    (hin : ∀ σ ∈ I, ∀ j ≤ N, node lc x ynode σ j ∈ Icc (blo j) (bhi j) ∧
      ∀ c, |node lc x ynode σ j c - (xh j c + σ * th j c + σ ^ 2 * t2h j c)| ≤ rad j c)
    (hGR : ∀ σ ∈ I, ∀ j ≤ N, lc j = false → Gvec (x σ j) = 0)
    (hph : ∀ σ ∈ I, phaseV (node lc x ynode σ mid) = vhat)
    (hfam : ∀ σ ∈ I, familyV dvec (node lc x ynode σ mid) = sval + σ)
    -- the uniqueness half of the Krawczyk test
    (huniq : ∀ σ ∈ I, ∀ ξ ∈ nodeBox N blo bhi,
      Sys N lc dR T ρ₁ ρ₂ xh th t2h rad mid vhat sval dvec σ ξ →
        ξ = fun j : Fin (N + 1) => node lc x ynode σ j) :
    (∀ i ≤ N, ContinuousOn (fun σ => x σ i) I) ∧
      (∀ i < N, lc i = true → (∀ j, i = j + 1 → lc j = false) →
        ContinuousOn (fun σ => ynode σ i) I) := by
  classical
  rcases I.eq_empty_or_nonempty with hI | ⟨σ₀, hσ₀⟩
  · subst hI
    exact ⟨fun _ _ => continuousOn_empty _, fun _ _ _ _ => continuousOn_empty _⟩
  have hdR : ∀ i < N, lc i = false → 0 ≤ dR i := fun i hi h1 => (hsegR σ₀ hσ₀ i hi h1).1
  have hT : ∀ i < N, lc i = true → 0 ≤ T i := fun i hi h1 => (hLC σ₀ hσ₀ i hi h1).1.nonneg
  have hZ := relClosed_sys (I := I) (xh := xh) (th := th) (t2h := t2h) (rad := rad) (mid := mid)
    (vhat := vhat) (sval := sval) (dvec := dvec) hρ₁ hR₁ hL₁lo hL₁hi hρ₂ hR₂ hL₂lo hL₂hi hdR hT
    hBR hBL hexR hexL
  set ν : ℝ → Fin (N + 1) → Fin 6 → ℝ := fun σ j => node lc x ynode σ j with hν
  have hmem : ∀ σ ∈ I, ν σ ∈ nodeBox N blo bhi := fun σ hσ j _ =>
    (hin σ hσ j (Nat.le_of_lt_succ j.2)).1
  have hzero : ∀ σ ∈ I, Sys N lc dR T ρ₁ ρ₂ xh th t2h rad mid vhat sval dvec σ (ν σ) := by
    intro σ hσ
    refine ⟨fun j c => (hin σ hσ j (Nat.le_of_lt_succ j.2)).2 c, ?_, ?_, ?_, ?_, hph σ hσ,
      hfam σ hσ⟩
    · intro i
      have hi : (i : ℕ) < N := i.2
      show SegRel lc dR T i (node lc x ynode σ i) (node lc x ynode σ ((i : ℕ) + 1))
      have hLCm : lc i = true → ∀ t ∈ Icc 0 (T i), y σ i t ∈ UL := fun h1 t ht => by
        have hfl := (hLC σ hσ i hi h1).1
        exact ⟨hLp σ hσ i hi h1 t (hfl.sub ht), EndToEnd.Lm_ne (hfl.E1_ne t (hfl.sub ht)),
          hfl.xi_ne t (hfl.sub ht), hfl.E1_ne t (hfl.sub ht)⟩
      have hLCs : lc i = true → Glue.SolOn fieldLC (y σ i) (Icc 0 (T i)) := fun h1 t ht => by
        have hfl := (hLC σ hσ i hi h1).1
        exact (hfl.sol t (hfl.sub ht)).hasDerivWithinAt
      refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
      · rw [node_false h1, node_false h2]
        obtain ⟨-, hs, hs0, hs1⟩ := hsegR σ hσ i hi h1
        exact ⟨γR σ i, hs, hs0, hs1, hregR σ hσ i hi h1⟩
      · rw [node_false h1, node_true h2]
        have hi1 : (i : ℕ) + 1 < N := lt_of_lc_true hN hi h2
        rw [← (hLC σ hσ _ hi1 h2).2, ← (hxLC σ hσ _ hi1 h2).1]
        obtain ⟨-, hs, hs0, hs1⟩ := hsegR σ hσ i hi h1
        exact ⟨γR σ i, hs, hs0, hs1, hregR σ hσ i hi h1⟩
      · rw [node_true h1, node_true h2]
        exact ⟨y σ i, hLCs h1, (hLC σ hσ i hi h1).2, hLL σ hσ i hi h1 h2, hLCm h1⟩
      · rw [node_true h1, node_false h2]
        exact ⟨y σ i (T i), ⟨y σ i, hLCs h1, (hLC σ hσ i hi h1).2, rfl, hLCm h1⟩,
          (hxLC σ hσ i hi h1).2⟩
    · intro j
      have hj : (j : ℕ) ≤ N := Nat.le_of_lt_succ j.2
      refine ⟨fun h => ?_, fun h => ?_⟩
      · show Gvec (node lc x ynode σ j) = 0
        rw [node_false h]
        exact hGR σ hσ j hj h
      · show GLC (node lc x ynode σ j) = 0
        have hjN := lt_of_lc_true hN hj h
        rw [node_true h, ← (hLC σ hσ j hjN h).2]
        exact hG0 σ hσ j hjN h
    · have e : ν σ 0 = x σ 0 := by simp [hν, node, h0]
      rw [e]
      exact ⟨u₁ σ, s₁ σ, o₁ σ hσ, hbase₁ σ hσ, hx₀ σ hσ⟩
    · have e : ν σ (Fin.last N) = x σ N := by simp [hν, node, hN]
      rw [e]
      exact ⟨u₂ σ, s₂ σ, o₂ σ hσ, hbase₂ σ hσ, hxN σ hσ⟩
  have hcont : ContinuousOn ν I :=
    continuousOn_of_unique (isCompact_nodeBox N blo bhi) hZ hmem hzero
      fun σ hσ p hp hs => huniq σ hσ p hp hs
  have hνj : ∀ j ≤ N, ContinuousOn (fun σ => node lc x ynode σ j) I := fun j hj =>
    (continuous_apply (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (N + 1))).comp_continuousOn hcont
  refine ⟨fun i hi => ?_, fun i hi h1 _ => (hνj i hi.le).congr fun σ _ => (node_true h1).symm⟩
  cases h : lc i
  · exact (hνj i hi).congr fun σ _ => (node_false h).symm
  · have hiN := lt_of_lc_true hN hi h
    have hUL : ∀ σ ∈ I, node lc x ynode σ i ∈ UL := fun σ hσ => hBL i hi h (hin σ hσ i hi).1
    have hc : ContinuousOn (fun σ => fromLC pair23 (node lc x ynode σ i)) I := fun σ hσ =>
      ContinuousAt.comp_continuousWithinAt (g := fromLC pair23)
        (f := fun σ => node lc x ynode σ i)
        (continuousAt_fromLC pair23 (hUL σ hσ).2.2.1 (hUL σ hσ).2.2.2) (hνj i hi σ hσ)
    refine hc.congr fun σ hσ => ?_
    show x σ i = fromLC pair23 (node lc x ynode σ i)
    rw [node_true h, ← (hLC σ hσ i hiN h).2]
    exact (hxLC σ hσ i hiN h).1

/-! ## Two certificates with the same first node have the same orbit -/

/-- **Uniqueness of global solutions.** Two collision free solutions of the reduced equations
(in vector form, defined for all time) with the same value at time `0` are equal. -/
theorem eq_of_isSol {Q Q' : ℝ → Fin 6 → ℝ} (hQ : IsSol fun t => State.ofVec (Q t))
    (hQ' : IsSol fun t => State.ofVec (Q' t)) (h0 : Q 0 = Q' 0) : Q = Q' := by
  have hd : ∀ {P : ℝ → Fin 6 → ℝ}, (IsSol fun t => State.ofVec (P t)) →
      ∀ t, HasDerivAt P (fieldVec (P t)) t := fun {P} hP t => by
    have h1 := hP.hasDerivAt_toVec t
    simpa only [State.toVec_ofVec] using h1
  have cQ := RotationContinuityChain.continuous_of_isSol hQ
  have cQ' := RotationContinuityChain.continuous_of_isSol hQ'
  funext t
  set R := |t| + 1 with hR
  have hR0 : 0 < R := by positivity
  set K := Q '' Icc (-R) R ∪ Q' '' Icc (-R) R with hKdef
  have hK : IsCompact K := (isCompact_Icc.image cQ).union (isCompact_Icc.image cQ')
  have hKU : K ⊆ UR := by
    rintro _ (⟨s, -, rfl⟩ | ⟨s, -, rfl⟩)
    exacts [hQ.reg s, hQ'.reg s]
  obtain ⟨C, hC⟩ := exists_lipschitzOnWith_of_contDiffOn isOpen_UR contDiffOn_fieldVec_UR hK hKU
  have ht : t ∈ Icc (-R) R := ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  exact ODE_solution_unique_of_mem_Icc (v := fun _ => fieldVec) (s := fun _ => K) (K := C)
    (fun _ _ => hC) (show (0 : ℝ) ∈ Ioo (-R) R from ⟨by linarith, hR0⟩) cQ.continuousOn
    (fun s _ => hd hQ s) (fun s hs => Or.inl ⟨s, Ioo_subset_Icc_self hs, rfl⟩)
    cQ'.continuousOn (fun s _ => hd hQ' s)
    (fun s hs => Or.inr ⟨s, Ioo_subset_Icc_self hs, rfl⟩) h0 ht

/-- **Two certificates whose first nodes agree have the same orbit.** The orbit of a certificate at
`σ` (`ExplicitCertifiedInterval.orbit`) is a collision free solution defined for all time
(`IsConnecting.sol`) whose value at time `0` is the first node `x σ 0` (the past clause of
`OrbitSpec` at `t = 0` with `hx₀`). Two such solutions with the same value at `0` coincide
(`eq_of_isSol`): this is the uniqueness of the backward orbit, of the pieces and of the forward
orbit in one statement. -/
theorem orbit_eq_of_x_zero {I I' : Set ℝ} (F : EndToEnd.ExplicitCertifiedInterval I)
    (F' : EndToEnd.ExplicitCertifiedInterval I') {σ σ' : ℝ} (hσ : σ ∈ I) (hσ' : σ' ∈ I')
    (h : F.x σ 0 = F'.x σ' 0) : F.orbit σ = F'.orbit σ' := by
  obtain ⟨⟨ψ, hc, -, -⟩, hp, -, -⟩ := EndToEnd.ExplicitCertifiedInterval.orbit_spec (F := F) hσ
  obtain ⟨⟨ψ', hc', -, -⟩, hp', -, -⟩ :=
    EndToEnd.ExplicitCertifiedInterval.orbit_spec (F := F') hσ'
  refine eq_of_isSol hc.sol hc'.sol ?_
  rw [hp 0 le_rfl, hp' 0 le_rfl, ← F.hx₀ σ hσ, ← F'.hx₀ σ' hσ', h]

end Shooting

end CollinearScattering.EndToEndContinuity
