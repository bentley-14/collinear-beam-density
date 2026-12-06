import CollinearScattering.ReducedToPhysical
import CollinearScattering.NearEjection
import CollinearScattering.BeamRescale
import CollinearScattering.Symmetry

/-!
# Reconstruction of a global solution from a reduced orbit

* `NewtonOn G m q p U`: Newton's equations without collision at every time of `U`.
* `NewtonOn.eqOn`: two such motions on an open preconnected `U` that agree at one time agree
  on `U`. `glue`: two motions on open sets whose intersection is preconnected and which agree at
  one common time glue to a motion on the union (G2, `concat_forward`).
* (G1) `reconQ`, `reconP`: the physical state with a given reduced vector and first Jacobi
  vector. `recon_eq`: every state with centre of mass and total momentum zero and `Z₁ ≠ 0` is
  recovered from its reduced vector and `Z₁`. `physical_state_continuous`: the quantitative
  continuity.
* (G3) `backward_completion`: near a point of a hyperbolic ejection orbit, a motion defined on
  an open set containing `[s, ∞)` extends to a global solution.
* (G4) `exists_extension_of_reduced`: the reconstruction of a physical motion from an orbit of
  the reduced flow that ends at the reduced state of a known future solution, with the first
  Jacobi vector `jacobiAlong` given explicitly by `Z₁ = c exp(∫ β₁)`.
  `beamAccumulation_witness`: the assembled statement, a witness for `BeamAccumulationRev`.
-/

namespace CollinearScattering.GlobalGluing

open Set Filter Topology Reduced

noncomputable section

/-! ## Motions on a set of times, uniqueness and gluing -/

section General

variable {n : ℕ} {G : ℝ} {m : Fin n → ℝ}

/-- Newton's equations without collision at every time of `U`. -/
def NewtonOn (G : ℝ) (m : Fin n → ℝ) (q p : ℝ → Fin n → Pt) (U : Set ℝ) : Prop :=
  ∀ t ∈ U, (∀ i j, i ≠ j → q t i ≠ q t j) ∧ (∀ i, HasDerivAt (fun s => q s i) (p t i) t) ∧
    (∀ i, HasDerivAt (fun s => p s i) (accel G m (q t) i) t)

lemma NewtonOn.mono {q p : ℝ → Fin n → Pt} {U V : Set ℝ} (h : NewtonOn G m q p U)
    (hVU : V ⊆ U) : NewtonOn G m q p V := fun t ht => h t (hVU ht)

lemma NewtonOn.union {q p : ℝ → Fin n → Pt} {U V : Set ℝ} (hU : NewtonOn G m q p U)
    (hV : NewtonOn G m q p V) : NewtonOn G m q p (U ∪ V) := fun t ht =>
  ht.elim (hU t) (hV t)

lemma isSolution_of_newtonOn {q p : ℝ → Fin n → Pt} (h : NewtonOn G m q p univ) :
    IsSolution G m q p :=
  ⟨fun t => (h t trivial).1, fun t => (h t trivial).2.1, fun t => (h t trivial).2.2⟩

lemma newtonOn_of_isSolution {q p : ℝ → Fin n → Pt} (h : IsSolution G m q p) (U : Set ℝ) :
    NewtonOn G m q p U := fun t _ =>
  ⟨h.collisionFree t, h.velocity t, h.newton t⟩

/-- `NewtonAt` at every time of `I` is `NewtonOn` for unit masses. -/
lemma newtonOn_of_newtonAt {q p : ℝ → Fin 3 → Pt} {I : Set ℝ}
    (h : ∀ t ∈ I, NewtonAt q p t) : NewtonOn 1 (fun _ => 1) q p I := fun t ht =>
  ⟨(h t ht).free, (h t ht).vel, (h t ht).newton⟩

/-- Transfer to functions that agree on an open set. -/
lemma NewtonOn.congr {q p Q P : ℝ → Fin n → Pt} {U : Set ℝ} (hU : IsOpen U)
    (h : NewtonOn G m q p U) (hQ : ∀ t ∈ U, Q t = q t) (hP : ∀ t ∈ U, P t = p t) :
    NewtonOn G m Q P U := by
  intro t ht
  obtain ⟨h1, h2, h3⟩ := h t ht
  have hev : ∀ᶠ s in 𝓝 t, s ∈ U := hU.mem_nhds ht
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · rw [hQ t ht]; exact h1
  · rw [hP t ht]
    exact (h2 i).congr_of_eventuallyEq (hev.mono fun s hs => by
      show Q s i = q s i
      rw [hQ s hs])
  · rw [hQ t ht]
    exact (h3 i).congr_of_eventuallyEq (hev.mono fun s hs => by
      show P s i = p s i
      rw [hP s hs])

lemma NewtonOn.hasDerivAt_state {q p : ℝ → Fin n → Pt} {U : Set ℝ} (h : NewtonOn G m q p U)
    {t : ℝ} (ht : t ∈ U) : HasDerivAt (fun s => (q s, p s)) (field G m (q t, p t)) t :=
  (hasDerivAt_pi.2 (h t ht).2.1).prodMk (hasDerivAt_pi.2 (h t ht).2.2)

lemma NewtonOn.eventually_mem_sepSet {q p : ℝ → Fin n → Pt} {U : Set ℝ}
    (h : NewtonOn G m q p U) {t₀ : ℝ} (ht₀ : t₀ ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ t in 𝓝 t₀, (q t, p t) ∈ sepSet n r := by
  obtain ⟨r, hr, hle⟩ := exists_pos_le_of_finite (fun k : Fin n × Fin n => k.1 ≠ k.2)
    (fun k => ‖q t₀ k.2 - q t₀ k.1‖)
    (fun k hk => norm_pos_iff.mpr (sub_ne_zero.mpr ((h t₀ ht₀).1 k.1 k.2 hk).symm))
  refine ⟨r / 2, by positivity, ?_⟩
  have hcont : ∀ i, ContinuousAt (fun s => q s i) t₀ :=
    fun i => ((h t₀ ht₀).2.1 i).continuousAt
  unfold sepSet
  simp only [mem_setOf_eq]
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun t h => (h hij).elim
  · have hc : ContinuousAt (fun s => ‖q s j - q s i‖) t₀ := ((hcont j).sub (hcont i)).norm
    have hlt : r / 2 < ‖q t₀ j - q t₀ i‖ := by
      have := hle (i, j) hij
      simp only at this
      linarith
    exact (hc.eventually (lt_mem_nhds hlt)).mono fun t ht _ => ht.le

/-- Local uniqueness. -/
lemma NewtonOn.eventuallyEq (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) {q p q' p' : ℝ → Fin n → Pt}
    {U : Set ℝ} (h1 : NewtonOn G m q p U) (h2 : NewtonOn G m q' p' U) (hU : IsOpen U)
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) (heq : (q t₀, p t₀) = (q' t₀, p' t₀)) :
    (fun s => (q s, p s)) =ᶠ[𝓝 t₀] (fun s => (q' s, p' s)) := by
  obtain ⟨r1, hr1, he1⟩ := h1.eventually_mem_sepSet ht₀
  obtain ⟨r2, hr2, he2⟩ := h2.eventually_mem_sepSet ht₀
  have hr : 0 < min r1 r2 := lt_min hr1 hr2
  obtain ⟨K, hK⟩ := field_lipschitzOn (n := n) (G := G) (m := m) hG hm hr
  have hsub1 : sepSet n r1 ⊆ sepSet n (min r1 r2) :=
    fun x hx i j hij => (min_le_left _ _).trans (hx i j hij)
  have hsub2 : sepSet n r2 ⊆ sepSet n (min r1 r2) :=
    fun x hx i j hij => (min_le_right _ _).trans (hx i j hij)
  have hUe : ∀ᶠ s in 𝓝 t₀, s ∈ U := hU.mem_nhds ht₀
  exact ODE_solution_unique_of_eventually (v := fun _ => field G m)
    (s := fun _ => sepSet n (min r1 r2)) (K := K) (Eventually.of_forall fun _ => hK)
    ((he1.and hUe).mono fun s hs => ⟨h1.hasDerivAt_state hs.2, hsub1 hs.1⟩)
    ((he2.and hUe).mono fun s hs => ⟨h2.hasDerivAt_state hs.2, hsub2 hs.1⟩) heq

/-- **Uniqueness on a preconnected open set.** Two collision-free motions on an open
preconnected set of times that agree at one time agree at every time of the set. -/
theorem NewtonOn.eqOn (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) {q p q' p' : ℝ → Fin n → Pt}
    {U : Set ℝ} (h1 : NewtonOn G m q p U) (h2 : NewtonOn G m q' p' U) (hU : IsOpen U)
    (hpc : IsPreconnected U) {t₁ : ℝ} (ht₁ : t₁ ∈ U) (hq : q t₁ = q' t₁) (hp : p t₁ = p' t₁) :
    ∀ t ∈ U, q t = q' t ∧ p t = p' t := by
  intro t ht
  have key : ((q t₁, p t₁) = (q' t₁, p' t₁)) ↔ ((q t, p t) = (q' t, p' t)) := by
    refine hpc.induction₂'
      (fun x y => ((q x, p x) = (q' x, p' x)) ↔ ((q y, p y) = (q' y, p' y)))
      (fun x hx => ?_) (fun x y z _ _ _ hxy hyz => hxy.trans hyz) ht₁ ht
    apply nhdsWithin_le_nhds
    by_cases hx' : (q x, p x) = (q' x, p' x)
    · filter_upwards [h1.eventuallyEq hG hm h2 hU hx hx'] with y hy
      have hy' : (q y, p y) = (q' y, p' y) := hy
      exact ⟨⟨fun _ => hy', fun _ => hx'⟩, ⟨fun _ => hx', fun _ => hy'⟩⟩
    · have hc : ContinuousAt (fun s => (q s, p s) - (q' s, p' s)) x :=
        (h1.hasDerivAt_state hx).continuousAt.sub (h2.hasDerivAt_state hx).continuousAt
      have hne : (fun s => (q s, p s) - (q' s, p' s)) x ≠ 0 := sub_ne_zero.mpr hx'
      filter_upwards [hc.eventually_ne hne] with y hy
      have hy' : (q y, p y) ≠ (q' y, p' y) := sub_ne_zero.mp hy
      exact ⟨⟨fun h => absurd h hx', fun h => absurd h hy'⟩,
        ⟨fun h => absurd h hy', fun h => absurd h hx'⟩⟩
  have h := key.mp (by rw [hq, hp])
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- **Gluing.** Two collision-free motions on open sets `U`, `V` whose intersection is
preconnected, agreeing at one time of `U ∩ V`, glue to a motion on `U ∪ V` that equals the first
on `U` and the second on `V`. -/
theorem glue (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) {q₁ p₁ q₂ p₂ : ℝ → Fin n → Pt} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : IsPreconnected (U ∩ V)) {t₁ : ℝ}
    (ht₁ : t₁ ∈ U ∩ V) (h1 : NewtonOn G m q₁ p₁ U) (h2 : NewtonOn G m q₂ p₂ V)
    (hq : q₁ t₁ = q₂ t₁) (hp : p₁ t₁ = p₂ t₁) :
    ∃ Q P : ℝ → Fin n → Pt, NewtonOn G m Q P (U ∪ V) ∧
      (∀ t ∈ U, Q t = q₁ t ∧ P t = p₁ t) ∧ (∀ t ∈ V, Q t = q₂ t ∧ P t = p₂ t) := by
  classical
  have hagree := NewtonOn.eqOn hG hm (h1.mono inter_subset_left) (h2.mono inter_subset_right)
    (hU.inter hV) hUV ht₁ hq hp
  have hEU : ∀ t ∈ U, (if t ∈ V then q₂ t else q₁ t) = q₁ t ∧
      (if t ∈ V then p₂ t else p₁ t) = p₁ t := by
    intro t ht
    by_cases htV : t ∈ V
    · rw [if_pos htV, if_pos htV]
      exact ⟨(hagree t ⟨ht, htV⟩).1.symm, (hagree t ⟨ht, htV⟩).2.symm⟩
    · rw [if_neg htV, if_neg htV]
      exact ⟨rfl, rfl⟩
  have hEV : ∀ t ∈ V, (if t ∈ V then q₂ t else q₁ t) = q₂ t ∧
      (if t ∈ V then p₂ t else p₁ t) = p₂ t := by
    intro t ht
    rw [if_pos ht, if_pos ht]
    exact ⟨rfl, rfl⟩
  refine ⟨fun t => if t ∈ V then q₂ t else q₁ t, fun t => if t ∈ V then p₂ t else p₁ t,
    NewtonOn.union (h1.congr hU (fun t ht => (hEU t ht).1) (fun t ht => (hEU t ht).2))
      (h2.congr hV (fun t ht => (hEV t ht).1) (fun t ht => (hEV t ht).2)), hEU, hEV⟩

/-- **(G2) Concatenation with a forward solution.** A motion on an open interval `I ∋ t₁` and a
motion on `(t₁ - η₁, ∞)` with the same state at `t₁` agree on the overlap and glue to a motion on
`I ∪ (t₁ - η₁, ∞)`. -/
theorem concat_forward (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) {q p Q₁ P₁ : ℝ → Fin n → Pt}
    {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) {t₁ η₁ : ℝ} (ht₁ : t₁ ∈ I) (hη₁ : 0 < η₁)
    (h : NewtonOn G m q p I) (h₁ : NewtonOn G m Q₁ P₁ (Ioi (t₁ - η₁)))
    (hq : q t₁ = Q₁ t₁) (hp : p t₁ = P₁ t₁) :
    (∀ t ∈ I, t₁ - η₁ < t → q t = Q₁ t ∧ p t = P₁ t) ∧
    ∃ Q P : ℝ → Fin n → Pt, NewtonOn G m Q P (I ∪ Ioi (t₁ - η₁)) ∧
      (∀ t ∈ I, Q t = q t ∧ P t = p t) ∧ (∀ t, t₁ - η₁ < t → Q t = Q₁ t ∧ P t = P₁ t) := by
  have hpc : IsPreconnected (I ∩ Ioi (t₁ - η₁)) := (hIc.inter (convex_Ioi _)).isPreconnected
  have ht : t₁ ∈ I ∩ Ioi (t₁ - η₁) := ⟨ht₁, show t₁ - η₁ < t₁ by linarith⟩
  refine ⟨fun t htI htη => NewtonOn.eqOn hG hm (h.mono inter_subset_left)
    (h₁.mono inter_subset_right) (hI.inter isOpen_Ioi) hpc ht hq hp t ⟨htI, htη⟩, ?_⟩
  obtain ⟨Q, P, hN, hE1, hE2⟩ := glue hG hm hI isOpen_Ioi hpc ht h h₁ hq hp
  exact ⟨Q, P, hN, hE1, fun t htη => hE2 t htη⟩

end General

/-! ## (G3) Backward completion near a hyperbolic ejection -/

/-- **(G3) Backward completion near an ejection.** Let `(q, p)` be a hyperbolic ejection with
pairwise distinct outgoing velocities and `t₀ > 0`. There is `δ > 0` such that every
collision-free motion `(Q, P)` on an open set `V ⊇ [s, ∞)` with `Q s` within `δ` of `q t₀` and
`P s` within `δ` of `-p t₀` extends to a global solution equal to `(Q, P)` on `[s, ∞)`. -/
theorem backward_completion {G : ℝ} {m : Fin 3 → ℝ} (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j)
    {q p : ℝ → Fin 3 → Pt} {L b : Fin 3 → Pt} (hej : IsEjection G m q p L b)
    (hb : ∀ i j, i ≠ j → b i ≠ b j) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ δ > 0, ∀ (Q P : ℝ → Fin 3 → Pt) (V : Set ℝ) (s : ℝ), IsOpen V → Ici s ⊆ V →
      NewtonOn G m Q P V → ‖Q s - q t₀‖ < δ → ‖P s + p t₀‖ < δ →
      ∃ Q' P' : ℝ → Fin 3 → Pt, IsSolution G m Q' P' ∧ ∀ t, s ≤ t → Q' t = Q t ∧ P' t = P t := by
  obtain ⟨δ, hδ, hfwd⟩ := exists_forward_solution_near_ejection hG hm hej hb ht₀
  refine ⟨δ, hδ, fun Q P V s hV hsV hN hQ hP => ?_⟩
  have hP' : ‖(-P s) - p t₀‖ < δ := by
    have e : -P s - p t₀ = -(P s + p t₀) := by abel
    rw [e, norm_neg]
    exact hP
  obtain ⟨Qf, Pf, η, hη, hQf0, hPf0, hsol⟩ := hfwd (Q s) (-P s) hQ hP'
  have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => s - x) (-1) t := fun t => by
    simpa using (hasDerivAt_id t).const_sub s
  have hback : NewtonOn G m (fun t => Qf (s - t)) (fun t => -Pf (s - t)) (Iio (s + η)) := by
    intro t ht
    have ht' : -η < s - t := by
      have : t < s + η := ht
      linarith
    obtain ⟨h1, h2, h3⟩ := hsol (s - t) ht'
    refine ⟨fun i j hij => h1 i j hij, fun i => ?_, fun i => ?_⟩
    · have h := (h2 i).scomp t (hd t)
      simpa [Function.comp_def] using h
    · have h := ((h3 i).scomp t (hd t)).fun_neg
      first
        | simpa [Function.comp_def] using h
        | (simp only [Function.comp_def] at h; exact h)
  -- a neighbourhood of `[s, ∞)` inside `V`
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV s (hsV Set.self_mem_Ici)
  have hIoi : Ioi (s - ε) ⊆ V := by
    intro t ht
    have ht' : s - ε < t := ht
    by_cases hts : s ≤ t
    · exact hsV hts
    · apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
  have hpc : IsPreconnected (Iio (s + η) ∩ Ioi (s - ε)) :=
    ((convex_Iio _).inter (convex_Ioi _)).isPreconnected
  have hs : s ∈ Iio (s + η) ∩ Ioi (s - ε) :=
    ⟨show s < s + η by linarith, show s - ε < s by linarith⟩
  have hq : Qf (s - s) = Q s := by rw [sub_self, hQf0]
  have hp : -Pf (s - s) = P s := by rw [sub_self, hPf0, neg_neg]
  obtain ⟨Q', P', hN', -, hE⟩ := glue hG hm isOpen_Iio isOpen_Ioi hpc hs hback (hN.mono hIoi)
    hq hp
  have huniv : (univ : Set ℝ) ⊆ Iio (s + η) ∪ Ioi (s - ε) := by
    intro t _
    by_cases h : t < s + η
    · exact Or.inl h
    · right
      show s - ε < t
      push_neg at h
      linarith
  refine ⟨Q', P', isSolution_of_newtonOn (hN'.mono huniv), fun t ht => hE t ?_⟩
  show s - ε < t
  linarith

/-! ## (G1) The physical state from the reduced state and the first Jacobi vector -/

/-- The reduced vector of the motion `(q, p)` at the time `t`. -/
def redVec (q p : ℝ → Fin 3 → Pt) (t : ℝ) : Fin 6 → ℝ :=
  (toState (jacobiZ₁ q t) (jacobiZ₂ q t) (jacobiZ₁ p t) (jacobiZ₂ p t)).toVec

/-- The positions with reduced vector `w` and first Jacobi vector `z`:
`bodies z (ζ z)`. -/
def reconQ (w : Fin 6 → ℝ) (z : ℂ) : Fin 3 → Pt := bodies z ((State.ofVec w).ζ * z)

/-- The velocities with reduced vector `w` and first Jacobi vector `z`:
`bodies (β₁ z / R) (β₂ z / R)` with `R = bigR z (ζ z)`. -/
def reconP (w : Fin 6 → ℝ) (z : ℂ) : Fin 3 → Pt :=
  bodies ((State.ofVec w).β₁ * z / ((bigR z ((State.ofVec w).ζ * z) : ℝ) : ℂ))
    ((State.ofVec w).β₂ * z / ((bigR z ((State.ofVec w).ζ * z) : ℝ) : ℂ))

lemma redVec_congr {q p Q P : ℝ → Fin 3 → Pt} {t : ℝ} (hQ : Q t = q t) (hP : P t = p t) :
    redVec Q P t = redVec q p t := by
  unfold redVec jacobiZ₁ jacobiZ₂
  rw [hQ, hP]

lemma jacobiZ₁_congr {q Q : ℝ → Fin 3 → Pt} {t : ℝ} (hQ : Q t = q t) :
    jacobiZ₁ Q t = jacobiZ₁ q t := by
  unfold jacobiZ₁
  rw [hQ]

/-- Three points with centre of mass at the origin are the bodies of their Jacobi vectors. -/
lemma bodies_jacobi (x : Fin 3 → Pt) (hx : x 0 + x 1 + x 2 = 0) :
    bodies ((b0 : ℂ) * (toC (x 2) - toC (x 0))) ((a0 : ℂ) * toC (x 1)) = x := by
  have hc : toC (x 0) + toC (x 1) + toC (x 2) = 0 := by
    rw [← map_add, ← map_add, hx, map_zero]
  have ha := a0_ne_c
  have hb := b0_ne_c
  have e : ∀ c : ℂ, c ≠ 0 → ∀ w : ℂ, 1 / (2 * c) * (c * w) = w / 2 := fun c hc w => by
    field_simp
  funext i
  apply toC_injective
  rw [toC_bodies]
  fin_cases i
  · show -(1 / (2 * (b0 : ℂ))) * ((b0 : ℂ) * (toC (x 2) - toC (x 0)))
        + -(1 / (2 * (a0 : ℂ))) * ((a0 : ℂ) * toC (x 1)) = toC (x 0)
    rw [neg_mul, e _ hb, neg_mul, e _ ha]
    linear_combination (-1 / 2 : ℂ) * hc
  · show 0 * ((b0 : ℂ) * (toC (x 2) - toC (x 0))) + 1 / (a0 : ℂ) * ((a0 : ℂ) * toC (x 1))
        = toC (x 1)
    rw [zero_mul, zero_add, one_div, inv_mul_cancel_left₀ ha]
  · show 1 / (2 * (b0 : ℂ)) * ((b0 : ℂ) * (toC (x 2) - toC (x 0)))
        + -(1 / (2 * (a0 : ℂ))) * ((a0 : ℂ) * toC (x 1)) = toC (x 2)
    rw [e _ hb, neg_mul, e _ ha]
    linear_combination (-1 / 2 : ℂ) * hc

/-- **(G1) Recovery.** A state with centre of mass and total momentum zero and `Z₁ ≠ 0` is the
reconstruction from its reduced vector and its first Jacobi vector. -/
theorem recon_eq {q p : ℝ → Fin 3 → Pt} {t : ℝ} (hq : q t 0 + q t 1 + q t 2 = 0)
    (hp : p t 0 + p t 1 + p t 2 = 0) (h0 : jacobiZ₁ q t ≠ 0) :
    reconQ (redVec q p t) (jacobiZ₁ q t) = q t ∧ reconP (redVec q p t) (jacobiZ₁ q t) = p t := by
  have hζ : (State.ofVec (redVec q p t)).ζ * jacobiZ₁ q t = jacobiZ₂ q t := by
    show jacobiZ₂ q t / jacobiZ₁ q t * jacobiZ₁ q t = _
    exact div_mul_cancel₀ _ h0
  have hR : ((bigR (jacobiZ₁ q t) (jacobiZ₂ q t) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (bigR_pos _ h0).ne'
  have h1 : (State.ofVec (redVec q p t)).β₁ * jacobiZ₁ q t
      / ((bigR (jacobiZ₁ q t) (jacobiZ₂ q t) : ℝ) : ℂ) = jacobiZ₁ p t := by
    show ((bigR (jacobiZ₁ q t) (jacobiZ₂ q t) : ℂ) * jacobiZ₁ p t / jacobiZ₁ q t) * jacobiZ₁ q t
      / ((bigR (jacobiZ₁ q t) (jacobiZ₂ q t) : ℝ) : ℂ) = _
    field_simp
  have h2 : (State.ofVec (redVec q p t)).β₂ * jacobiZ₁ q t
      / ((bigR (jacobiZ₁ q t) (jacobiZ₂ q t) : ℝ) : ℂ) = jacobiZ₂ p t := by
    show ((bigR (jacobiZ₁ q t) (jacobiZ₂ q t) : ℂ) * jacobiZ₂ p t / jacobiZ₁ q t) * jacobiZ₁ q t
      / ((bigR (jacobiZ₁ q t) (jacobiZ₂ q t) : ℝ) : ℂ) = _
    field_simp
  unfold reconQ reconP
  rw [hζ, h1, h2]
  exact ⟨bodies_jacobi (q t) hq, bodies_jacobi (p t) hp⟩

lemma continuous_bigR : Continuous (fun x : ℂ × ℂ => bigR x.1 x.2) := by
  have hs : Continuous (fun x : ℂ × ℂ => size x.1 x.2) :=
    ((Complex.continuous_normSq.comp continuous_fst).add
      (Complex.continuous_normSq.comp continuous_snd)).sqrt
  exact hs.mul hs.sqrt

lemma continuous_bigR_comp {α : Type*} [TopologicalSpace α] {f g : α → ℂ} (hf : Continuous f)
    (hg : Continuous g) : Continuous (fun x => bigR (f x) (g x)) := by
  have h := continuous_bigR.comp (hf.prodMk hg)
  exact h

lemma continuous_bodies (i : Fin 3) : Continuous (fun x : ℂ × ℂ => bodies x.1 x.2 i) :=
  ofCL.continuous.comp ((continuous_const.mul continuous_fst).add
    (continuous_const.mul continuous_snd))

lemma continuousAt_bodies_comp {α : Type*} [TopologicalSpace α] {f g : α → ℂ} {x : α}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (i : Fin 3) :
    ContinuousAt (fun y => bodies (f y) (g y) i) x := by
  have h := (continuous_bodies i).continuousAt.comp (hf.prodMk hg)
  exact h

lemma continuous_mk (k l : Fin 6) : Continuous (fun w : Fin 6 → ℝ => (⟨w k, w l⟩ : ℂ)) := by
  have e : (fun w : Fin 6 → ℝ => (⟨w k, w l⟩ : ℂ))
      = fun w => (w k : ℂ) + (w l : ℂ) * Complex.I :=
    funext fun w => Complex.mk_eq_add_mul_I _ _
  rw [e]
  exact (Complex.continuous_ofReal.comp (continuous_apply k)).add
    ((Complex.continuous_ofReal.comp (continuous_apply l)).mul continuous_const)

/-- Continuity of the reconstruction at a point with `z₀ ≠ 0`. -/
theorem continuousAt_recon {w₀ : Fin 6 → ℝ} {z₀ : ℂ} (hz : z₀ ≠ 0) :
    ContinuousAt (fun x : (Fin 6 → ℝ) × ℂ => (reconQ x.1 x.2, reconP x.1 x.2)) (w₀, z₀) := by
  have hζ : Continuous (fun x : (Fin 6 → ℝ) × ℂ => (State.ofVec x.1).ζ) :=
    (continuous_mk 0 1).comp continuous_fst
  have hβ₁ : Continuous (fun x : (Fin 6 → ℝ) × ℂ => (State.ofVec x.1).β₁) :=
    (continuous_mk 2 3).comp continuous_fst
  have hβ₂ : Continuous (fun x : (Fin 6 → ℝ) × ℂ => (State.ofVec x.1).β₂) :=
    (continuous_mk 4 5).comp continuous_fst
  have hZ₂ : Continuous (fun x : (Fin 6 → ℝ) × ℂ => (State.ofVec x.1).ζ * x.2) :=
    hζ.mul continuous_snd
  have hR : Continuous (fun x : (Fin 6 → ℝ) × ℂ =>
      ((bigR x.2 ((State.ofVec x.1).ζ * x.2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_bigR_comp continuous_snd hZ₂)
  have hR0 : ((bigR z₀ ((State.ofVec w₀).ζ * z₀) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (bigR_pos _ hz).ne'
  have hV₁ : ContinuousAt (fun x : (Fin 6 → ℝ) × ℂ =>
      (State.ofVec x.1).β₁ * x.2 / ((bigR x.2 ((State.ofVec x.1).ζ * x.2) : ℝ) : ℂ)) (w₀, z₀) :=
    ((hβ₁.mul continuous_snd).continuousAt).div hR.continuousAt hR0
  have hV₂ : ContinuousAt (fun x : (Fin 6 → ℝ) × ℂ =>
      (State.ofVec x.1).β₂ * x.2 / ((bigR x.2 ((State.ofVec x.1).ζ * x.2) : ℝ) : ℂ)) (w₀, z₀) :=
    ((hβ₂.mul continuous_snd).continuousAt).div hR.continuousAt hR0
  refine ContinuousAt.prodMk ?_ ?_
  · refine continuousAt_pi.2 fun i => ?_
    unfold reconQ
    exact continuousAt_bodies_comp continuous_snd.continuousAt hZ₂.continuousAt i
  · refine continuousAt_pi.2 fun i => ?_
    unfold reconP
    exact continuousAt_bodies_comp hV₁ hV₂ i

/-- **(G1) Quantitative continuity of the reconstruction.** -/
theorem recon_close {w₀ : Fin 6 → ℝ} {z₀ : ℂ} (hz₀ : z₀ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (w : Fin 6 → ℝ) (z : ℂ), ‖w - w₀‖ < η → ‖z - z₀‖ < η →
      ‖reconQ w z - reconQ w₀ z₀‖ < ε ∧ ‖reconP w z - reconP w₀ z₀‖ < ε := by
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp (continuousAt_recon (w₀ := w₀) hz₀) ε hε
  refine ⟨η, hη, fun w z hw hz => ?_⟩
  have hd : dist (w, z) (w₀, z₀) < η := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt hw hz
  have h := hball (x := (w, z)) hd
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at h
  exact ⟨lt_of_le_of_lt (le_max_left _ _) h, lt_of_le_of_lt (le_max_right _ _) h⟩

/-- **(G1) The physical state depends continuously on the reduced state and `Z₁`.** For a
reference state with centre of mass and momentum zero and `Z₁ ≠ 0`, every `ε > 0` has an `η > 0`
such that any other such state whose reduced vector and first Jacobi vector are `η`-close is
`ε`-close in positions and velocities. -/
theorem physical_state_continuous {q₀ p₀ : ℝ → Fin 3 → Pt} {t₀ : ℝ}
    (hq₀ : q₀ t₀ 0 + q₀ t₀ 1 + q₀ t₀ 2 = 0) (hp₀ : p₀ t₀ 0 + p₀ t₀ 1 + p₀ t₀ 2 = 0)
    (h0 : jacobiZ₁ q₀ t₀ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (q p : ℝ → Fin 3 → Pt) (t : ℝ), q t 0 + q t 1 + q t 2 = 0 →
      p t 0 + p t 1 + p t 2 = 0 → jacobiZ₁ q t ≠ 0 →
      ‖redVec q p t - redVec q₀ p₀ t₀‖ < η → ‖jacobiZ₁ q t - jacobiZ₁ q₀ t₀‖ < η →
      ‖q t - q₀ t₀‖ < ε ∧ ‖p t - p₀ t₀‖ < ε := by
  obtain ⟨η, hη, h⟩ := recon_close (w₀ := redVec q₀ p₀ t₀) h0 hε
  refine ⟨η, hη, fun q p t hq hp hz hw hzz => ?_⟩
  have h1 := h _ _ hw hzz
  rw [(recon_eq hq hp hz).1, (recon_eq hq hp hz).2, (recon_eq hq₀ hp₀ h0).1,
    (recon_eq hq₀ hp₀ h0).2] at h1
  exact h1

/-! ## (G4) The reconstruction with explicit Jacobi vectors, and the assembled statement -/

/-- The first Jacobi vector along the reconstruction: `Z₁(τ) = c exp(∫_{τ₁}^{τ} β₁)`. Its
modulus is `|c| exp(∫ Re β₁)` and its argument is `arg c + ∫ Im β₁`. -/
def jacobiAlong (y : ℝ → Fin 6 → ℝ) (τ₁ : ℝ) (c : ℂ) (τ : ℝ) : ℂ :=
  c * Complex.exp (∫ σ in τ₁..τ, (State.ofVec (y σ)).β₁)

lemma jacobiAlong_self (y : ℝ → Fin 6 → ℝ) (τ₁ : ℝ) (c : ℂ) : jacobiAlong y τ₁ c τ₁ = c := by
  unfold jacobiAlong
  rw [intervalIntegral.integral_same, Complex.exp_zero, mul_one]

lemma jacobiAlong_spec {y : ℝ → Fin 6 → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hconv : Convex ℝ J)
    {τ₁ : ℝ} (hτ₁ : τ₁ ∈ J) (hy : ∀ τ ∈ J, HasDerivAt y (fieldVec (y τ)) τ) {c : ℂ}
    (hc : c ≠ 0) :
    ∀ τ ∈ J, jacobiAlong y τ₁ c τ ≠ 0 ∧
      HasDerivAt (jacobiAlong y τ₁ c) ((State.ofVec (y τ)).β₁ * jacobiAlong y τ₁ c τ) τ := by
  have hβ : ContinuousOn (fun τ => (State.ofVec (y τ)).β₁) J := fun τ hτ =>
    (hasDerivAt_complex_of_vec (hy τ hτ)).2.1.continuousAt.continuousWithinAt
  have hint : ∀ t ∈ J, IntervalIntegrable (fun σ => (State.ofVec (y σ)).β₁)
      MeasureTheory.volume τ₁ t :=
    fun t ht => (hβ.mono (hconv.ordConnected.uIcc_subset hτ₁ ht)).intervalIntegrable
  have hderiv : ∀ t ∈ J, HasDerivAt (fun t => ∫ σ in τ₁..t, (State.ofVec (y σ)).β₁)
      ((State.ofVec (y t)).β₁) t :=
    fun t ht => (intervalIntegral.integral_hasStrictDerivAt_right (hint t ht)
      (hβ.stronglyMeasurableAtFilter hJ t ht) (hβ.continuousAt (hJ.mem_nhds ht))).hasDerivAt
  intro τ hτ
  refine ⟨mul_ne_zero hc (Complex.exp_ne_zero _), ?_⟩
  have h := ((hderiv τ hτ).cexp).const_mul c
  unfold jacobiAlong
  refine h.congr_deriv ?_
  ring

lemma toVec_ofVec' (w : Fin 6 → ℝ) : (State.ofVec w).toVec = w := by
  funext i
  fin_cases i <;> rfl

/-- The Jacobi form of the reconstruction for a given first Jacobi vector `Z₁` with
`Z₁' = β₁ Z₁`, with the bodies written as `reconQ`, `reconP`. -/
theorem exists_jacobi_explicit {y : ℝ → Fin 6 → ℝ} {J : Set ℝ}
    (hy : ∀ τ ∈ J, HasDerivAt y (fieldVec (y τ)) τ)
    (hreg : ∀ τ ∈ J, (State.ofVec (y τ)).Regular) {Z₁ : ℝ → ℂ}
    (hZ₁ : ∀ τ ∈ J, Z₁ τ ≠ 0 ∧ HasDerivAt Z₁ ((State.ofVec (y τ)).β₁ * Z₁ τ) τ) :
    ∃ Z₂ V₁ V₂ : ℝ → ℂ, ∀ τ ∈ J,
      (toState (Z₁ τ) (Z₂ τ) (V₁ τ) (V₂ τ)).toVec = y τ ∧
      HasDerivAt Z₁ ((bigR (Z₁ τ) (Z₂ τ) : ℂ) * V₁ τ) τ ∧
      HasDerivAt Z₂ ((bigR (Z₁ τ) (Z₂ τ) : ℂ) * V₂ τ) τ ∧
      HasDerivAt V₁ ((bigR (Z₁ τ) (Z₂ τ) : ℂ) * jacobiForce₁ (Z₁ τ) (Z₂ τ)) τ ∧
      HasDerivAt V₂ ((bigR (Z₁ τ) (Z₂ τ) : ℂ) * jacobiForce₂ (Z₁ τ) (Z₂ τ)) τ ∧
      bodies (Z₁ τ) (Z₂ τ) = reconQ (y τ) (Z₁ τ) ∧
      bodies (V₁ τ) (V₂ τ) = reconP (y τ) (Z₁ τ) := by
  refine ⟨fun τ => (State.ofVec (y τ)).ζ * Z₁ τ,
    fun τ => (State.ofVec (y τ)).β₁ * Z₁ τ
      / ((bigR (Z₁ τ) ((State.ofVec (y τ)).ζ * Z₁ τ) : ℝ) : ℂ),
    fun τ => (State.ofVec (y τ)).β₂ * Z₁ τ
      / ((bigR (Z₁ τ) ((State.ofVec (y τ)).ζ * Z₁ τ) : ℝ) : ℂ),
    fun τ hτ => ?_⟩
  obtain ⟨hζ, hβ₁, hβ₂⟩ := hasDerivAt_complex_of_vec (hy τ hτ)
  obtain ⟨h0, hZd⟩ := hZ₁ τ hτ
  obtain ⟨hZ₂, -, hV₁, hV₂⟩ := jacobi_of_reduced_at (S := fun u => State.ofVec (y u))
    hζ hβ₁ hβ₂ (hreg τ hτ) h0 hZd
  have hR0 : ((bigR (Z₁ τ) ((State.ofVec (y τ)).ζ * Z₁ τ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (bigR_pos _ h0).ne'
  refine ⟨?_, ?_, ?_, hV₁, hV₂, rfl, rfl⟩
  · show (toState (Z₁ τ) ((State.ofVec (y τ)).ζ * Z₁ τ)
      ((State.ofVec (y τ)).β₁ * Z₁ τ / ((bigR (Z₁ τ) ((State.ofVec (y τ)).ζ * Z₁ τ) : ℝ) : ℂ))
      ((State.ofVec (y τ)).β₂ * Z₁ τ
        / ((bigR (Z₁ τ) ((State.ofVec (y τ)).ζ * Z₁ τ) : ℝ) : ℂ))).toVec = y τ
    rw [toState_of_state _ h0]
    exact toVec_ofVec' (y τ)
  · refine hZd.congr_deriv ?_
    show (State.ofVec (y τ)).β₁ * Z₁ τ
      = ((bigR (Z₁ τ) ((State.ofVec (y τ)).ζ * Z₁ τ) : ℝ) : ℂ) * ((State.ofVec (y τ)).β₁ * Z₁ τ
        / ((bigR (Z₁ τ) ((State.ofVec (y τ)).ζ * Z₁ τ) : ℝ) : ℂ))
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hR0]
  · refine hZ₂.congr_deriv ?_
    show (State.ofVec (y τ)).β₂ * Z₁ τ
      = ((bigR (Z₁ τ) ((State.ofVec (y τ)).ζ * Z₁ τ) : ℝ) : ℂ) * ((State.ofVec (y τ)).β₂ * Z₁ τ
        / ((bigR (Z₁ τ) ((State.ofVec (y τ)).ζ * Z₁ τ) : ℝ) : ℂ))
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hR0]

/-- **The reconstruction with explicit physical state.** As `exists_newton_of_reduced`, for a
given first Jacobi vector `Z₁` with `Z₁' = β₁ Z₁`, and with the state at the time `T τ` equal to
`(reconQ (y τ) (Z₁ τ), reconP (y τ) (Z₁ τ))`. -/
theorem exists_newton_explicit {y : ℝ → Fin 6 → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hconv : Convex ℝ J) {τ₁ : ℝ} (hτ₁ : τ₁ ∈ J)
    (hy : ∀ τ ∈ J, HasDerivAt y (fieldVec (y τ)) τ)
    (hreg : ∀ τ ∈ J, (State.ofVec (y τ)).Regular) {Z₁ : ℝ → ℂ}
    (hZ : ∀ τ ∈ J, Z₁ τ ≠ 0 ∧ HasDerivAt Z₁ ((State.ofVec (y τ)).β₁ * Z₁ τ) τ) :
    ∃ (T : ℝ → ℝ) (q p : ℝ → Fin 3 → Pt), StrictMonoOn T J ∧ T τ₁ = 0 ∧ ContinuousOn T J ∧
      (∀ τ ∈ J, NewtonAt q p (T τ)) ∧
      (∀ τ ∈ J, redVec q p (T τ) = y τ) ∧
      (∀ τ ∈ J, q (T τ) = reconQ (y τ) (Z₁ τ) ∧ p (T τ) = reconP (y τ) (Z₁ τ)) ∧
      (∀ τ ∈ J, jacobiZ₁ q (T τ) = Z₁ τ) := by
  obtain ⟨Z₂, V₁, V₂, hall⟩ := exists_jacobi_explicit hy hreg hZ
  have hRc : ContinuousOn (fun τ => bigR (Z₁ τ) (Z₂ τ)) J := fun τ hτ => by
    obtain ⟨-, hZ₁, hZ₂, -, -, -, -⟩ := hall τ hτ
    exact (hasDerivAt_bigR (V₁ := fun u => ((bigR (Z₁ u) (Z₂ u) : ℝ) : ℂ) * V₁ u)
      (V₂ := fun u => ((bigR (Z₁ u) (Z₂ u) : ℝ) : ℂ) * V₂ u) hZ₁ hZ₂
      (hZ τ hτ).1).continuousAt.continuousWithinAt
  have hRpos : ∀ τ ∈ J, 0 < bigR (Z₁ τ) (Z₂ τ) := fun τ hτ => bigR_pos _ (hZ τ hτ).1
  obtain ⟨T, g, hmono, hT0, hTd, hg, hgd⟩ := exists_time_and_inverse hJ hconv hτ₁ hRc hRpos
  have eZ₁ : ∀ τ ∈ J, jacobiZ₁ (fun u => bodies (Z₁ (g u)) (Z₂ (g u))) (T τ) = Z₁ τ :=
    fun τ hτ => (jacobiZ₁_bodies (fun s => Z₁ (g s)) (fun s => Z₂ (g s)) (T τ)).trans
      (congrArg Z₁ (hg τ hτ))
  have eZ₂ : ∀ τ ∈ J, jacobiZ₂ (fun u => bodies (Z₁ (g u)) (Z₂ (g u))) (T τ) = Z₂ τ :=
    fun τ hτ => (jacobiZ₂_bodies (fun s => Z₁ (g s)) (fun s => Z₂ (g s)) (T τ)).trans
      (congrArg Z₂ (hg τ hτ))
  have eV₁ : ∀ τ ∈ J, jacobiZ₁ (fun u => bodies (V₁ (g u)) (V₂ (g u))) (T τ) = V₁ τ :=
    fun τ hτ => (jacobiZ₁_bodies (fun s => V₁ (g s)) (fun s => V₂ (g s)) (T τ)).trans
      (congrArg V₁ (hg τ hτ))
  have eV₂ : ∀ τ ∈ J, jacobiZ₂ (fun u => bodies (V₁ (g u)) (V₂ (g u))) (T τ) = V₂ τ :=
    fun τ hτ => (jacobiZ₂_bodies (fun s => V₁ (g s)) (fun s => V₂ (g s)) (T τ)).trans
      (congrArg V₂ (hg τ hτ))
  refine ⟨T, fun u => bodies (Z₁ (g u)) (Z₂ (g u)), fun u => bodies (V₁ (g u)) (V₂ (g u)),
    hmono, hT0, fun τ hτ => (hTd τ hτ).continuousAt.continuousWithinAt, fun τ hτ => ?_,
    fun τ hτ => ?_, fun τ hτ => ?_, eZ₁⟩
  · obtain ⟨htv, hZ₁d, hZ₂d, hV₁d, hV₂d, -, -⟩ := hall τ hτ
    have h0 := (hZ τ hτ).1
    have hg' := hg τ hτ
    have hRne := (hRpos τ hτ).ne'
    have hS : (toState (Z₁ τ) (Z₂ τ) (V₁ τ) (V₂ τ)).Regular := by
      have e : State.ofVec (y τ) = toState (Z₁ τ) (Z₂ τ) (V₁ τ) (V₂ τ) := by
        rw [← htv]; rfl
      rw [← e]
      exact hreg τ hτ
    have hA := A_ne_zero_of_regular h0 hS
    have hB := B_ne_zero_of_regular h0 hS
    have d1 : HasDerivAt (fun s => Z₁ (g s)) (V₁ τ) (T τ) :=
      hasDerivAt_comp_inverse hRne hg' hZ₁d (hgd τ hτ)
    have d2 : HasDerivAt (fun s => Z₂ (g s)) (V₂ τ) (T τ) :=
      hasDerivAt_comp_inverse hRne hg' hZ₂d (hgd τ hτ)
    have d3 : HasDerivAt (fun s => V₁ (g s)) (jacobiForce₁ (Z₁ τ) (Z₂ τ)) (T τ) :=
      hasDerivAt_comp_inverse hRne hg' hV₁d (hgd τ hτ)
    have d4 : HasDerivAt (fun s => V₂ (g s)) (jacobiForce₂ (Z₁ τ) (Z₂ τ)) (T τ) :=
      hasDerivAt_comp_inverse hRne hg' hV₂d (hgd τ hτ)
    refine ⟨?_, fun i => ?_, fun i => ?_, bodies_cm _ _⟩
    · show ∀ i j, i ≠ j →
        bodies (Z₁ (g (T τ))) (Z₂ (g (T τ))) i ≠ bodies (Z₁ (g (T τ))) (Z₂ (g (T τ))) j
      rw [hg']
      exact bodies_free h0 hA hB
    · show HasDerivAt (fun s => bodies (Z₁ (g s)) (Z₂ (g s)) i)
        (bodies (V₁ (g (T τ))) (V₂ (g (T τ))) i) (T τ)
      rw [hg']
      exact hasDerivAt_bodies d1 d2 i
    · show HasDerivAt (fun s => bodies (V₁ (g s)) (V₂ (g s)) i)
        (accel 1 (fun _ => 1) (bodies (Z₁ (g (T τ))) (Z₂ (g (T τ)))) i) (T τ)
      rw [hg', ← bodies_force]
      exact hasDerivAt_bodies d3 d4 i
  · unfold redVec
    rw [eZ₁ τ hτ, eZ₂ τ hτ, eV₁ τ hτ, eV₂ τ hτ]
    exact (hall τ hτ).1
  · show bodies (Z₁ (g (T τ))) (Z₂ (g (T τ))) = _ ∧ bodies (V₁ (g (T τ))) (V₂ (g (T τ))) = _
    rw [hg τ hτ]
    exact ⟨(hall τ hτ).2.2.2.2.2.1, (hall τ hτ).2.2.2.2.2.2⟩

/-- **(G4) Extension of a future solution backwards along a reduced orbit.** Let `(Qb, Pb)` be a
collision-free motion of three unit masses on `(-η₁, ∞)` with centre of mass and total momentum
zero at time `0`. Let `y` solve the reduced equation on the open interval `J` with regular states,
`τ₀ < τ₁` in `J`, and `y τ₁` the reduced vector of `(Qb, Pb)` at time `0`. Then there are a time
`T₀ < 0` and a collision-free motion `(Q, P)` on an open set `W ⊇ [T₀, ∞)`, equal to `(Qb, Pb)`
on `(-η₁, ∞)`, whose reduced vector at `T₀` is `y τ₀`, whose first Jacobi vector at `T₀` is
`Z₁ = jacobiAlong y τ₁ (jacobiZ₁ Qb 0) τ₀ = Z₁(0) exp(∫_{τ₁}^{τ₀} β₁)`, and whose state at
`T₀` is the reconstruction `(reconQ (y τ₀) Z₁, reconP (y τ₀) Z₁)`. -/
theorem exists_extension_of_reduced {Qb Pb : ℝ → Fin 3 → Pt} {η₁ : ℝ} (hη₁ : 0 < η₁)
    (hb : NewtonOn 1 (fun _ => 1) Qb Pb (Ioi (-η₁)))
    (hcm : Qb 0 0 + Qb 0 1 + Qb 0 2 = 0) (hmom : Pb 0 0 + Pb 0 1 + Pb 0 2 = 0)
    {y : ℝ → Fin 6 → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hconv : Convex ℝ J) {τ₀ τ₁ : ℝ}
    (hτ₀ : τ₀ ∈ J) (hτ₁ : τ₁ ∈ J) (hlt : τ₀ < τ₁)
    (hy : ∀ τ ∈ J, HasDerivAt y (fieldVec (y τ)) τ)
    (hreg : ∀ τ ∈ J, (State.ofVec (y τ)).Regular)
    (hy₁ : y τ₁ = redVec Qb Pb 0) :
    ∃ (Q P : ℝ → Fin 3 → Pt) (W : Set ℝ) (T₀ : ℝ), T₀ < 0 ∧ IsOpen W ∧ Ici T₀ ⊆ W ∧
      NewtonOn 1 (fun _ => 1) Q P W ∧ (∀ t, -η₁ < t → Q t = Qb t ∧ P t = Pb t) ∧
      Q T₀ = reconQ (y τ₀) (jacobiAlong y τ₁ (jacobiZ₁ Qb 0) τ₀) ∧
      P T₀ = reconP (y τ₀) (jacobiAlong y τ₁ (jacobiZ₁ Qb 0) τ₀) ∧
      redVec Q P T₀ = y τ₀ ∧ jacobiZ₁ Q T₀ = jacobiAlong y τ₁ (jacobiZ₁ Qb 0) τ₀ := by
  have h0mem : (0 : ℝ) ∈ Ioi (-η₁) := show -η₁ < 0 by linarith
  have hN0 := hb 0 h0mem
  have hc : jacobiZ₁ Qb 0 ≠ 0 := by
    have h1 : toC (Qb 0 2) - toC (Qb 0 0) ≠ 0 :=
      sub_ne_zero.mpr fun h' => hN0.1 2 0 (by decide) (toC_injective h')
    exact mul_ne_zero b0_ne_c h1
  obtain ⟨T, q, p, hmono, hT1, hTc, hN, hred, hrec, hZ⟩ :=
    exists_newton_explicit hJ hconv hτ₁ hy hreg (jacobiAlong_spec hJ hconv hτ₁ hy hc)
  have hIpre : IsPreconnected (T '' J) := hconv.isPreconnected.image T hTc
  have hIopen : IsOpen (T '' J) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨τ, hτ, rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ τ hτ
    have hm : τ - ε / 2 ∈ J := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith)
    have hp : τ + ε / 2 ∈ J := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith)
    have h1 : T (τ - ε / 2) < T τ := hmono hm hτ (by linarith)
    have h2 : T τ < T (τ + ε / 2) := hmono hτ hp (by linarith)
    exact Filter.mem_of_superset (Ioo_mem_nhds h1 h2)
      (Ioo_subset_Icc_self.trans (hIpre.Icc_subset ⟨_, hm, rfl⟩ ⟨_, hp, rfl⟩))
  have hNI : NewtonOn 1 (fun _ => 1) q p (T '' J) := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact ⟨(hN τ hτ).free, (hN τ hτ).vel, (hN τ hτ).newton⟩
  have h0I : (0 : ℝ) ∈ T '' J := ⟨τ₁, hτ₁, hT1⟩
  have hq0 : q 0 = Qb 0 ∧ p 0 = Pb 0 := by
    have h := hrec τ₁ hτ₁
    rw [hT1, jacobiAlong_self, hy₁] at h
    obtain ⟨e1, e2⟩ := recon_eq hcm hmom hc
    exact ⟨h.1.trans e1, h.2.trans e2⟩
  have hinter : IsPreconnected (T '' J ∩ Ioi (-η₁)) :=
    ((Real.convex_iff_isPreconnected.mpr hIpre).inter (convex_Ioi _)).isPreconnected
  obtain ⟨Q, P, hNQ, hEU, hEV⟩ := glue (G := 1) (m := fun _ => 1) zero_le_one
    (fun _ => zero_le_one) hIopen isOpen_Ioi hinter ⟨h0I, h0mem⟩ hNI hb hq0.1 hq0.2
  have hT₀ : T τ₀ < 0 := hT1 ▸ hmono hτ₀ hτ₁ hlt
  have hT₀I : T τ₀ ∈ T '' J := ⟨τ₀, hτ₀, rfl⟩
  obtain ⟨eQ, eP⟩ := hEU (T τ₀) hT₀I
  refine ⟨Q, P, T '' J ∪ Ioi (-η₁), T τ₀, hT₀, hIopen.union isOpen_Ioi, ?_, hNQ,
    fun t ht => hEV t ht, ?_, ?_, ?_, ?_⟩
  · intro t ht
    by_cases h : -η₁ < t
    · exact Or.inr h
    · left
      push_neg at h
      exact hIpre.Icc_subset hT₀I h0I ⟨ht, by linarith⟩
  · rw [eQ]; exact (hrec τ₀ hτ₀).1
  · rw [eP]; exact (hrec τ₀ hτ₀).2
  · rw [redVec_congr eQ eP]; exact hred τ₀ hτ₀
  · rw [jacobiZ₁_congr eQ]; exact hZ τ₀ hτ₀

/-- **(G4, assembled) A witness for `BeamAccumulationRev`.** Let `(q, p)` be a hyperbolic
ejection of three unit masses with pairwise distinct outgoing velocities and `t₀ > 0`. There is
`δ > 0` with the following property. Let `(Qb, Pb)` be a collision-free motion on `(-η₁, ∞)` with
centre of mass and momentum zero at time `0` and velocities tending to `-a`, and let `y` be a
regular orbit of the reduced flow on `J` with `τ₀ < τ₁` and `y τ₁` the reduced vector of
`(Qb, Pb)` at `0`. If the reconstructed state from `y τ₀` and
`Z₁ = jacobiAlong y τ₁ (jacobiZ₁ Qb 0) τ₀` is within `δ` of `(q t₀, -p t₀)`, then there is a
global solution with velocities tending to `-a` whose state at some time `s < 0` is exactly that
reconstructed state (so within `δ` of `(q t₀, -p t₀)`), with reduced vector `y τ₀` at `s`, and
which equals `(Qb, Pb)` for `t ≥ 0`. -/
theorem beamAccumulation_witness {q p : ℝ → Fin 3 → Pt} {L b : Fin 3 → Pt}
    (hej : IsEjection 1 (fun _ => 1) q p L b) (hbd : ∀ i j, i ≠ j → b i ≠ b j) {t₀ : ℝ}
    (ht₀ : 0 < t₀) :
    ∃ δ > 0, ∀ (a : Fin 3 → Pt) (Qb Pb : ℝ → Fin 3 → Pt) (η₁ : ℝ), 0 < η₁ →
      NewtonOn 1 (fun _ => 1) Qb Pb (Ioi (-η₁)) →
      Qb 0 0 + Qb 0 1 + Qb 0 2 = 0 → Pb 0 0 + Pb 0 1 + Pb 0 2 = 0 →
      (∀ i, Tendsto (fun t => Pb t i) atTop (𝓝 (-a i))) →
      ∀ (y : ℝ → Fin 6 → ℝ) (J : Set ℝ) (τ₀ τ₁ : ℝ), IsOpen J → Convex ℝ J → τ₀ ∈ J →
      τ₁ ∈ J → τ₀ < τ₁ → (∀ τ ∈ J, HasDerivAt y (fieldVec (y τ)) τ) →
      (∀ τ ∈ J, (State.ofVec (y τ)).Regular) → y τ₁ = redVec Qb Pb 0 →
      ‖reconQ (y τ₀) (jacobiAlong y τ₁ (jacobiZ₁ Qb 0) τ₀) - q t₀‖ < δ →
      ‖reconP (y τ₀) (jacobiAlong y τ₁ (jacobiZ₁ Qb 0) τ₀) + p t₀‖ < δ →
      ∃ (Q P : ℝ → Fin 3 → Pt) (s : ℝ), IsSolution 1 (fun _ => 1) Q P ∧
        (∀ i, Tendsto (fun t => P t i) atTop (𝓝 (-a i))) ∧
        ‖Q s - q t₀‖ < δ ∧ ‖P s + p t₀‖ < δ ∧ s < 0 ∧
        Q s = reconQ (y τ₀) (jacobiAlong y τ₁ (jacobiZ₁ Qb 0) τ₀) ∧
        P s = reconP (y τ₀) (jacobiAlong y τ₁ (jacobiZ₁ Qb 0) τ₀) ∧
        redVec Q P s = y τ₀ ∧ ∀ t, 0 ≤ t → Q t = Qb t ∧ P t = Pb t := by
  obtain ⟨δ, hδ, hcomp⟩ := backward_completion (G := 1) (m := fun _ => 1) zero_le_one
    (fun _ => zero_le_one) hej hbd ht₀
  refine ⟨δ, hδ, fun a Qb Pb η₁ hη₁ hb hcm hmom hlim y J τ₀ τ₁ hJ hconv hτ₀ hτ₁ hlt hy hreg
    hy₁ hQδ hPδ => ?_⟩
  obtain ⟨Q, P, W, T₀, hT₀, hW, hTW, hNW, hEb, hQT, hPT, hredT, -⟩ :=
    exists_extension_of_reduced hη₁ hb hcm hmom hJ hconv hτ₀ hτ₁ hlt hy hreg hy₁
  obtain ⟨Q', P', hsol, hE⟩ := hcomp Q P W T₀ hW hTW hNW (by rw [hQT]; exact hQδ)
    (by rw [hPT]; exact hPδ)
  obtain ⟨eQ, eP⟩ := hE T₀ le_rfl
  have hfut : ∀ t, 0 ≤ t → Q' t = Qb t ∧ P' t = Pb t := fun t ht =>
    ⟨(hE t (by linarith)).1.trans (hEb t (by linarith)).1,
      (hE t (by linarith)).2.trans (hEb t (by linarith)).2⟩
  refine ⟨Q', P', T₀, hsol, fun i => ?_, ?_, ?_, hT₀, eQ.trans hQT, eP.trans hPT, ?_, hfut⟩
  · refine (hlim i).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [(hfut t ht).2]
  · rw [eQ, hQT]; exact hQδ
  · rw [eP, hPT]; exact hPδ
  · rw [redVec_congr eQ eP]; exact hredT

end

end CollinearScattering.GlobalGluing
