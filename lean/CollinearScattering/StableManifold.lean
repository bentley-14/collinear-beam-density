import CollinearScattering.Perron

/-!
# The local stable manifold

The time reversal of `Perron.exists_unstable_manifold`: for the same field
`u' = A u + Nu (u, s)`, `s' = D s + Ns (u, s)` under `Perron.Hyp`, the points of the ball whose
*forward* orbit stays in the ball form the graph `u = Ψ s` of a function with Lipschitz constant
`L` over the stable coordinate, every such orbit begins on the graph, and these orbits
tend to the rest point exponentially as `t → +∞` (`Perron.exists_stable_manifold`).

Reversing time exchanges the roles of the two coordinates: `(s(-t), u(-t))` is a backward orbit
of the field with linear parts `-D`, `-A` (`Cone.ForwardOrbit.reverse`, `Perron.Hyp.reverse`).
-/

namespace CollinearScattering

open Set

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

namespace Cone

/-- An orbit `(u, s)` of the field that stays in `B` for all times `t ≥ t₀`. -/
structure ForwardOrbit (gu : X × Y → X) (gs : X × Y → Y) (B : Set (X × Y))
    (u : ℝ → X) (s : ℝ → Y) (t₀ : ℝ) : Prop where
  du : ∀ t ≥ t₀, HasDerivAt u (gu (u t, s t)) t
  ds : ∀ t ≥ t₀, HasDerivAt s (gs (u t, s t)) t
  mem : ∀ t ≥ t₀, (u t, s t) ∈ B

lemma hasDerivAt_comp_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {f' : E} {t : ℝ} (h : HasDerivAt f f' (-t)) : HasDerivAt (fun t => f (-t)) (-f') t := by
  have := h.scomp t (hasDerivAt_neg t)
  simpa [Function.comp_def] using this

variable {gu : X × Y → X} {gs : X × Y → Y} {B : Set (X × Y)}

/-- Reversal of time turns a forward orbit into a backward orbit of the reversed field, with the
two coordinates exchanged. -/
lemma ForwardOrbit.reverse {u : ℝ → X} {s : ℝ → Y} {t₀ : ℝ} (o : ForwardOrbit gu gs B u s t₀) :
    BackwardOrbit (fun z : Y × X => -gs (z.2, z.1)) (fun z : Y × X => -gu (z.2, z.1))
      {z : Y × X | (z.2, z.1) ∈ B} (fun t => s (-t)) (fun t => u (-t)) (-t₀) :=
  ⟨fun t ht => hasDerivAt_comp_neg (o.ds (-t) (by linarith)),
    fun t ht => hasDerivAt_comp_neg (o.du (-t) (by linarith)),
    fun t ht => o.mem (-t) (by linarith)⟩

/-- The converse. -/
lemma BackwardOrbit.reverse {p : ℝ → Y} {q : ℝ → X} {t₀ : ℝ}
    (o : BackwardOrbit (fun z : Y × X => -gs (z.2, z.1)) (fun z : Y × X => -gu (z.2, z.1))
      {z : Y × X | (z.2, z.1) ∈ B} p q t₀) :
    ForwardOrbit gu gs B (fun t => q (-t)) (fun t => p (-t)) (-t₀) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => o.mem (-t) (by linarith)⟩
  · have h := hasDerivAt_comp_neg (o.ds (-t) (by linarith))
    simpa using h
  · have h := hasDerivAt_comp_neg (o.du (-t) (by linarith))
    simpa using h

end Cone

namespace Perron

variable [CompleteSpace X] [CompleteSpace Y]
  {A : X →L[ℝ] X} {D : Y →L[ℝ] Y} {Nu : X × Y → X} {Ns : X × Y → Y} {a b ℓ ρ : ℝ}

omit [CompleteSpace X] [CompleteSpace Y] in
lemma swap_mem_closedBall {z : Y × X} :
    (z.2, z.1) ∈ Metric.closedBall (0 : X × Y) ρ ↔ z ∈ Metric.closedBall (0 : Y × X) ρ := by
  rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, max_comm]

omit [CompleteSpace X] [CompleteSpace Y] in
lemma norm_swap_sub (z w : Y × X) : ‖((z.2, z.1) : X × Y) - (w.2, w.1)‖ = ‖z - w‖ := by
  rw [Prod.norm_def, Prod.norm_def, max_comm]
  rfl

/-- The hypotheses for the reversed field. -/
theorem Hyp.reverse (h : Hyp A D Nu Ns a b ℓ ρ) :
    Hyp (-D) (-A) (fun z : Y × X => -Ns (z.2, z.1)) (fun z : Y × X => -Nu (z.2, z.1))
      b a ℓ ρ where
  ha := h.hb
  hb := h.ha
  hρ := h.hρ
  hℓ := h.hℓ
  hℓa := h.hℓb
  hℓb := h.hℓa
  hA := fun y => by
    have := h.hD y
    simp only [ContinuousLinearMap.neg_apply, inner_neg_right]
    linarith
  hD := fun x => by
    have := h.hA x
    simp only [ContinuousLinearMap.neg_apply, inner_neg_right]
    linarith
  hNu := fun z hz w hw => by
    have h1 := h.hNs (z.2, z.1) (swap_mem_closedBall.mpr hz) (w.2, w.1) (swap_mem_closedBall.mpr hw)
    rw [norm_swap_sub] at h1
    rw [neg_sub_neg, norm_sub_rev]
    exact h1
  hNs := fun z hz w hw => by
    have h1 := h.hNu (z.2, z.1) (swap_mem_closedBall.mpr hz) (w.2, w.1) (swap_mem_closedBall.mpr hw)
    rw [norm_swap_sub] at h1
    rw [neg_sub_neg, norm_sub_rev]
    exact h1
  hNu0 := by
    show -Ns ((0 : X), (0 : Y)) = 0
    rw [neg_eq_zero]; exact h.hNs0
  hNs0 := by
    show -Nu ((0 : X), (0 : Y)) = 0
    rw [neg_eq_zero]; exact h.hNu0

omit [CompleteSpace X] [CompleteSpace Y] in
/-- A backward orbit of the reversed field in the form of `Hyp.reverse` is one in the form of
`Cone.ForwardOrbit.reverse`, and conversely. -/
lemma backwardOrbit_rev_iff {p : ℝ → Y} {q : ℝ → X} {t₀ : ℝ} :
    Cone.BackwardOrbit (fun z : Y × X => (-D) z.1 + -Ns (z.2, z.1))
        (fun z : Y × X => (-A) z.2 + -Nu (z.2, z.1)) (Metric.closedBall (0 : Y × X) ρ) p q t₀
      ↔ Cone.BackwardOrbit
        (fun z : Y × X => -((fun w : X × Y => D w.2 + Ns w) (z.2, z.1)))
        (fun z : Y × X => -((fun w : X × Y => A w.1 + Nu w) (z.2, z.1)))
        {z : Y × X | (z.2, z.1) ∈ Metric.closedBall (0 : X × Y) ρ} p q t₀ := by
  have e1 : (fun z : Y × X => (-D) z.1 + -Ns (z.2, z.1))
      = fun z : Y × X => -((fun w : X × Y => D w.2 + Ns w) (z.2, z.1)) := by
    funext z
    show (-D) z.1 + -Ns (z.2, z.1) = -(D z.1 + Ns (z.2, z.1))
    rw [neg_add, ContinuousLinearMap.neg_apply]
  have e2 : (fun z : Y × X => (-A) z.2 + -Nu (z.2, z.1))
      = fun z : Y × X => -((fun w : X × Y => A w.1 + Nu w) (z.2, z.1)) := by
    funext z
    show (-A) z.2 + -Nu (z.2, z.1) = -(A z.2 + Nu (z.2, z.1))
    rw [neg_add, ContinuousLinearMap.neg_apply]
  have e3 : {z : Y × X | (z.2, z.1) ∈ Metric.closedBall (0 : X × Y) ρ}
      = Metric.closedBall (0 : Y × X) ρ := by
    ext z
    exact swap_mem_closedBall
  rw [e1, e2, e3]

/-- **The local stable manifold as a Lipschitz graph.** Under `Hyp`, and `L > 0` with
`ℓ < (a - ℓ) L` and `ℓ L < b - ℓ`, there is a function `Ψ` on the ball `|s₀| ≤ ρ - ℓ ρ / b`
such that over every such `s₀` the point `(Ψ s₀, s₀)` starts an orbit that stays in the ball of
radius `ρ` for all `t ≥ 0`; every orbit that stays in the ball for all `t ≥ 0` starts on the
graph; `Ψ` has Lipschitz constant `L` and `Ψ 0 = 0`; and such orbits satisfy `|u| ≤ L |s|` and
`|s(t)| ≤ |s(0)| exp(-(b - ℓ - ℓ L) t)` for `t ≥ 0`. -/
theorem exists_stable_manifold (h : Hyp A D Nu Ns a b ℓ ρ) {L : ℝ} (hL : 0 < L)
    (hL1 : ℓ < (a - ℓ) * L) (hL2 : ℓ * L < b - ℓ) :
    ∃ Ψ : Y → X,
      (∀ s₀ : Y, ‖s₀‖ + ℓ * ρ / b ≤ ρ → ∃ (u : ℝ → X) (s : ℝ → Y),
        Cone.ForwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
          (Metric.closedBall (0 : X × Y) ρ) u s 0 ∧ s 0 = s₀ ∧ u 0 = Ψ s₀) ∧
      (∀ (u : ℝ → X) (s : ℝ → Y),
        Cone.ForwardOrbit (fun z => A z.1 + Nu z) (fun z => D z.2 + Ns z)
          (Metric.closedBall (0 : X × Y) ρ) u s 0 → ‖s 0‖ + ℓ * ρ / b ≤ ρ →
        u 0 = Ψ (s 0) ∧ (∀ t ≥ 0, ‖u t‖ ≤ L * ‖s t‖) ∧
          ∀ t ≥ 0, ‖s t‖ ≤ ‖s 0‖ * Real.exp (-(b - ℓ - ℓ * L) * t)) ∧
      (∀ s₀ s₁ : Y, ‖s₀‖ + ℓ * ρ / b ≤ ρ → ‖s₁‖ + ℓ * ρ / b ≤ ρ →
        ‖Ψ s₀ - Ψ s₁‖ ≤ L * ‖s₀ - s₁‖) ∧
      Ψ 0 = 0 := by
  obtain ⟨Φ, hex, huniq, hlip, h0⟩ := exists_unstable_manifold h.reverse hL hL1 hL2
  refine ⟨Φ, ?_, ?_, hlip, h0⟩
  · intro s₀ hs₀
    obtain ⟨p, q, o, hp, hq⟩ := hex s₀ hs₀
    have o' := Cone.BackwardOrbit.reverse (gu := fun w : X × Y => A w.1 + Nu w)
      (gs := fun w : X × Y => D w.2 + Ns w) (B := Metric.closedBall (0 : X × Y) ρ)
      (backwardOrbit_rev_iff.mp o)
    rw [neg_zero] at o'
    refine ⟨fun t => q (-t), fun t => p (-t), o', ?_, ?_⟩
    · show p (-0) = s₀
      rw [neg_zero]; exact hp
    · show q (-0) = Φ s₀
      rw [neg_zero]; exact hq
  · intro u s o hs
    have o' := backwardOrbit_rev_iff.mpr o.reverse
    rw [neg_zero] at o'
    have hs' : ‖(fun t => s (-t)) 0‖ + ℓ * ρ / b ≤ ρ := by
      show ‖s (-0)‖ + ℓ * ρ / b ≤ ρ
      rw [neg_zero]; exact hs
    obtain ⟨hg, hc, hd⟩ := huniq _ _ o' hs'
    refine ⟨?_, ?_, ?_⟩
    · have : u (-0) = Φ (s (-0)) := hg
      rwa [neg_zero] at this
    · intro t ht
      have := hc (-t) (by linarith)
      simpa using this
    · intro t ht
      have := hd (-t) (by linarith)
      simp only [neg_neg, neg_zero, sub_zero] at this
      convert this using 2
      ring_nf

end Perron

end CollinearScattering
