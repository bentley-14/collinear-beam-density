import CollinearScattering.ForwardGlobal

/-!
# Global solutions near a solution that is hyperbolic at both ends

Let `(Q, P)` be a global collision-free solution whose velocities have pairwise distinct limits
in the past and in the future. Every state close to `(Q 0, P 0)` is the state at time `0` of a
global collision-free solution, and its past velocity limit is close to that of `(Q, P)`.

The forward half is `ForwardGlobal.forward_global`; the backward half is the same theorem for
the time reversal; the two halves are glued with `GlobalGluing.glue`.
-/

open Filter Topology Set

namespace CollinearScattering.GlobalNear

open CollinearScattering CollinearScattering.GlobalGluing

/-- Time reversal of a local motion. -/
lemma newtonOn_neg {G : ℝ} {m : Fin 3 → ℝ} {q p : ℝ → Fin 3 → Pt} {W : Set ℝ}
    (h : NewtonOn G m q p W) :
    NewtonOn G m (fun t => q (-t)) (fun t => -p (-t)) (Neg.neg ⁻¹' W) := by
  intro t ht
  obtain ⟨hf, hv, hn⟩ := h (-t) ht
  refine ⟨hf, fun i => ?_, fun i => ?_⟩
  · have := (hv i).scomp t (hasDerivAt_neg t)
    simp only [neg_smul, one_smul] at this
    exact this
  · have := ((hn i).scomp t (hasDerivAt_neg t)).neg
    simp only [neg_smul, one_smul, neg_neg] at this
    exact this

/-- **A forward half-solution from every state near a forward hyperbolic reference.** -/
theorem forward_half {q p : ℝ → Fin 3 → Pt} {b : Fin 3 → Pt}
    (hN : NewtonOn 1 (fun _ => 1) q p univ)
    (hout : ∀ i, Tendsto (fun t => p t i) atTop (𝓝 (b i)))
    (hb : ∀ i j, i ≠ j → b i ≠ b j) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : PS 3, ‖x - (q 0, p 0)‖ < δ →
      ∃ (Q₁ P₁ : ℝ → Fin 3 → Pt) (η : ℝ) (b' : Fin 3 → Pt), 0 < η ∧
        NewtonOn 1 (fun _ => 1) Q₁ P₁ (Ioi (-η)) ∧ Q₁ 0 = x.1 ∧ P₁ 0 = x.2 ∧
        Tendsto P₁ atTop (𝓝 b') ∧ ‖b' - b‖ < ε := by
  obtain ⟨rc, hrc, δ, hδ, κ, -, R, -, s₁, -, hX⟩ :=
    ForwardGlobal.forward_global (G := 1) (m := fun _ => 1) zero_le_one
      (fun _ => zero_le_one) (q := q) (p := p) (ts := 0)
      (fun t _ => (hN t trivial).1)
      (fun t _ => hasDerivAt_pi.2 (hN t trivial).2.1)
      (fun t _ => hasDerivAt_pi.2 (hN t trivial).2.2)
      (tendsto_pi_nhds.2 hout) hb hε
  refine ⟨δ, hδ, fun x hx => ?_⟩
  obtain ⟨X, hX0, hcut, hsep, -, b', hb', hb'b⟩ := hX x hx
  have hc : Continuous fun u => (X u).1 :=
    continuous_iff_continuousAt.2 fun u => (hcut.hasDerivAt_fst u).continuousAt
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ i j, i ≠ j → rc < ‖(X u).1 j - (X u).1 i‖ := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun u h => (h hij).elim
    · have hcc : ContinuousAt (fun u => ‖(X u).1 j - (X u).1 i‖) 0 :=
        (((continuous_apply j).comp hc).sub ((continuous_apply i).comp hc)).norm.continuousAt
      exact (hcc.eventually (lt_mem_nhds (hsep 0 le_rfl i j hij))).mono fun u hu _ => hu
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hW : ∀ u ∈ Ioi (-η), ∀ i j, i ≠ j → rc < ‖(X u).1 j - (X u).1 i‖ := by
    intro u hu
    rcases le_or_gt 0 u with h0 | h0
    · exact hsep u h0
    · refine hball ?_
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨hu, by linarith⟩
  refine ⟨fun u => (X u).1, fun u => (X u).2, η, b', hη,
    ForwardGlobal.newtonOn_of_cut hcut hrc.le hW, ?_, ?_, hb', hb'b⟩
  · show (X 0).1 = x.1
    rw [hX0]
  · show (X 0).2 = x.2
    rw [hX0]

/-- **Global solutions near a solution hyperbolic at both ends, with close past limits.** -/
theorem global_near {Q P : ℝ → Fin 3 → Pt} {b a' : Fin 3 → Pt}
    (hsol : IsSolution 1 (fun _ => 1) Q P)
    (hpast : ∀ i, Tendsto (fun t => P t i) atBot (𝓝 (b i))) (hb : ∀ i j, i ≠ j → b i ≠ b j)
    (hfut : ∀ i, Tendsto (fun t => P t i) atTop (𝓝 (a' i)))
    (ha' : ∀ i j, i ≠ j → a' i ≠ a' j) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : PS 3, ‖x - (Q 0, P 0)‖ < δ →
      ∃ (Q' P' : ℝ → Fin 3 → Pt) (b' : Fin 3 → Pt), IsSolution 1 (fun _ => 1) Q' P' ∧
        Q' 0 = x.1 ∧ P' 0 = x.2 ∧ (∀ i, Tendsto (fun t => P' t i) atBot (𝓝 (b' i))) ∧
        ‖b' - b‖ < ε := by
  have hN : NewtonOn 1 (fun _ => 1) Q P univ := newtonOn_of_isSolution hsol univ
  have hNr : NewtonOn 1 (fun _ => 1) (fun t => Q (-t)) (fun t => -P (-t)) univ := by
    have := newtonOn_neg hN
    simpa using this
  have hrlim : ∀ i, Tendsto (fun t => (-P (-t)) i) atTop (𝓝 ((-b) i)) := fun i =>
    ((hpast i).comp tendsto_neg_atTop_atBot).neg
  have hnb : ∀ i j, i ≠ j → (-b) i ≠ (-b) j := fun i j hij h => hb i j hij (neg_injective h)
  obtain ⟨δ₁, hδ₁, H₁⟩ := forward_half hN hfut ha' one_pos
  obtain ⟨δ₂, hδ₂, H₂⟩ := forward_half hNr hrlim hnb hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx => ?_⟩
  obtain ⟨Q₁, P₁, η₁, -, hη₁, hN₁, hQ₁, hP₁, -, -⟩ := H₁ x (lt_of_lt_of_le hx (min_le_left _ _))
  have hx2 : ‖((x.1, -x.2) : PS 3) - (Q (-0), -P (-0))‖ < δ₂ := by
    have e : ((x.1, -x.2) : PS 3) - (Q (-0), -P (-0)) = ((x - (Q 0, P 0)).1, -(x - (Q 0, P 0)).2) := by
      rw [neg_zero]
      refine Prod.ext rfl ?_
      show -x.2 - -P 0 = -(x.2 - P 0)
      abel
    have hx' := lt_of_lt_of_le hx (min_le_right δ₁ δ₂)
    rw [Prod.norm_def] at hx'
    rw [e, Prod.norm_def]
    simpa only [norm_neg] using hx'
  obtain ⟨Q₂, P₂, η₂, b₂, hη₂, hN₂, hQ₂, hP₂, hb₂, hb₂b⟩ := H₂ (x.1, -x.2) hx2
  have hN₃ : NewtonOn 1 (fun _ => 1) (fun t => Q₂ (-t)) (fun t => -P₂ (-t)) (Iio η₂) := by
    refine (newtonOn_neg hN₂).mono fun t ht => ?_
    show -η₂ < -t
    have : t < η₂ := ht
    linarith
  have hpc : IsPreconnected (Ioi (-η₁) ∩ Iio η₂) :=
    ((convex_Ioi (-η₁)).inter (convex_Iio η₂)).isPreconnected
  have h0 : (0 : ℝ) ∈ Ioi (-η₁) ∩ Iio η₂ := ⟨by show -η₁ < 0; linarith, hη₂⟩
  obtain ⟨Q', P', hN', hE₁, hE₂⟩ := glue zero_le_one (fun _ => zero_le_one) isOpen_Ioi isOpen_Iio
    hpc h0 hN₁ hN₃ (by simp only [neg_zero]; rw [hQ₁, hQ₂])
    (by simp only [neg_zero]; rw [hP₁, hP₂]; simp)
  have hsol' : IsSolution 1 (fun _ => 1) Q' P' := by
    refine isSolution_of_newtonOn (hN'.mono fun t _ => ?_)
    rcases lt_or_ge (-η₁) t with h | h
    · exact Or.inl h
    · exact Or.inr (show t < η₂ by linarith)
  refine ⟨Q', P', -b₂, hsol', ?_, ?_, ?_, ?_⟩
  · rw [(hE₁ 0 h0.1).1, hQ₁]
  · rw [(hE₁ 0 h0.1).2, hP₁]
  · have hlim : Tendsto (fun t => -P₂ (-t)) atBot (𝓝 (-b₂)) :=
      (hb₂.comp tendsto_neg_atBot_atTop).neg
    have hlim' : Tendsto P' atBot (𝓝 (-b₂)) := by
      refine hlim.congr' ?_
      filter_upwards [eventually_lt_atBot η₂] with t ht
      exact (hE₂ t ht).2.symm
    exact tendsto_pi_nhds.1 hlim'
  · have e : -b₂ - b = -(b₂ - -b) := by abel
    rw [e, norm_neg]
    exact hb₂b

end CollinearScattering.GlobalNear
