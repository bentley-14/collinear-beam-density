/-
The far-away outcomes: for a collinear beam of three bodies with pairwise distinct speeds,
every outcome of two successive pair turns is a limit of real scattering outcomes with the
exact incoming velocities (`twoPassageClosure`). With `Triangle.lean` this gives the equal-mass
triangle theorem without any hypothesis (`equal_mass_triangle`).
-/
import CollinearScattering.Scales2

open Filter Topology Set

namespace CollinearScattering

@[fun_prop]
theorem continuous_perp : Continuous perp := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun z w => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, ← perp_sub, norm_perp]; simp

namespace TP

variable (D : TP)

set_option maxHeartbeats 3200000 in
/-- For good angles, real scattering outcomes come arbitrarily close to the two-turn outcome. -/
theorem exists_near (hgood : D.Good) {ε : ℝ} (hε : 0 < ε) :
    ∃ c, Scatters D.G D.m D.a c ∧ ‖c - D.cs‖ ≤ ε := by
  have hlipK := ev_lin (4 * lipK D.G (D.κ0 / 2) D.m) one_pos
  have hrcκ := ev_lin D.rc (d := D.κ0 / 2) (half_pos D.κ0_pos)
  obtain ⟨N, hN1, hS, hA, hF, hAng, hB, hC, hlip, hrc⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (D.ev_start.and (D.ev_stageA.and (D.ev_flight.and
      (D.ev_ang.and (D.ev_stageB.and ((D.ev_final hgood hε).and (hlipK.and hrcκ)))))))).exists
  have hN0 : 0 < N := by linarith
  have hcA := D.cA_pos
  choose! X hX using hS
  obtain ⟨tB, htB⟩ : ∃ tB : ℝ, tB = D.cA * N ^ 4 + (N ^ 8 - N ^ 7) := ⟨_, rfl⟩
  have h78 : N ^ 7 ≤ N ^ 8 := pow_le_pow_right₀ hN1 (by norm_num)
  have htB0 : 0 ≤ tB := by
    rw [htB]
    have : 0 ≤ D.cA * N ^ 4 := by positivity
    linarith
  have hmid : ∀ σ, |σ| ≤ N ^ 6 →
      (∀ t ∈ Icc 0 tB, ∀ p q, p ≠ q → D.rc ≤ ‖(X σ t).1 q - (X σ t).1 p‖) ∧
      D.Mid tB (N ^ 8) (N ^ 7) σ (D.KB * (N ^ 3)⁻¹) (D.KEB * N ^ 5) (D.KEB' * N ^ 7) (X σ) := by
    intro σ hσ
    obtain ⟨s1, hAA⟩ := hA σ (X σ) hσ (hX σ hσ)
    obtain ⟨s2, hM⟩ := hF σ (X σ) hσ (hX σ hσ).sol hAA
    rw [htB]
    refine ⟨fun t ht p q hpq => ?_, hM⟩
    rcases le_total t (D.cA * N ^ 4) with h | h
    · exact s1 t ⟨ht.1, h⟩ p q hpq
    · exact s2 t ⟨h, ht.2⟩ p q hpq
  -- Lipschitz dependence of the state at tB on the offset
  have hK0 : 0 ≤ lipK D.G (D.κ0 / 2) D.m :=
    lipK_nonneg D.hG.le (fun l => (D.hm l).le) (half_pos D.κ0_pos)
  have hrcS : D.rc ≤ D.κ0 / 2 * N ^ 4 :=
    le_pow_dom hN1 (half_pos D.κ0_pos).le (by norm_num) hrc
  have hlipS : 4 * lipK D.G (D.κ0 / 2) D.m ≤ N ^ 4 := by
    have := le_pow_dom (b := 4) hN1 zero_le_one (by norm_num) hlip
    rwa [one_mul] at this
  obtain ⟨Lc, hLc⟩ : ∃ Lc : ℝ, Lc = (1 + 2 * lipK D.G (D.κ0 / 2) D.m / N ^ 4)
      * Real.exp (cutK D.G D.m D.rc * tB) := ⟨_, rfl⟩
  have hLc0 : 0 ≤ Lc := by rw [hLc]; positivity
  have hlipX : ∀ σ σ', |σ| ≤ N ^ 6 → |σ'| ≤ N ^ 6 → ‖X σ tB - X σ' tB‖ ≤ Lc * |σ - σ'| := by
    intro σ σ' hσ hσ'
    have h1 := IsCutSolution.dist_le D.hG.le (fun l => (D.hm l).le) D.rc_pos (hX σ hσ).sol
      (hX σ' hσ').sol (t := tB) htB0
    have h2 := (hX σ hσ).lip D (hX σ' hσ') (one_le_pow₀ hN1) hrcS hlipS
    calc ‖X σ tB - X σ' tB‖ ≤ ‖X σ 0 - X σ' 0‖ * Real.exp (cutK D.G D.m D.rc * tB) := h1
      _ ≤ (1 + 2 * lipK D.G (D.κ0 / 2) D.m / N ^ 4) * |σ - σ'|
          * Real.exp (cutK D.G D.m D.rc * tB) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Lc * |σ - σ'| := by rw [hLc]; ring
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : PS 3 → ℝ,
      Φ = fun x => kAng (x.1 D.k - x.1 D.j) (x.2 D.k - x.2 D.j) := ⟨_, rfl⟩
  have hΦc : Continuous Φ := by
    rw [hΦ]
    unfold kAng
    have c1 : Continuous fun x : PS 3 => x.1 D.k - x.1 D.j :=
      ((continuous_apply D.k).comp continuous_fst).sub ((continuous_apply D.j).comp continuous_fst)
    have c2 : Continuous fun x : PS 3 => x.2 D.k - x.2 D.j :=
      ((continuous_apply D.k).comp continuous_snd).sub ((continuous_apply D.j).comp continuous_snd)
    exact (continuous_perp.comp c1).inner c2
  have hgc : ContinuousOn (fun σ => X σ tB) (Icc (-(N ^ 6)) (N ^ 6)) := by
    have : LipschitzOnWith ⟨Lc, hLc0⟩ (fun σ => X σ tB) (Icc (-(N ^ 6)) (N ^ 6)) := by
      refine LipschitzOnWith.of_dist_le_mul fun σ hσ σ' hσ' => ?_
      rw [dist_eq_norm, Real.dist_eq]
      exact hlipX σ σ' (abs_le.mpr hσ) (abs_le.mpr hσ')
    exact this.continuousOn
  have hFc : ContinuousOn (fun σ => Φ (X σ tB)) (Icc (-(N ^ 6)) (N ^ 6)) :=
    hΦc.comp_continuousOn hgc
  have hΦval : ∀ σ, Φ (X σ tB)
      = kAng (relPos (X σ) D.j D.k tB) (relVel (X σ) D.j D.k tB) := fun σ => by rw [hΦ]; rfl
  have hN6 : (0 : ℝ) ≤ N ^ 6 := by positivity
  have hw0 := D.norm_w2_pos
  have hend1 : Φ (X (N ^ 6) tB) ≤ D.L2 := by
    have h1 := hAng (N ^ 6) (X (N ^ 6)) tB (by rw [abs_of_nonneg hN6])
      (hmid (N ^ 6) (by rw [abs_of_nonneg hN6])).2
    rw [hΦval]
    have h2 := le_abs_self (kAng (relPos (X (N ^ 6)) D.j D.k tB) (relVel (X (N ^ 6)) D.j D.k tB)
      + N ^ 6 * ‖D.w2‖)
    have h3 := neg_abs_le D.L2
    linarith
  have hend2 : D.L2 ≤ Φ (X (-(N ^ 6)) tB) := by
    have h1 := hAng (-(N ^ 6)) (X (-(N ^ 6))) tB (by rw [abs_neg, abs_of_nonneg hN6])
      (hmid (-(N ^ 6)) (by rw [abs_neg, abs_of_nonneg hN6])).2
    rw [hΦval]
    have h2 := neg_abs_le (kAng (relPos (X (-(N ^ 6))) D.j D.k tB)
      (relVel (X (-(N ^ 6))) D.j D.k tB) + -(N ^ 6) * ‖D.w2‖)
    have h3 := le_abs_self D.L2
    linarith
  obtain ⟨σ, hσI, hσv⟩ :=
    intermediate_value_Icc' (by linarith : -(N ^ 6) ≤ N ^ 6) hFc ⟨hend1, hend2⟩
  beta_reduce at hσv
  have hσ : |σ| ≤ N ^ 6 := abs_le.mpr hσI
  obtain ⟨s12, hM⟩ := hmid σ hσ
  have hsol := (hX σ hσ).sol
  have hang : kAng (relPos (X σ) D.j D.k tB) (relVel (X σ) D.j D.k tB) = D.L2 := by
    rw [← hΦval]; exact hσv
  obtain ⟨s3, hCC⟩ := hB σ (X σ) tB hσ hsol hM hang
  obtain ⟨s4, c, hc1, hc2⟩ := hC (X σ) (tB + 16 * N ^ 7) hsol hCC
  refine ⟨c, (hX σ hσ).scat c ?_ ?_, hc2⟩
  · intro t ht p q hpq
    rcases le_total t tB with h | h
    · exact s12 t ⟨ht, h⟩ p q hpq
    · rcases le_total t (tB + 16 * N ^ 7) with h' | h'
      · exact s3 t ⟨h, h'⟩ p q hpq
      · exact s4 t h' p q hpq
  · intro l
    exact (tendsto_pi_nhds.mp hc1) l

/-- For good angles the two-turn outcome is a limit of scattering outcomes. -/
theorem mem_closure (hgood : D.Good) : D.cs ∈ closure {c | Scatters D.G D.m D.a c} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨c, hc1, hc2⟩ := D.exists_near hgood (half_pos hε)
  refine ⟨c, hc1, ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  linarith

end TP

theorem inner_or_perp_ne {w x : Pt} (hw : w ≠ 0) (hx : x ≠ 0) :
    (inner ℝ (perp w) x : ℝ) ≠ 0 ∨ (inner ℝ w x : ℝ) ≠ 0 := by
  by_contra h
  push_neg at h
  have := frame_expansion_sq w x
  rw [h.1, h.2, zero_smul, zero_smul, add_zero] at this
  rcases smul_eq_zero.mp this with h1 | h1
  · exact hw (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1))
  · exact hx h1

theorem trig_form (P w x : Pt) (c φ : ℝ) :
    (inner ℝ (perp (P - c • rot φ w)) x : ℝ) = (inner ℝ (perp P) x : ℝ)
      + (-(c * (inner ℝ (perp w) x : ℝ))) * Real.cos φ + (c * (inner ℝ w x : ℝ)) * Real.sin φ := by
  unfold rot
  rw [perp_sub, perp_smul, perp_add, perp_smul, perp_smul, perp_perp]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_neg_left]
  ring

theorem mem_of_dense {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {f : α → β}
    (hf : Continuous f) {A : Set α} (hA : Dense A) {S : Set β} (hS : IsClosed S)
    (h : ∀ a ∈ A, f a ∈ S) (x : α) : f x ∈ S :=
  (hS.preimage hf).closure_subset_iff.mpr h (hA x)

theorem continuous_pairTurn_angle (m : Fin 3 → ℝ) (i j : Fin 3) (a : Fin 3 → Pt) :
    Continuous fun θ : ℝ => pairTurn m i j θ a := by
  refine continuous_pi fun l => ?_
  simp only [pairTurn, rot]
  split_ifs <;> fun_prop

theorem continuous_pairTurn_conf (m : Fin 3 → ℝ) (i j : Fin 3) (θ : ℝ) :
    Continuous fun a : Fin 3 → Pt => pairTurn m i j θ a := by
  refine continuous_pi fun l => ?_
  simp only [pairTurn, rot]
  split_ifs <;> fun_prop

theorem dense_sin_ne : Dense {θ : ℝ | Real.sin θ ≠ 0} := by
  have h := dense_trig_ne (A₀ := 0) (A₁ := 0) (A₂ := 1) (Or.inr one_ne_zero)
  have e : {θ : ℝ | Real.sin θ ≠ 0} = {φ : ℝ | 0 + 0 * Real.cos φ + 1 * Real.sin φ ≠ 0} := by
    ext x; simp
  rw [e]; exact h

/-- The data of a two-passage construction from plain hypotheses. -/
def mkTP {G : ℝ} {m : Fin 3 → ℝ} {e : Pt} {v : Fin 3 → ℝ} (hG : 0 < G) (hm : ∀ l, 0 < m l)
    (he : ‖e‖ = 1) (hv : Function.Injective v) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) {θ φ : ℝ} (hθ : Real.sin θ ≠ 0) (hφ : Real.sin φ ≠ 0) : TP :=
  { G := G, m := m, e := e, v := v, i := i, j := j, k := k, θ := θ, φ := φ, hG := hG, hm := hm,
    he := he, hij := hij, hjk := hjk, hik := hik, hvij := hv.ne hij, hvik := hv.ne hik,
    hvjk := hv.ne hjk, hθ := hθ, hφ := hφ }

set_option maxHeartbeats 3200000 in
/-- **Far-away outcomes.** For a collinear beam of three bodies with pairwise distinct speeds,
every outcome of two successive pair turns is a limit of scattering outcomes with exactly the
incoming velocities of the beam. -/
theorem twoPassageClosure {G : ℝ} {m : Fin 3 → ℝ} {e : Pt} {v : Fin 3 → ℝ} (hG : 0 < G)
    (hm : ∀ l, 0 < m l) (he : ‖e‖ = 1) (hv : Function.Injective v) :
    TwoPassageClosure G m (beam e v) := by
  intro i j k hij hjk hik θ φ
  obtain ⟨S, hSd⟩ : ∃ S : Set (Fin 3 → Pt),
      S = closure {c | Scatters G m (beam e v) c} := ⟨_, rfl⟩
  rw [← hSd]
  have hSc : IsClosed S := by rw [hSd]; exact isClosed_closure
  have step1 : ∀ θ : ℝ, Real.sin θ ≠ 0 → ∀ φ : ℝ,
      pairTurn m j k φ (pairTurn m i j θ (beam e v)) ∈ S := by
    intro θ hθ
    have hφ0 : Real.sin (Real.pi / 2) ≠ 0 := by rw [Real.sin_pi_div_two]; exact one_ne_zero
    obtain ⟨D0, hD0⟩ : ∃ D0 : TP, D0 = mkTP hG hm he hv hij hjk hik hθ hφ0 := ⟨_, rfl⟩
    have hw : D0.w2 ≠ 0 := D0.w2_ne
    have hx : D0.x0 ≠ 0 := norm_pos_iff.mp D0.norm_x0_pos
    have hck : D0.m D0.k / D0.M2 ≠ 0 := div_ne_zero (D0.hm _).ne' D0.hM2.ne'
    have hcj : D0.m D0.j / D0.M2 ≠ 0 := div_ne_zero (D0.hm _).ne' D0.hM2.ne'
    have hor := inner_or_perp_ne hw hx
    obtain ⟨A0, hA0⟩ : ∃ A0 : ℝ, A0 = (inner ℝ (perp (D0.C2 - D0.b D0.i)) D0.x0 : ℝ) := ⟨_, rfl⟩
    obtain ⟨s0, hs0⟩ : ∃ s0 : Set ℝ,
        s0 = {φ : ℝ | 0 + 0 * Real.cos φ + 1 * Real.sin φ ≠ 0} := ⟨_, rfl⟩
    obtain ⟨s1, hs1⟩ : ∃ s1 : Set ℝ, s1 = {φ : ℝ | A0
        + (-(D0.m D0.k / D0.M2 * (inner ℝ (perp D0.w2) D0.x0 : ℝ))) * Real.cos φ
        + (D0.m D0.k / D0.M2 * (inner ℝ D0.w2 D0.x0 : ℝ)) * Real.sin φ ≠ 0} := ⟨_, rfl⟩
    obtain ⟨s2, hs2⟩ : ∃ s2 : Set ℝ, s2 = {φ : ℝ | A0
        + (-(-(D0.m D0.j / D0.M2) * (inner ℝ (perp D0.w2) D0.x0 : ℝ))) * Real.cos φ
        + (-(D0.m D0.j / D0.M2) * (inner ℝ D0.w2 D0.x0 : ℝ)) * Real.sin φ ≠ 0} := ⟨_, rfl⟩
    have d0 : Dense s0 := by rw [hs0]; exact dense_trig_ne (Or.inr one_ne_zero)
    have o0 : IsOpen s0 := by rw [hs0]; exact isOpen_trig_ne _ _ _
    have d1 : Dense s1 := by
      rw [hs1]
      refine dense_trig_ne ?_
      rcases hor with h | h
      · exact Or.inl (neg_ne_zero.mpr (mul_ne_zero hck h))
      · exact Or.inr (mul_ne_zero hck h)
    have o1 : IsOpen s1 := by rw [hs1]; exact isOpen_trig_ne _ _ _
    have d2 : Dense s2 := by
      rw [hs2]
      refine dense_trig_ne ?_
      rcases hor with h | h
      · exact Or.inl (neg_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr hcj) h))
      · exact Or.inr (mul_ne_zero (neg_ne_zero.mpr hcj) h)
    have dall : Dense (s0 ∩ (s1 ∩ s2)) :=
      d0.inter_of_isOpen_left (d1.inter_of_isOpen_left d2 o1) o0
    refine mem_of_dense (continuous_pairTurn_angle m j k _) dall hSc ?_
    intro φ hφ
    have hφs : Real.sin φ ≠ 0 := by
      have := hφ.1
      rw [hs0] at this
      simpa using this
    obtain ⟨Dφ, hDφ⟩ : ∃ Dφ : TP, Dφ = mkTP hG hm he hv hij hjk hik hθ hφs := ⟨_, rfl⟩
    have hgood : Dφ.Good := by
      constructor
      · rw [Dφ.cs_j]
        have e1 : Dφ.C2 - (Dφ.m Dφ.k / Dφ.M2) • rot Dφ.φ Dφ.w2 - Dφ.b Dφ.i
            = (Dφ.C2 - Dφ.b Dφ.i) - (Dφ.m Dφ.k / Dφ.M2) • rot Dφ.φ Dφ.w2 := by abel
        rw [e1, trig_form]
        have h1 := hφ.2.1
        rw [hs1, hA0, hD0] at h1
        rw [hDφ]
        exact h1
      · rw [Dφ.cs_k]
        have e1 : Dφ.C2 + (Dφ.m Dφ.j / Dφ.M2) • rot Dφ.φ Dφ.w2 - Dφ.b Dφ.i
            = (Dφ.C2 - Dφ.b Dφ.i) - (-(Dφ.m Dφ.j / Dφ.M2)) • rot Dφ.φ Dφ.w2 := by
          rw [neg_smul]; abel
        rw [e1, trig_form]
        have h1 := hφ.2.2
        rw [hs2, hA0, hD0] at h1
        rw [hDφ]
        exact h1
    have := Dφ.mem_closure hgood
    rw [hDφ] at this
    rw [hSd]
    exact this
  exact mem_of_dense (f := fun θ : ℝ => pairTurn m j k φ (pairTurn m i j θ (beam e v)))
    ((continuous_pairTurn_conf m j k φ).comp (continuous_pairTurn_angle m i j _)) dense_sin_ne
    hSc (fun θ hθ => step1 θ hθ φ) θ

/-- **Equal-mass triangle theorem.** Three equal masses in the plane, incoming velocities
collinear, centred and pairwise distinct. Every centred triple of outgoing velocities with the
same kinetic energy is, after a rotation of the plane, a limit of scattering outcomes. -/
theorem equal_mass_triangle {G μ : ℝ} (hG : 0 < G) (hμ : 0 < μ) {e : Pt} (he : ‖e‖ = 1)
    {v : Fin 3 → ℝ} (hv : ∑ l, v l = 0) (hinj : Function.Injective v) {c : Fin 3 → Pt}
    (hc0 : ∑ l, c l = 0) (hcE : ∑ l, ‖c l‖ ^ 2 = ∑ l, v l ^ 2) :
    ∃ ψ : ℝ, (fun l => rot ψ (c l)) ∈ closure {c' | Scatters G (fun _ => μ) (beam e v) c'} :=
  triangle_of_twoPassage hμ he hv (twoPassageClosure hG (fun _ => hμ) he hinj) hc0 hcE

end CollinearScattering
