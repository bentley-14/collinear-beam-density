import CollinearScattering.GapCollisionOrbit
import CollinearScattering.TransverseJacobi

/-!
# The collision orbit of a collinear beam, as a motion of three bodies

`GapCollisionOrbit.lean` gives the two gaps. Here they become three bodies on the line of a unit
vector `e`, with centre of mass at the origin, in reversed time: a solution of Newton's equations
on `t < 0` whose velocities tend to the incoming velocities `c i • e` of the beam as `t → -∞` and
which ends in triple collision at `t = 0`.

* `pos m g₀ g₁`: the positions with gaps `g₀, g₁` and centre of mass zero (linear in the gaps).
* `neg_pairLap_pos`: Newton's accelerations of that configuration are `pos` of the gap forces.
* `bodies_of_gaps`: a solution of the gap equations gives a collision-free solution of Newton's
  equations on `t < 0`.
* `exists_collision_orbit_bodies`: **for an Euler ray of the masses and incoming speeds
  `c 2 < c 1 < c 0` with zero total momentum there is such a solution with velocities tending to
  `c i • e` at `-∞` and positions tending to `0` at `0⁻`.**
* `exists_collision_orbit_equal_masses`: three equal masses, any `G > 0`.
-/

open Set Filter Topology

namespace CollinearScattering.CollisionOrbitBodies

open CollisionAsymptotics TransverseJacobi

variable {G : ℝ} {m : Fin 3 → ℝ}

/-- Coefficients of the first gap in the positions. -/
noncomputable def cA (m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(m 1 + m 2) / (m 0 + m 1 + m 2), m 0 / (m 0 + m 1 + m 2), m 0 / (m 0 + m 1 + m 2)]

/-- Coefficients of the second gap in the positions. -/
noncomputable def cB (m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-m 2 / (m 0 + m 1 + m 2), -m 2 / (m 0 + m 1 + m 2), (m 0 + m 1) / (m 0 + m 1 + m 2)]

/-- The positions of three bodies on a line with gaps `g₀, g₁` and centre of mass zero. -/
noncomputable def pos (m : Fin 3 → ℝ) (g₀ g₁ : ℝ) (i : Fin 3) : ℝ := cA m i * g₀ + cB m i * g₁

lemma pos_zero_div (g₀ g₁ : ℝ) :
    pos m g₀ g₁ 0 = (-(m 1 + m 2) * g₀ - m 2 * g₁) / (m 0 + m 1 + m 2) := by
  show -(m 1 + m 2) / (m 0 + m 1 + m 2) * g₀ + -m 2 / (m 0 + m 1 + m 2) * g₁ = _
  ring

lemma pos_one_div (g₀ g₁ : ℝ) :
    pos m g₀ g₁ 1 = (m 0 * g₀ - m 2 * g₁) / (m 0 + m 1 + m 2) := by
  show m 0 / (m 0 + m 1 + m 2) * g₀ + -m 2 / (m 0 + m 1 + m 2) * g₁ = _
  ring

lemma pos_two_div (g₀ g₁ : ℝ) :
    pos m g₀ g₁ 2 = (m 0 * g₀ + (m 0 + m 1) * g₁) / (m 0 + m 1 + m 2) := by
  show m 0 / (m 0 + m 1 + m 2) * g₀ + (m 0 + m 1) / (m 0 + m 1 + m 2) * g₁ = _
  ring

lemma pos_diff (hM : m 0 + m 1 + m 2 ≠ 0) (g₀ g₁ : ℝ) :
    pos m g₀ g₁ 1 - pos m g₀ g₁ 0 = g₀ ∧ pos m g₀ g₁ 2 - pos m g₀ g₁ 1 = g₁ := by
  rw [pos_zero_div, pos_one_div, pos_two_div]
  constructor
  · rw [← sub_div, div_eq_iff hM]
    ring
  · rw [← sub_div, div_eq_iff hM]
    ring

/-- A configuration with centre of mass zero is `pos` of its gaps. -/
lemma pos_eq (hM : m 0 + m 1 + m 2 ≠ 0) (x : Fin 3 → ℝ)
    (hcm : m 0 * x 0 + m 1 * x 1 + m 2 * x 2 = 0) (i : Fin 3) :
    pos m (x 1 - x 0) (x 2 - x 1) i = x i := by
  fin_cases i
  · show pos m (x 1 - x 0) (x 2 - x 1) 0 = x 0
    rw [pos_zero_div, div_eq_iff hM]
    linear_combination (-1 : ℝ) * hcm
  · show pos m (x 1 - x 0) (x 2 - x 1) 1 = x 1
    rw [pos_one_div, div_eq_iff hM]
    linear_combination (-1 : ℝ) * hcm
  · show pos m (x 1 - x 0) (x 2 - x 1) 2 = x 2
    rw [pos_two_div, div_eq_iff hM]
    linear_combination (-1 : ℝ) * hcm

lemma pos_strictMono (hM : m 0 + m 1 + m 2 ≠ 0) {g₀ g₁ : ℝ} (h₀ : 0 < g₀) (h₁ : 0 < g₁) :
    StrictMono (pos m g₀ g₁) := by
  obtain ⟨d0, d1⟩ := pos_diff hM g₀ g₁
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · show pos m g₀ g₁ 0 < pos m g₀ g₁ 1
    linarith
  · show pos m g₀ g₁ 1 < pos m g₀ g₁ 2
    linarith

lemma tendsto_pos {α : Type*} {l : Filter α} {f₀ f₁ : α → ℝ} {a b : ℝ}
    (h₀ : Tendsto f₀ l (𝓝 a)) (h₁ : Tendsto f₁ l (𝓝 b)) (i : Fin 3) :
    Tendsto (fun s => pos m (f₀ s) (f₁ s) i) l (𝓝 (pos m a b i)) :=
  (h₀.const_mul _).add (h₁.const_mul _)

lemma hasDerivAt_pos {f₀ f₁ : ℝ → ℝ} {a b t : ℝ} (h₀ : HasDerivAt f₀ a t)
    (h₁ : HasDerivAt f₁ b t) (i : Fin 3) :
    HasDerivAt (fun s => pos m (f₀ s) (f₁ s) i) (pos m a b i) t :=
  (h₀.const_mul _).add (h₁.const_mul _)

lemma pairLap_three (G : ℝ) (m x z : Fin 3 → ℝ) :
    pairLap G m x z 0 = G * (m 1 * (z 0 - z 1) / |x 0 - x 1| ^ 3
      + m 2 * (z 0 - z 2) / |x 0 - x 2| ^ 3) ∧
    pairLap G m x z 1 = G * (m 0 * (z 1 - z 0) / |x 1 - x 0| ^ 3
      + m 2 * (z 1 - z 2) / |x 1 - x 2| ^ 3) ∧
    pairLap G m x z 2 = G * (m 0 * (z 2 - z 0) / |x 2 - x 0| ^ 3
      + m 1 * (z 2 - z 1) / |x 2 - x 1| ^ 3) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [pairLap, Fin.sum_univ_three]

/-- Newton's accelerations on the line are `pos` of the two gap forces. -/
lemma neg_pairLap_pos (hM : m 0 + m 1 + m 2 ≠ 0) {g₀ g₁ : ℝ} (h₀ : 0 < g₀) (h₁ : 0 < g₁)
    (i : Fin 3) :
    -pairLap G m (pos m g₀ g₁) (pos m g₀ g₁) i
      = pos m (gapForce (G * (m 0 + m 1)) (G * m 2) g₀ g₁)
          (gapForce (G * (m 1 + m 2)) (G * m 0) g₁ g₀) i := by
  obtain ⟨d0, d1⟩ := pos_diff hM g₀ g₁
  obtain ⟨p0, p1, p2⟩ := pairLap_three G m (pos m g₀ g₁) (pos m g₀ g₁)
  have hs : 0 < g₀ + g₁ := add_pos h₀ h₁
  have e01 : pos m g₀ g₁ 0 - pos m g₀ g₁ 1 = -g₀ := by linarith
  have e02 : pos m g₀ g₁ 0 - pos m g₀ g₁ 2 = -(g₀ + g₁) := by linarith
  have e10 : pos m g₀ g₁ 1 - pos m g₀ g₁ 0 = g₀ := d0
  have e12 : pos m g₀ g₁ 1 - pos m g₀ g₁ 2 = -g₁ := by linarith
  have e20 : pos m g₀ g₁ 2 - pos m g₀ g₁ 0 = g₀ + g₁ := by linarith
  have e21 : pos m g₀ g₁ 2 - pos m g₀ g₁ 1 = g₁ := d1
  have hg0 := h₀.ne'
  have hg1 := h₁.ne'
  have hsn := hs.ne'
  fin_cases i
  · show -pairLap G m (pos m g₀ g₁) (pos m g₀ g₁) 0 = pos m _ _ 0
    rw [p0, e01, e02, abs_neg, abs_neg, abs_of_pos h₀, abs_of_pos hs, pos_zero_div,
      eq_div_iff hM]
    unfold gapForce
    field_simp
    ring
  · show -pairLap G m (pos m g₀ g₁) (pos m g₀ g₁) 1 = pos m _ _ 1
    rw [p1, e10, e12, abs_neg, abs_of_pos h₀, abs_of_pos h₁, pos_one_div, eq_div_iff hM]
    unfold gapForce
    field_simp
    ring
  · show -pairLap G m (pos m g₀ g₁) (pos m g₀ g₁) 2 = pos m _ _ 2
    rw [p2, e20, e21, abs_of_pos hs, abs_of_pos h₁, pos_two_div, eq_div_iff hM]
    unfold gapForce
    field_simp
    ring

/-- The positions in the plane at time `t < 0`, from the gaps at time `-t`. -/
noncomputable def qOf (m : Fin 3 → ℝ) (e : Pt) (g₀ g₁ : ℝ → ℝ) (t : ℝ) (i : Fin 3) : Pt :=
  pos m (g₀ (-t)) (g₁ (-t)) i • e

/-- The velocities in the plane at time `t < 0`, from the gap velocities at time `-t`. -/
noncomputable def pOf (m : Fin 3 → ℝ) (e : Pt) (v₀ v₁ : ℝ → ℝ) (t : ℝ) (i : Fin 3) : Pt :=
  -(pos m (v₀ (-t)) (v₁ (-t)) i • e)

/-- **From the gaps to the bodies.** -/
theorem bodies_of_gaps (hM : m 0 + m 1 + m 2 ≠ 0) {e : Pt} (he : ‖e‖ = 1)
    {g₀ g₁ v₀ v₁ : ℝ → ℝ}
    (hsol : ∀ T, 0 < T →
      GapSolution (G * (m 0 + m 1)) (G * m 2) (G * (m 1 + m 2)) (G * m 0) g₀ g₁ v₀ v₁ T)
    (hpos : ∀ t, 0 < t → 0 < g₀ t ∧ 0 < g₁ t) :
    (∀ t, t < 0 → HasDerivAt (qOf m e g₀ g₁) (pOf m e v₀ v₁ t) t ∧
      HasDerivAt (pOf m e v₀ v₁) (accel G m (qOf m e g₀ g₁ t)) t) ∧
    (∀ t, t < 0 → ∀ i j, i ≠ j → qOf m e g₀ g₁ t i ≠ qOf m e g₀ g₁ t j) := by
  have he0 : e ≠ 0 := by
    intro h
    rw [h, norm_zero] at he
    exact zero_ne_one he
  refine ⟨fun t ht => ?_, fun t ht i j hij h => ?_⟩
  · have hs : 0 < -t := by linarith
    have S := hsol (-t) hs
    have hmem : -t ∈ Ioc 0 (-t) := ⟨hs, le_rfl⟩
    obtain ⟨hp0, hp1⟩ := hpos (-t) hs
    have hneg : HasDerivAt (fun τ : ℝ => -τ) (-1) t := (hasDerivAt_id t).neg
    constructor
    · refine hasDerivAt_pi.mpr fun i => ?_
      have h1 : HasDerivAt (fun τ => pos m (g₀ (-τ)) (g₁ (-τ)) i)
          (pos m (v₀ (-t)) (v₁ (-t)) i * -1) t :=
        (hasDerivAt_pos (S.d₀ (-t) hmem) (S.d₁ (-t) hmem) i).comp t hneg
      have h2 := h1.smul_const e
      have e1 : (pos m (v₀ (-t)) (v₁ (-t)) i * -1) • e = pOf m e v₀ v₁ t i := by
        rw [mul_neg_one, neg_smul]
        rfl
      rw [e1] at h2
      exact h2
    · refine hasDerivAt_pi.mpr fun i => ?_
      have h3 : HasDerivAt (fun τ => pos m (v₀ (-τ)) (v₁ (-τ)) i)
          (pos m (gapForce (G * (m 0 + m 1)) (G * m 2) (g₀ (-t)) (g₁ (-t)))
            (gapForce (G * (m 1 + m 2)) (G * m 0) (g₁ (-t)) (g₀ (-t))) i * -1) t :=
        (hasDerivAt_pos (S.dd₀ (-t) hmem) (S.dd₁ (-t) hmem) i).comp t hneg
      have h4 := (h3.smul_const e).neg
      have e2 : -((pos m (gapForce (G * (m 0 + m 1)) (G * m 2) (g₀ (-t)) (g₁ (-t)))
            (gapForce (G * (m 1 + m 2)) (G * m 0) (g₁ (-t)) (g₀ (-t))) i * -1) • e)
          = accel G m (qOf m e g₀ g₁ t) i := by
        rw [mul_neg_one, neg_smul, neg_neg, ← neg_pairLap_pos hM hp0 hp1 i]
        exact (accel_line G m (pos m (g₀ (-t)) (g₁ (-t))) he i).symm
      rw [e2] at h4
      exact h4
  · have hs : 0 < -t := by linarith
    obtain ⟨hp0, hp1⟩ := hpos (-t) hs
    exact hij ((pos_strictMono hM hp0 hp1).injective (smul_left_injective ℝ he0 h))

/-- **The collision orbit of a collinear beam.** -/
theorem exists_collision_orbit_bodies (hm : ∀ i, 0 < m i) {e₀ e₁ k : ℝ}
    (E : EulerRay (G * (m 0 + m 1)) (G * m 2) (G * (m 1 + m 2)) (G * m 0) e₀ e₁ k)
    {e : Pt} (he : ‖e‖ = 1) {c : Fin 3 → ℝ} (h01 : c 1 < c 0) (h12 : c 2 < c 1)
    (hcm : ∑ i, m i * c i = 0) :
    ∃ (B : ℝ) (g₀ g₁ v₀ v₁ : ℝ → ℝ),
      (∀ T, 0 < T →
        GapSolution (G * (m 0 + m 1)) (G * m 2) (G * (m 1 + m 2)) (G * m 0) g₀ g₁ v₀ v₁ T) ∧
      (∀ t, 0 < t → (e₀ * scaleR k t ≤ g₀ t ∧ g₀ t ≤ e₀ * (scaleR k t + B * t)) ∧
        (e₁ * scaleR k t ≤ g₁ t ∧ g₁ t ≤ e₁ * (scaleR k t + B * t))) ∧
      (Tendsto v₀ atTop (𝓝 (c 0 - c 1)) ∧ Tendsto v₁ atTop (𝓝 (c 1 - c 2))) ∧
      (∀ t, t < 0 → HasDerivAt (qOf m e g₀ g₁) (pOf m e v₀ v₁ t) t ∧
        HasDerivAt (pOf m e v₀ v₁) (accel G m (qOf m e g₀ g₁ t)) t) ∧
      (∀ t, t < 0 → ∀ i j, i ≠ j → qOf m e g₀ g₁ t i ≠ qOf m e g₀ g₁ t j) ∧
      (∀ i, Tendsto (fun t => pOf m e v₀ v₁ t i) atBot (𝓝 (c i • e))) ∧
      (∀ i, Tendsto (fun t => qOf m e g₀ g₁ t i) (𝓝[<] 0) (𝓝 0)) := by
  have hM : m 0 + m 1 + m 2 ≠ 0 := by
    have h0 := hm 0
    have h1 := hm 1
    have h2 := hm 2
    linarith
  have hw₀ : 0 < c 0 - c 1 := by linarith
  have hw₁ : 0 < c 1 - c 2 := by linarith
  obtain ⟨B, hBd⟩ : ∃ B : ℝ, B = max ((c 0 - c 1) / e₀) ((c 1 - c 2) / e₁) := ⟨_, rfl⟩
  have hB₀ : c 0 - c 1 ≤ e₀ * B := by
    have h := mul_le_mul_of_nonneg_left (le_max_left ((c 0 - c 1) / e₀) ((c 1 - c 2) / e₁))
      E.he₀.le
    rw [mul_div_cancel₀ _ E.he₀.ne'] at h
    rw [hBd]
    exact h
  have hB₁ : c 1 - c 2 ≤ e₁ * B := by
    have h := mul_le_mul_of_nonneg_left (le_max_right ((c 0 - c 1) / e₀) ((c 1 - c 2) / e₁))
      E.he₁.le
    rw [mul_div_cancel₀ _ E.he₁.ne'] at h
    rw [hBd]
    exact h
  obtain ⟨g₀, g₁, v₀, v₁, hsol, hbd, hv₀, hv₁⟩ :=
    GapCollisionOrbit.exists_gapSolution E hw₀.le hB₀ hw₁.le hB₁
  have hpos : ∀ t, 0 < t → 0 < g₀ t ∧ 0 < g₁ t := by
    intro t ht
    have hR := scaleR_pos E.hk ht
    obtain ⟨⟨h1, -⟩, ⟨h2, -⟩⟩ := hbd t ht
    exact ⟨lt_of_lt_of_le (mul_pos E.he₀ hR) h1, lt_of_lt_of_le (mul_pos E.he₁ hR) h2⟩
  obtain ⟨hder, hfree⟩ := bodies_of_gaps (G := G) hM he hsol hpos
  refine ⟨B, g₀, g₁, v₀, v₁, hsol, hbd, ⟨hv₀, hv₁⟩, hder, hfree, fun i => ?_, fun i => ?_⟩
  · -- the incoming velocities
    have hcm' : m 0 * -c 0 + m 1 * -c 1 + m 2 * -c 2 = 0 := by
      rw [Fin.sum_univ_three] at hcm
      linarith
    have hlim : pos m (c 0 - c 1) (c 1 - c 2) i = -c i := by
      have e1 : c 0 - c 1 = -c 1 - -c 0 := by ring
      have e2 : c 1 - c 2 = -c 2 - -c 1 := by ring
      rw [e1, e2]
      exact pos_eq hM (fun j => -c j) hcm' i
    have h1 := tendsto_pos (m := m) (hv₀.comp tendsto_neg_atBot_atTop)
      (hv₁.comp tendsto_neg_atBot_atTop) i
    have h2 := (h1.smul_const e).neg
    rw [hlim, neg_smul, neg_neg] at h2
    exact h2
  · -- the collision
    have hz : ∀ {g : ℝ → ℝ} {ε : ℝ}, (∀ t, 0 < t → ε * scaleR k t ≤ g t ∧
        g t ≤ ε * (scaleR k t + B * t)) → Tendsto g (𝓝[>] 0) (𝓝 0) := by
      intro g ε h
      have hR0 : Tendsto (scaleR k) (𝓝[>] 0) (𝓝 0) := tendsto_scaleR_zero
      have hid : Tendsto (fun t : ℝ => B * t) (𝓝[>] 0) (𝓝 0) := by
        have h := (tendsto_nhdsWithin_of_tendsto_nhds
          (continuous_id.tendsto (0 : ℝ)) : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)).const_mul B
        rwa [mul_zero] at h
      have hlo : Tendsto (fun t => ε * scaleR k t) (𝓝[>] 0) (𝓝 0) := by
        have h := hR0.const_mul ε
        rwa [mul_zero] at h
      have hup : Tendsto (fun t => ε * (scaleR k t + B * t)) (𝓝[>] 0) (𝓝 0) := by
        have h := (hR0.add hid).const_mul ε
        rwa [add_zero, mul_zero] at h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact (h t ht).1
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact (h t ht).2
    have hneg : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝[>] 0) := by
      have h := tendsto_neg_nhdsLT (a := (0 : ℝ))
      rwa [neg_zero] at h
    have h0 : Tendsto g₀ (𝓝[>] 0) (𝓝 0) := hz fun t ht => (hbd t ht).1
    have h1 : Tendsto g₁ (𝓝[>] 0) (𝓝 0) := hz fun t ht => (hbd t ht).2
    have h2 := (tendsto_pos (m := m) (h0.comp hneg) (h1.comp hneg) i).smul_const e
    have e3 : pos m 0 0 i • e = 0 := by
      unfold pos
      rw [mul_zero, mul_zero, add_zero, zero_smul]
    rw [e3] at h2
    exact h2

/-- The Euler ray of three equal masses. -/
lemma equalMass_eulerRay {μ : ℝ} (hG : 0 < G) (hμ : 0 < μ) :
    EulerRay (G * (μ + μ)) (G * μ) (G * (μ + μ)) (G * μ) (1 / 2) (1 / 2) (10 * (G * μ)) := by
  have h := mul_pos hG hμ
  refine ⟨by norm_num, by norm_num, by positivity, by positivity, by positivity, h.le, h.le,
    ?_, ?_⟩ <;>
  · unfold gapForce
    norm_num
    ring

/-- **The collision orbit of a collinear beam of three equal masses.** -/
theorem exists_collision_orbit_equal_masses {μ : ℝ} (hG : 0 < G) (hμ : 0 < μ) {e : Pt}
    (he : ‖e‖ = 1) {c : Fin 3 → ℝ} (h01 : c 1 < c 0) (h12 : c 2 < c 1) (hcm : ∑ i, c i = 0) :
    ∃ q p : ℝ → Fin 3 → Pt,
      (∀ t, t < 0 → HasDerivAt q (p t) t ∧ HasDerivAt p (accel G (fun _ => μ) (q t)) t) ∧
      (∀ t, t < 0 → ∀ i j, i ≠ j → q t i ≠ q t j) ∧
      (∀ i, Tendsto (fun t => p t i) atBot (𝓝 (c i • e))) ∧
      (∀ i, Tendsto (fun t => q t i) (𝓝[<] 0) (𝓝 0)) := by
  have hcm' : ∑ i, (fun _ : Fin 3 => μ) i * c i = 0 := by
    rw [← Finset.mul_sum, hcm, mul_zero]
  obtain ⟨B, g₀, g₁, v₀, v₁, -, -, -, hder, hfree, hp, hq⟩ :=
    exists_collision_orbit_bodies (G := G) (m := fun _ => μ) (fun _ => hμ)
      (equalMass_eulerRay hG hμ) he h01 h12 hcm'
  exact ⟨_, _, hder, hfree, hp, hq⟩

end CollinearScattering.CollisionOrbitBodies
