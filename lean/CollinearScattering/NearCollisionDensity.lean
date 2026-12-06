/-
Density of the scattering image from rotated ejection leaves.

This file proves the last, purely logical, step of the near-collision argument, with the
definitions of `Statement.lean`. Its two inputs are hypotheses of the theorems of this file:

* `hshadow` (dynamics): there is a set `leaf` of outgoing velocity triples and an interval
  `[α, β]` of angles of length at least a full turn such that the leaf rotated by every angle of
  the interval lies in the closure of the set of outcomes of the beam `a`;
* `hcover` (ejection coverage): every non-collinear triple of the energy sphere, or its mirror
  image in a line fixed by the beam, is a rotation of a point of the leaf.

Conclusion (`energySphere_subset_closure_of_rotated_leaf`): every point of the energy sphere
is a limit of outcomes of the beam.

Also proved here, without hypotheses: the scattering relation is invariant under linear
isometries of the plane (`Scatters.map`), the closure of the image of a beam is invariant under
an isometry fixing the beam, and the non-collinear triples are dense in the energy sphere.
-/
import CollinearScattering.FarOutcomes

open Filter Topology Set

namespace CollinearScattering

/-! ### Rotations -/

theorem perp_neg (z : Pt) : perp (-z) = -perp z := by
  ext i; fin_cases i <;> simp [perp]

theorem rot_rot (θ φ : ℝ) (z : Pt) : rot θ (rot φ z) = rot (θ + φ) z := by
  unfold rot
  rw [perp_add, perp_smul, perp_smul, perp_perp, Real.cos_add, Real.sin_add]
  module

theorem rot_zero (z : Pt) : rot 0 z = z := by
  simp [rot]

theorem rot_int_mul_two_pi (k : ℤ) (z : Pt) : rot (k * (2 * Real.pi)) z = z := by
  have hc : Real.cos (k * (2 * Real.pi)) = 1 := Real.cos_int_mul_two_pi k
  have hs : Real.sin (k * (2 * Real.pi)) = 0 := by
    have h := Real.sin_add_int_mul_two_pi 0 k
    rw [zero_add, Real.sin_zero] at h
    exact h
  simp [rot, hc, hs]

theorem continuous_rot (z : Pt) : Continuous fun ψ : ℝ => rot ψ z := by
  unfold rot
  exact (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)

theorem continuous_rot_family (e : Fin 3 → Pt) :
    Continuous fun ψ : ℝ => (fun i => rot ψ (e i) : Fin 3 → Pt) :=
  continuous_pi fun i => continuous_rot (e i)

/-- An interval of length at least a full turn contains a representative of every angle. -/
theorem exists_angle_in_Icc {α β : ℝ} (h : α + 2 * Real.pi ≤ β) (θ : ℝ) :
    ∃ ψ ∈ Icc α β, ∃ k : ℤ, ψ = θ + k * (2 * Real.pi) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  refine ⟨θ + ⌈(α - θ) / (2 * Real.pi)⌉ * (2 * Real.pi), ⟨?_, ?_⟩, _, rfl⟩
  · have h1 := Int.le_ceil ((α - θ) / (2 * Real.pi))
    have h2 := (div_le_iff₀ hpi).mp h1
    linarith
  · have h1 := Int.ceil_lt_add_one ((α - θ) / (2 * Real.pi))
    have h2 : (⌈(α - θ) / (2 * Real.pi)⌉ : ℝ) * (2 * Real.pi) < α - θ + 2 * Real.pi := by
      have := mul_lt_mul_of_pos_right h1 hpi
      rwa [add_mul, div_mul_cancel₀ _ hpi.ne', one_mul] at this
    linarith

/-! ### Isometries and the scattering relation -/

variable {n : ℕ} {G : ℝ} {m : Fin n → ℝ}

/-- The scattering relation is invariant under linear isometries of the plane. -/
theorem Scatters.map {a b : Fin n → Pt} (h : Scatters G m a b) (L : Pt →L[ℝ] Pt)
    (hL : ∀ x, ‖L x‖ = ‖x‖) :
    Scatters G m (fun i => L (a i)) (fun i => L (b i)) := by
  have h1 := h.reverse (ContinuousLinearMap.id ℝ Pt) (fun x => rfl)
  have h2 := h1.reverse L hL
  simpa using h2

/-- If a linear isometry fixes the beam, it maps the closure of the image of the beam into
itself. -/
theorem closure_image_map {a : Fin n → Pt} (L : Pt →L[ℝ] Pt) (hL : ∀ x, ‖L x‖ = ‖x‖)
    (ha : ∀ i, L (a i) = a i) {b : Fin n → Pt} (hb : b ∈ closure {b | Scatters G m a b}) :
    (fun i => L (b i)) ∈ closure {b | Scatters G m a b} := by
  have hcont : Continuous fun c : Fin n → Pt => (fun i => L (c i) : Fin n → Pt) :=
    continuous_pi fun i => L.continuous.comp (continuous_apply i)
  refine map_mem_closure hcont hb fun c hc => ?_
  have h := Scatters.map (G := G) (m := m) hc L hL
  have ha' : (fun i => L (a i)) = a := funext ha
  rwa [ha'] at h

/-! ### The reduction -/

/-- Three points of the plane that do not lie on a line: the oriented area of the triangle
is not zero. -/
def NonCollinear (b : Fin 3 → Pt) : Prop :=
  (inner ℝ (perp (b 1 - b 0)) (b 2 - b 0) : ℝ) ≠ 0

/-- If the leaf, rotated by every angle of an interval of length at least a full turn, lies in
the closure of the image, then every rotation of every point of the leaf lies in that closure. -/
theorem mem_closure_of_rot_mem_leaf {G : ℝ} {m : Fin 3 → ℝ} {a : Fin 3 → Pt}
    {leaf : Set (Fin 3 → Pt)} {α β : ℝ} (hαβ : α + 2 * Real.pi ≤ β)
    (hshadow : ∀ ψ ∈ Icc α β, ∀ e ∈ leaf,
      (fun i => rot ψ (e i)) ∈ closure {b | Scatters G m a b})
    {b : Fin 3 → Pt} {ψ₀ : ℝ} (hb : (fun i => rot ψ₀ (b i)) ∈ leaf) :
    b ∈ closure {b | Scatters G m a b} := by
  obtain ⟨ψ, hψ, k, hk⟩ := exists_angle_in_Icc hαβ (-ψ₀)
  have h := hshadow ψ hψ _ hb
  have hfun : (fun i => rot ψ (rot ψ₀ (b i))) = b := by
    funext i
    rw [rot_rot, hk]
    have : -ψ₀ + (k : ℝ) * (2 * Real.pi) + ψ₀ = (k : ℝ) * (2 * Real.pi) := by ring
    rw [this, rot_int_mul_two_pi]
  rwa [hfun] at h

/-- The hypothesis on an interval of angles follows from the same hypothesis on a dense subset
of the interval. -/
theorem shadow_of_dense {G : ℝ} {m : Fin 3 → ℝ} {a : Fin 3 → Pt} {leaf : Set (Fin 3 → Pt)}
    {A : Set ℝ} (hA : ∀ ψ ∈ A, ∀ e ∈ leaf,
      (fun i => rot ψ (e i)) ∈ closure {b | Scatters G m a b}) :
    ∀ ψ ∈ closure A, ∀ e ∈ leaf, (fun i => rot ψ (e i)) ∈ closure {b | Scatters G m a b} := by
  intro ψ hψ e he
  have h := map_mem_closure (continuous_rot_family e) hψ
    (t := closure {b | Scatters G m a b}) (fun φ hφ => hA φ hφ e he)
  rwa [closure_closure] at h

/-- **Density of the image from rotated leaves, non-collinear outcomes.** Let `σ` be a linear
isometry of the plane that fixes the incoming velocities and is an involution (for a collinear
beam: the reflection in the line of the beam). Assume the two hypotheses described at the top of
this file. Then every non-collinear point of the energy sphere is a limit of outcomes. -/
theorem nonCollinear_subset_closure_of_rotated_leaf {G : ℝ} {m : Fin 3 → ℝ} {a : Fin 3 → Pt}
    (σ : Pt →L[ℝ] Pt) (hσ : ∀ x, ‖σ x‖ = ‖x‖) (hσσ : ∀ x, σ (σ x) = x)
    (hσa : ∀ i, σ (a i) = a i)
    {leaf : Set (Fin 3 → Pt)} {α β : ℝ} (hαβ : α + 2 * Real.pi ≤ β)
    (hshadow : ∀ ψ ∈ Icc α β, ∀ e ∈ leaf,
      (fun i => rot ψ (e i)) ∈ closure {b | Scatters G m a b})
    (hcover : ∀ b ∈ EnergySphere m a, NonCollinear b →
      (∃ ψ, (fun i => rot ψ (b i)) ∈ leaf) ∨ (∃ ψ, (fun i => rot ψ (σ (b i))) ∈ leaf))
    {b : Fin 3 → Pt} (hb : b ∈ EnergySphere m a) (hnc : NonCollinear b) :
    b ∈ closure {b | Scatters G m a b} := by
  rcases hcover b hb hnc with ⟨ψ, hψ⟩ | ⟨ψ, hψ⟩
  · exact mem_closure_of_rot_mem_leaf hαβ hshadow hψ
  · have h1 : (fun i => σ (b i)) ∈ closure {b | Scatters G m a b} :=
      mem_closure_of_rot_mem_leaf hαβ hshadow (b := fun i => σ (b i)) hψ
    have h2 := closure_image_map (G := G) (m := m) σ hσ hσa h1
    have h3 : (fun i => σ (σ (b i))) = b := funext fun i => hσσ (b i)
    rwa [h3] at h2

/-! ### Non-collinear triples are dense in the energy sphere -/

theorem wedge_cyc (x y z : Pt) :
    (inner ℝ (perp (y - x)) (z - x) : ℝ) = inner ℝ (perp (z - y)) (x - y) := by
  simp [perp, PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem wedge_swap (x y z : Pt) :
    (inner ℝ (perp (y - x)) (z - x) : ℝ) = -inner ℝ (perp (z - x)) (y - x) := by
  simp [perp, PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem lagrange_identity (d x : Pt) :
    (inner ℝ d x : ℝ) ^ 2 + (inner ℝ (perp d) x : ℝ) ^ 2 = (inner ℝ d d : ℝ) * inner ℝ x x := by
  have hd : (inner ℝ d d : ℝ) = d 0 * d 0 + d 1 * d 1 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  have hx : (inner ℝ x x : ℝ) = x 0 * x 0 + x 1 * x 1 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  rw [hd, hx]
  simp [perp, PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem pairTurn_apply_fst (m : Fin 3 → ℝ) (i j : Fin 3) (θ : ℝ) (b : Fin 3 → Pt) :
    pairTurn m i j θ b i = (m i + m j)⁻¹ • (m i • b i + m j • b j)
      - (m j / (m i + m j)) • rot θ (b j - b i) := by
  simp [pairTurn]

theorem pairTurn_apply_snd (m : Fin 3 → ℝ) {i j : Fin 3} (hij : i ≠ j) (θ : ℝ)
    (b : Fin 3 → Pt) :
    pairTurn m i j θ b j = (m i + m j)⁻¹ • (m i • b i + m j • b j)
      + (m i / (m i + m j)) • rot θ (b j - b i) := by
  simp [pairTurn, hij.symm]

theorem pairTurn_apply_other (m : Fin 3 → ℝ) {i j k : Fin 3} (hki : k ≠ i) (hkj : k ≠ j)
    (θ : ℝ) (b : Fin 3 → Pt) : pairTurn m i j θ b k = b k := by
  simp [pairTurn, hki, hkj]

theorem pair_energy (mi mj : ℝ) (hM : mi + mj ≠ 0) (C w : Pt) :
    mi * ‖C - (mj / (mi + mj)) • w‖ ^ 2 + mj * ‖C + (mi / (mi + mj)) • w‖ ^ 2
      = (mi + mj) * ‖C‖ ^ 2 + (mi * mj / (mi + mj)) * ‖w‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, norm_smul, inner_smul_right,
    inner_smul_right]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

/-- A collinear point of the energy sphere is a limit of non-collinear points of the sphere:
turn the relative velocity of a pair whose centre of mass is not the third point. The
hypothesis `hW` expresses non-collinearity through the ordering `i, j, k`. -/
theorem mem_closure_nonCollinear_aux {m : Fin 3 → ℝ} {a b : Fin 3 → Pt} (hm : ∀ l, 0 < m l)
    (hb : b ∈ EnergySphere m a) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hk : b k ≠ 0)
    (hW : ∀ c : Fin 3 → Pt, NonCollinear c ↔ (inner ℝ (perp (c j - c i)) (c k - c i) : ℝ) ≠ 0)
    (hcol : ¬ NonCollinear b) :
    b ∈ closure (EnergySphere m a ∩ {c | NonCollinear c}) := by
  obtain ⟨hmom, hen, hdis⟩ := hb
  have hMpos : 0 < m i + m j := add_pos (hm i) (hm j)
  have hM : m i + m j ≠ 0 := hMpos.ne'
  set C : Pt := (m i + m j)⁻¹ • (m i • b i + m j • b j) with hC
  set d : Pt := b j - b i with hd
  have hd0 : d ≠ 0 := sub_ne_zero.mpr (hdis i j hij).symm
  -- the path
  set f : ℝ → Fin 3 → Pt := fun θ => pairTurn m i j θ b with hf
  have hfi : ∀ θ, f θ i = C - (m j / (m i + m j)) • rot θ d := fun θ =>
    pairTurn_apply_fst m i j θ b
  have hfj : ∀ θ, f θ j = C + (m i / (m i + m j)) • rot θ d := fun θ =>
    pairTurn_apply_snd m hij θ b
  have hfk : ∀ θ, f θ k = b k := fun θ => pairTurn_apply_other m hik.symm hjk.symm θ b
  have hbi : b i = C - (m j / (m i + m j)) • d := by
    rw [hC, hd]; match_scalars <;> field_simp <;> ring
  have hbj : b j = C + (m i / (m i + m j)) • d := by
    rw [hC, hd]; match_scalars <;> field_simp <;> ring
  have hf0 : f 0 = b := by
    funext l
    by_cases hli : l = i
    · rw [hli, hfi, rot_zero, ← hbi]
    · by_cases hlj : l = j
      · rw [hlj, hfj, rot_zero, ← hbj]
      · exact pairTurn_apply_other m hli hlj 0 b
  have hcont : Continuous f := continuous_pairTurn_angle m i j b
  -- momentum
  have hmomf : ∀ θ, ∑ l, m l • f θ l = 0 := by
    intro θ
    rw [sum_three hij hjk hik, hfi, hfj, hfk, ← hmom, sum_three hij hjk hik (fun l => m l • b l)]
    congr 1
    rw [hC]; match_scalars <;> field_simp <;> ring
  -- energy
  have henf : ∀ θ, ∑ l, m l * ‖f θ l‖ ^ 2 = ∑ l, m l * ‖a l‖ ^ 2 := by
    intro θ
    rw [← hen, sum_three hij hjk hik, sum_three hij hjk hik (fun l => m l * ‖b l‖ ^ 2), hfi, hfj,
      hfk, pair_energy _ _ hM, norm_rot]
    rw [hbi, hbj, pair_energy _ _ hM]
  -- distinctness near 0
  have hdist : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ p q : Fin 3, p ≠ q → f θ p ≠ f θ q := by
    rw [Filter.eventually_all]; intro p
    rw [Filter.eventually_all]; intro q
    by_cases hpq : p = q
    · exact Filter.Eventually.of_forall fun θ h => absurd hpq h
    · have hc : ContinuousAt (fun θ => f θ p - f θ q) 0 :=
        (((continuous_apply p).comp hcont).sub ((continuous_apply q).comp hcont)).continuousAt
      have h0 : f 0 p - f 0 q ≠ 0 := by
        rw [hf0]; exact sub_ne_zero.mpr (hdis p q hpq)
      filter_upwards [hc.eventually_ne h0] with θ hθ _ heq
      exact hθ (sub_eq_zero.mpr heq)
  -- the third point is not the centre of mass of the pair
  set x : Pt := b k - C with hx
  have hCk : C = -(m k / (m i + m j)) • b k := by
    have h1 : m i • b i + m j • b j = -(m k • b k) := by
      have := hmom
      rw [sum_three hij hjk hik] at this
      exact eq_neg_of_add_eq_zero_left this
    rw [hC, h1]; match_scalars; field_simp
  have hx0 : x ≠ 0 := by
    have h1 : x = (1 + m k / (m i + m j)) • b k := by
      rw [hx, hCk]; module
    rw [h1]
    have : 0 < 1 + m k / (m i + m j) := by have := div_pos (hm k) hMpos; linarith
    exact smul_ne_zero this.ne' hk
  -- collinearity of b in terms of x
  have hperp : (inner ℝ (perp d) x : ℝ) = 0 := by
    have h1 : (inner ℝ (perp (b j - b i)) (b k - b i) : ℝ) = 0 := by
      by_contra h; exact hcol ((hW b).mpr h)
    have h2 : b k - b i = x + (m j / (m i + m j)) • d := by
      rw [hx]; nth_rewrite 1 [hbi]; module
    rw [← hd, h2, inner_add_right, inner_smul_right, inner_perp_self, mul_zero, add_zero] at h1
    exact h1
  have hdx : (inner ℝ d x : ℝ) ≠ 0 := by
    intro h
    have h1 := lagrange_identity d x
    rw [h, hperp] at h1
    have h2 : (inner ℝ d d : ℝ) ≠ 0 := fun h => hd0 (inner_self_eq_zero.mp h)
    have h3 : (inner ℝ x x : ℝ) = 0 := by
      have : (inner ℝ d d : ℝ) * inner ℝ x x = 0 := by rw [← h1]; ring
      exact (mul_eq_zero.mp this).resolve_left h2
    exact hx0 (inner_self_eq_zero.mp h3)
  -- the area of the turned triple
  have harea : ∀ θ, (inner ℝ (perp (f θ j - f θ i)) (f θ k - f θ i) : ℝ)
      = -(Real.sin θ * inner ℝ d x) := by
    intro θ
    have h1 : f θ j - f θ i = rot θ d := by
      rw [hfi, hfj]; match_scalars <;> field_simp <;> ring
    have h2 : f θ k - f θ i = x + (m j / (m i + m j)) • rot θ d := by
      rw [hfi, hfk, hx]; module
    have h3 : perp (rot θ d) = Real.cos θ • perp d - Real.sin θ • d := by
      unfold rot
      rw [perp_add, perp_smul, perp_smul, perp_perp]; module
    rw [h1, h2, inner_add_right, inner_smul_right, inner_perp_self, mul_zero, add_zero, h3,
      inner_sub_left, inner_smul_left, inner_smul_left, hperp]
    simp
  -- conclusion
  have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 b) := by
    have := hcont.tendsto 0
    rw [hf0] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  have hIoo : Ioo (0 : ℝ) Real.pi ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT_of_mem ⟨le_refl 0, Real.pi_pos⟩
  filter_upwards [hIoo, nhdsWithin_le_nhds hdist] with θ hθ hθd
  refine ⟨⟨hmomf θ, henf θ, hθd⟩, ?_⟩
  show NonCollinear (f θ)
  rw [hW, harea]
  exact neg_ne_zero.mpr (mul_ne_zero (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne' hdx)

/-- The non-collinear triples are dense in the energy sphere. -/
theorem energySphere_subset_closure_nonCollinear {m : Fin 3 → ℝ} {a : Fin 3 → Pt}
    (hm : ∀ l, 0 < m l) : EnergySphere m a ⊆ closure (EnergySphere m a ∩ {c | NonCollinear c}) := by
  intro b hb
  by_cases hnc : NonCollinear b
  · exact subset_closure ⟨hb, hnc⟩
  · by_cases h0 : b 0 = 0
    · have h1 : b 1 ≠ 0 := fun h => hb.2.2 0 1 (by decide) (h0.trans h.symm)
      refine mem_closure_nonCollinear_aux hm hb (i := 0) (j := 2) (k := 1) (by decide) (by decide)
        (by decide) h1 (fun c => ?_) hnc
      unfold NonCollinear
      rw [wedge_swap (c 0) (c 1) (c 2), neg_ne_zero]
    · refine mem_closure_nonCollinear_aux hm hb (i := 1) (j := 2) (k := 0) (by decide) (by decide)
        (by decide) h0 (fun c => ?_) hnc
      unfold NonCollinear
      rw [wedge_cyc (c 0) (c 1) (c 2)]

/-- **Density of the image from rotated leaves.** Positive masses, a beam `a`, a linear isometric
involution `σ` of the plane fixing the beam, and the two hypotheses described at the top of this
file. Then every point of the energy sphere is a limit of outcomes of the beam: the scattering
image is dense in the energy sphere. -/
theorem energySphere_subset_closure_of_rotated_leaf {G : ℝ} {m : Fin 3 → ℝ} {a : Fin 3 → Pt}
    (hm : ∀ l, 0 < m l)
    (σ : Pt →L[ℝ] Pt) (hσ : ∀ x, ‖σ x‖ = ‖x‖) (hσσ : ∀ x, σ (σ x) = x)
    (hσa : ∀ i, σ (a i) = a i)
    {leaf : Set (Fin 3 → Pt)} {α β : ℝ} (hαβ : α + 2 * Real.pi ≤ β)
    (hshadow : ∀ ψ ∈ Icc α β, ∀ e ∈ leaf,
      (fun i => rot ψ (e i)) ∈ closure {b | Scatters G m a b})
    (hcover : ∀ b ∈ EnergySphere m a, NonCollinear b →
      (∃ ψ, (fun i => rot ψ (b i)) ∈ leaf) ∨ (∃ ψ, (fun i => rot ψ (σ (b i))) ∈ leaf)) :
    EnergySphere m a ⊆ closure {b | Scatters G m a b} := by
  intro b hb
  have h1 := energySphere_subset_closure_nonCollinear hm hb
  have h2 : EnergySphere m a ∩ {c | NonCollinear c} ⊆ closure {b | Scatters G m a b} :=
    fun c hc => nonCollinear_subset_closure_of_rotated_leaf σ hσ hσσ hσa hαβ hshadow hcover
      hc.1 hc.2
  exact closure_minimal h2 isClosed_closure h1

/-- **Collinear beams.** The same statement with `σ` the reflection in the line of the beam.
For a collinear beam `a i = v i • e`, the two hypotheses `hshadow` and `hcover` imply that the
scattering image is dense in the energy sphere. -/
theorem collinear_dense_of_rotated_leaf {G : ℝ} {m : Fin 3 → ℝ} {a : Fin 3 → Pt}
    (hm : ∀ l, 0 < m l) {e : Pt} {v : Fin 3 → ℝ} (ha : ∀ i, a i = v i • e)
    {leaf : Set (Fin 3 → Pt)} {α β : ℝ} (hαβ : α + 2 * Real.pi ≤ β)
    (hshadow : ∀ ψ ∈ Icc α β, ∀ c ∈ leaf,
      (fun i => rot ψ (c i)) ∈ closure {b | Scatters G m a b})
    (hcover : ∀ b ∈ EnergySphere m a, NonCollinear b →
      (∃ ψ, (fun i => rot ψ (b i)) ∈ leaf) ∨
      (∃ ψ, (fun i => rot ψ (Submodule.reflection (ℝ ∙ e) (b i))) ∈ leaf)) :
    EnergySphere m a ⊆ closure {b | Scatters G m a b} := by
  set σ : Pt →L[ℝ] Pt := (Submodule.reflection (ℝ ∙ e)).toLinearIsometry.toContinuousLinearMap with hσdef
  have hσapp : ∀ x, σ x = Submodule.reflection (ℝ ∙ e) x := fun x => rfl
  refine energySphere_subset_closure_of_rotated_leaf hm σ (fun x => ?_) (fun x => ?_)
    (fun i => ?_) hαβ hshadow (fun b hb hnc => ?_)
  · rw [hσapp]; exact LinearIsometryEquiv.norm_map _ x
  · rw [hσapp, hσapp]; exact Submodule.reflection_reflection _ x
  · rw [hσapp, ha i]
    exact Submodule.reflection_mem_subspace_eq_self
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e))
  · exact hcover b hb hnc

end CollinearScattering
