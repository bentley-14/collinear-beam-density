/-
The two-body (Kepler) problem in relative coordinates, `r'' = -μ r / |r|³`.
* `gcut`: the kernel truncated inside the radius `rc`; globally Lipschitz.
* conservation of energy and angular momentum along solutions of the truncated equation, as
  long as `|r| ≥ rc`;
* `exists_kepler`: for every initial state with nonzero angular momentum there is a solution
  for all time, and it never comes closer to the origin than a positive radius.
-/
import CollinearScattering.GlobalODE
import CollinearScattering.TwoPassage

open Filter Topology Set

namespace CollinearScattering

section Cut

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The pair kernel truncated inside radius `rc`. -/
noncomputable def gcut (rc : ℝ) (u : E) : E := ((max ‖u‖ rc) ^ 3)⁻¹ • u

theorem gcut_eq {rc : ℝ} {u : E} (h : rc ≤ ‖u‖) : gcut rc u = pairKernel u := by
  unfold gcut pairKernel; rw [max_eq_left h]

theorem inv_cube_sub_mul_le {a b r : ℝ} (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    |(a ^ 3)⁻¹ - (b ^ 3)⁻¹| * b ≤ 3 * |a - b| / r ^ 3 := by
  have ha0 : 0 < a := lt_of_lt_of_le hr ha
  have hb0 : 0 < b := lt_of_lt_of_le hr hb
  have hx : a⁻¹ ≤ r⁻¹ := inv_anti₀ hr ha
  have hy : b⁻¹ ≤ r⁻¹ := inv_anti₀ hr hb
  have hx0 : 0 < a⁻¹ := by positivity
  have hy0 : 0 < b⁻¹ := by positivity
  have hρ : 0 < r⁻¹ := by positivity
  have e : ((a ^ 3)⁻¹ - (b ^ 3)⁻¹) * b
      = (b - a) * (a⁻¹ * ((a⁻¹) ^ 2 + a⁻¹ * b⁻¹ + (b⁻¹) ^ 2)) := by
    field_simp; ring
  have hbig : a⁻¹ * ((a⁻¹) ^ 2 + a⁻¹ * b⁻¹ + (b⁻¹) ^ 2) ≤ 3 * (r⁻¹) ^ 3 := by
    have h2 : (a⁻¹) ^ 2 ≤ (r⁻¹) ^ 2 := pow_le_pow_left₀ hx0.le hx 2
    have h3 : (b⁻¹) ^ 2 ≤ (r⁻¹) ^ 2 := pow_le_pow_left₀ hy0.le hy 2
    have h1 : a⁻¹ * b⁻¹ ≤ r⁻¹ * r⁻¹ := mul_le_mul hx hy hy0.le hρ.le
    have h4 : (a⁻¹) ^ 2 + a⁻¹ * b⁻¹ + (b⁻¹) ^ 2 ≤ 3 * (r⁻¹) ^ 2 := by nlinarith
    calc a⁻¹ * ((a⁻¹) ^ 2 + a⁻¹ * b⁻¹ + (b⁻¹) ^ 2) ≤ r⁻¹ * (3 * (r⁻¹) ^ 2) :=
          mul_le_mul hx h4 (by positivity) hρ.le
      _ = 3 * (r⁻¹) ^ 3 := by ring
  have hbabs : |(a ^ 3)⁻¹ - (b ^ 3)⁻¹| * b = |((a ^ 3)⁻¹ - (b ^ 3)⁻¹) * b| := by
    rw [abs_mul, abs_of_pos hb0]
  rw [hbabs, e, abs_mul, abs_of_pos (by positivity :
    0 < a⁻¹ * ((a⁻¹) ^ 2 + a⁻¹ * b⁻¹ + (b⁻¹) ^ 2)), abs_sub_comm b a]
  calc |a - b| * (a⁻¹ * ((a⁻¹) ^ 2 + a⁻¹ * b⁻¹ + (b⁻¹) ^ 2))
      ≤ |a - b| * (3 * (r⁻¹) ^ 3) := mul_le_mul_of_nonneg_left hbig (abs_nonneg _)
    _ = 3 * |a - b| / r ^ 3 := by rw [div_eq_mul_inv, inv_pow]; ring

/-- The truncated kernel is globally Lipschitz. -/
theorem gcut_lipschitz {rc : ℝ} (hr : 0 < rc) (u u' : E) :
    ‖gcut rc u - gcut rc u'‖ ≤ 4 / rc ^ 3 * ‖u - u'‖ := by
  obtain ⟨a, ha⟩ : ∃ a, a = max ‖u‖ rc := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = max ‖u'‖ rc := ⟨_, rfl⟩
  have har : rc ≤ a := by rw [ha]; exact le_max_right _ _
  have hbr : rc ≤ b := by rw [hb]; exact le_max_right _ _
  have ha0 : 0 < a := lt_of_lt_of_le hr har
  have hub : ‖u'‖ ≤ b := by rw [hb]; exact le_max_left _ _
  have hab : |a - b| ≤ ‖u - u'‖ := by
    rw [ha, hb]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_norm_sub_norm_le u u')
  have hsplit : gcut rc u - gcut rc u' = (a ^ 3)⁻¹ • (u - u') + ((a ^ 3)⁻¹ - (b ^ 3)⁻¹) • u' := by
    unfold gcut; rw [← ha, ← hb]; module
  have h1 : (a ^ 3)⁻¹ ≤ (rc ^ 3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hr.le har 3)
  have h2 := inv_cube_sub_mul_le hr har hbr
  have hr3 : 0 < rc ^ 3 := by positivity
  calc ‖gcut rc u - gcut rc u'‖
      ≤ ‖(a ^ 3)⁻¹ • (u - u')‖ + ‖((a ^ 3)⁻¹ - (b ^ 3)⁻¹) • u'‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ = (a ^ 3)⁻¹ * ‖u - u'‖ + |(a ^ 3)⁻¹ - (b ^ 3)⁻¹| * ‖u'‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (by positivity : 0 < (a ^ 3)⁻¹)]
    _ ≤ (rc ^ 3)⁻¹ * ‖u - u'‖ + |(a ^ 3)⁻¹ - (b ^ 3)⁻¹| * b :=
        add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hub (abs_nonneg _))
    _ ≤ (rc ^ 3)⁻¹ * ‖u - u'‖ + 3 * ‖u - u'‖ / rc ^ 3 := by
        have : 3 * |a - b| / rc ^ 3 ≤ 3 * ‖u - u'‖ / rc ^ 3 :=
          div_le_div_of_nonneg_right (by linarith) hr3.le
        linarith
    _ = 4 / rc ^ 3 * ‖u - u'‖ := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; ring

end Cut

/-- The quarter turn as a continuous linear map. -/
noncomputable def perpL : Pt →L[ℝ] Pt :=
  LinearMap.toContinuousLinearMap (IsLinearMap.mk' perp ⟨perp_add, perp_smul⟩)

theorem perpL_apply (z : Pt) : perpL z = perp z := rfl

/-- Twice the energy of a relative state. -/
noncomputable def kEnergy (μ : ℝ) (r w : Pt) : ℝ := ‖w‖ ^ 2 - 2 * μ * ‖r‖⁻¹

/-- Angular momentum of a relative state. -/
noncomputable def kAng (r w : Pt) : ℝ := inner ℝ (perp r) w

theorem inner_perp_self' (z : Pt) : (inner ℝ z (perp z) : ℝ) = 0 := by
  rw [real_inner_comm]; exact inner_perp_self z

/-- States with given energy and angular momentum stay away from the origin. -/
theorem norm_gt_of_invariants {μ rc : ℝ} (hμ : 0 ≤ μ) (hrc : 0 < rc) {r w : Pt} {E0 L0 : ℝ}
    (hE : kEnergy μ r w = E0) (hL : kAng r w = L0)
    (hsmall : |E0| * rc ^ 2 + 2 * μ * rc < L0 ^ 2) : rc < ‖r‖ := by
  by_contra hcon
  push_neg at hcon
  have hρ0 : 0 ≤ ‖r‖ := norm_nonneg r
  have hCS : L0 ^ 2 ≤ ‖r‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [← hL]
    have := abs_real_inner_le_norm (perp r) w
    rw [norm_perp] at this
    have h2 : |kAng r w| ^ 2 ≤ (‖r‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [sq_abs] at h2
    unfold kAng at h2 ⊢
    nlinarith
  rcases eq_or_lt_of_le hρ0 with h0 | hpos
  · rw [← h0] at hCS
    have : (0 : ℝ) ≤ |E0| * rc ^ 2 + 2 * μ * rc := by positivity
    nlinarith
  · have hw : ‖w‖ ^ 2 = E0 + 2 * μ * ‖r‖⁻¹ := by
      unfold kEnergy at hE; linarith
    have h1 : ‖r‖ ^ 2 * ‖w‖ ^ 2 = E0 * ‖r‖ ^ 2 + 2 * μ * ‖r‖ := by
      rw [hw]; field_simp
    have h2 : E0 * ‖r‖ ^ 2 ≤ |E0| * rc ^ 2 := by
      have a1 : E0 * ‖r‖ ^ 2 ≤ |E0| * ‖r‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self E0) (sq_nonneg _)
      have a2 : ‖r‖ ^ 2 ≤ rc ^ 2 := pow_le_pow_left₀ hρ0 hcon 2
      have a3 := mul_le_mul_of_nonneg_left a2 (abs_nonneg E0)
      linarith
    have h3 : 2 * μ * ‖r‖ ≤ 2 * μ * rc := by
      have := mul_le_mul_of_nonneg_left hcon (by positivity : (0:ℝ) ≤ 2 * μ)
      linarith
    linarith

/-- A solution of the relative two-body problem for all time. -/
structure IsKepler (μ : ℝ) (r w : ℝ → Pt) : Prop where
  ne_zero : ∀ t, r t ≠ 0
  vel : ∀ t, HasDerivAt r (w t) t
  acc : ∀ t, HasDerivAt w (-μ • pairKernel (r t)) t

section Truncated

variable {μ rc : ℝ} {r w : ℝ → Pt}

theorem hasDerivAt_kEnergy_zero (hr : ∀ t, HasDerivAt r (w t) t)
    (hw : ∀ t, HasDerivAt w (-μ • gcut rc (r t)) t) (hrc : 0 < rc) {t : ℝ} (ht : rc ≤ ‖r t‖) :
    HasDerivAt (fun τ => kEnergy μ (r τ) (w τ)) 0 t := by
  have h0 : r t ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hrc ht)
  have h1 := (hw t).norm_sq
  have h2 := (hasDerivAt_inv_norm (hr t) h0).const_mul (2 * μ)
  have h3 := h1.sub h2
  unfold kEnergy
  convert h3 using 1
  all_goals try rfl
  rw [gcut_eq ht, inner_smul_right, real_inner_comm (pairKernel (r t)) (w t)]
  ring

theorem hasDerivAt_kAng_zero (hr : ∀ t, HasDerivAt r (w t) t)
    (hw : ∀ t, HasDerivAt w (-μ • gcut rc (r t)) t) (t : ℝ) :
    HasDerivAt (fun τ => kAng (r τ) (w τ)) 0 t := by
  have h1 : HasDerivAt (fun τ => perpL (r τ)) (perpL (w t)) t :=
    perpL.hasFDerivAt.comp_hasDerivAt t (hr t)
  have h2 := h1.inner ℝ (hw t)
  unfold kAng
  convert h2 using 1
  all_goals try rfl
  rw [perpL_apply, perpL_apply, inner_perp_self]
  unfold gcut
  rw [inner_smul_right, inner_smul_right, inner_perp_self]
  ring

/-- Going forward in time, the truncated solution never reaches the truncation radius. -/
theorem no_entry_forward (hμ : 0 ≤ μ) (hrc : 0 < rc) (hr : ∀ t, HasDerivAt r (w t) t)
    (hw : ∀ t, HasDerivAt w (-μ • gcut rc (r t)) t)
    (hsmall : |kEnergy μ (r 0) (w 0)| * rc ^ 2 + 2 * μ * rc < kAng (r 0) (w 0) ^ 2)
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) : rc < ‖r t₁‖ := by
  by_contra hcon
  push_neg at hcon
  have hrcont : Continuous fun t => ‖r t‖ :=
    (continuous_iff_continuousAt.2 fun t => (hr t).continuousAt).norm
  have h0 : rc < ‖r 0‖ := norm_gt_of_invariants hμ hrc rfl rfl hsmall
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = Icc 0 t₁ ∩ (fun t => ‖r t‖) ⁻¹' Iic rc := ⟨_, rfl⟩
  have hclosed : IsClosed S := by
    rw [hS]; exact isClosed_Icc.inter (isClosed_Iic.preimage hrcont)
  have hne : S.Nonempty := ⟨t₁, by rw [hS]; exact ⟨⟨ht₁, le_rfl⟩, hcon⟩⟩
  have hbdd : BddBelow S := ⟨0, fun t ht => by rw [hS] at ht; exact ht.1.1⟩
  obtain ⟨ts, hts⟩ : ∃ ts, ts = sInf S := ⟨_, rfl⟩
  have htsS : ts ∈ S := by rw [hts]; exact hclosed.csInf_mem hne hbdd
  have hts' := htsS
  rw [hS] at hts'
  obtain ⟨⟨hts0, hts1⟩, htsle⟩ := hts'
  have htsle' : ‖r ts‖ ≤ rc := htsle
  have hbefore : ∀ τ, 0 ≤ τ → τ < ts → rc < ‖r τ‖ := by
    intro τ hτ0 hτ
    by_contra hh
    push_neg at hh
    have : τ ∈ S := by rw [hS]; exact ⟨⟨hτ0, by linarith⟩, hh⟩
    have := csInf_le hbdd this
    rw [← hts] at this
    linarith
  have htspos : 0 < ts := by
    rcases eq_or_lt_of_le hts0 with h | h
    · rw [← h] at htsle'; linarith
    · exact h
  have htsge : rc ≤ ‖r ts‖ := by
    by_contra hh
    push_neg at hh
    have hopen : ∀ᶠ τ in 𝓝 ts, ‖r τ‖ < rc := hrcont.continuousAt.eventually (gt_mem_nhds hh)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hopen
    have hτ : max 0 (ts - ε / 2) < ts := max_lt htspos (by linarith)
    have hd : dist (max 0 (ts - ε / 2)) ts < ε := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · have := le_max_right 0 (ts - ε / 2); linarith
      · linarith
    have := hbefore _ (le_max_left _ _) hτ
    have := hball hd
    linarith
  have hall : ∀ τ ∈ Icc 0 ts, rc ≤ ‖r τ‖ := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ.2 with h | h
    · rw [h]; exact htsge
    · exact (hbefore τ hτ.1 h).le
  have hE := norm_sub_le_of_norm_deriv_le (f := fun τ => kEnergy μ (r τ) (w τ))
    (f' := fun _ => 0) (B := fun _ => 0) (B' := fun _ => 0) hts0
    (fun τ hτ => hasDerivAt_kEnergy_zero hr hw hrc (hall τ hτ))
    (fun τ _ => hasDerivAt_const τ 0) (fun τ _ => by simp)
  have hL := norm_sub_le_of_norm_deriv_le (f := fun τ => kAng (r τ) (w τ))
    (f' := fun _ => 0) (B := fun _ => 0) (B' := fun _ => 0) hts0
    (fun τ _ => hasDerivAt_kAng_zero hr hw τ)
    (fun τ _ => hasDerivAt_const τ 0) (fun τ _ => by simp)
  simp only [sub_self, norm_le_zero_iff, sub_eq_zero] at hE hL
  have := norm_gt_of_invariants hμ hrc hE hL hsmall
  linarith

end Truncated

theorem kepler_field_lipschitz {μ rc : ℝ} (hμ : 0 ≤ μ) (hrc : 0 < rc) (x y : Pt × Pt) :
    ‖((x.2, -μ • gcut rc x.1) : Pt × Pt) - (y.2, -μ • gcut rc y.1)‖
      ≤ (1 + μ * (4 / rc ^ 3)) * ‖x - y‖ := by
  have h1 : ‖x.1 - y.1‖ ≤ ‖x - y‖ := norm_fst_le (x - y)
  have h2 : ‖x.2 - y.2‖ ≤ ‖x - y‖ := norm_snd_le (x - y)
  have hxy := norm_nonneg (x - y)
  have hc : 0 ≤ μ * (4 / rc ^ 3) := by positivity
  rw [Prod.mk_sub_mk, Prod.norm_def]
  refine max_le (by nlinarith) ?_
  show ‖-μ • gcut rc x.1 - -μ • gcut rc y.1‖ ≤ _
  rw [← smul_sub, norm_smul, norm_neg, Real.norm_of_nonneg hμ]
  have h3 := gcut_lipschitz hrc x.1 y.1
  calc μ * ‖gcut rc x.1 - gcut rc y.1‖ ≤ μ * (4 / rc ^ 3 * ‖x.1 - y.1‖) :=
        mul_le_mul_of_nonneg_left h3 hμ
    _ ≤ μ * (4 / rc ^ 3) * ‖x - y‖ := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h1 (by positivity)) hμ
    _ ≤ (1 + μ * (4 / rc ^ 3)) * ‖x - y‖ := by nlinarith

/-- **Global solutions of the two-body problem.** For every initial relative state with
nonzero angular momentum there is a solution for all time. -/
theorem exists_kepler {μ : ℝ} (hμ : 0 < μ) (r₀ w₀ : Pt) (hL : kAng r₀ w₀ ≠ 0) :
    ∃ r w : ℝ → Pt, IsKepler μ r w ∧ r 0 = r₀ ∧ w 0 = w₀ := by
  obtain ⟨E0, hE0⟩ : ∃ E0, E0 = kEnergy μ r₀ w₀ := ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ : ∃ L0, L0 = kAng r₀ w₀ := ⟨_, rfl⟩
  have hL0sq : 0 < L0 ^ 2 := by rw [hL0]; positivity
  -- a truncation radius below the reach of the orbit
  obtain ⟨rc, hrc, hrc1, hrc2⟩ : ∃ rc : ℝ, 0 < rc ∧ rc ≤ 1 ∧ (|E0| + 2 * μ) * rc < L0 ^ 2 := by
    have hden : 0 < 2 * (|E0| + 2 * μ) := by positivity
    refine ⟨min 1 (L0 ^ 2 / (2 * (|E0| + 2 * μ))), lt_min one_pos (by positivity),
      min_le_left _ _, ?_⟩
    have h1 : min 1 (L0 ^ 2 / (2 * (|E0| + 2 * μ))) ≤ L0 ^ 2 / (2 * (|E0| + 2 * μ)) :=
      min_le_right _ _
    have h2 : (|E0| + 2 * μ) * (L0 ^ 2 / (2 * (|E0| + 2 * μ))) = L0 ^ 2 / 2 := by
      field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ |E0| + 2 * μ)
    linarith
  have hsmall : |E0| * rc ^ 2 + 2 * μ * rc < L0 ^ 2 := by
    have : rc ^ 2 ≤ rc := by nlinarith
    nlinarith [abs_nonneg E0]
  obtain ⟨x, hx0, hx⟩ := exists_global_solution
    (v := fun x : Pt × Pt => ((x.2, -μ • gcut rc x.1) : Pt × Pt))
    (K := 1 + μ * (4 / rc ^ 3)) (by positivity) (kepler_field_lipschitz hμ.le hrc) (r₀, w₀)
  have hr : ∀ t, HasDerivAt (fun t => (x t).1) (x t).2 t := fun t =>
    (ContinuousLinearMap.fst ℝ Pt Pt).hasFDerivAt.comp_hasDerivAt t (hx t)
  have hw : ∀ t, HasDerivAt (fun t => (x t).2) (-μ • gcut rc (x t).1) t := fun t =>
    (ContinuousLinearMap.snd ℝ Pt Pt).hasFDerivAt.comp_hasDerivAt t (hx t)
  have h01 : (x 0).1 = r₀ := by rw [hx0]
  have h02 : (x 0).2 = w₀ := by rw [hx0]
  have hfwd : ∀ t, 0 ≤ t → rc < ‖(x t).1‖ := fun t ht =>
    no_entry_forward (r := fun t => (x t).1) (w := fun t => (x t).2) hμ.le hrc hr hw
      (by simp only [h01, h02, ← hE0, ← hL0]; exact hsmall) ht
  have hbwd : ∀ t, 0 ≤ t → rc < ‖(x (-t)).1‖ := by
    intro t ht
    have hr' : ∀ s, HasDerivAt (fun s => (x (-s)).1) (-(x (-s)).2) s := fun s => by
      have := HasDerivAt.scomp s (hr (-s)) (hasDerivAt_neg s)
      simp at this ⊢
      exact this
    have hw' : ∀ s, HasDerivAt (fun s => -(x (-s)).2) (-μ • gcut rc (x (-s)).1) s := fun s => by
      have := (HasDerivAt.scomp s (hw (-s)) (hasDerivAt_neg s)).neg
      simp at this ⊢
      exact this
    have := no_entry_forward (r := fun s => (x (-s)).1) (w := fun s => -(x (-s)).2) hμ.le hrc
      hr' hw' (by
        simp only [neg_zero, h01, h02]
        have e1 : kEnergy μ r₀ (-w₀) = E0 := by rw [hE0]; unfold kEnergy; rw [norm_neg]
        have e2 : kAng r₀ (-w₀) = -L0 := by rw [hL0]; unfold kAng; rw [inner_neg_right]
        rw [e1, e2, neg_sq]; exact hsmall) ht
    exact this
  have hall : ∀ t, rc < ‖(x t).1‖ := by
    intro t
    rcases le_total 0 t with ht | ht
    · exact hfwd t ht
    · have := hbwd (-t) (by linarith)
      rwa [neg_neg] at this
  refine ⟨fun t => (x t).1, fun t => (x t).2, ⟨fun t => ?_, hr, fun t => ?_⟩, h01, h02⟩
  · exact norm_pos_iff.mp (lt_trans hrc (hall t))
  · have := hw t
    rwa [gcut_eq (hall t).le] at this

end CollinearScattering
