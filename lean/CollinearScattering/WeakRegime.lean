/-
The weak regime. If the straight lines through the state at time `t₀` keep all pair
separations at least `κ (R + (t - t₀))` for `t ≥ t₀`, and `R` is large, then the solution of
the truncated equation stays within `C/R` in velocity and `C (t - t₀)/R` in position of those
lines, keeps separations above `κ/2 (R + (t - t₀))`, and its velocities converge as `t → ∞`.
The proof is a first-exit argument.
-/
import CollinearScattering.CutSystem
import CollinearScattering.Dependence

open Filter Topology Set

namespace CollinearScattering

section Calc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- As `norm_sub_le_of_norm_deriv_le`, with the bound required only on `[s, t)`. -/
theorem norm_sub_le_of_norm_deriv_le_Ico {f f' : ℝ → E} {B B' : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hf : ∀ x ∈ Icc s t, HasDerivAt f (f' x) x)
    (hB : ∀ x ∈ Icc s t, HasDerivAt B (B' x) x)
    (bound : ∀ x ∈ Ico s t, ‖f' x‖ ≤ B' x) :
    ‖f t - f s‖ ≤ B t - B s := by
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun x => f x - f s) (f' := f') (a := s) (b := t) (B := fun x => B x - B s) (B' := B')
    (fun x hx => ((hf x hx).sub_const (f s)).continuousAt.continuousWithinAt)
    (fun x hx => ((hf x (Ico_subset_Icc_self hx)).sub_const (f s)).hasDerivWithinAt)
    (by simp)
    (fun x hx => ((hB x hx).sub_const (B s)).continuousAt.continuousWithinAt)
    (fun x hx => ((hB x (Ico_subset_Icc_self hx)).sub_const (B s)).hasDerivWithinAt)
    bound
  exact key (right_mem_Icc.mpr hst)

end Calc

variable {n : ℕ} {G rc κ R t₀ : ℝ} {m : Fin n → ℝ} {X : ℝ → PS n}

/-- The straight line through the state at time `t₀`. -/
noncomputable def freeLine (X : ℝ → PS n) (t₀ t : ℝ) : Fin n → Pt :=
  (X t₀).1 + (t - t₀) • (X t₀).2

theorem IsCutSolution.continuous (hX : IsCutSolution G m rc X) : Continuous X :=
  continuous_iff_continuousAt.2 fun t => (hX t).continuousAt

/-- Core estimate: separation on `[t₀, t)` gives the bounds, and strict separation, at `t`. -/
theorem weak_core (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 0 < R)
    (hX : IsCutSolution G m rc X)
    (hfree : ∀ t, t₀ ≤ t → ∀ i j, i ≠ j →
      κ * (R + (t - t₀)) ≤ ‖freeLine X t₀ t j - freeLine X t₀ t i‖)
    (hsmall : 4 * forceConst G (κ / 2) m ≤ κ * R) (hrcκ : rc ≤ κ / 2 * R)
    {t : ℝ} (ht : t₀ ≤ t)
    (hsep : ∀ τ ∈ Ico t₀ t, ∀ i j, i ≠ j → κ / 2 * (R + (τ - t₀)) ≤ ‖(X τ).1 j - (X τ).1 i‖) :
    (∀ i j, i ≠ j → κ / 2 * (R + (t - t₀)) < ‖(X t).1 j - (X t).1 i‖) ∧
    ‖(X t).2 - (X t₀).2‖ ≤ forceConst G (κ / 2) m / R ∧
    ‖(X t).1 - freeLine X t₀ t‖ ≤ forceConst G (κ / 2) m / R * (t - t₀) := by
  obtain ⟨C, hCd⟩ : ∃ C, C = forceConst G (κ / 2) m := ⟨_, rfl⟩
  rw [← hCd] at hsmall ⊢
  have hC : 0 ≤ C := by rw [hCd]; exact forceConst_nonneg hG hm (half_pos hκ)
  have hacc : ∀ τ ∈ Ico t₀ t, ‖accelCut G m rc (X τ).1‖ ≤ C * ((R + (τ - t₀)) ^ 2)⁻¹ := by
    intro τ hτ
    have hpos : 0 < R + (τ - t₀) := by linarith [hτ.1]
    have hr : 0 < κ / 2 * (R + (τ - t₀)) := by positivity
    have hs := hsep τ hτ
    have hrc' : ∀ i j, i ≠ j → rc ≤ ‖(X τ).1 j - (X τ).1 i‖ := fun i j hij => by
      have := hs i j hij
      have : κ / 2 * R ≤ κ / 2 * (R + (τ - t₀)) := by nlinarith [hτ.1]
      linarith
    rw [accelCut_eq hrc']
    have h := norm_accel_pi_le (G := G) (m := m) hG hm hr hs
    have e : G * (∑ j, m j) / (κ / 2 * (R + (τ - t₀))) ^ 2 = C * ((R + (τ - t₀)) ^ 2)⁻¹ := by
      rw [hCd]; unfold forceConst
      have h1 : κ ≠ 0 := hκ.ne'
      have h2 : R + (τ - t₀) ≠ 0 := hpos.ne'
      rw [mul_pow]; field_simp
    rw [e] at h
    exact h
  -- velocity
  have hvel : ∀ τ ∈ Icc t₀ t, ‖(X τ).2 - (X t₀).2‖ ≤ C / R := by
    intro τ hτ
    have key := norm_sub_le_of_norm_deriv_le_Ico (f := fun s => (X s).2)
      (f' := fun s => accelCut G m rc (X s).1)
      (B := fun s => C * (-(R + (s - t₀))⁻¹)) (B' := fun s => C * ((R + (s - t₀)) ^ 2)⁻¹) hτ.1
      (fun s _ => hX.hasDerivAt_snd s)
      (fun s hs => ((hasDerivAt_neg_inv_add (by linarith [hs.1] : R + (s - t₀) ≠ 0)).comp_sub_const
        s t₀).const_mul C)
      (fun s hs => hacc s ⟨hs.1, lt_of_lt_of_le hs.2 hτ.2⟩)
    simp only [sub_self, add_zero] at key
    have h1 : 0 ≤ (R + (τ - t₀))⁻¹ := by
      have : 0 < R + (τ - t₀) := by linarith [hτ.1]
      positivity
    have h2 := mul_nonneg hC h1
    rw [div_eq_mul_inv]
    linarith
  -- position
  have hpos : ‖(X t).1 - freeLine X t₀ t‖ ≤ C / R * (t - t₀) := by
    have hd : ∀ s, HasDerivAt (fun s => (X s).1 - freeLine X t₀ s) ((X s).2 - (X t₀).2) s := by
      intro s
      have h1 : HasDerivAt (fun s => freeLine X t₀ s) (X t₀).2 s := by
        unfold freeLine
        have := (((hasDerivAt_id s).sub_const t₀).smul_const (X t₀).2).const_add (X t₀).1
        simpa using this
      exact (hX.hasDerivAt_fst s).sub h1
    have key := norm_sub_le_of_norm_deriv_le (f := fun s => (X s).1 - freeLine X t₀ s)
      (f' := fun s => (X s).2 - (X t₀).2) (B := fun s => C / R * s) (B' := fun _ => C / R) ht
      (fun s _ => hd s)
      (fun s _ => by simpa using (hasDerivAt_id s).const_mul (C / R)) hvel
    have e0 : (X t₀).1 - freeLine X t₀ t₀ = 0 := by unfold freeLine; simp
    beta_reduce at key
    rw [e0, sub_zero] at key
    linarith
  refine ⟨fun i j hij => ?_, hvel t (right_mem_Icc.mpr ht), hpos⟩
  have hf := hfree t ht i j hij
  obtain ⟨D, hD⟩ : ∃ D : Fin n → Pt, D = (X t).1 - freeLine X t₀ t := ⟨_, rfl⟩
  rw [← hD] at hpos
  have hDij : ‖D j - D i‖ ≤ 2 * (C / R * (t - t₀)) := (norm_coord_sub_le D i j).trans (by linarith)
  have e : (X t).1 j - (X t).1 i
      = (freeLine X t₀ t j - freeLine X t₀ t i) + (D j - D i) := by
    rw [hD]; simp only [Pi.sub_apply]; abel
  have htri : ‖freeLine X t₀ t j - freeLine X t₀ t i‖
      ≤ ‖(X t).1 j - (X t).1 i‖ + ‖D j - D i‖ := by
    rw [e]
    calc ‖freeLine X t₀ t j - freeLine X t₀ t i‖
        = ‖(freeLine X t₀ t j - freeLine X t₀ t i + (D j - D i)) - (D j - D i)‖ := by
          congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  have hτ : 0 ≤ t - t₀ := by linarith
  have hCR : 2 * (C / R * (t - t₀)) ≤ κ / 2 * (t - t₀) := by
    have : C / R ≤ κ / 4 := by rw [div_le_iff₀ hR]; linarith
    nlinarith
  nlinarith

/-- **Weak regime, forward in time.** -/
theorem weak_forward (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 0 < R)
    (hX : IsCutSolution G m rc X)
    (hfree : ∀ t, t₀ ≤ t → ∀ i j, i ≠ j →
      κ * (R + (t - t₀)) ≤ ‖freeLine X t₀ t j - freeLine X t₀ t i‖)
    (hsmall : 4 * forceConst G (κ / 2) m ≤ κ * R) (hrcκ : rc ≤ κ / 2 * R)
    {t : ℝ} (ht : t₀ ≤ t) :
    (∀ i j, i ≠ j → κ / 2 * (R + (t - t₀)) < ‖(X t).1 j - (X t).1 i‖) ∧
    ‖(X t).2 - (X t₀).2‖ ≤ forceConst G (κ / 2) m / R ∧
    ‖(X t).1 - freeLine X t₀ t‖ ≤ forceConst G (κ / 2) m / R * (t - t₀) := by
  -- strict separation for all later times, by a first-exit argument
  have hall : ∀ t₁, t₀ ≤ t₁ → ∀ i j, i ≠ j →
      κ / 2 * (R + (t₁ - t₀)) < ‖(X t₁).1 j - (X t₁).1 i‖ := by
    intro t₁ ht₁
    by_contra hcon
    push_neg at hcon
    obtain ⟨i₁, j₁, hij₁, hbad⟩ := hcon
    have hQc : ∀ i j : Fin n, Continuous fun τ => ‖(X τ).1 j - (X τ).1 i‖ := fun i j =>
      (((continuous_apply j).comp (continuous_fst.comp hX.continuous)).sub
        ((continuous_apply i).comp (continuous_fst.comp hX.continuous))).norm
    obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = Icc t₀ t₁ ∩ ⋃ i : Fin n, ⋃ j : Fin n,
        {τ | i ≠ j ∧ ‖(X τ).1 j - (X τ).1 i‖ ≤ κ / 2 * (R + (τ - t₀))} := ⟨_, rfl⟩
    have hclosed : IsClosed S := by
      rw [hS]
      refine isClosed_Icc.inter (isClosed_iUnion_of_finite fun i =>
        isClosed_iUnion_of_finite fun j => ?_)
      by_cases hij : i = j
      · have : {τ : ℝ | i ≠ j ∧ ‖(X τ).1 j - (X τ).1 i‖ ≤ κ / 2 * (R + (τ - t₀))} = ∅ := by
          ext τ; simp [hij]
        rw [this]; exact isClosed_empty
      · have : {τ : ℝ | i ≠ j ∧ ‖(X τ).1 j - (X τ).1 i‖ ≤ κ / 2 * (R + (τ - t₀))}
            = {τ : ℝ | ‖(X τ).1 j - (X τ).1 i‖ ≤ κ / 2 * (R + (τ - t₀))} := by
          ext τ; simp [hij]
        rw [this]
        exact isClosed_le (hQc i j) (by fun_prop)
    have hmem : ∀ τ, τ ∈ S ↔ τ ∈ Icc t₀ t₁ ∧ ∃ i j, i ≠ j ∧
        ‖(X τ).1 j - (X τ).1 i‖ ≤ κ / 2 * (R + (τ - t₀)) := by
      intro τ; rw [hS]; simp
    have hne : S.Nonempty := ⟨t₁, (hmem t₁).2 ⟨⟨ht₁, le_rfl⟩, i₁, j₁, hij₁, hbad⟩⟩
    have hbdd : BddBelow S := ⟨t₀, fun τ hτ => ((hmem τ).1 hτ).1.1⟩
    obtain ⟨ts, hts⟩ : ∃ ts, ts = sInf S := ⟨_, rfl⟩
    have htsS : ts ∈ S := by rw [hts]; exact hclosed.csInf_mem hne hbdd
    obtain ⟨⟨hts0, -⟩, i, j, hij, hviol⟩ := (hmem ts).1 htsS
    have hbefore : ∀ τ ∈ Ico t₀ ts, ∀ i j, i ≠ j →
        κ / 2 * (R + (τ - t₀)) ≤ ‖(X τ).1 j - (X τ).1 i‖ := by
      intro τ hτ i j hij
      by_contra hh
      push_neg at hh
      have hin : τ ∈ S := (hmem τ).2 ⟨⟨hτ.1, by
        have := ((hmem ts).1 htsS).1.2; linarith [hτ.2]⟩, i, j, hij, hh.le⟩
      have := csInf_le hbdd hin
      rw [← hts] at this
      linarith [hτ.2]
    have := (weak_core hG hm hκ hR hX hfree hsmall hrcκ hts0 hbefore).1 i j hij
    linarith
  exact weak_core hG hm hκ hR hX hfree hsmall hrcκ ht
    (fun τ hτ i j hij => (hall τ hτ.1 i j hij).le)

/-- Force bound in the weak regime. -/
theorem weak_accel_bound (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 0 < R)
    (hX : IsCutSolution G m rc X)
    (hfree : ∀ t, t₀ ≤ t → ∀ i j, i ≠ j →
      κ * (R + (t - t₀)) ≤ ‖freeLine X t₀ t j - freeLine X t₀ t i‖)
    (hsmall : 4 * forceConst G (κ / 2) m ≤ κ * R) (hrcκ : rc ≤ κ / 2 * R)
    {t : ℝ} (ht : t₀ ≤ t) :
    ‖accelCut G m rc (X t).1‖ ≤ forceConst G (κ / 2) m * ((R + (t - t₀)) ^ 2)⁻¹ := by
  have hs := (weak_forward hG hm hκ hR hX hfree hsmall hrcκ ht).1
  have hpos : 0 < R + (t - t₀) := by linarith
  have hr : 0 < κ / 2 * (R + (t - t₀)) := by positivity
  have hrc' : ∀ i j, i ≠ j → rc ≤ ‖(X t).1 j - (X t).1 i‖ := fun i j hij => by
    have := hs i j hij
    have : κ / 2 * R ≤ κ / 2 * (R + (t - t₀)) := by nlinarith
    linarith
  rw [accelCut_eq hrc']
  have h := norm_accel_pi_le (G := G) (m := m) hG hm hr (fun i j hij => (hs i j hij).le)
  have e : G * (∑ j, m j) / (κ / 2 * (R + (t - t₀))) ^ 2
      = forceConst G (κ / 2) m * ((R + (t - t₀)) ^ 2)⁻¹ := by
    unfold forceConst
    have h1 : κ ≠ 0 := hκ.ne'
    have h2 : R + (t - t₀) ≠ 0 := hpos.ne'
    rw [mul_pow]; field_simp
  rw [e] at h
  exact h

/-- In the weak regime the velocities converge as `t → ∞`. -/
theorem weak_forward_limit (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hrc : 0 < rc) (hκ : 0 < κ)
    (hR : 1 ≤ R) (hX : IsCutSolution G m rc X)
    (hfree : ∀ t, t₀ ≤ t → ∀ i j, i ≠ j →
      κ * (R + (t - t₀)) ≤ ‖freeLine X t₀ t j - freeLine X t₀ t i‖)
    (hsmall : 4 * forceConst G (κ / 2) m ≤ κ * R) (hrcκ : rc ≤ κ / 2 * R) :
    ∃ c : Fin n → Pt, Tendsto (fun t => (X t).2) atTop (𝓝 c) ∧
      ‖c - (X t₀).2‖ ≤ forceConst G (κ / 2) m / R := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hacont : Continuous (accelCut G m rc) :=
    (LipschitzWith.of_dist_le_mul (K := ⟨G * (∑ j, m j) * (8 / rc ^ 3), by
      have : 0 ≤ ∑ j, m j := Finset.sum_nonneg fun j _ => hm j
      positivity⟩) fun x y => by
      rw [dist_eq_norm, dist_eq_norm]
      exact accelCut_lipschitz hG hm hrc x y).continuous
  have hgc : Continuous fun u : ℝ => accelCut G m rc (X (t₀ + |u|)).1 :=
    hacont.comp (continuous_fst.comp (hX.continuous.comp (continuous_const.add continuous_abs)))
  have hgb : ∀ u : ℝ, ‖accelCut G m rc (X (t₀ + |u|)).1‖
      ≤ forceConst G (κ / 2) m * ((R + |u|) ^ 2)⁻¹ := by
    intro u
    have h := weak_accel_bound hG hm hκ hR0 hX hfree hsmall hrcκ
      (t := t₀ + |u|) (by linarith [abs_nonneg u])
    simpa using h
  obtain ⟨V, -, hV, -, -, -, l, hVtop⟩ := exists_primitives hgc hR hgb
  have hconst : ∀ u, 0 ≤ u → (X (t₀ + u)).2 - V u = (X (t₀ + 0)).2 - V 0 := by
    intro u hu
    have hd : ∀ s ∈ Icc (0:ℝ) u, HasDerivAt (fun s => (X (t₀ + s)).2 - V s)
        (accelCut G m rc (X (t₀ + s)).1 - accelCut G m rc (X (t₀ + |s|)).1) s := fun s _ =>
      ((hX.hasDerivAt_snd (t₀ + s)).comp_const_add t₀ s).sub (hV s)
    have key := norm_sub_le_of_norm_deriv_le (f := fun s => (X (t₀ + s)).2 - V s)
      (B := fun _ => 0) (B' := fun _ => 0) hu hd (fun s _ => hasDerivAt_const s 0)
      (fun s hs => by rw [abs_of_nonneg hs.1, sub_self, norm_zero])
    simp only [sub_self, norm_le_zero_iff, sub_eq_zero] at key
    exact key
  have hlim : Tendsto (fun t => (X t).2) atTop (𝓝 (l + ((X (t₀ + 0)).2 - V 0))) := by
    have h1 : Tendsto (fun t : ℝ => V (t - t₀) + ((X (t₀ + 0)).2 - V 0)) atTop
        (𝓝 (l + ((X (t₀ + 0)).2 - V 0))) :=
      (hVtop.comp (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)).add_const _
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have := hconst (t - t₀) (by linarith)
    rw [add_sub_cancel] at this
    rw [← this]; abel
  refine ⟨_, hlim, ?_⟩
  refine le_of_tendsto ((hlim.sub_const (X t₀).2).norm) ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  exact (weak_forward hG hm hκ hR0 hX hfree hsmall hrcκ ht).2.1

end CollinearScattering
