/-
The weak regime on a time interval with a general separation profile `σ`. If the straight
lines through the state at `t₀` keep all pair separations at least `2 σ(t)` on `[t₀, t₁]`, the
force budget `Bf` (a primitive of a bound for `G M / σ²`) stays below `ε`, and
`4 ε (t - t₀) ≤ σ(t)`, then the truncated solution stays within `ε` in velocity and
`ε (t - t₀)` in position of those lines, and all separations stay above `σ(t)`.
-/
import CollinearScattering.WeakRegime

open Filter Topology Set

namespace CollinearScattering

variable {n : ℕ} {G rc t₀ t₁ ε : ℝ} {m : Fin n → ℝ} {X : ℝ → PS n} {σ Bf bf : ℝ → ℝ}

theorem weak_general_core (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hX : IsCutSolution G m rc X)
    (hσ : ∀ t ∈ Icc t₀ t₁, 0 < σ t) (hσrc : ∀ t ∈ Icc t₀ t₁, rc ≤ σ t)
    (hfree : ∀ t ∈ Icc t₀ t₁, ∀ i j, i ≠ j →
      2 * σ t ≤ ‖freeLine X t₀ t j - freeLine X t₀ t i‖)
    (hbf : ∀ t ∈ Icc t₀ t₁, G * (∑ j, m j) * ((σ t) ^ 2)⁻¹ ≤ bf t)
    (hBf : ∀ t ∈ Icc t₀ t₁, HasDerivAt Bf (bf t) t)
    (hBε : ∀ t ∈ Icc t₀ t₁, Bf t - Bf t₀ ≤ ε)
    (hpos : ∀ t ∈ Icc t₀ t₁, 4 * (ε * (t - t₀)) ≤ σ t)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁)
    (hsep : ∀ τ ∈ Ico t₀ t, ∀ i j, i ≠ j → σ τ ≤ ‖(X τ).1 j - (X τ).1 i‖) :
    (∀ i j, i ≠ j → σ t < ‖(X t).1 j - (X t).1 i‖) ∧
    ‖(X t).2 - (X t₀).2‖ ≤ ε ∧ ‖(X t).1 - freeLine X t₀ t‖ ≤ ε * (t - t₀) := by
  have hsub : ∀ {τ : ℝ}, τ ∈ Icc t₀ t → τ ∈ Icc t₀ t₁ := fun hτ => ⟨hτ.1, hτ.2.trans ht.2⟩
  have hacc : ∀ τ ∈ Ico t₀ t, ‖accelCut G m rc (X τ).1‖ ≤ bf τ := by
    intro τ hτ
    have hτ1 : τ ∈ Icc t₀ t₁ := hsub (Ico_subset_Icc_self hτ)
    have hs := hsep τ hτ
    have hrc' : ∀ i j, i ≠ j → rc ≤ ‖(X τ).1 j - (X τ).1 i‖ := fun i j hij =>
      (hσrc τ hτ1).trans (hs i j hij)
    rw [accelCut_eq hrc']
    have h := norm_accel_pi_le (G := G) (m := m) hG hm (hσ τ hτ1) hs
    rw [div_eq_mul_inv] at h
    exact h.trans (hbf τ hτ1)
  have hvel : ∀ τ ∈ Icc t₀ t, ‖(X τ).2 - (X t₀).2‖ ≤ ε := by
    intro τ hτ
    have key := norm_sub_le_of_norm_deriv_le_Ico (f := fun s => (X s).2)
      (f' := fun s => accelCut G m rc (X s).1) (B := Bf) (B' := bf) hτ.1
      (fun s _ => hX.hasDerivAt_snd s)
      (fun s hs => hBf s (hsub ⟨hs.1, hs.2.trans hτ.2⟩))
      (fun s hs => hacc s ⟨hs.1, lt_of_lt_of_le hs.2 hτ.2⟩)
    exact key.trans (hBε τ (hsub hτ))
  have hposn : ‖(X t).1 - freeLine X t₀ t‖ ≤ ε * (t - t₀) := by
    have hd : ∀ s, HasDerivAt (fun s => (X s).1 - freeLine X t₀ s) ((X s).2 - (X t₀).2) s := by
      intro s
      have h1 : HasDerivAt (fun s => freeLine X t₀ s) (X t₀).2 s := by
        unfold freeLine
        have := (((hasDerivAt_id s).sub_const t₀).smul_const (X t₀).2).const_add (X t₀).1
        simpa using this
      exact (hX.hasDerivAt_fst s).sub h1
    have key := norm_sub_le_of_norm_deriv_le (f := fun s => (X s).1 - freeLine X t₀ s)
      (f' := fun s => (X s).2 - (X t₀).2) (B := fun s => ε * s) (B' := fun _ => ε) ht.1
      (fun s _ => hd s)
      (fun s _ => by simpa using (hasDerivAt_id s).const_mul ε) hvel
    have e0 : (X t₀).1 - freeLine X t₀ t₀ = 0 := by unfold freeLine; simp
    beta_reduce at key
    rw [e0, sub_zero] at key
    linarith
  refine ⟨fun i j hij => ?_, hvel t (right_mem_Icc.mpr ht.1), hposn⟩
  have hf := hfree t ht i j hij
  obtain ⟨D, hD⟩ : ∃ D : Fin n → Pt, D = (X t).1 - freeLine X t₀ t := ⟨_, rfl⟩
  rw [← hD] at hposn
  have hDij : ‖D j - D i‖ ≤ 2 * (ε * (t - t₀)) := (norm_coord_sub_le D i j).trans (by linarith)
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
  have := hpos t ht
  have := hσ t ht
  linarith

/-- **Weak regime on an interval with a separation profile.** -/
theorem weak_general (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hX : IsCutSolution G m rc X)
    (hσc : Continuous σ)
    (hσ : ∀ t ∈ Icc t₀ t₁, 0 < σ t) (hσrc : ∀ t ∈ Icc t₀ t₁, rc ≤ σ t)
    (hfree : ∀ t ∈ Icc t₀ t₁, ∀ i j, i ≠ j →
      2 * σ t ≤ ‖freeLine X t₀ t j - freeLine X t₀ t i‖)
    (hbf : ∀ t ∈ Icc t₀ t₁, G * (∑ j, m j) * ((σ t) ^ 2)⁻¹ ≤ bf t)
    (hBf : ∀ t ∈ Icc t₀ t₁, HasDerivAt Bf (bf t) t)
    (hBε : ∀ t ∈ Icc t₀ t₁, Bf t - Bf t₀ ≤ ε)
    (hpos : ∀ t ∈ Icc t₀ t₁, 4 * (ε * (t - t₀)) ≤ σ t)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    (∀ i j, i ≠ j → σ t < ‖(X t).1 j - (X t).1 i‖) ∧
    ‖(X t).2 - (X t₀).2‖ ≤ ε ∧ ‖(X t).1 - freeLine X t₀ t‖ ≤ ε * (t - t₀) := by
  have hall : ∀ s ∈ Icc t₀ t₁, ∀ i j, i ≠ j → σ s < ‖(X s).1 j - (X s).1 i‖ := by
    intro s hs
    by_contra hcon
    push_neg at hcon
    obtain ⟨i₁, j₁, hij₁, hbad⟩ := hcon
    have hQc : ∀ i j : Fin n, Continuous fun τ => ‖(X τ).1 j - (X τ).1 i‖ := fun i j =>
      (((continuous_apply j).comp (continuous_fst.comp hX.continuous)).sub
        ((continuous_apply i).comp (continuous_fst.comp hX.continuous))).norm
    obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = Icc t₀ s ∩ ⋃ i : Fin n, ⋃ j : Fin n,
        {τ | i ≠ j ∧ ‖(X τ).1 j - (X τ).1 i‖ ≤ σ τ} := ⟨_, rfl⟩
    have hclosed : IsClosed S := by
      rw [hS]
      refine isClosed_Icc.inter (isClosed_iUnion_of_finite fun i =>
        isClosed_iUnion_of_finite fun j => ?_)
      by_cases hij : i = j
      · have : {τ : ℝ | i ≠ j ∧ ‖(X τ).1 j - (X τ).1 i‖ ≤ σ τ} = ∅ := by
          ext τ; simp [hij]
        rw [this]; exact isClosed_empty
      · have : {τ : ℝ | i ≠ j ∧ ‖(X τ).1 j - (X τ).1 i‖ ≤ σ τ}
            = {τ : ℝ | ‖(X τ).1 j - (X τ).1 i‖ ≤ σ τ} := by
          ext τ; simp [hij]
        rw [this]
        exact isClosed_le (hQc i j) hσc
    have hmem : ∀ τ, τ ∈ S ↔ τ ∈ Icc t₀ s ∧ ∃ i j, i ≠ j ∧
        ‖(X τ).1 j - (X τ).1 i‖ ≤ σ τ := by
      intro τ; rw [hS]; simp
    have hne : S.Nonempty := ⟨s, (hmem s).2 ⟨⟨hs.1, le_rfl⟩, i₁, j₁, hij₁, hbad⟩⟩
    have hbdd : BddBelow S := ⟨t₀, fun τ hτ => ((hmem τ).1 hτ).1.1⟩
    obtain ⟨ts, hts⟩ : ∃ ts, ts = sInf S := ⟨_, rfl⟩
    have htsS : ts ∈ S := by rw [hts]; exact hclosed.csInf_mem hne hbdd
    obtain ⟨⟨hts0, hts1⟩, i, j, hij, hviol⟩ := (hmem ts).1 htsS
    have hbefore : ∀ τ ∈ Ico t₀ ts, ∀ i j, i ≠ j → σ τ ≤ ‖(X τ).1 j - (X τ).1 i‖ := by
      intro τ hτ i j hij
      by_contra hh
      push_neg at hh
      have hin : τ ∈ S := (hmem τ).2 ⟨⟨hτ.1, by linarith [hτ.2]⟩, i, j, hij, hh.le⟩
      have := csInf_le hbdd hin
      rw [← hts] at this
      linarith [hτ.2]
    have := (weak_general_core hG hm hX hσ hσrc hfree hbf hBf hBε hpos
      ⟨hts0, hts1.trans hs.2⟩ hbefore).1 i j hij
    linarith
  exact weak_general_core hG hm hX hσ hσrc hfree hbf hBf hBε hpos ht
    (fun τ hτ i j hij => (hall τ ⟨hτ.1, by linarith [hτ.2, ht.2]⟩ i j hij).le)

end CollinearScattering
