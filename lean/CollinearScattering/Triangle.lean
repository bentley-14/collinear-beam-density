/-
The equal-mass triangle theorem, conditional on the far-away outcomes: if every outcome of two
successive idealized passages is a limit of real scattering outcomes (`TwoPassageClosure`),
then for three equal masses and a centred parallel beam every velocity triple with zero
momentum and the same energy is, after a rotation, a limit of real scattering outcomes.
-/
import CollinearScattering.TwoPassage

open Filter Topology Set

namespace CollinearScattering

theorem mem_three {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (l : Fin 3) :
    l = i ∨ l = j ∨ l = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all

theorem exists_third {i j : Fin 3} (hij : i ≠ j) : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

theorem norm_sq_comb {e : Pt} (he : ‖e‖ = 1) (α β : ℝ) :
    ‖α • e + β • perp e‖ ^ 2 = α ^ 2 + β ^ 2 := by
  have h0 : (inner ℝ (α • e) (β • perp e) : ℝ) = 0 := by
    rw [inner_smul_left, inner_smul_right, real_inner_comm, inner_perp_self]; simp
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
  rw [norm_smul, norm_smul, norm_perp, he, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  rw [sq, h1, ← sq_abs α, ← sq_abs β]; ring

theorem norm_sq_pair (M D : Pt) : ‖M - D‖ ^ 2 + ‖M + D‖ ^ 2 = 2 * ‖M‖ ^ 2 + 2 * ‖D‖ ^ 2 := by
  have := parallelogram_law_with_norm ℝ M D
  nlinarith

theorem exists_angle_between {A B y : ℝ}
    (h : (A ^ 2 ≤ y ^ 2 ∧ y ^ 2 ≤ B ^ 2) ∨ (B ^ 2 ≤ y ^ 2 ∧ y ^ 2 ≤ A ^ 2)) :
    ∃ θ : ℝ, (A ^ 2 + B ^ 2) / 2 - (B ^ 2 - A ^ 2) / 2 * Real.cos θ = y ^ 2 := by
  by_cases hAB : B ^ 2 - A ^ 2 = 0
  · refine ⟨0, ?_⟩
    rw [hAB]
    rcases h with h | h <;> nlinarith
  · have hb : -1 ≤ (A ^ 2 + B ^ 2 - 2 * y ^ 2) / (B ^ 2 - A ^ 2)
        ∧ (A ^ 2 + B ^ 2 - 2 * y ^ 2) / (B ^ 2 - A ^ 2) ≤ 1 := by
      rcases lt_or_gt_of_ne hAB with hneg | hpos
      · have hlt : B ^ 2 < A ^ 2 := by linarith
        have h' : B ^ 2 ≤ y ^ 2 ∧ y ^ 2 ≤ A ^ 2 := by
          rcases h with h | h
          · exact ⟨by linarith, by linarith⟩
          · exact h
        constructor
        · rw [le_div_iff_of_neg hneg]; linarith
        · rw [div_le_iff_of_neg hneg]; linarith
      · have hlt : A ^ 2 < B ^ 2 := by linarith
        have h' : A ^ 2 ≤ y ^ 2 ∧ y ^ 2 ≤ B ^ 2 := by
          rcases h with h | h
          · exact h
          · exact ⟨by linarith, by linarith⟩
        constructor
        · rw [le_div_iff₀ hpos]; linarith
        · rw [div_le_iff₀ hpos]; linarith
    refine ⟨Real.arccos ((A ^ 2 + B ^ 2 - 2 * y ^ 2) / (B ^ 2 - A ^ 2)), ?_⟩
    rw [Real.cos_arccos hb.1 hb.2]
    field_simp
    ring

section EqualMass

variable {μ : ℝ}

theorem pairTurn_eq_fst (hμ : μ ≠ 0) (i j : Fin 3) (θ : ℝ) (a : Fin 3 → Pt) :
    pairTurn (fun _ => μ) i j θ a i
      = (1 / 2 : ℝ) • (a i + a j) - (1 / 2 : ℝ) • rot θ (a j - a i) := by
  simp only [pairTurn, if_true]
  have h2 : μ + μ ≠ 0 := fun hh => hμ (by linarith)
  have e1 : (μ + μ)⁻¹ • (μ • a i + μ • a j) = (1 / 2 : ℝ) • (a i + a j) := by
    rw [← smul_add, smul_smul]; congr 1
    rw [inv_mul_eq_div, div_eq_iff h2]; ring
  have e2 : μ / (μ + μ) = 1 / 2 := by rw [div_eq_iff h2]; ring
  rw [e1, e2]

theorem pairTurn_eq_snd (hμ : μ ≠ 0) {i j : Fin 3} (hij : i ≠ j) (θ : ℝ) (a : Fin 3 → Pt) :
    pairTurn (fun _ => μ) i j θ a j
      = (1 / 2 : ℝ) • (a i + a j) + (1 / 2 : ℝ) • rot θ (a j - a i) := by
  simp only [pairTurn, if_neg (Ne.symm hij), if_true]
  have h2 : μ + μ ≠ 0 := fun hh => hμ (by linarith)
  have e1 : (μ + μ)⁻¹ • (μ • a i + μ • a j) = (1 / 2 : ℝ) • (a i + a j) := by
    rw [← smul_add, smul_smul]; congr 1
    rw [inv_mul_eq_div, div_eq_iff h2]; ring
  have e2 : μ / (μ + μ) = 1 / 2 := by rw [div_eq_iff h2]; ring
  rw [e1, e2]

theorem pairTurn_eq_other {i j l : Fin 3} (hli : l ≠ i) (hlj : l ≠ j) (θ : ℝ)
    (a : Fin 3 → Pt) : pairTurn (fun _ => μ) i j θ a l = a l := by
  simp only [pairTurn, if_neg hli, if_neg hlj]

set_option maxHeartbeats 1000000 in
/-- **Equal-mass triangle theorem, conditional on the far-away outcomes.** -/
theorem triangle_of_twoPassage {G : ℝ} (hμ : 0 < μ) {e : Pt} (he : ‖e‖ = 1) {v : Fin 3 → ℝ}
    (hv : ∑ l, v l = 0) (h : TwoPassageClosure G (fun _ => μ) (beam e v)) {c : Fin 3 → Pt}
    (hc0 : ∑ l, c l = 0) (hcE : ∑ l, ‖c l‖ ^ 2 = ∑ l, v l ^ 2) :
    ∃ ψ : ℝ, (fun l => rot ψ (c l)) ∈ closure {c' | Scatters G (fun _ => μ) (beam e v) c'} := by
  have hμ0 : μ ≠ 0 := hμ.ne'
  -- median outgoing speed
  obtain ⟨i, j0, k0, hij0, hjk0, hik0, hlo, hhi⟩ := exists_median (fun l => ‖c l‖)
  beta_reduce at hlo hhi
  have hcsum := sum_three hij0 hjk0 hik0 c
  rw [hc0] at hcsum
  have htri : ‖c k0‖ ≤ ‖c j0‖ + ‖c i‖ := by
    have e1 : c k0 = -(c i + c j0) := by
      have : c i + c j0 + c k0 = 0 := hcsum.symm
      exact eq_neg_of_add_eq_zero_right this
    rw [e1, norm_neg]
    exact (norm_add_le _ _).trans (by linarith)
  have hcen := sum_three hij0 hjk0 hik0 (fun l => ‖c l‖ ^ 2)
  beta_reduce at hcen
  -- sorted incoming speeds
  obtain ⟨i', j', k', hij', hjk', hik', hlo', hhi'⟩ := exists_median (fun l => |v l|)
  beta_reduce at hlo' hhi'
  have hvsum := sum_three hij' hjk' hik' v
  rw [hv] at hvsum
  have hmax : |v k'| = |v j'| + |v i'| :=
    abs_max_eq_sum (by linarith) (hlo'.trans hhi') hhi'
  have hven := sum_three hij' hjk' hik' (fun l => v l ^ 2)
  beta_reduce at hven
  have hband := equal_mass_median_speed_band (p := |v j'|) (q := |v i'|) (x := ‖c j0‖)
    (y := ‖c i‖) (z := ‖c k0‖) (abs_nonneg _) hlo' (norm_nonneg _) hlo hhi htri (by
      rw [← hmax, sq_abs, sq_abs, sq_abs]
      linarith)
  -- partner
  obtain ⟨j, hij, hpart⟩ : ∃ j : Fin 3, i ≠ j ∧
      ((|v i| ≤ ‖c i‖ ∧ ‖c i‖ ≤ |v j|) ∨ (|v j| ≤ ‖c i‖ ∧ ‖c i‖ ≤ |v i|)) := by
    rcases mem_three hij' hjk' hik' i with hi | hi | hi
    · subst hi
      rcases le_total ‖c i‖ |v i| with hy | hy
      · exact ⟨j', hij', Or.inr ⟨hband.1, hy⟩⟩
      · exact ⟨k', hik', Or.inl ⟨hy, by rw [hmax]; exact hband.2⟩⟩
    · subst hi
      exact ⟨k', hjk', Or.inl ⟨hband.1, by rw [hmax]; exact hband.2⟩⟩
    · subst hi
      exact ⟨j', hjk'.symm, Or.inr ⟨hband.1, by rw [hmax]; exact hband.2⟩⟩
  obtain ⟨k, hik, hjk⟩ := exists_third hij
  -- first turn
  have hsq : ∀ {s t : ℝ}, |s| ≤ t → s ^ 2 ≤ t ^ 2 := fun {s t} hst => by
    rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg _) hst 2
  have hsq' : ∀ {s t : ℝ}, 0 ≤ t → t ≤ |s| → t ^ 2 ≤ s ^ 2 := fun {s t} ht hst => by
    rw [← sq_abs s]; exact pow_le_pow_left₀ ht hst 2
  obtain ⟨θ, hθ⟩ := exists_angle_between (A := v i) (B := v j) (y := ‖c i‖) (by
    rcases hpart with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hsq h1, hsq' (norm_nonneg _) h2⟩
    · exact Or.inr ⟨hsq h1, hsq' (norm_nonneg _) h2⟩)
  obtain ⟨a, ha⟩ : ∃ a : Fin 3 → Pt, a = beam e v := ⟨_, rfl⟩
  have hal : ∀ l, a l = v l • e := fun l => by rw [ha]; rfl
  obtain ⟨b, hb⟩ : ∃ b : Fin 3 → Pt, b = pairTurn (fun _ => μ) i j θ a := ⟨_, rfl⟩
  have hbi : b i = (1 / 2 : ℝ) • (a i + a j) - (1 / 2 : ℝ) • rot θ (a j - a i) := by
    rw [hb]; exact pairTurn_eq_fst hμ0 i j θ a
  have hbj : b j = (1 / 2 : ℝ) • (a i + a j) + (1 / 2 : ℝ) • rot θ (a j - a i) := by
    rw [hb]; exact pairTurn_eq_snd hμ0 hij θ a
  have hbk : b k = a k := by
    rw [hb]; exact pairTurn_eq_other hik.symm hjk.symm θ a
  have hbnorm : ‖b i‖ ^ 2 = ‖c i‖ ^ 2 := by
    have e1 : b i = ((v i + v j) / 2 - (v j - v i) / 2 * Real.cos θ) • e
        + (-((v j - v i) / 2 * Real.sin θ)) • perp e := by
      rw [hbi, hal i, hal j]
      unfold rot
      rw [← sub_smul, perp_smul]
      module
    rw [e1, norm_sq_comb he, ← hθ]
    have hcs := Real.cos_sq_add_sin_sq θ
    linear_combination ((v j - v i) ^ 2 / 4) * hcs
  have hbnorm' : ‖b i‖ = ‖c i‖ := by
    have := congrArg Real.sqrt hbnorm
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
  -- momentum and energy of b
  have hasum : a i + a j + a k = 0 := by
    have := sum_three hij hjk hik a
    rw [← this, ha]
    simp only [beam]
    rw [← Finset.sum_smul, hv, zero_smul]
  have hbsum : b i + b j + b k = 0 := by
    rw [hbi, hbj, hbk, ← hasum]; module
  have hben : ‖b i‖ ^ 2 + ‖b j‖ ^ 2 + ‖b k‖ ^ 2 = ∑ l, v l ^ 2 := by
    have h1 := norm_sq_pair ((1 / 2 : ℝ) • (a i + a j)) ((1 / 2 : ℝ) • rot θ (a j - a i))
    have h2 := norm_sq_pair ((1 / 2 : ℝ) • (a i + a j)) ((1 / 2 : ℝ) • (a j - a i))
    have e1 : (1 / 2 : ℝ) • (a i + a j) - (1 / 2 : ℝ) • (a j - a i) = a i := by module
    have e2 : (1 / 2 : ℝ) • (a i + a j) + (1 / 2 : ℝ) • (a j - a i) = a j := by module
    rw [e1, e2] at h2
    rw [← hbi, ← hbj] at h1
    have h3 : ‖(1 / 2 : ℝ) • rot θ (a j - a i)‖ = ‖(1 / 2 : ℝ) • (a j - a i)‖ := by
      rw [norm_smul, norm_smul, norm_rot]
    have hnl : ∀ l, ‖a l‖ ^ 2 = v l ^ 2 := fun l => by
      rw [hal l, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
    have h4 := sum_three hij hjk hik (fun l => v l ^ 2)
    beta_reduce at h4
    rw [h4, hbk, ← hnl i, ← hnl j, ← hnl k]
    rw [h3] at h1
    linarith
  -- rotate c so that body i matches
  obtain ⟨ψ, hψ⟩ := exists_rot hbnorm'.symm
  refine ⟨ψ, ?_⟩
  obtain ⟨c', hc'⟩ : ∃ c' : Fin 3 → Pt, c' = fun l => rot ψ (c l) := ⟨_, rfl⟩
  rw [← hc']
  have hc'i : c' i = b i := by rw [hc']; exact hψ
  have hc'n : ∀ l, ‖c' l‖ = ‖c l‖ := fun l => by rw [hc']; exact norm_rot ψ (c l)
  have hc'sum : c' i + c' j + c' k = 0 := by
    have h1 := sum_three hij hjk hik c
    rw [hc0] at h1
    rw [hc']
    simp only
    rw [← rot_add, ← rot_add, ← h1, rot_zero_vec]
  have hc'en : ‖c' i‖ ^ 2 + ‖c' j‖ ^ 2 + ‖c' k‖ ^ 2 = ∑ l, v l ^ 2 := by
    have h1 := sum_three hij hjk hik (fun l => ‖c l‖ ^ 2)
    beta_reduce at h1
    rw [hc'n, hc'n, hc'n, ← hcE, h1]
  -- second turn
  have hjk_sum : c' j + c' k = b j + b k := by
    have h1 : c' j + c' k = -c' i := by
      rw [eq_neg_iff_add_eq_zero]; rw [← hc'sum]; abel
    have h2 : b j + b k = -b i := by
      rw [eq_neg_iff_add_eq_zero]; rw [← hbsum]; abel
    rw [h1, h2, hc'i]
  have hjk_en : ‖c' j‖ ^ 2 + ‖c' k‖ ^ 2 = ‖b j‖ ^ 2 + ‖b k‖ ^ 2 := by
    have : ‖c' i‖ ^ 2 = ‖b i‖ ^ 2 := by rw [hc'i]
    linarith
  have hwn : ‖b k - b j‖ = ‖c' k - c' j‖ := by
    have p1 := parallelogram_law_with_norm ℝ (b k) (b j)
    have p2 := parallelogram_law_with_norm ℝ (c' k) (c' j)
    have e1 : ‖b k + b j‖ = ‖c' k + c' j‖ := by
      rw [add_comm (b k), add_comm (c' k), hjk_sum]
    have h3 : ‖b k - b j‖ * ‖b k - b j‖ = ‖c' k - c' j‖ * ‖c' k - c' j‖ := by
      rw [e1] at p1
      nlinarith
    exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).mp h3
  obtain ⟨φ, hφ⟩ := exists_rot hwn
  have hfinal : pairTurn (fun _ => μ) j k φ b = c' := by
    funext l
    rcases mem_three hij hjk hik l with hl | hl | hl
    · rw [hl, pairTurn_eq_other hij hik φ b, hc'i]
    · rw [hl, pairTurn_eq_fst hμ0 j k φ b, hφ, ← hjk_sum]; module
    · rw [hl, pairTurn_eq_snd hμ0 hjk φ b, hφ, ← hjk_sum]; module
  rw [← hfinal, hb, ha]
  exact h i j k hij hjk hik θ φ

end EqualMass

end CollinearScattering
