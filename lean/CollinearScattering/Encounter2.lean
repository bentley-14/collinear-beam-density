/-
The encounter lemma, part 2: the first-exit argument. Under explicit smallness conditions the
separations and the speed cap assumed in `enc_bounds` hold on the whole window. Also the
radial completion: `⟨r, w⟩` grows at rate at least `emin`, so the pair ends up separating.
-/
import CollinearScattering.Encounter

open Filter Topology Set

namespace CollinearScattering

theorem Icc_subset_of_Ico_subset {s : Set ℝ} (hs : IsClosed s) {a b : ℝ} (hab : a ≤ b)
    (ha : a ∈ s) (h : Ico a b ⊆ s) : Icc a b ⊆ s := by
  rcases eq_or_lt_of_le hab with heq | hlt
  · intro x hx
    have : x = a := le_antisymm (by rw [heq]; exact hx.2) hx.1
    rw [this]; exact ha
  · rw [← closure_Ico hlt.ne]
    exact hs.closure_subset_iff.mpr h

variable {G rc : ℝ} {m : Fin 3 → ℝ} {X : ℝ → PS 3} {α β γ : Fin 3}

theorem continuous_pos (hX : IsCutSolution G m rc X) (i : Fin 3) :
    Continuous fun t => (X t).1 i :=
  (continuous_apply i).comp (continuous_fst.comp hX.continuous)

theorem continuous_vel (hX : IsCutSolution G m rc X) (i : Fin 3) :
    Continuous fun t => (X t).2 i :=
  (continuous_apply i).comp (continuous_snd.comp hX.continuous)

theorem continuous_relPos (hX : IsCutSolution G m rc X) : Continuous (relPos X α β) :=
  (continuous_pos hX β).sub (continuous_pos hX α)

theorem continuous_relVel (hX : IsCutSolution G m rc X) : Continuous (relVel X α β) :=
  (continuous_vel hX β).sub (continuous_vel hX α)

/-- Positions of the pair members in terms of `pairPos` and `relPos`. -/
theorem pos_fst_eq (hM : m α + m β ≠ 0) (t : ℝ) :
    (X t).1 α = (m α + m β)⁻¹ • (pairPos m X α β t - m β • relPos X α β t) := by
  unfold pairPos relPos
  have : pairPos m X α β t - m β • relPos X α β t = (m α + m β) • (X t).1 α := by
    unfold pairPos relPos; module
  unfold pairPos relPos at this
  rw [this, smul_smul, inv_mul_cancel₀ hM, one_smul]

theorem pos_snd_eq (hM : m α + m β ≠ 0) (t : ℝ) :
    (X t).1 β = (m α + m β)⁻¹ • (pairPos m X α β t + m α • relPos X α β t) := by
  have : pairPos m X α β t + m α • relPos X α β t = (m α + m β) • (X t).1 β := by
    unfold pairPos relPos; module
  rw [this, smul_smul, inv_mul_cancel₀ hM, one_smul]

/-- Distance from `γ` to a pair member is at least the distance to the pair's centre of mass
minus the size of the pair. -/
theorem dist_third_ge (hm : ∀ j, 0 ≤ m j) (hM : 0 < m α + m β) (t : ℝ) :
    ‖(X t).1 γ - (m α + m β)⁻¹ • pairPos m X α β t‖ - ‖relPos X α β t‖
        ≤ ‖(X t).1 γ - (X t).1 α‖ ∧
    ‖(X t).1 γ - (m α + m β)⁻¹ • pairPos m X α β t‖ - ‖relPos X α β t‖
        ≤ ‖(X t).1 γ - (X t).1 β‖ := by
  have hMi : 0 < (m α + m β)⁻¹ := inv_pos.mpr hM
  have h1 : (m α + m β)⁻¹ * m β ≤ 1 := by
    rw [inv_mul_le_iff₀ hM]; linarith [hm α]
  have h2 : (m α + m β)⁻¹ * m α ≤ 1 := by
    rw [inv_mul_le_iff₀ hM]; linarith [hm β]
  constructor
  · have e : (X t).1 γ - (m α + m β)⁻¹ • pairPos m X α β t
        = ((X t).1 γ - (X t).1 α) - ((m α + m β)⁻¹ * m β) • relPos X α β t := by
      rw [pos_fst_eq hM.ne' t, smul_sub, smul_smul]; abel
    have h3 : ‖((m α + m β)⁻¹ * m β) • relPos X α β t‖ ≤ ‖relPos X α β t‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hMi.le (hm β))]
      exact mul_le_of_le_one_left (norm_nonneg _) h1
    have h4 := norm_sub_le ((X t).1 γ - (X t).1 α) (((m α + m β)⁻¹ * m β) • relPos X α β t)
    rw [← e] at h4
    linarith
  · have e : (X t).1 γ - (m α + m β)⁻¹ • pairPos m X α β t
        = ((X t).1 γ - (X t).1 β) + ((m α + m β)⁻¹ * m α) • relPos X α β t := by
      rw [pos_snd_eq hM.ne' t, smul_add, smul_smul]; abel
    have h3 : ‖((m α + m β)⁻¹ * m α) • relPos X α β t‖ ≤ ‖relPos X α β t‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hMi.le (hm α))]
      exact mul_le_of_le_one_left (norm_nonneg _) h2
    have h4 := norm_add_le ((X t).1 γ - (X t).1 β) (((m α + m β)⁻¹ * m α) • relPos X α β t)
    rw [← e] at h4
    linarith

/-- Hypotheses of the encounter lemma on the window `[t₀, t₀ + W]`: pair `(α, β)`, third
body `γ`. `ρ₁` is the guaranteed minimal distance of the pair, `Dh` the guaranteed distance of
the third body, `Dfree` its predicted distance, `wcap` a cap on the relative speed. -/
structure EncHyp (G rc : ℝ) (m : Fin 3 → ℝ) (X : ℝ → PS 3) (α β γ : Fin 3)
    (t₀ W ρ₁ Dh Dfree wcap μ pbar rmax aγ ac : ℝ) : Prop where
  hX : IsCutSolution G m rc X
  hαβ : α ≠ β
  hβγ : β ≠ γ
  hαγ : α ≠ γ
  hG : 0 ≤ G
  hm : ∀ j, 0 ≤ m j
  hM : 0 < m α + m β
  hρ : 0 < ρ₁
  hD : 0 < Dh
  h1 : rc ≤ ρ₁
  h2 : rc ≤ Dh
  hW : 0 ≤ W
  hμ : μ = G * (m α + m β)
  hp : pbar = G * m γ * (2 * (Dh ^ 2)⁻¹)
  hrm : rmax = ‖relPos X α β t₀‖ + wcap * W
  haγ : aγ = G * (m α + m β) * (Dh ^ 2)⁻¹
  hac : ac = G * m γ * ((m α + m β) * (Dh ^ 2)⁻¹)
  hr0 : ρ₁ < ‖relPos X α β t₀‖
  hw0 : ‖relVel X α β t₀‖ < wcap
  hpred : ∀ τ ∈ Icc t₀ (t₀ + W), Dfree ≤ ‖((X t₀).1 γ + (τ - t₀) • (X t₀).2 γ)
    - (m α + m β)⁻¹ • (pairPos m X α β t₀ + (τ - t₀) • pairMom m X α β t₀)‖
  hmargin : Dh + aγ * W * W + (m α + m β)⁻¹ * (ac * W * W) + rmax < Dfree
  hL : rmax * pbar * W ≤ |kAng (relPos X α β t₀) (relVel X α β t₀)|
  hinv : (|kEnergy μ (relPos X α β t₀) (relVel X α β t₀)| + 2 * wcap * pbar * W) * ρ₁ ^ 2
      + 2 * μ * ρ₁ < (|kAng (relPos X α β t₀) (relVel X α β t₀)| - rmax * pbar * W) ^ 2
  hcapE : kEnergy μ (relPos X α β t₀) (relVel X α β t₀) + 2 * wcap * pbar * W
      + 2 * μ * ρ₁⁻¹ < wcap ^ 2

variable {t₀ W ρ₁ Dh Dfree wcap μ pbar rmax aγ ac : ℝ}

/-- The strict form of the separations and the cap. -/
def EncGood (X : ℝ → PS 3) (α β γ : Fin 3) (ρ₁ Dh wcap : ℝ) (t : ℝ) : Prop :=
  ρ₁ < ‖relPos X α β t‖ ∧ Dh < ‖(X t).1 γ - (X t).1 α‖ ∧ Dh < ‖(X t).1 γ - (X t).1 β‖ ∧
    ‖relVel X α β t‖ < wcap

theorem EncGood.weak {t : ℝ} (h : EncGood X α β γ ρ₁ Dh wcap t) :
    Sep3 (X t).1 ρ₁ Dh α β γ ∧ ‖relVel X α β t‖ ≤ wcap :=
  ⟨⟨h.1.le, h.2.1.le, h.2.2.1.le⟩, h.2.2.2.le⟩

set_option maxHeartbeats 1600000 in
theorem EncHyp.core (H : EncHyp G rc m X α β γ t₀ W ρ₁ Dh Dfree wcap μ pbar rmax aγ ac)
    {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + W))
    (hpre : ∀ τ ∈ Ico t₀ t, Sep3 (X τ).1 ρ₁ Dh α β γ ∧ ‖relVel X α β τ‖ ≤ wcap) :
    EncGood X α β γ ρ₁ Dh wcap t := by
  have hX := H.hX
  have hμ0 : 0 ≤ μ := by rw [H.hμ]; exact mul_nonneg H.hG H.hM.le
  have hp0 : 0 ≤ pbar := by rw [H.hp]; have := H.hG; have := H.hm γ; positivity
  have hwc0 : 0 ≤ wcap := (norm_nonneg _).trans H.hw0.le
  have hMi : 0 < (m α + m β)⁻¹ := inv_pos.mpr H.hM
  have haγ0 : 0 ≤ aγ := by rw [H.haγ]; have := H.hG; have := H.hM; positivity
  have hac0 : 0 ≤ ac := by rw [H.hac]; have := H.hG; have := H.hm γ; have := H.hM; positivity
  have hrm_ge : ‖relPos X α β t₀‖ ≤ rmax := by
    rw [H.hrm]; have := mul_nonneg hwc0 H.hW; linarith
  -- the weak conditions at the initial time
  have hinit : Sep3 (X t₀).1 ρ₁ Dh α β γ ∧ ‖relVel X α β t₀‖ ≤ wcap := by
    have hd := dist_third_ge (X := X) (α := α) (β := β) (γ := γ) H.hm H.hM t₀
    have hp := H.hpred t₀ ⟨le_rfl, by linarith [H.hW]⟩
    simp only [sub_self, zero_smul, add_zero] at hp
    have hmg := H.hmargin
    have hnn1 : 0 ≤ aγ * W * W := by have := H.hW; positivity
    have hnn2 : 0 ≤ (m α + m β)⁻¹ * (ac * W * W) := by have := H.hW; positivity
    exact ⟨⟨H.hr0.le, by linarith [hd.1], by linarith [hd.2]⟩, H.hw0.le⟩
  have hclosed : IsClosed {τ | Sep3 (X τ).1 ρ₁ Dh α β γ ∧ ‖relVel X α β τ‖ ≤ wcap} := by
    have c1 : Continuous fun τ => ‖relPos X α β τ‖ := (continuous_relPos hX).norm
    have c2 : Continuous fun τ => ‖(X τ).1 γ - (X τ).1 α‖ :=
      ((continuous_pos hX γ).sub (continuous_pos hX α)).norm
    have c3 : Continuous fun τ => ‖(X τ).1 γ - (X τ).1 β‖ :=
      ((continuous_pos hX γ).sub (continuous_pos hX β)).norm
    have c4 : Continuous fun τ => ‖relVel X α β τ‖ := (continuous_relVel hX).norm
    have s1 : IsClosed {τ : ℝ | ρ₁ ≤ ‖relPos X α β τ‖} := isClosed_le continuous_const c1
    have s2 : IsClosed {τ : ℝ | Dh ≤ ‖(X τ).1 γ - (X τ).1 α‖} := isClosed_le continuous_const c2
    have s3 : IsClosed {τ : ℝ | Dh ≤ ‖(X τ).1 γ - (X τ).1 β‖} := isClosed_le continuous_const c3
    have s4 : IsClosed {τ : ℝ | ‖relVel X α β τ‖ ≤ wcap} := isClosed_le c4 continuous_const
    exact (s1.inter (s2.inter s3)).inter s4
  have hIcc : ∀ τ ∈ Icc t₀ t, Sep3 (X τ).1 ρ₁ Dh α β γ ∧ ‖relVel X α β τ‖ ≤ wcap :=
    fun τ hτ => Icc_subset_of_Ico_subset hclosed ht.1 hinit hpre hτ
  obtain ⟨hrb, hE, hLd, -, -, hqγ, -, hpq⟩ := enc_bounds hX H.hαβ H.hβγ H.hαγ H.hG H.hm H.hρ
    H.hD H.h1 H.h2 ht.1 (by linarith [ht.2] : t - t₀ ≤ W) (fun τ hτ => (hIcc τ hτ).1)
    (fun τ hτ => (hIcc τ hτ).2) H.hμ H.hp H.hrm H.haγ H.hac
  have htt : t ∈ Icc t₀ t := right_mem_Icc.mpr ht.1
  have hsept := (hIcc t htt).1
  obtain ⟨E0, hE0⟩ : ∃ E0, E0 = kEnergy μ (relPos X α β t₀) (relVel X α β t₀) := ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ : ∃ L0, L0 = kAng (relPos X α β t₀) (relVel X α β t₀) := ⟨_, rfl⟩
  obtain ⟨Et, hEt⟩ : ∃ Et, Et = kEnergy μ (relPos X α β t) (relVel X α β t) := ⟨_, rfl⟩
  obtain ⟨Lt, hLt⟩ : ∃ Lt, Lt = kAng (relPos X α β t) (relVel X α β t) := ⟨_, rfl⟩
  have hLh := H.hL
  have hinv := H.hinv
  have hcapE := H.hcapE
  rw [← hE0, ← hEt] at hE
  rw [← hL0, ← hLt] at hLd
  rw [← hL0] at hLh hinv
  rw [← hE0] at hinv hcapE
  have hEabs : |Et| ≤ |E0| + 2 * wcap * pbar * W := by
    have := abs_sub_abs_le_abs_sub Et E0
    linarith
  have hLabs : |L0| - rmax * pbar * W ≤ |Lt| := by
    have := abs_sub_abs_le_abs_sub L0 Lt
    rw [abs_sub_comm] at this
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine norm_gt_of_invariants hμ0 H.hρ hEt.symm hLt.symm ?_
    have h3 : (|L0| - rmax * pbar * W) ^ 2 ≤ Lt ^ 2 := by
      rw [← sq_abs Lt]
      exact pow_le_pow_left₀ (by linarith) hLabs 2
    have h4 : |Et| * ρ₁ ^ 2 ≤ (|E0| + 2 * wcap * pbar * W) * ρ₁ ^ 2 :=
      mul_le_mul_of_nonneg_right hEabs (sq_nonneg _)
    linarith
  all_goals first
    | (-- distances to the third body
       have hd := dist_third_ge (X := X) (α := α) (β := β) (γ := γ) H.hm H.hM t
       have hp := H.hpred t ht
       have hmg := H.hmargin
       have e : (X t).1 γ - (m α + m β)⁻¹ • pairPos m X α β t
           = (((X t₀).1 γ + (t - t₀) • (X t₀).2 γ)
               - (m α + m β)⁻¹ • (pairPos m X α β t₀ + (t - t₀) • pairMom m X α β t₀))
             + ((X t).1 γ - ((X t₀).1 γ + (t - t₀) • (X t₀).2 γ))
             - (m α + m β)⁻¹ • (pairPos m X α β t
                 - (pairPos m X α β t₀ + (t - t₀) • pairMom m X α β t₀)) := by
         rw [smul_sub]; abel
       have h5 : ‖(m α + m β)⁻¹ • (pairPos m X α β t
           - (pairPos m X α β t₀ + (t - t₀) • pairMom m X α β t₀))‖
           ≤ (m α + m β)⁻¹ * (ac * W * W) := by
         rw [norm_smul, Real.norm_of_nonneg hMi.le]
         exact mul_le_mul_of_nonneg_left hpq hMi.le
       have h6 : Dfree - aγ * W * W - (m α + m β)⁻¹ * (ac * W * W)
           ≤ ‖(X t).1 γ - (m α + m β)⁻¹ • pairPos m X α β t‖ := by
         rw [e]
         have t1 := norm_sub_le
           ((((X t₀).1 γ + (t - t₀) • (X t₀).2 γ)
               - (m α + m β)⁻¹ • (pairPos m X α β t₀ + (t - t₀) • pairMom m X α β t₀))
             + ((X t).1 γ - ((X t₀).1 γ + (t - t₀) • (X t₀).2 γ))
             - (m α + m β)⁻¹ • (pairPos m X α β t
                 - (pairPos m X α β t₀ + (t - t₀) • pairMom m X α β t₀)))
           (((X t).1 γ - ((X t₀).1 γ + (t - t₀) • (X t₀).2 γ))
             - (m α + m β)⁻¹ • (pairPos m X α β t
                 - (pairPos m X α β t₀ + (t - t₀) • pairMom m X α β t₀)))
         have t2 := norm_sub_le ((X t).1 γ - ((X t₀).1 γ + (t - t₀) • (X t₀).2 γ))
           ((m α + m β)⁻¹ • (pairPos m X α β t
                 - (pairPos m X α β t₀ + (t - t₀) • pairMom m X α β t₀)))
         have e2 : (((X t₀).1 γ + (t - t₀) • (X t₀).2 γ)
               - (m α + m β)⁻¹ • (pairPos m X α β t₀ + (t - t₀) • pairMom m X α β t₀))
             + ((X t).1 γ - ((X t₀).1 γ + (t - t₀) • (X t₀).2 γ))
             - (m α + m β)⁻¹ • (pairPos m X α β t
                 - (pairPos m X α β t₀ + (t - t₀) • pairMom m X α β t₀))
             - (((X t).1 γ - ((X t₀).1 γ + (t - t₀) • (X t₀).2 γ))
             - (m α + m β)⁻¹ • (pairPos m X α β t
                 - (pairPos m X α β t₀ + (t - t₀) • pairMom m X α β t₀)))
             = ((X t₀).1 γ + (t - t₀) • (X t₀).2 γ)
               - (m α + m β)⁻¹ • (pairPos m X α β t₀ + (t - t₀) • pairMom m X α β t₀) := by
           abel
         rw [e2] at t1
         linarith
       first
         | (show Dh < ‖(X t).1 γ - (X t).1 α‖; linarith [hd.1])
         | (show Dh < ‖(X t).1 γ - (X t).1 β‖; linarith [hd.2]))
    | (-- the speed cap
       show ‖relVel X α β t‖ < wcap
       by_contra hcon
       push_neg at hcon
       have hsq : wcap ^ 2 ≤ ‖relVel X α β t‖ ^ 2 := pow_le_pow_left₀ hwc0 hcon 2
       have hen : ‖relVel X α β t‖ ^ 2 = Et + 2 * μ * ‖relPos X α β t‖⁻¹ := by
         rw [hEt]; unfold kEnergy; ring
       have hinvr : ‖relPos X α β t‖⁻¹ ≤ ρ₁⁻¹ := inv_anti₀ H.hρ hsept.1
       have h7 : 2 * μ * ‖relPos X α β t‖⁻¹ ≤ 2 * μ * ρ₁⁻¹ :=
         mul_le_mul_of_nonneg_left hinvr (by positivity)
       have h8 : Et ≤ E0 + 2 * wcap * pbar * W := by
         have := (abs_le.mp hE).2; linarith
       linarith)

/-- **Encounter lemma: the separations and the cap hold on the whole window.** -/
theorem EncHyp.good (H : EncHyp G rc m X α β γ t₀ W ρ₁ Dh Dfree wcap μ pbar rmax aγ ac)
    {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + W)) : EncGood X α β γ ρ₁ Dh wcap t := by
  by_contra hbad
  have hX := H.hX
  have hopen : IsOpen {τ | EncGood X α β γ ρ₁ Dh wcap τ} := by
    have c1 : Continuous fun τ => ‖relPos X α β τ‖ := (continuous_relPos hX).norm
    have c2 : Continuous fun τ => ‖(X τ).1 γ - (X τ).1 α‖ :=
      ((continuous_pos hX γ).sub (continuous_pos hX α)).norm
    have c3 : Continuous fun τ => ‖(X τ).1 γ - (X τ).1 β‖ :=
      ((continuous_pos hX γ).sub (continuous_pos hX β)).norm
    have c4 : Continuous fun τ => ‖relVel X α β τ‖ := (continuous_relVel hX).norm
    have s1 : IsOpen {τ : ℝ | ρ₁ < ‖relPos X α β τ‖} := isOpen_lt continuous_const c1
    have s2 : IsOpen {τ : ℝ | Dh < ‖(X τ).1 γ - (X τ).1 α‖} := isOpen_lt continuous_const c2
    have s3 : IsOpen {τ : ℝ | Dh < ‖(X τ).1 γ - (X τ).1 β‖} := isOpen_lt continuous_const c3
    have s4 : IsOpen {τ : ℝ | ‖relVel X α β τ‖ < wcap} := isOpen_lt c4 continuous_const
    exact s1.inter (s2.inter (s3.inter s4))
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = Icc t₀ t ∩ {τ | ¬EncGood X α β γ ρ₁ Dh wcap τ} := ⟨_, rfl⟩
  have hclosed : IsClosed S := by
    rw [hS]; exact isClosed_Icc.inter (isClosed_compl_iff.mpr hopen)
  have hne : S.Nonempty := ⟨t, by rw [hS]; exact ⟨⟨ht.1, le_rfl⟩, hbad⟩⟩
  have hbdd : BddBelow S := ⟨t₀, fun τ hτ => by rw [hS] at hτ; exact hτ.1.1⟩
  obtain ⟨ts, hts⟩ : ∃ ts, ts = sInf S := ⟨_, rfl⟩
  have htsS : ts ∈ S := by rw [hts]; exact hclosed.csInf_mem hne hbdd
  have hts' := htsS
  rw [hS] at hts'
  obtain ⟨⟨hts0, hts1⟩, htsbad⟩ := hts'
  have hbefore : ∀ τ ∈ Ico t₀ ts, Sep3 (X τ).1 ρ₁ Dh α β γ ∧ ‖relVel X α β τ‖ ≤ wcap := by
    intro τ hτ
    by_contra hh
    have hnot : ¬EncGood X α β γ ρ₁ Dh wcap τ := fun hg => hh hg.weak
    have hin : τ ∈ S := by rw [hS]; exact ⟨⟨hτ.1, by linarith [hτ.2]⟩, hnot⟩
    have := csInf_le hbdd hin
    rw [← hts] at this
    linarith [hτ.2]
  exact htsbad (H.core ⟨hts0, by linarith [ht.2]⟩ hbefore)

/-- All bounds of `enc_bounds` on the window. -/
theorem EncHyp.bounds (H : EncHyp G rc m X α β γ t₀ W ρ₁ Dh Dfree wcap μ pbar rmax aγ ac)
    {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + W)) :
    ‖relPos X α β t‖ ≤ rmax ∧
    |kEnergy μ (relPos X α β t) (relVel X α β t)
        - kEnergy μ (relPos X α β t₀) (relVel X α β t₀)| ≤ 2 * wcap * pbar * W ∧
    |kAng (relPos X α β t) (relVel X α β t)
        - kAng (relPos X α β t₀) (relVel X α β t₀)| ≤ rmax * pbar * W ∧
    ‖eccV μ (relPos X α β t) (relVel X α β t)
        - eccV μ (relPos X α β t₀) (relVel X α β t₀)‖ ≤ 2 * rmax * wcap * pbar * W ∧
    ‖(X t).2 γ - (X t₀).2 γ‖ ≤ aγ * W ∧
    ‖(X t).1 γ - ((X t₀).1 γ + (t - t₀) • (X t₀).2 γ)‖ ≤ aγ * W * W ∧
    ‖pairMom m X α β t - pairMom m X α β t₀‖ ≤ ac * W ∧
    ‖pairPos m X α β t - (pairPos m X α β t₀ + (t - t₀) • pairMom m X α β t₀)‖
      ≤ ac * W * W :=
  enc_bounds H.hX H.hαβ H.hβγ H.hαγ H.hG H.hm H.hρ H.hD H.h1 H.h2 ht.1
    (by linarith [ht.2] : t - t₀ ≤ W)
    (fun τ hτ => (H.good ⟨hτ.1, hτ.2.trans ht.2⟩).weak.1)
    (fun τ hτ => (H.good ⟨hτ.1, hτ.2.trans ht.2⟩).weak.2) H.hμ H.hp H.hrm H.haγ H.hac

set_option maxHeartbeats 1600000 in
/-- **Radial completion.** With `emin = E₀ - 2 wcap pbar W - rmax pbar`, the radial quantity
`⟨r, w⟩` grows at rate at least `emin`, and `‖r‖²` is bounded below by the corresponding
parabola. -/
theorem EncHyp.radial (H : EncHyp G rc m X α β γ t₀ W ρ₁ Dh Dfree wcap μ pbar rmax aγ ac)
    {emin : ℝ} (hemin : emin = kEnergy μ (relPos X α β t₀) (relVel X α β t₀)
      - 2 * wcap * pbar * W - rmax * pbar) {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + W)) :
    (inner ℝ (relPos X α β t₀) (relVel X α β t₀) : ℝ) + emin * (t - t₀)
        ≤ inner ℝ (relPos X α β t) (relVel X α β t) ∧
    ‖relPos X α β t₀‖ ^ 2 + 2 * (inner ℝ (relPos X α β t₀) (relVel X α β t₀) : ℝ) * (t - t₀)
        + emin * (t - t₀) ^ 2 ≤ ‖relPos X α β t‖ ^ 2 := by
  have hX := H.hX
  have hμ0 : 0 ≤ μ := by rw [H.hμ]; exact mul_nonneg H.hG H.hM.le
  have hp0 : 0 ≤ pbar := by rw [H.hp]; have := H.hG; have := H.hm γ; positivity
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = inner ℝ (relPos X α β t₀) (relVel X α β t₀) := ⟨_, rfl⟩
  rw [← hc0]
  -- derivative of the radial quantity
  have hder : ∀ τ ∈ Icc t₀ (t₀ + W), ∃ Dv : ℝ, emin ≤ Dv ∧
      HasDerivAt (fun s => (inner ℝ (relPos X α β s) (relVel X α β s) : ℝ)) Dv τ := by
    intro τ hτ
    have hg := H.good hτ
    have hs := hg.weak.1
    have hne : relPos X α β τ ≠ 0 := norm_pos_iff.mp (lt_trans H.hρ hg.1)
    have hwd : HasDerivAt (relVel X α β)
        (-μ • pairKernel (relPos X α β τ) + tidal G m (X τ).1 α β γ) τ := by
      rw [H.hμ]; exact hasDerivAt_relVel hX H.hαβ H.hβγ H.hαγ H.h1 H.h2 hs
    have hd := (hasDerivAt_relPos (α := α) (β := β) hX τ).inner ℝ hwd
    refine ⟨_, ?_, hd⟩
    obtain ⟨hrb, hE, -, -, -, -, -, -⟩ := H.bounds hτ
    have hpi : ‖tidal G m (X τ).1 α β γ‖ ≤ pbar := by
      rw [H.hp]; exact norm_tidal_le H.hG H.hm H.hD hs.2.1 hs.2.2
    have h1 : (inner ℝ (relPos X α β τ) (pairKernel (relPos X α β τ)) : ℝ)
        = ‖relPos X α β τ‖⁻¹ := by
      rw [real_inner_comm]; exact inner_pairKernel_self hne
    have h2 : -(rmax * pbar) ≤ (inner ℝ (relPos X α β τ) (tidal G m (X τ).1 α β γ) : ℝ) := by
      have a := abs_real_inner_le_norm (relPos X α β τ) (tidal G m (X τ).1 α β γ)
      have b : ‖relPos X α β τ‖ * ‖tidal G m (X τ).1 α β γ‖ ≤ rmax * pbar :=
        mul_le_mul hrb hpi (norm_nonneg _) ((norm_nonneg _).trans hrb)
      linarith [(abs_le.mp a).1]
    have h3 : 0 ≤ μ * ‖relPos X α β τ‖⁻¹ := by positivity
    have h4 := (abs_le.mp hE).1
    rw [inner_add_right, inner_smul_right, h1, real_inner_self_eq_norm_sq, hemin]
    unfold kEnergy at h4 ⊢
    nlinarith
  have hcont1 : Continuous fun s => (inner ℝ (relPos X α β s) (relVel X α β s) : ℝ) :=
    (continuous_relPos hX).inner (continuous_relVel hX)
  -- first monotonicity
  have hmono1 : MonotoneOn (fun s => (inner ℝ (relPos X α β s) (relVel X α β s) : ℝ) - emin * s)
      (Icc t₀ (t₀ + W)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (hcont1.sub (continuous_const.mul continuous_id)).continuousOn ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨Dv, -, hd⟩ := hder x (Ioo_subset_Icc_self hx)
      exact (hd.fun_sub ((hasDerivAt_id x).const_mul emin)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨Dv, hDv, hd⟩ := hder x (Ioo_subset_Icc_self hx)
      have := (hd.fun_sub ((hasDerivAt_id x).const_mul emin)).deriv
      simp only [id_eq, mul_one] at this
      rw [this]; linarith
  have hfirst : ∀ τ ∈ Icc t₀ (t₀ + W),
      c0 + emin * (τ - t₀) ≤ inner ℝ (relPos X α β τ) (relVel X α β τ) := by
    intro τ hτ
    have := hmono1 (left_mem_Icc.mpr (by linarith [H.hW])) hτ hτ.1
    simp only at this
    rw [← hc0] at this
    linarith
  refine ⟨hfirst t ht, ?_⟩
  have hd2 : ∀ x, HasDerivAt
      (fun s => ‖relPos X α β s‖ ^ 2 - 2 * c0 * (s - t₀) - emin * (s - t₀) ^ 2)
      (2 * (inner ℝ (relPos X α β x) (relVel X α β x) : ℝ) - 2 * c0 - emin * (2 * (x - t₀))) x := by
    intro x
    have h1 := (hasDerivAt_relPos (α := α) (β := β) hX x).norm_sq
    have h2 : HasDerivAt (fun s : ℝ => 2 * c0 * (s - t₀)) (2 * c0) x := by
      simpa using ((hasDerivAt_id x).sub_const t₀).const_mul (2 * c0)
    have h3 : HasDerivAt (fun s : ℝ => emin * (s - t₀) ^ 2) (emin * (2 * (x - t₀))) x := by
      have := (((hasDerivAt_id x).sub_const t₀).pow 2).const_mul emin
      simpa using this
    exact (h1.sub h2).sub h3
  have hmono2 : MonotoneOn
      (fun s => ‖relPos X α β s‖ ^ 2 - 2 * c0 * (s - t₀) - emin * (s - t₀) ^ 2)
      (Icc t₀ (t₀ + W)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (continuous_iff_continuousAt.2 fun x => (hd2 x).continuousAt).continuousOn
      (fun x _ => (hd2 x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hd2 x).deriv]
    have := hfirst x (Ioo_subset_Icc_self hx)
    linarith
  have := hmono2 (left_mem_Icc.mpr (by linarith [H.hW])) ht ht.1
  simp only [sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at this
  linarith

end CollinearScattering
