import CollinearScattering.MatchingStatements
import CollinearScattering.ShadowingSymmetry

/-!
# The mirrored window (S2)

`MatchingSpine.MirrorWindowStatement` is proved. The glued family `Qg` of a computed chain
(`ChainWindow.glue`) is replaced by its mirror image `symLin ∘ Qg θ`. The mirror symmetry is a
linear isometry of `ℝ⁶` that commutes with the field and fixes `L⁻` and `E⁺`, so admissibility
(`IsConnecting.sym`, `Transversal.sym`, `SlowApproach.sym`), joint continuity and the uniform entry
into both rest balls transfer, and the rotation changes sign (`rot_symLin`). Then
`ChainWindowFamily.window_of_family` gives the window family for the same boxes: it derives the
ends from ball entry and the boxes alone. The bracket `[A, B]` with integer `N` becomes
`[-B, -A]` with integer `-N`, at the opposite end of the window.

* `rot_symLin`: the rotation of the mirror curve.
* `mirrorWindow`: the statement.
-/

open Set Filter Topology Metric MeasureTheory

namespace CollinearScattering.MirrorWindow

open CollinearScattering CollinearScattering.Reduced CollinearScattering.ChainFamily
open CollinearScattering.ComputedCertificate CollinearScattering.EndToEnd

noncomputable section

/-- The rotation of the mirror curve is the opposite rotation. -/
theorem rot_symLin (Q : ℝ → Fin 6 → ℝ) :
    CertificateRanges.rot (fun t => symLin (Q t)) = -CertificateRanges.rot Q := by
  have h : ∀ t, symLin (Q t) 3 = -Q t 3 := fun t => by
    rw [symLin_apply]
    simp [symSign]
  unfold CertificateRanges.rot
  simp only [h, integral_neg]
  ring

lemma symLin_Lminus : symLin Lminus.toVec = Lminus.toVec := by
  rw [← toVec_sym, Lminus_sym]

lemma symLin_Eplus : symLin Eplus.toVec = Eplus.toVec := by
  rw [← toVec_sym, Eplus_sym]

lemma norm_symLin_sub (w p : Fin 6 → ℝ) (hp : symLin p = p) : ‖symLin w - p‖ = ‖w - p‖ := by
  conv_lhs => rw [← hp, ← map_sub, norm_symLin]

variable {A B : ℝ}

/-- **The mirrored window of a computed chain.** -/
theorem mirror_of_computed {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}
    (hB : ReducedShadow.Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE) (X : ComputedChain A B) :
    ∃ N : ℤ, ∃ θ₀ θ₁, θ₀ < θ₁ ∧ ∃ W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL
      (ℓE := ℓE) (LE := LE) (ρE := ρE) ΨE,
      (W.Δ θ₀ ≤ -B - N * (2 * Real.pi) ∧ -A - N * (2 * Real.pi) ≤ W.Δ θ₁) ∨
      (W.Δ θ₁ ≤ -B - N * (2 * Real.pi) ∧ -A - N * (2 * Real.pi) ≤ W.Δ θ₀) := by
  classical
  obtain ⟨qf, hqf⟩ := ChainWindow.exists_pieces X
  have hw : ∀ k ≤ X.K, -X.w k ≤ X.w k := fun k hk => by linarith [X.hw k hk]
  -- the joins (as in `ChainWindow.window_of_computed`)
  choose! sO hsO sI hsI hbox hsys using X.hjoin
  have hjq : ∀ k < X.K, qf k (sO k) = qf (k + 1) (sI k) := fun k hk => by
    rw [hqf k hk.le, hqf (k + 1) hk]
    exact ComputedInterval.orbit_eq_of_join _ _ (hsO k hk) (hsI k hk) (hbox k hk) (hsys k hk)
  obtain ⟨σin, hσin0, hσin⟩ : ∃ σin : ℕ → ℝ, σin 0 = -X.w 0 ∧ ∀ j, σin (j + 1) = sI j :=
    ⟨fun k => Nat.casesOn k (-X.w 0) sI, rfl, fun j => rfl⟩
  obtain ⟨σout, hσout⟩ : ∃ σout : ℕ → ℝ, ∀ k, σout k = if k < X.K then sO k else X.w k :=
    ⟨_, fun k => rfl⟩
  have hin : ∀ k ≤ X.K, σin k ∈ Icc (-X.w k) (X.w k) := by
    intro k hk
    rcases k with _ | j
    · rw [hσin0]; exact ⟨le_rfl, hw 0 (Nat.zero_le _)⟩
    · rw [hσin j]; exact hsI j hk
  have hout : ∀ k ≤ X.K, σout k ∈ Icc (-X.w k) (X.w k) := by
    intro k hk
    rw [hσout k]
    split_ifs with h
    · exact hsO k h
    · exact ⟨hw k hk, le_rfl⟩
  have hjoin : ∀ k < X.K, qf k (σout k) = qf (k + 1) (σin (k + 1)) := by
    intro k hk
    rw [hσout k, if_pos hk, hσin k]
    exact hjq k hk
  obtain ⟨Qg, hcont, hmem, hΔ, hQ0, hQK⟩ := ChainWindow.glue X hqf hin hout hjoin
  have hadm : ∀ θ ∈ Icc (0 : ℝ) (X.K + 1), ∃ ψ : ℝ → ℝ,
      IsConnecting (fun t => State.ofVec (Qg θ t)) ψ (CertificateRanges.rot (Qg θ)) ∧
      Transversal (fun t => State.ofVec (Qg θ t)) ∧
      SlowApproach (fun t => State.ofVec (Qg θ t)) := by
    intro θ hθ
    obtain ⟨k, hk, σ, hσ, he⟩ := hmem θ hθ
    rw [he, hqf k hk]
    exact ((X.F k hk).toExplicit.orbit_spec hσ).1
  have hpastB := ChainCommonEnds.window_past_ball X.K (fun k => Icc (-X.w k) (X.w k)) qf
    (fun k hk => by rw [hqf k hk]; exact ChainCommonEnds.past_ball _) hmem
  have hfutB := ChainCommonEnds.window_fut_ball X.K (fun k => Icc (-X.w k) (X.w k)) qf
    (fun k hk => by rw [hqf k hk]; exact ChainCommonEnds.fut_ball (hw k hk) _) hmem
  -- the mirror family
  set Qm : ℝ → ℝ → Fin 6 → ℝ := fun θ t => symLin (Qg θ t) with hQm
  have hrot : ∀ θ, CertificateRanges.rot (Qm θ) = -CertificateRanges.rot (Qg θ) :=
    fun θ => rot_symLin (Qg θ)
  have hadm' : ∀ θ ∈ Icc (0 : ℝ) (X.K + 1), ∃ ψ : ℝ → ℝ,
      IsConnecting (fun t => State.ofVec (Qm θ t)) ψ (CertificateRanges.rot (Qm θ)) ∧
      Transversal (fun t => State.ofVec (Qm θ t)) ∧
      SlowApproach (fun t => State.ofVec (Qm θ t)) := by
    intro θ hθ
    obtain ⟨ψ, hc, ht, hs⟩ := hadm θ hθ
    have e : (fun t => State.ofVec (Qm θ t)) = fun t => (State.ofVec (Qg θ t)).sym :=
      funext fun t => ofVec_symLin _
    rw [e, hrot θ]
    exact ⟨fun t => -ψ t, hc.sym, ht.sym, hs.sym⟩
  have hcont' : ContinuousOn (fun p : ℝ × ℝ => Qm p.1 p.2) (Icc (0 : ℝ) (X.K + 1) ×ˢ univ) :=
    symEquiv.continuous.comp_continuousOn hcont
  have hΔ' : ContinuousOn (fun θ => CertificateRanges.rot (Qm θ)) (Icc (0 : ℝ) (X.K + 1)) :=
    hΔ.neg.congr fun θ _ => hrot θ
  have hpastB' : ∀ r > 0, ∃ T ≤ (0 : ℝ), ∀ θ ∈ Icc (0 : ℝ) (X.K + 1), ∀ t ≤ T,
      ‖Qm θ t - Lminus.toVec‖ ≤ r := by
    intro r hr
    obtain ⟨T, hT, h⟩ := hpastB r hr
    refine ⟨T, hT, fun θ hθ t ht => ?_⟩
    rw [hQm, norm_symLin_sub _ _ symLin_Lminus]
    exact h θ hθ t ht
  have hfutB' : ∀ r > 0, ∃ T ≥ (0 : ℝ), ∀ θ ∈ Icc (0 : ℝ) (X.K + 1), ∀ t ≥ T,
      ‖Qm θ t - Eplus.toVec‖ ≤ r := by
    intro r hr
    obtain ⟨T, hT, h⟩ := hfutB r hr
    refine ⟨T, hT, fun θ hθ t ht => ?_⟩
    rw [hQm, norm_symLin_sub _ _ symLin_Eplus]
    exact h θ hθ t ht
  obtain ⟨W, hW⟩ := ChainWindowFamily.window_of_family hB (by positivity) hadm' hcont' hΔ'
    hpastB' hfutB'
  -- the bracket
  obtain ⟨N, hN⟩ := ChainWindow.branch X hqf hsO hsI hjq
  have e0 := hN 0 (Nat.zero_le _) (σin 0) (hin 0 (Nat.zero_le _))
  have eK := hN X.K le_rfl (σout X.K) (hout X.K le_rfl)
  refine ⟨-N, 0, (X.K : ℝ) + 1, by positivity, W, ?_⟩
  rw [hW, hW, hrot, hrot, hQ0, hQK]
  push_cast
  rcases X.hrange with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right
    constructor <;> linarith [e0.1, e0.2, eK.1, eK.2]
  · left
    constructor <;> linarith [e0.1, e0.2, eK.1, eK.2]

/-- **S2: the mirrored window.** -/
theorem mirrorWindow : MatchingSpine.MirrorWindowStatement :=
  by
  intro ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE A B hB hdGL hdGE C
  exact mirror_of_computed hB (C.toComputed hdGL hdGE)


end

end CollinearScattering.MirrorWindow
