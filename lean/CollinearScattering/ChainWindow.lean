import CollinearScattering.ChainWindowFamily

/-!
# The chain statement: assembly

`ChainFamily.ChainWindowStatement` is proved. The certified intervals of a final chain are glued
along the window `[0, K + 1]`: on `[k, k + 1]` the parameter runs affinely from the entrance
parameter of interval `k` to its exit parameter, and at the joins the two orbits are equal
(`ComputedInterval.orbit_eq_of_join`). The glued family is jointly continuous
(`ChainJoinContinuity.chain_window_cont`, `ChainJointContinuity.jointContinuity_of_sol`), its
rotation is continuous, its orbits are admissible, and it enters both rest balls uniformly
(`ChainCommonEnds`). `ChainWindowFamily.window_of_family` gives the window family.

For the bracket: on interval `k` the rotation is within the tail of the Lean sum, which differs
from the code's sum by `n_k 2π` (`piece_mod`); the printed enclosures put
`rot + n_k 2π` in `[plo k, phi k]`. At a join the rotations agree, and the window condition
`hwin` (`< 2π`) forces `n_k = n_{k+1}`. With `N = n_0` the range condition `hrange` gives the
bracket of `[A - 2πN, B - 2πN]` at the two ends of the window.

* `chainWindow`: the statement.
-/

open Set Filter Topology Metric

namespace CollinearScattering.ChainWindow

open CollinearScattering CollinearScattering.Reduced CollinearScattering.ChainFamily
open CollinearScattering.ComputedCertificate CollinearScattering.EndToEnd

noncomputable section

variable {A B : ℝ}

/-- The pieces of a computed chain as one total function of the interval index. -/
lemma exists_pieces (X : ComputedChain A B) : ∃ qf : ℕ → ℝ → ℝ → Fin 6 → ℝ,
    ∀ k (hk : k ≤ X.K), qf k = (X.F k hk).toExplicit.orbit := by
  classical
  exact ⟨fun k => if hk : k ≤ X.K then (X.F k hk).toExplicit.orbit else fun _ _ => 0,
    fun k hk => by simp only [dif_pos hk]⟩

/-- **One branch integer for the whole chain.** -/
theorem branch (X : ComputedChain A B) {qf : ℕ → ℝ → ℝ → Fin 6 → ℝ}
    (hqf : ∀ k (hk : k ≤ X.K), qf k = (X.F k hk).toExplicit.orbit)
    {sO sI : ℕ → ℝ} (hsO : ∀ k < X.K, sO k ∈ Icc (-X.w k) (X.w k))
    (hsI : ∀ k < X.K, sI k ∈ Icc (-X.w (k + 1)) (X.w (k + 1)))
    (hjq : ∀ k < X.K, qf k (sO k) = qf (k + 1) (sI k)) :
    ∃ N : ℤ, ∀ k ≤ X.K, ∀ σ ∈ Icc (-X.w k) (X.w k),
      X.plo k ≤ CertificateRanges.rot (qf k σ) + N * (2 * Real.pi) ∧
        CertificateRanges.rot (qf k σ) + N * (2 * Real.pi) ≤ X.phi k := by
  have hn : ∀ k ≤ X.K, ∃ n : ℤ, ∀ σ ∈ Icc (-X.w k) (X.w k),
      X.plo k ≤ CertificateRanges.rot (qf k σ) + n * (2 * Real.pi) ∧
        CertificateRanges.rot (qf k σ) + n * (2 * Real.pi) ≤ X.phi k := by
    intro k hk
    have hne : (Icc (-X.w k) (X.w k)).Nonempty := ⟨X.w k, by linarith [X.hw k hk], le_rfl⟩
    obtain ⟨n, hn⟩ := (X.F k hk).toExplicit.piece_mod isPreconnected_Icc hne
    refine ⟨n, fun σ hσ => ?_⟩
    have h1 := (X.F k hk).toExplicit.enclosure hσ
    have h2 := hn σ hσ
    have h3 := X.henc k hk σ hσ
    rw [← ComputedInterval.toExplicit_codeSum, ← ComputedInterval.toExplicit_tail] at h3
    rw [hqf k hk]
    rw [abs_le] at h1
    constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
  choose! n hnk using hn
  have hconst : ∀ k ≤ X.K, n k = n 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hjK : j < X.K := hj
      rw [← ih hjK.le]
      have a1 := hnk j hjK.le (sO j) (hsO j hjK)
      have a2 := hnk (j + 1) hj (sI j) (hsI j hjK)
      rw [← hjq j hjK] at a2
      have hwin := X.hwin j hjK
      have m1 := le_max_left (X.phi j) (X.phi (j + 1))
      have m2 := le_max_right (X.phi j) (X.phi (j + 1))
      have m3 := min_le_left (X.plo j) (X.plo (j + 1))
      have m4 := min_le_right (X.plo j) (X.plo (j + 1))
      have hpi := Real.pi_pos
      have u1 : ((n (j + 1) - n j : ℤ) : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
        push_cast; nlinarith
      have u2 : ((n j - n (j + 1) : ℤ) : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
        push_cast; nlinarith
      have v1 := lt_of_mul_lt_mul_right u1 (by positivity)
      have v2 := lt_of_mul_lt_mul_right u2 (by positivity)
      have w1 : n (j + 1) - n j < 1 := by exact_mod_cast v1
      have w2 : n j - n (j + 1) < 1 := by exact_mod_cast v2
      omega
  exact ⟨n 0, fun k hk σ hσ => by rw [← hconst k hk]; exact hnk k hk σ hσ⟩

/-- **The glued window of a computed chain.** -/
theorem glue (X : ComputedChain A B) {qf : ℕ → ℝ → ℝ → Fin 6 → ℝ}
    (hqf : ∀ k (hk : k ≤ X.K), qf k = (X.F k hk).toExplicit.orbit)
    {σin σout : ℕ → ℝ} (hin : ∀ k ≤ X.K, σin k ∈ Icc (-X.w k) (X.w k))
    (hout : ∀ k ≤ X.K, σout k ∈ Icc (-X.w k) (X.w k))
    (hjoin : ∀ k < X.K, qf k (σout k) = qf (k + 1) (σin (k + 1))) :
    ∃ Qg : ℝ → ℝ → Fin 6 → ℝ,
      ContinuousOn (fun p : ℝ × ℝ => Qg p.1 p.2) (Icc (0 : ℝ) (X.K + 1) ×ˢ univ) ∧
      (∀ θ ∈ Icc (0 : ℝ) (X.K + 1), ∃ k ≤ X.K, ∃ σ ∈ Icc (-X.w k) (X.w k), Qg θ = qf k σ) ∧
      ContinuousOn (fun θ => CertificateRanges.rot (Qg θ)) (Icc (0 : ℝ) (X.K + 1)) ∧
      Qg 0 = qf 0 (σin 0) ∧ Qg ((X.K : ℝ) + 1) = qf X.K (σout X.K) := by
  have hne : ∀ k ≤ X.K, (Icc (-X.w k) (X.w k)).Nonempty := fun k hk =>
    ⟨X.w k, by linarith [X.hw k hk], le_rfl⟩
  have hq : ∀ k ≤ X.K, ContinuousOn (fun p : ℝ × ℝ => qf k p.1 p.2)
      (Icc (-X.w k) (X.w k) ×ˢ univ) := by
    intro k hk
    rw [hqf k hk]
    refine ChainJointContinuity.jointContinuity_of_sol
      (fun σ hσ => ((X.F k hk).toExplicit.orbit_spec hσ).1.choose_spec.1.sol) ?_
    refine ((X.F k hk).toExplicit.hxc 0 (Nat.zero_le _)).congr fun σ hσ => ?_
    obtain ⟨-, hpast, -, -⟩ := (X.F k hk).toExplicit.orbit_spec hσ
    show (X.F k hk).toExplicit.orbit σ 0 = (X.F k hk).toExplicit.x σ 0
    rw [hpast 0 le_rfl, (X.F k hk).toExplicit.hx₀ σ hσ]
  have hqr : ∀ k ≤ X.K, ContinuousOn
      (fun p : ℝ × Unit => CertificateRanges.rot (qf k p.1)) (Icc (-X.w k) (X.w k) ×ˢ univ) := by
    intro k hk
    rw [hqf k hk]
    exact ((X.F k hk).toExplicit.continuousOn_rot (hne k hk)).comp continuousOn_fst
      fun p hp => hp.1
  have H := ChainJoinContinuity.chain_window_cont X.K X.w qf hq σin σout hin hout hjoin
  have HΔ := ChainJoinContinuity.chain_window_cont X.K X.w
    (fun k σ (_ : Unit) => CertificateRanges.rot (qf k σ)) hqr σin σout hin hout
    (fun k hk => by funext u; rw [hjoin k hk])
  refine ⟨_, H.1, H.2, ?_, ?_, ?_⟩
  · exact HΔ.1.comp (f := fun θ : ℝ => (θ, ()))
      (continuousOn_id.prodMk continuousOn_const) fun θ hθ => ⟨hθ, mem_univ _⟩
  · simp
  · have hfl : ⌊((X.K : ℝ) + 1)⌋₊ = X.K + 1 := by
      have := Nat.floor_natCast (R := ℝ) (X.K + 1)
      push_cast at this
      exact this
    show qf (min X.K ⌊((X.K : ℝ) + 1)⌋₊) _ = _
    simp only [hfl, min_eq_left (Nat.le_succ X.K)]
    congr 1
    ring

/-- **The window of a computed chain.** -/
theorem window_of_computed {ℓL LL ρL : ℝ} {ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3}
    {ℓE LE ρE : ℝ} {ΦE : EulerFrame.E2 → EulerFrame.E4} {ΨE : EulerFrame.E4 → EulerFrame.E2}
    (hB : ReducedShadow.Boxes ℓL LL ρL ΦL ΨL ℓE LE ρE ΦE ΨE) (X : ComputedChain A B) :
    ∃ N : ℤ, ∃ θ₀ θ₁, θ₀ < θ₁ ∧ ∃ W : WindowFamily θ₀ θ₁ (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL
      (ℓE := ℓE) (LE := LE) (ρE := ρE) ΨE,
      (W.Δ θ₀ ≤ A - N * (2 * Real.pi) ∧ B - N * (2 * Real.pi) ≤ W.Δ θ₁) ∨
      (W.Δ θ₁ ≤ A - N * (2 * Real.pi) ∧ B - N * (2 * Real.pi) ≤ W.Δ θ₀) := by
  classical
  obtain ⟨qf, hqf⟩ := exists_pieces X
  have hw : ∀ k ≤ X.K, -X.w k ≤ X.w k := fun k hk => by linarith [X.hw k hk]
  -- the joins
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
  obtain ⟨Qg, hcont, hmem, hΔ, hQ0, hQK⟩ := glue X hqf hin hout hjoin
  -- admissibility
  have hadm : ∀ θ ∈ Icc (0 : ℝ) (X.K + 1), ∃ ψ : ℝ → ℝ,
      IsConnecting (fun t => State.ofVec (Qg θ t)) ψ (CertificateRanges.rot (Qg θ)) ∧
      Transversal (fun t => State.ofVec (Qg θ t)) ∧
      SlowApproach (fun t => State.ofVec (Qg θ t)) := by
    intro θ hθ
    obtain ⟨k, hk, σ, hσ, he⟩ := hmem θ hθ
    rw [he, hqf k hk]
    exact ((X.F k hk).toExplicit.orbit_spec hσ).1
  -- uniform entries
  have hpastB := ChainCommonEnds.window_past_ball X.K (fun k => Icc (-X.w k) (X.w k)) qf
    (fun k hk => by rw [hqf k hk]; exact ChainCommonEnds.past_ball _) hmem
  have hfutB := ChainCommonEnds.window_fut_ball X.K (fun k => Icc (-X.w k) (X.w k)) qf
    (fun k hk => by rw [hqf k hk]; exact ChainCommonEnds.fut_ball (hw k hk) _) hmem
  obtain ⟨W, hW⟩ := ChainWindowFamily.window_of_family hB (by positivity) hadm hcont hΔ
    hpastB hfutB
  -- the bracket
  obtain ⟨N, hN⟩ := branch X hqf hsO hsI hjq
  have e0 := hN 0 (Nat.zero_le _) (σin 0) (hin 0 (Nat.zero_le _))
  have eK := hN X.K le_rfl (σout X.K) (hout X.K le_rfl)
  refine ⟨N, 0, (X.K : ℝ) + 1, by positivity, W, ?_⟩
  rw [hW, hW, hQ0, hQK]
  rcases X.hrange with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    constructor <;> linarith [e0.1, e0.2, eK.1, eK.2]
  · right
    constructor <;> linarith [e0.1, e0.2, eK.1, eK.2]

/-- **The chain statement.** -/
theorem chainWindow {ℓL LL ρL : ℝ} (ΦL ΨL : LagrangeFrame.E3 → LagrangeFrame.E3)
    {ℓE LE ρE : ℝ} (ΦE : EulerFrame.E2 → EulerFrame.E4) (ΨE : EulerFrame.E4 → EulerFrame.E2)
    (A B : ℝ) :
    ChainWindowStatement (ℓL := ℓL) (LL := LL) (ρL := ρL) ΦL ΨL (ℓE := ℓE) (LE := LE)
      (ρE := ρE) ΦE ΨE A B := fun hB hdGL hdGE C =>
  window_of_computed hB (C.toComputed hdGL hdGE)

end

end CollinearScattering.ChainWindow
