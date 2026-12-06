import CollinearScattering.CircleCover
import CollinearScattering.AdmissibleCertificate

/-!
# From per-interval certificates to the range statement `hchain` of one chain

`CircleCover.rotationCoverageMod_of_six_ranges` needs, for each of the six computed ranges `c`,

    `hchain c : ∃ N : ℤ, ∀ y ∈ Icc (chainLo c) (chainHi c), y - N * (2π) ∈ closure AdmissibleRotations`.

This file derives it from the per-interval certificates: it supplies the theorem
(`chain_range`, `chain_hchain`) and its combination over the six ranges
(`rotationCoverageMod_of_certificates`). The proof is `chain_values_mod` (ChainGluing.lean); the
hypotheses are, one by one, what the computation provides.

## The hypotheses and their sources

A chain is a list of parameter intervals `k = 0, …, K` (for a combined chain such as
`a_minus_bridge`, `f1 = f1_dn reversed + f1_up`, the list of both, joined at the shared first
interval; for `a_plus` only intervals 1 to 129, so `K = 128`). Fix a topological space `E` of
orbits (for instance node tuples of the fixed layout of `verify_chain.py`, or connecting orbits up
to time shift) and a function `Δ : E → ℝ`, the rotation of an orbit.

* `hP`, `hne`: the piece `P k ⊆ E` of interval `k` is preconnected and nonempty. In the verifier
  `P k` is the image of the parameter interval `σ ∈ [-w, w]` under the solution map of the Krawczyk
  test (unique solution in the box for each `σ`, continuous in `σ`; `family.py`, `krawczyk.py`).
  In this file `E` is an arbitrary topological space.
* `hjoin`: consecutive pieces share an orbit. `verify_chain.py` ("joined to the previous
  one"); for separately driven chains `combine_chains.py`.
* `hΔ`: `Δ` is continuous on the union of the pieces. This is a hypothesis of `chain_range`
  without numerical content; the Lean input for it is `rotation_sub_le`
  (RotationContinuity.lean), which needs `LipschitzOnWith K fieldVec S` on a set `S` containing
  the pieces.
* `hcert`: for every orbit `x ∈ P k` there is a curve `Q` with
  - `IsConnecting`, `Transversal`, `SlowApproach` for `Q` with rotation `∫_{(0,∞)} Q·3 + ∫_{(-∞,0]} Q·3`:
    the first three conclusions of `Reduced.admissible_of_certificate` (AdmissibleCertificate.lean),
    applied to the certificate data of interval `k` at the parameter of `x` (the scalar
    and end hypotheses are checked by the LEAN_SLOPE pass of the verifier; `hnd` on the
    Levi-Civita pieces is treated in `CertificateChart.lean`, and the chart identity is proved in
    `ChartIdentities.lean`);
  - `Δ x` equal to that rotation: the meaning of `Δ` (and at a joined orbit, the statement that both
    certificates describe the same orbit, whose rotation does not depend on the time origin);
  - `|rotation - S k x| ≤ T k x`: the conclusion of `Reduced.rotation_enclosure`
    (RotationEnclosure.lean), where `S k x = ∑ i, ∫_0^{d i} γ i t 3` is the sum of the Lean angle
    increments over the certified pieces and `T k x` is the tail bound
    `K₁ (1 + L₁) ‖u₁ 0‖ / (a₁ - ℓ₁ - ℓ₁ L₁) + K₂ (1 + L₂) ‖s₂ 0‖ / (b₂ - ℓ₂ - ℓ₂ L₂)`
    (`tails` in `run_family.py`, `verify_chain.py`).
* `hmod` (the one hypothesis about branches, one per chain): on each piece the angle that the code
  encloses, `c k x` (the sum of the per-segment angles `psi`, an argument on the branch fixed by the
  references `argc` of interval `k`, `krawczyk.py`), differs from the Lean sum `S k x` by
  one integer multiple of `2π` on the whole piece. On the S-chart segments the two increments are
  equal; on the 20 Levi-Civita segments they agree modulo `2π`, and the integer is constant on
  the piece if the branch stays fixed over the box (`BranchInteger.lean`). `hmod_of_pointwise` reduces it to the pointwise relation plus continuity of
  `c k - S k` on the piece. Only one integer per piece is assumed; the verifier's branch check
  `hwin` then makes it one integer per chain.
* `henc`: `lo k ≤ c k x - T k x` and `c k x + T k x ≤ hi k`: the printed enclosure
  `rotation in [plo, phi]` of interval `k`, `plo = sum(psi lo) - 1e-12 - tails`,
  `phi = sum(psi hi) + 1e-12 + tails` over the hull of `σ` (`verify_chain.py`); the floating
  sum is also computed with directed rounding.
* `hwin`: at each joint `max (hi k) (hi (k+1)) - min (lo k) (lo (k+1)) < 2π`: "same branch of the
  angle" (`verify_chain.py`, `< 6.0`).
* range (`chain_hchain`, `rotationCoverageMod_of_certificates`): the computed range lies in
  `[hi 0, lo K]` or in `[hi K, lo 0]` (`verify_chain.py`); for the
  six ranges of `CircleCover` these are the scalar inequalities between `chainLo c`, `chainHi c` and
  the first and last enclosures (`runs/*.rat_verify.out`).

## Results

* `hmod_of_pointwise`: one integer per piece from the pointwise relation and continuity.
* `chain_range`: one integer `N` for the chain such that `y - 2πN` is an admissible rotation for
  every `y` in `[hi 0, lo K] ∪ [hi K, lo 0]`.
* `chain_hchain`: the form of `hchain` for one chain.
* `ChainCertificate`: the hypotheses of `chain_range` bundled; `rotationCoverageMod_of_certificates`:
  six such chains with the range inequalities give `RotationCoverageMod`.
-/

namespace CollinearScattering.CertificateRanges

open Set Real MeasureTheory

/-- **The integer of a piece.** If `f - g` is continuous on a preconnected nonempty set and is an
integer multiple of `2π` at every point, it is the same multiple on the whole set. -/
theorem hmod_of_pointwise {E : Type*} [TopologicalSpace E] {P : Set E} (hP : IsPreconnected P)
    (hne : P.Nonempty) {f g : E → ℝ} (hc : ContinuousOn (fun x => f x - g x) P)
    (hpt : ∀ x ∈ P, ∃ n : ℤ, f x = g x + n * (2 * π)) :
    ∃ n : ℤ, ∀ x ∈ P, f x = g x + n * (2 * π) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨n, hn⟩ := hpt x₀ hx₀
  have hint : ∀ x ∈ P, ∃ m : ℤ, (fun x => f x - g x) x = m * (2 * π) := by
    intro x hx
    obtain ⟨m, hm⟩ := hpt x hx
    exact ⟨m, by simp only; linarith only [hm]⟩
  refine ⟨n, fun x hx => ?_⟩
  have h := const_of_int_mul hP hc (by positivity) hint x hx x₀ hx₀
  linarith only [h, hn]

/-- The rotation `∫_{(0,∞)} Q·3 + ∫_{(-∞,0]} Q·3` of a curve, the angle in the conclusions of
`admissible_of_certificate` and `rotation_enclosure`. -/
noncomputable def rot (Q : ℝ → Fin 6 → ℝ) : ℝ :=
  (∫ τ in Ioi 0, Q τ 3) + ∫ τ in Iic 0, Q τ 3

/-- What one certificate gives for one orbit `x` of a piece: a curve `Q` that is an admissible
connecting orbit with rotation `rot Q` (the conclusion of `admissible_of_certificate`), whose
rotation is `Δ x`, and whose rotation is within `T` of the Lean segment sum `S` (the conclusion of
`rotation_enclosure`). -/
def CertifiedAt (Δ S T : ℝ) : Prop :=
  ∃ (Q : ℝ → Fin 6 → ℝ) (ψ : ℝ → ℝ),
    Reduced.IsConnecting (fun t => Reduced.State.ofVec (Q t)) ψ (rot Q) ∧
    Reduced.Transversal (fun t => Reduced.State.ofVec (Q t)) ∧
    Reduced.SlowApproach (fun t => Reduced.State.ofVec (Q t)) ∧
    Δ = rot Q ∧ |rot Q - S| ≤ T

lemma CertifiedAt.mem {Δ S T : ℝ} (h : CertifiedAt Δ S T) : Δ ∈ Reduced.AdmissibleRotations := by
  obtain ⟨Q, ψ, hc, ht, hs, he, -⟩ := h
  rw [he]
  exact Reduced.mem_admissibleRotations hc ht hs

lemma CertifiedAt.abs_le {Δ S T : ℝ} (h : CertifiedAt Δ S T) : |Δ - S| ≤ T := by
  obtain ⟨Q, ψ, -, -, -, he, hb⟩ := h
  rw [he]
  exact hb

/-- **One chain of certified intervals gives one range of admissible rotations, up to one
integer.** The hypotheses are listed in the header of the file with the verifier check or Lean
theorem that supplies each. -/
theorem chain_range {E : Type*} [TopologicalSpace E] (K : ℕ) (P : ℕ → Set E)
    -- the pieces and the joins
    (hP : ∀ k ≤ K, IsPreconnected (P k)) (hne : ∀ k ≤ K, (P k).Nonempty)
    (hjoin : ∀ k < K, (P k ∩ P (k + 1)).Nonempty)
    -- the rotation, continuous on the union (`rotation_sub_le`)
    (Δ : E → ℝ) (hΔ : ContinuousOn Δ (⋃ k ∈ Iic K, P k))
    -- `admissible_of_certificate` and `rotation_enclosure`, orbit by orbit
    (S T : ℕ → E → ℝ) (hcert : ∀ k ≤ K, ∀ x ∈ P k, CertifiedAt (Δ x) (S k x) (T k x))
    -- the branch: the code's angle is the Lean segment sum plus one multiple of `2π` per piece
    (c : ℕ → E → ℝ) (hmod : ∀ k ≤ K, ∃ n : ℤ, ∀ x ∈ P k, c k x = S k x + n * (2 * π))
    -- the printed enclosures and the branch check at the joints
    (lo hi : ℕ → ℝ) (henc : ∀ k ≤ K, ∀ x ∈ P k, lo k ≤ c k x - T k x ∧ c k x + T k x ≤ hi k)
    (hwin : ∀ k < K, max (hi k) (hi (k + 1)) - min (lo k) (lo (k + 1)) < 2 * π) :
    ∃ N : ℤ, ∀ y ∈ Icc (hi 0) (lo K) ∪ Icc (hi K) (lo 0),
      y - N * (2 * π) ∈ Reduced.AdmissibleRotations := by
  choose! n hn using hmod
  -- the enclosed angle of `chain_values_mod`: the rotation shifted by the integer of the piece
  have henc' : ∀ k ≤ K, ∀ x ∈ P k, Δ x + (n k : ℝ) * (2 * π) ∈ Icc (lo k) (hi k) := by
    intro k hk x hx
    have h1 := hn k hk x hx
    have h2 := abs_le.mp (hcert k hk x hx).abs_le
    have h3 := henc k hk x hx
    constructor
    · linarith only [h1, h2.1, h2.2, h3.1]
    · linarith only [h1, h2.1, h2.2, h3.2]
  have he : ∀ k ≤ K, ContinuousOn (fun x => Δ x + (n k : ℝ) * (2 * π)) (P k) := by
    intro k hk
    refine (hΔ.mono fun x hx => ?_).add continuousOn_const
    exact mem_iUnion₂.mpr ⟨k, mem_Iic.mpr hk, hx⟩
  obtain ⟨N, -, h1, h2⟩ := chain_values_mod K P hP hne hjoin Δ hΔ
    (fun k x => Δ x + (n k : ℝ) * (2 * π)) he (fun k _ x _ => ⟨n k, rfl⟩) lo hi henc' hwin
  refine ⟨N, fun y hy => ?_⟩
  have hy' : y ∈ (fun x => Δ x + N * (2 * π)) '' (⋃ k ∈ Iic K, P k) := by
    rcases hy with hy | hy
    · exact h1 hy
    · exact h2 hy
  obtain ⟨x, hx, rfl⟩ := hy'
  obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
  have e : Δ x + (N : ℝ) * (2 * π) - N * (2 * π) = Δ x := by ring
  rw [e]
  exact (hcert k (mem_Iic.mp hk) x hxk).mem

/-- **The form of `hchain` for one chain.** If the range `[A, B]` lies in `[hi 0, lo K]` or in
`[hi K, lo 0]`, one integer `N` moves all of it into the closure of the admissible
rotations. -/
theorem chain_hchain {E : Type*} [TopologicalSpace E] (K : ℕ) (P : ℕ → Set E)
    (hP : ∀ k ≤ K, IsPreconnected (P k)) (hne : ∀ k ≤ K, (P k).Nonempty)
    (hjoin : ∀ k < K, (P k ∩ P (k + 1)).Nonempty)
    (Δ : E → ℝ) (hΔ : ContinuousOn Δ (⋃ k ∈ Iic K, P k))
    (S T : ℕ → E → ℝ) (hcert : ∀ k ≤ K, ∀ x ∈ P k, CertifiedAt (Δ x) (S k x) (T k x))
    (c : ℕ → E → ℝ) (hmod : ∀ k ≤ K, ∃ n : ℤ, ∀ x ∈ P k, c k x = S k x + n * (2 * π))
    (lo hi : ℕ → ℝ) (henc : ∀ k ≤ K, ∀ x ∈ P k, lo k ≤ c k x - T k x ∧ c k x + T k x ≤ hi k)
    (hwin : ∀ k < K, max (hi k) (hi (k + 1)) - min (lo k) (lo (k + 1)) < 2 * π)
    (A B : ℝ) (hAB : (hi 0 ≤ A ∧ B ≤ lo K) ∨ (hi K ≤ A ∧ B ≤ lo 0)) :
    ∃ N : ℤ, ∀ y ∈ Icc A B, y - N * (2 * π) ∈ closure Reduced.AdmissibleRotations := by
  obtain ⟨N, hN⟩ := chain_range K P hP hne hjoin Δ hΔ S T hcert c hmod lo hi henc hwin
  refine ⟨N, fun y hy => subset_closure (hN y ?_)⟩
  rcases hAB with h | h
  · exact Or.inl ⟨le_trans h.1 hy.1, le_trans hy.2 h.2⟩
  · exact Or.inr ⟨le_trans h.1 hy.1, le_trans hy.2 h.2⟩

/-- The hypotheses of `chain_range` for one chain, bundled (see the header for their sources). -/
structure ChainCertificate (E : Type*) [TopologicalSpace E] where
  K : ℕ
  P : ℕ → Set E
  hP : ∀ k ≤ K, IsPreconnected (P k)
  hne : ∀ k ≤ K, (P k).Nonempty
  hjoin : ∀ k < K, (P k ∩ P (k + 1)).Nonempty
  rotation : E → ℝ
  hΔ : ContinuousOn rotation (⋃ k ∈ Iic K, P k)
  S : ℕ → E → ℝ
  T : ℕ → E → ℝ
  hcert : ∀ k ≤ K, ∀ x ∈ P k, CertifiedAt (rotation x) (S k x) (T k x)
  c : ℕ → E → ℝ
  hmod : ∀ k ≤ K, ∃ n : ℤ, ∀ x ∈ P k, c k x = S k x + n * (2 * π)
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  henc : ∀ k ≤ K, ∀ x ∈ P k, lo k ≤ c k x - T k x ∧ c k x + T k x ≤ hi k
  hwin : ∀ k < K, max (hi k) (hi (k + 1)) - min (lo k) (lo (k + 1)) < 2 * π

/-- **Rotation coverage from six certified chains.** If chain `C c` carries the range
`[chainLo c, chainHi c]` of `CircleCover` (the scalar inequalities `hrange` against its first and
last enclosures), rotation coverage holds modulo full turns. -/
theorem rotationCoverageMod_of_certificates {E : Fin 6 → Type*} [∀ c, TopologicalSpace (E c)]
    (C : ∀ c, ChainCertificate (E c))
    (hrange : ∀ c, ((C c).hi 0 ≤ CircleCover.chainLo c ∧ CircleCover.chainHi c ≤ (C c).lo (C c).K)
      ∨ ((C c).hi (C c).K ≤ CircleCover.chainLo c ∧ CircleCover.chainHi c ≤ (C c).lo 0)) :
    RotationCoverageMod :=
  CircleCover.rotationCoverageMod_of_six_ranges fun c =>
    chain_hchain (C c).K (C c).P (C c).hP (C c).hne (C c).hjoin (C c).rotation (C c).hΔ (C c).S (C c).T
      (C c).hcert (C c).c (C c).hmod (C c).lo (C c).hi (C c).henc (C c).hwin _ _ (hrange c)

end CollinearScattering.CertificateRanges
