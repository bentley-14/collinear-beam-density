import CollinearScattering.FinalCertificate

/-!
# The data of one certified interval without the transversality field

`FinalCore I` is `FinalCertificate.FinalInterval I` without the fields `Λ₁ Λ₂ hnd`: the same
fields, in the same order, with the same statements as in `FinalCertificate.lean`.
`HndFinal.lean` proves `hnd` from these fields and the finite shooting hypothesis, and builds the
`FinalInterval`.
-/

namespace CollinearScattering.FinalCertificate

open Set
open scoped NNReal
open CollinearScattering.Reduced CollinearScattering.CertificateChart
  CollinearScattering.BranchInteger CollinearScattering.EndToEnd
  CollinearScattering.EndToEndContinuity CollinearScattering.ComputedCertificate
  CollinearScattering.JoinAndPieces

/-- **One certified interval without the transversality field**: the fields of `FinalInterval`
other than `Λ₁ Λ₂ hnd`. -/
structure FinalCore (I : Set ℝ) where
  -- radii and slopes (V)
  ρ₁ : ℝ
  ρ₂ : ℝ
  L₁ : ℝ
  L₂ : ℝ
  hρ₁ : 0 ≤ ρ₁
  hR₁ : ρ₁ ≤ 1 / 1000000
  hρ₂ : 0 ≤ ρ₂
  hR₂ : ρ₂ ≤ 1 / 1000000
  hL₁lo : (63 / 100) * CertificateExplicit.ellL ρ₁ ≤ L₁
  hL₁hi : L₁ ≤ 1
  hL₂lo : (377 / 1000) * CertificateExplicit.ellE ρ₂ ≤ L₂
  hL₂hi : L₂ ≤ 1
  -- the layout
  N : ℕ
  lc : ℕ → Bool
  h0 : lc 0 = false
  hN : lc N = false
  T : ℕ → ℝ
  g : ℕ → ℂ
  kb : ℕ → ℤ
  -- the nodes (V)
  x : ℝ → ℕ → Fin 6 → ℝ
  ynode : ℝ → ℕ → Fin 6 → ℝ
  -- segments in the chart of red.py (layout dR; V)
  dR : ℕ → ℝ
  γR : ℝ → ℕ → ℝ → Fin 6 → ℝ
  hsegR : ∀ σ ∈ I, ∀ i < N, lc i = false →
    0 ≤ dR i ∧ Glue.SolOn fieldVec (γR σ i) (Icc 0 (dR i)) ∧ γR σ i 0 = x σ i ∧
      γR σ i (dR i) = x σ (i + 1)
  hregR : ∀ σ ∈ I, ∀ i < N, lc i = false → ∀ t ∈ Icc 0 (dR i), (State.ofVec (γR σ i t)).Regular
  -- Levi-Civita segments (V)
  y : ℝ → ℕ → ℝ → Fin 6 → ℝ
  J : ℝ → ℕ → Set ℝ
  hLC : ∀ σ ∈ I, ∀ i < N, lc i = true →
    LCFlow pair23 (y σ i) (J σ i) (T i) ∧ y σ i 0 = ynode σ i
  hG0 : ∀ σ ∈ I, ∀ i < N, lc i = true → GLC (y σ i 0) = 0
  hLp : ∀ σ ∈ I, ∀ i < N, lc i = true → ∀ s ∈ J σ i, Lp (y σ i s) ≠ 0
  hxLC : ∀ σ ∈ I, ∀ i < N, lc i = true →
    x σ i = fromLC pair23 (y σ i 0) ∧ x σ (i + 1) = fromLC pair23 (y σ i (T i))
  -- the end rows at the Lagrange collision point (V)
  hball₁ : ∀ σ ∈ I, RadiusLminus.frame (x σ 0 - Lminus.toVec)
    ∈ Metric.closedBall (0 : RadiusLminus.E3 × RadiusLminus.E3) ρ₁
  hrow₁ : ∀ σ ∈ I,
    (RadiusLminus.frame (x σ 0 - Lminus.toVec)).2 0
        = PhiL hρ₁ hR₁ (RadiusLminus.frame (x σ 0 - Lminus.toVec)).1 0 ∧
      (RadiusLminus.frame (x σ 0 - Lminus.toVec)).2 1
        = PhiL hρ₁ hR₁ (RadiusLminus.frame (x σ 0 - Lminus.toVec)).1 1
  -- the end rows at the Euler ejection point (V)
  hball₂ : ∀ σ ∈ I, RadiusEplus.frame (x σ N - Eplus.toVec)
    ∈ Metric.closedBall (0 : RadiusEplus.E2 × RadiusEplus.E4) ρ₂
  hrow₂ : ∀ σ ∈ I, (RadiusEplus.frame (x σ N - Eplus.toVec)).1 0
    = PsiE hρ₂ hR₂ (RadiusEplus.frame (x σ N - Eplus.toVec)).2 0
  -- the slow cone at the last node (V)
  hslow : ∀ σ ∈ I, ‖CertificateExplicit.πr (RadiusEplus.frame (x σ N - Eplus.toVec)).2‖
    ≤ ‖CertificateExplicit.πp (RadiusEplus.frame (x σ N - Eplus.toVec)).2‖
  hp0 : ∀ σ ∈ I, CertificateExplicit.πp (RadiusEplus.frame (x σ N - Eplus.toVec)).2 ≠ 0
  -- the compact set of the pieces (layout n δ B; V)
  n : ℝ
  δ : ℝ
  B : ℝ
  hδ : 0 < δ
  hSR : ∀ σ ∈ I, ∀ i < N, lc i = false → ∀ t ∈ Icc 0 (dR i), γR σ i t ∈ Clustering.Kset n δ B
  hSL : ∀ σ ∈ I, ∀ i < N, lc i = true → ∀ s ∈ Icc 0 (T i),
    fromLC pair23 (y σ i s) ∈ Clustering.Kset n δ B
  -- the code's angle (layout code; V)
  code : ℝ → ℕ → ℝ
  hRR : ∀ σ ∈ I, ∀ i < N, lc i = false → lc (i + 1) = false →
    code σ i = ∫ t in (0 : ℝ)..dR i, γR σ i t 3
  hRL : ∀ σ ∈ I, ∀ i < N, lc i = false → lc (i + 1) = true →
    0 < (D2 pair23 (x σ (i + 1)) * (starRingEnd ℂ) (g i)).re ∧
    code σ i = (∫ t in (0 : ℝ)..dR i, γR σ i t 3)
      + codeArg (g i) (kb i) (D2 pair23 (x σ (i + 1)))
  hLL : ∀ σ ∈ I, ∀ i < N, lc i = true → lc (i + 1) = true →
    y σ i (T i) = ynode σ (i + 1) ∧ code σ i = ∫ s in (0 : ℝ)..T i, codeIntegrand (y σ i s)
  hLR : ∀ σ ∈ I, ∀ i < N, lc i = true → lc (i + 1) = false →
    0 < (E1 pair23 (y σ i (T i)) * (starRingEnd ℂ) (g i)).re ∧
    code σ i = (∫ s in (0 : ℝ)..T i, codeIntegrand (y σ i s))
      + codeArg (g i) (kb i) (E1 pair23 (y σ i (T i)))
  -- the verifier's boxes and the data of its system (layout)
  blo : ℕ → Fin 6 → ℝ
  bhi : ℕ → Fin 6 → ℝ
  xh : ℕ → Fin 6 → ℝ
  th : ℕ → Fin 6 → ℝ
  t2h : ℕ → Fin 6 → ℝ
  rad : ℕ → Fin 6 → ℝ
  mid : Fin (N + 1)
  vhat : ℝ
  sval : ℝ
  dvec : Fin 6 → ℝ
  -- the Krawczyk test (V)
  hBR : ∀ j ≤ N, lc j = false → Icc (blo j) (bhi j) ⊆ UR
  hBL : ∀ j ≤ N, lc j = true → Icc (blo j) (bhi j) ⊆ UL
  hexR : ∀ i < N, lc i = false → ∃ S, IsCompact S ∧ S ⊆ UR ∧
    ∀ p ∈ Icc (blo i) (bhi i), ∃ γ, FlowSpec fieldVec (dR i) S p γ
  hexL : ∀ i < N, lc i = true → ∃ S, IsCompact S ∧ S ⊆ UL ∧
    ∀ p ∈ Icc (blo i) (bhi i), ∃ γ, FlowSpec fieldLC (T i) S p γ
  hin : ∀ σ ∈ I, ∀ j ≤ N, node lc x ynode σ j ∈ Icc (blo j) (bhi j) ∧
    ∀ c, |node lc x ynode σ j c - (xh j c + σ * th j c + σ ^ 2 * t2h j c)| ≤ rad j c
  hGR : ∀ σ ∈ I, ∀ j ≤ N, lc j = false → Gvec (x σ j) = 0
  hph : ∀ σ ∈ I, phaseV (node lc x ynode σ mid) = vhat
  hfam : ∀ σ ∈ I, familyV dvec (node lc x ynode σ mid) = sval + σ
  -- the base conditions over the end boxes (V)
  hB₁ : ∀ q ∈ Icc (blo 0) (bhi 0), ‖(RadiusLminus.frame (q - Lminus.toVec)).1‖
    + CertificateExplicit.ellL ρ₁ * ρ₁ / RadiusLminus.aL ≤ ρ₁
  hB₂ : ∀ q ∈ Icc (blo N) (bhi N), ‖(RadiusEplus.frame (q - Eplus.toVec)).2‖
    + CertificateExplicit.ellE ρ₂ * ρ₂ / RadiusEplus.bE ≤ ρ₂
  -- the uniqueness half of the Krawczyk test (V)
  huniq : ∀ σ ∈ I, ∀ ξ ∈ nodeBox N blo bhi,
    Sys N lc dR T ρ₁ ρ₂ xh th t2h rad mid vhat sval dvec σ ξ →
      ξ = fun j : Fin (N + 1) => node lc x ynode σ j

end CollinearScattering.FinalCertificate
