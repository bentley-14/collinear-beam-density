import CollinearScattering.ComputedCertificate

/-!
# The Levi-Civita pieces and the joins of `ComputedChain`, proved

Two identification claims of `ComputedCertificate` (kind L in its header) are proved here.

## (A) The Levi-Civita piece is the chart image of the regularized solution

`lcPiece y T` is an `ε`-chosen solution of `fieldVec` (`EndToEnd.LCPieceSpec`). On a regular
segment (`LCFlow pair23 y J T`, `GLC (y 0) = 0`, `Lp ≠ 0`: the fields `hLC hG0 hLp` of
`ComputedInterval`) it is the chart image of `y` after the time change
`τ s = ∫_0^s thetaLC (y u) du`:

* `lcPiece_timeChange`: `lcPiece y T (τ s) = fromLC pair23 (y s)` for `s ∈ [0, T]`
  (uniqueness of solutions, `EndToEndContinuity.solOn_unique`, against the piece of
  `ChartIdentities.lc_segment'` on `[0, s]`);
* `lcPiece_image`: `lcPiece y T '' [0, τ T] = (fromLC pair23 ∘ y) '' [0, T]`;
* `hS_of_chart`: the field `hS` of `ComputedInterval` from the bound on the red pieces `γR` and
  the bound on the chart images `fromLC pair23 (y σ i s)`, `s ∈ [0, T i]` (what `kset.py`
  evaluates on a regular segment).

## (B) The join: what remains computational

`CoreNat` collects the equations of `EndToEndContinuity.Sys` other than the family box and the
family equation (segments, energies, the two end conditions, the phase), for a node vector
indexed by `ℕ`.

* `core_nodes`: the certified nodes of an interval satisfy its own `CoreNat` (from its fields).
* `core_transfer`: under `SameLayout F F'` (same `N`, the same charts `lc j` for `j ≤ N`, the same
  durations `dR i` on red segments and `T i` on regular segments, the same middle node and phase
  value), the nodes of `F` satisfy the `CoreNat` of `F'`, given the two end conditions with the
  radii of `F'`.
* The end conditions depend on the radius. `endL_transfer`, `endE_transfer`: a point of the local
  unstable (stable) manifold in the ball of radius `ρ` with the base condition lies on the local
  manifold in the ball of radius `ρ'` as soon as its unstable (stable) coordinate satisfies the
  base condition for `ρ'`. For `ρ ≤ ρ'` the same orbit works; for `ρ' < ρ` the orbit of the
  manifold of radius `ρ'` through the same unstable coordinate also lies in the ball of radius
  `ρ`, so the uniqueness half of `Perron.exists_unstable_manifold_of_fderiv` at radius `ρ` gives
  the same stable coordinate. So the end conditions transfer exactly when the previous node
  satisfies the base condition of the next interval. That is the computed hypothesis
  `BaseBoxL F'`, `BaseBoxE F'` (the base condition over the whole box of the first, resp. last,
  node of `F'`), which `family.py` (`krawczyk_fam`, `base`, the `inside` test over the hull `big`)
  evaluates; with the previous node in that box (the box part of the join test) it gives the
  base condition at the previous node.
* `sys_of_reducedJoin`, `orbit_eq_of_reducedJoin`: the join claim of `ComputedChain.hjoin` from
  `ReducedJoin` (layout equalities, previous nodes in the next stored boxes, previous nodes in
  the next family boxes at the mapped parameter `joinParam`) and `BaseBoxL`, `BaseBoxE`; the
  family equation holds at `σ' = joinParam` by definition.
* `hjoin_of_reduced`: the field `hjoin` of `ComputedChain`, in its exact form, from these.
-/

namespace CollinearScattering.JoinAndPieces

open Set MeasureTheory
open CollinearScattering.Reduced CollinearScattering.CertificateChart
  CollinearScattering.BranchInteger CollinearScattering.EndToEnd
  CollinearScattering.EndToEndContinuity CollinearScattering.ComputedCertificate

noncomputable section

/-! ## (A) The Levi-Civita pieces -/

section pieces

variable {y : ℝ → Fin 6 → ℝ} {J : Set ℝ} {T : ℝ}

lemma lcPiece_spec (hfl : LCFlow pair23 y J T) (hG0 : GLC (y 0) = 0)
    (hLp : ∀ s ∈ J, Lp (y s) ≠ 0) : LCPieceSpec y T (lcPiece y T) :=
  Classical.epsilon_spec (p := LCPieceSpec y T)
    (lc_segment_angle hfl.isOpen hfl.convex hfl.nonneg hfl.sub hfl.sol hG0 hfl.xi_ne hfl.E1_ne
      hLp fun s hs => EndToEnd.Lm_ne (hfl.E1_ne s hs))

lemma theta_continuousOn (hfl : LCFlow pair23 y J T) :
    ContinuousOn (fun s => thetaLC (y s)) (Icc 0 T) :=
  continuous_thetaLC.comp_continuousOn fun s hs =>
    (hfl.sol s (hfl.sub hs)).continuousAt.continuousWithinAt

/-- The time change `τ s = ∫_0^s θ` maps `[0, T]` into `[0, τ T]`. -/
lemma tau_mem (hfl : LCFlow pair23 y J T) {s : ℝ} (hs : s ∈ Icc 0 T) :
    (∫ u in (0 : ℝ)..s, thetaLC (y u)) ∈ Icc 0 (∫ u in (0 : ℝ)..T, thetaLC (y u)) := by
  have hc := theta_continuousOn hfl
  have hpos : ∀ u ∈ Icc 0 T, 0 ≤ thetaLC (y u) := fun u hu =>
    (thetaLC_pos (hfl.xi_ne u (hfl.sub hu))).le
  have h1 : IntervalIntegrable (fun u => thetaLC (y u)) volume 0 s :=
    ContinuousOn.intervalIntegrable_of_Icc hs.1 (hc.mono (Icc_subset_Icc_right hs.2))
  have h2 : IntervalIntegrable (fun u => thetaLC (y u)) volume s T :=
    ContinuousOn.intervalIntegrable_of_Icc hs.2 (hc.mono (Icc_subset_Icc_left hs.1))
  have e0 : 0 ≤ ∫ u in (0 : ℝ)..s, thetaLC (y u) :=
    intervalIntegral.integral_nonneg hs.1 fun u hu => hpos u ⟨hu.1, hu.2.trans hs.2⟩
  have e1 : 0 ≤ ∫ u in s..T, thetaLC (y u) :=
    intervalIntegral.integral_nonneg hs.2 fun u hu => hpos u ⟨hs.1.trans hu.1, hu.2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  exact ⟨e0, by linarith⟩

/-- **(A) The Levi-Civita piece is the chart image of the regularized solution after the time
change.** For `s ∈ [0, T]`, `lcPiece y T (∫_0^s θ) = fromLC pair23 (y s)`. -/
theorem lcPiece_timeChange (hfl : LCFlow pair23 y J T) (hG0 : GLC (y 0) = 0)
    (hLp : ∀ s ∈ J, Lp (y s) ≠ 0) {s : ℝ} (hs : s ∈ Icc 0 T) :
    lcPiece y T (∫ u in (0 : ℝ)..s, thetaLC (y u)) = fromLC pair23 (y s) := by
  obtain ⟨-, hsol, h0, -, hreg, -⟩ := lcPiece_spec hfl hG0 hLp
  have hsubs : Icc 0 s ⊆ J := (Icc_subset_Icc_right hs.2).trans hfl.sub
  obtain ⟨γ, hτ, hγ, hγ0, hγs, hγreg⟩ := ChartIdentities.lc_segment' hfl.isOpen hfl.convex hs.1
    hsubs hfl.sol hG0 hfl.xi_ne hfl.E1_ne hLp fun u hu => EndToEnd.Lm_ne (hfl.E1_ne u hu)
  have hsub' : Icc 0 (∫ u in (0 : ℝ)..s, thetaLC (y u))
      ⊆ Icc 0 (∫ u in (0 : ℝ)..T, thetaLC (y u)) :=
    Icc_subset_Icc_right (tau_mem hfl hs).2
  rw [← hγs]
  exact solOn_unique isOpen_UR contDiffOn_fieldVec_UR hτ
    (fun t ht => (hsol t (hsub' ht)).mono hsub') hγ (fun t ht => hreg t (hsub' ht)) hγreg
    (h0.trans hγ0.symm)

/-- Every point of the Levi-Civita piece is the chart image of a point of the regularized
segment, at the time given by the time change. -/
theorem lcPiece_exists (hfl : LCFlow pair23 y J T) (hG0 : GLC (y 0) = 0)
    (hLp : ∀ s ∈ J, Lp (y s) ≠ 0) {t : ℝ}
    (ht : t ∈ Icc 0 (∫ u in (0 : ℝ)..T, thetaLC (y u))) :
    ∃ s ∈ Icc 0 T, (∫ u in (0 : ℝ)..s, thetaLC (y u)) = t ∧
      lcPiece y T t = fromLC pair23 (y s) := by
  have hc := theta_continuousOn hfl
  have hτc : ContinuousOn (fun s => ∫ u in (0 : ℝ)..s, thetaLC (y u)) (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
      (f := fun u => thetaLC (y u)) (by rw [uIcc_of_le hfl.nonneg]; exact hc.integrableOn_Icc)
    rwa [uIcc_of_le hfl.nonneg] at h
  have ht' : t ∈ Icc (∫ u in (0 : ℝ)..0, thetaLC (y u)) (∫ u in (0 : ℝ)..T, thetaLC (y u)) := by
    rwa [intervalIntegral.integral_same]
  obtain ⟨s, hs, hst⟩ := intermediate_value_Icc hfl.nonneg hτc ht'
  exact ⟨s, hs, hst, by rw [← hst]; exact lcPiece_timeChange hfl hG0 hLp hs⟩

/-- **(A), image form.** The image of the Levi-Civita piece on `[0, ∫_0^T θ]` is the chart
image of the image of `y` on `[0, T]`. -/
theorem lcPiece_image (hfl : LCFlow pair23 y J T) (hG0 : GLC (y 0) = 0)
    (hLp : ∀ s ∈ J, Lp (y s) ≠ 0) :
    lcPiece y T '' Icc 0 (∫ u in (0 : ℝ)..T, thetaLC (y u))
      = (fun s => fromLC pair23 (y s)) '' Icc 0 T := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨s, hs, -, he⟩ := lcPiece_exists hfl hG0 hLp ht
    exact ⟨s, hs, he.symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, tau_mem hfl hs, lcPiece_timeChange hfl hG0 hLp hs⟩

/-- A set containing the chart image of the regularized segment contains the Levi-Civita
piece. -/
theorem lcPiece_mem {K : Set (Fin 6 → ℝ)} (hfl : LCFlow pair23 y J T) (hG0 : GLC (y 0) = 0)
    (hLp : ∀ s ∈ J, Lp (y s) ≠ 0) (hK : ∀ s ∈ Icc 0 T, fromLC pair23 (y s) ∈ K) :
    ∀ t ∈ Icc 0 (∫ u in (0 : ℝ)..T, thetaLC (y u)), lcPiece y T t ∈ K := by
  intro t ht
  obtain ⟨s, hs, -, he⟩ := lcPiece_exists hfl hG0 hLp ht
  rw [he]
  exact hK s hs

end pieces

/-- **The field `hS` of `ComputedInterval` from the chart images.** The hypotheses `hLC hG0 hLp`
are fields of `ComputedInterval` (`hLC` without its second half); `hSR` (red segments) and `hSL`
(the chart image `fromLC pair23 (y σ i s)` of each regular segment over its regularized time
`[0, T i]`) are what `kset.py` computes. -/
theorem hS_of_chart {I : Set ℝ} {N : ℕ} {lc : ℕ → Bool} {dR T : ℕ → ℝ}
    {γR : ℝ → ℕ → ℝ → Fin 6 → ℝ} {y : ℝ → ℕ → ℝ → Fin 6 → ℝ} {J : ℝ → ℕ → Set ℝ}
    {K : Set (Fin 6 → ℝ)}
    (hLC : ∀ σ ∈ I, ∀ i < N, lc i = true → LCFlow pair23 (y σ i) (J σ i) (T i))
    (hG0 : ∀ σ ∈ I, ∀ i < N, lc i = true → GLC (y σ i 0) = 0)
    (hLp : ∀ σ ∈ I, ∀ i < N, lc i = true → ∀ s ∈ J σ i, Lp (y σ i s) ≠ 0)
    (hSR : ∀ σ ∈ I, ∀ i < N, lc i = false → ∀ t ∈ Icc 0 (dR i), γR σ i t ∈ K)
    (hSL : ∀ σ ∈ I, ∀ i < N, lc i = true → ∀ s ∈ Icc 0 (T i), fromLC pair23 (y σ i s) ∈ K) :
    ∀ σ ∈ I, ∀ i < N, ∀ t ∈ Icc 0 (segDur lc dR (y σ) T i),
      segPiece lc (γR σ) (y σ) T i t ∈ K := by
  intro σ hσ i hi t ht
  cases h : lc i
  · have h' : ¬ (lc i = true) := by simp [h]
    rw [segDur, if_neg h'] at ht
    rw [segPiece, if_neg h']
    exact hSR σ hσ i hi h t ht
  · rw [segDur, if_pos h] at ht
    rw [segPiece, if_pos h]
    exact lcPiece_mem (hLC σ hσ i hi h) (hG0 σ hσ i hi h) (hLp σ hσ i hi h)
      (hSL σ hσ i hi h) t ht

/-! ## (B) The join -/

/-- The equations of `Sys` other than the family box and the family equation, for a node vector
indexed by `ℕ` (node `j` in the chart `lc j`): segments, energies, the two end conditions, the
phase condition at the middle node. -/
def CoreNat (N : ℕ) (lc : ℕ → Bool) (dR T : ℕ → ℝ) (ρ₁ ρ₂ : ℝ) (mid : ℕ) (vhat : ℝ)
    (ν : ℕ → Fin 6 → ℝ) : Prop :=
  (∀ i < N, SegRel lc dR T i (ν i) (ν (i + 1))) ∧
  (∀ j ≤ N, (lc j = false → Gvec (ν j) = 0) ∧ (lc j = true → GLC (ν j) = 0)) ∧
  EndL ρ₁ (ν 0) ∧ EndE ρ₂ (ν N) ∧ phaseV (ν mid) = vhat

/-- The family box `xh + σ th + σ² t2h ± rad` of `Sys`, for a node vector indexed by `ℕ`. -/
def FamBox (N : ℕ) (xh th t2h rad : ℕ → Fin 6 → ℝ) (σ : ℝ) (ν : ℕ → Fin 6 → ℝ) : Prop :=
  ∀ j ≤ N, ∀ c, |ν j c - (xh j c + σ * th j c + σ ^ 2 * t2h j c)| ≤ rad j c

/-- `Sys` is the family box, `CoreNat` and the family equation. -/
theorem sys_of_core {N : ℕ} {lc : ℕ → Bool} {dR T : ℕ → ℝ} {ρ₁ ρ₂ : ℝ}
    {xh th t2h rad : ℕ → Fin 6 → ℝ} {mid : Fin (N + 1)} {vhat sval : ℝ} {dvec : Fin 6 → ℝ}
    {σ : ℝ} {ν : ℕ → Fin 6 → ℝ} (hb : FamBox N xh th t2h rad σ ν)
    (hc : CoreNat N lc dR T ρ₁ ρ₂ mid vhat ν) (hf : familyV dvec (ν mid) = sval + σ) :
    Sys N lc dR T ρ₁ ρ₂ xh th t2h rad mid vhat sval dvec σ (fun j : Fin (N + 1) => ν j) := by
  obtain ⟨hs, hg, hl, he, hp⟩ := hc
  refine ⟨fun j c => hb j (Nat.le_of_lt_succ j.2) c, fun i => ?_,
    fun j => hg j (Nat.le_of_lt_succ j.2), ?_, ?_, hp, hf⟩
  · show SegRel lc dR T i (ν (i.castSucc : ℕ)) (ν (i.succ : ℕ))
    rw [Fin.coe_castSucc, Fin.val_succ]
    exact hs i i.2
  · show EndL ρ₁ (ν ((0 : Fin (N + 1)) : ℕ))
    rw [Fin.val_zero]
    exact hl
  · show EndE ρ₂ (ν ((Fin.last N : Fin (N + 1)) : ℕ))
    rw [Fin.val_last]
    exact he

namespace ComputedInterval

variable {I I' : Set ℝ}

/-- **The certified nodes satisfy the interval's own equations** (segments, energies, ends,
phase), from the fields of `ComputedInterval` (the argument of `hxc_hentry_of_krawczyk`). -/
theorem core_nodes (F : ComputedInterval I) {σ : ℝ} (hσ : σ ∈ I) :
    CoreNat F.N F.lc F.dR F.T F.ρ₁ F.ρ₂ F.mid F.vhat (F.nodes σ) := by
  refine ⟨fun i hi => ?_, fun j hj => ⟨fun h => ?_, fun h => ?_⟩, ?_, ?_, F.hph σ hσ⟩
  · show SegRel F.lc F.dR F.T i (node F.lc F.x F.ynode σ i) (node F.lc F.x F.ynode σ (i + 1))
    have hLCm : F.lc i = true → ∀ t ∈ Icc 0 (F.T i), F.y σ i t ∈ UL := fun h1 t ht => by
      have hfl := (F.hLC σ hσ i hi h1).1
      exact ⟨F.hLp σ hσ i hi h1 t (hfl.sub ht), EndToEnd.Lm_ne (hfl.E1_ne t (hfl.sub ht)),
        hfl.xi_ne t (hfl.sub ht), hfl.E1_ne t (hfl.sub ht)⟩
    have hLCs : F.lc i = true → Glue.SolOn fieldLC (F.y σ i) (Icc 0 (F.T i)) := fun h1 t ht =>
      ((F.hLC σ hσ i hi h1).1.sol t ((F.hLC σ hσ i hi h1).1.sub ht)).hasDerivWithinAt
    refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
    · rw [node_false h1, node_false h2]
      obtain ⟨-, hs, hs0, hs1⟩ := F.hsegR σ hσ i hi h1
      exact ⟨F.γR σ i, hs, hs0, hs1, F.hregR σ hσ i hi h1⟩
    · rw [node_false h1, node_true h2]
      have hi1 : i + 1 < F.N := lt_of_lc_true F.hN hi h2
      rw [← (F.hLC σ hσ _ hi1 h2).2, ← (F.hxLC σ hσ _ hi1 h2).1]
      obtain ⟨-, hs, hs0, hs1⟩ := F.hsegR σ hσ i hi h1
      exact ⟨F.γR σ i, hs, hs0, hs1, F.hregR σ hσ i hi h1⟩
    · rw [node_true h1, node_true h2]
      exact ⟨F.y σ i, hLCs h1, (F.hLC σ hσ i hi h1).2, (F.hLL σ hσ i hi h1 h2).1, hLCm h1⟩
    · rw [node_true h1, node_false h2]
      exact ⟨F.y σ i (F.T i), ⟨F.y σ i, hLCs h1, (F.hLC σ hσ i hi h1).2, rfl, hLCm h1⟩,
        (F.hxLC σ hσ i hi h1).2⟩
  · show Gvec (node F.lc F.x F.ynode σ j) = 0
    rw [node_false h]
    exact F.hGR σ hσ j hj h
  · show GLC (node F.lc F.x F.ynode σ j) = 0
    have hjN := lt_of_lc_true F.hN hj h
    rw [node_true h, ← (F.hLC σ hσ j hjN h).2]
    exact F.hG0 σ hσ j hjN h
  · show EndL F.ρ₁ (node F.lc F.x F.ynode σ 0)
    rw [node_false F.h0]
    exact ⟨F.u₁ σ, F.s₁ σ, F.o₁ σ hσ, F.hbase₁ σ hσ, F.hx₀ σ hσ⟩
  · show EndE F.ρ₂ (node F.lc F.x F.ynode σ F.N)
    rw [node_false F.hN]
    exact ⟨F.u₂ σ, F.s₂ σ, F.o₂ σ hσ, F.hbase₂ σ hσ, F.hxN σ hσ⟩

end ComputedInterval

/-- **The same layout** for two intervals (L, the run's numbers; `combine_chains.py` and
`verify_chain.py` compare the stored layouts): the same number of segments, the same chart at
each node, the same tick on each red segment, the same regularized duration on each regular
segment, the same middle node and the same phase value. -/
structure SameLayout {I I' : Set ℝ} (F : ComputedInterval I) (F' : ComputedInterval I') :
    Prop where
  hN : F'.N = F.N
  hlc : ∀ j ≤ F.N, F'.lc j = F.lc j
  hdR : ∀ i < F.N, F.lc i = false → F'.dR i = F.dR i
  hT : ∀ i < F.N, F.lc i = true → F'.T i = F.T i
  hmid : (F'.mid : ℕ) = F.mid
  hvhat : F'.vhat = F.vhat

lemma segRel_transfer {lc lc' : ℕ → Bool} {dR dR' T T' : ℕ → ℝ} {i : ℕ}
    {p q : Fin 6 → ℝ} (h0 : lc' i = lc i) (h1 : lc' (i + 1) = lc (i + 1))
    (hdR : lc i = false → dR' i = dR i) (hT : lc i = true → T' i = T i)
    (h : SegRel lc dR T i p q) : SegRel lc' dR' T' i p q := by
  obtain ⟨k1, k2, k3, k4⟩ := h
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · rw [h0] at a; rw [h1] at b; rw [hdR a]; exact k1 a b
  · rw [h0] at a; rw [h1] at b; rw [hdR a]; exact k2 a b
  · rw [h0] at a; rw [h1] at b; rw [hT a]; exact k3 a b
  · rw [h0] at a; rw [h1] at b; rw [hT a]; exact k4 a b

/-- **(B) The equations of the next interval at the previous nodes.** Under `SameLayout F F'`,
the certified nodes of `F` at `σ` satisfy the segment, energy and phase equations of `F'`; the
end conditions of `F'` are the two hypotheses `hL`, `hE` (see `endL_transfer`, `endE_transfer`). -/
theorem core_transfer {I I' : Set ℝ} (F : ComputedInterval I) (F' : ComputedInterval I')
    (L : SameLayout F F') {σ : ℝ} (hσ : σ ∈ I) (hL : EndL F'.ρ₁ (F.nodes σ 0))
    (hE : EndE F'.ρ₂ (F.nodes σ F.N)) :
    CoreNat F'.N F'.lc F'.dR F'.T F'.ρ₁ F'.ρ₂ F'.mid F'.vhat (F.nodes σ) := by
  obtain ⟨hs, hg, -, -, hp⟩ := ComputedInterval.core_nodes F hσ
  refine ⟨fun i hi => ?_, fun j hj => ?_, hL, ?_, ?_⟩
  · rw [L.hN] at hi
    exact segRel_transfer (L.hlc i hi.le) (L.hlc (i + 1) hi) (L.hdR i hi) (L.hT i hi) (hs i hi)
  · rw [L.hN] at hj
    rw [L.hlc j hj]
    exact hg j hj
  · rw [L.hN]; exact hE
  · rw [L.hmid, L.hvhat]; exact hp

/-! ### The end conditions for another radius -/

/-- **Transfer of the end condition at `L⁻` to another radius.** A point on the local unstable
manifold in the ball of radius `ρ` (with the base condition) is on the local unstable manifold in
the ball of radius `ρ'` if its unstable coordinate satisfies the base condition for `ρ'`. -/
theorem endL_transfer {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (hR : ρ ≤ 1 / 1000000) (hρ' : 0 ≤ ρ')
    (hR' : ρ' ≤ 1 / 1000000) {p : Fin 6 → ℝ} (h : EndL ρ p)
    (hb : ‖(RadiusLminus.frame (p - Lminus.toVec)).1‖
      + CertificateExplicit.ellL ρ' * ρ' / RadiusLminus.aL ≤ ρ') : EndL ρ' p := by
  obtain ⟨u, s, ho, hbase, hp⟩ := h
  have hw : RadiusLminus.frame (p - Lminus.toVec) = (u 0, s 0) := by
    rw [hp, add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply]
  rw [hw] at hb
  rcases le_total ρ ρ' with hle | hle
  · exact ⟨u, s, ⟨ho.du, ho.ds, fun t ht => Metric.closedBall_subset_closedBall hle (ho.mem t ht)⟩,
      hb, hp⟩
  · have h₁ : Perron.Hyp RadiusLminus.A RadiusLminus.D
        (fun z => adaptedU fieldVec Lminus.toVec RadiusLminus.frame z - RadiusLminus.A z.1)
        (fun z => adaptedS fieldVec Lminus.toVec RadiusLminus.frame z - RadiusLminus.D z.2)
        RadiusLminus.aL RadiusLminus.bL (CertificateExplicit.ellL ρ) ρ :=
      (RadiusLminus.restData_Lminus_explicit hρ hR).1.hyp
    have h₁' : Perron.Hyp RadiusLminus.A RadiusLminus.D
        (fun z => adaptedU fieldVec Lminus.toVec RadiusLminus.frame z - RadiusLminus.A z.1)
        (fun z => adaptedS fieldVec Lminus.toVec RadiusLminus.frame z - RadiusLminus.D z.2)
        RadiusLminus.aL RadiusLminus.bL (CertificateExplicit.ellL ρ') ρ' :=
      (RadiusLminus.restData_Lminus_explicit hρ' hR').1.hyp
    have hl := CertificateExplicit.ellL_le hR
    have hl' := CertificateExplicit.ellL_le hR'
    obtain ⟨hL, hL1, hL2⟩ := CertificateExplicit.slope_Lminus (L := 1)
      (CertificateExplicit.ellL_pos hρ) hl (by linarith) le_rfl
    obtain ⟨hL', hL1', hL2'⟩ := CertificateExplicit.slope_Lminus (L := 1)
      (CertificateExplicit.ellL_pos hρ') hl' (by linarith) le_rfl
    obtain ⟨Φ, -, hall, -, -⟩ := Perron.exists_unstable_manifold_of_fderiv h₁ hL hL1 hL2
    obtain ⟨Φ', hex', -, -, -⟩ := Perron.exists_unstable_manifold_of_fderiv h₁' hL' hL1' hL2'
    obtain ⟨u', s', ho', hu', hs'⟩ := hex' (u 0) hb
    have ho'' : Cone.BackwardOrbit (adaptedU fieldVec Lminus.toVec RadiusLminus.frame)
        (adaptedS fieldVec Lminus.toVec RadiusLminus.frame)
        (Metric.closedBall (0 : RadiusLminus.E3 × RadiusLminus.E3) ρ) u' s' 0 :=
      ⟨ho'.du, ho'.ds, fun t ht => Metric.closedBall_subset_closedBall hle (ho'.mem t ht)⟩
    have e1 := (hall u s ho hbase).1
    have e2 := (hall u' s' ho'' (by rw [hu']; exact hbase)).1
    refine ⟨u', s', ho', by rw [hu']; exact hb, ?_⟩
    rw [hp, e2, hu', ← e1]

/-- **Transfer of the end condition at `E⁺` to another radius** (the stable manifold, the base
condition on the stable coordinate). -/
theorem endE_transfer {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (hR : ρ ≤ 1 / 1000000) (hρ' : 0 ≤ ρ')
    (hR' : ρ' ≤ 1 / 1000000) {p : Fin 6 → ℝ} (h : EndE ρ p)
    (hb : ‖(RadiusEplus.frame (p - Eplus.toVec)).2‖
      + CertificateExplicit.ellE ρ' * ρ' / RadiusEplus.bE ≤ ρ') : EndE ρ' p := by
  obtain ⟨u, s, ho, hbase, hp⟩ := h
  have hw : RadiusEplus.frame (p - Eplus.toVec) = (u 0, s 0) := by
    rw [hp, add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply]
  rw [hw] at hb
  rcases le_total ρ ρ' with hle | hle
  · exact ⟨u, s, ⟨ho.du, ho.ds, fun t ht => Metric.closedBall_subset_closedBall hle (ho.mem t ht)⟩,
      hb, hp⟩
  · have h₂ : Perron.Hyp RadiusEplus.A RadiusEplus.D
        (fun z => adaptedU fieldVec Eplus.toVec RadiusEplus.frame z - RadiusEplus.A z.1)
        (fun z => adaptedS fieldVec Eplus.toVec RadiusEplus.frame z - RadiusEplus.D z.2)
        RadiusEplus.aE RadiusEplus.bE (CertificateExplicit.ellE ρ) ρ :=
      (RadiusEplus.restData_Eplus_explicit hρ hR).1.hyp
    have h₂' : Perron.Hyp RadiusEplus.A RadiusEplus.D
        (fun z => adaptedU fieldVec Eplus.toVec RadiusEplus.frame z - RadiusEplus.A z.1)
        (fun z => adaptedS fieldVec Eplus.toVec RadiusEplus.frame z - RadiusEplus.D z.2)
        RadiusEplus.aE RadiusEplus.bE (CertificateExplicit.ellE ρ') ρ' :=
      (RadiusEplus.restData_Eplus_explicit hρ' hR').1.hyp
    have hl := CertificateExplicit.ellE_le hR
    have hl' := CertificateExplicit.ellE_le hR'
    obtain ⟨hL, hL1, hL2⟩ := CertificateExplicit.slope_Eplus (L := 1)
      (CertificateExplicit.ellE_pos hρ) hl (by linarith) le_rfl
    obtain ⟨hL', hL1', hL2'⟩ := CertificateExplicit.slope_Eplus (L := 1)
      (CertificateExplicit.ellE_pos hρ') hl' (by linarith) le_rfl
    obtain ⟨Ψ, -, hall, -, -⟩ := Perron.exists_stable_manifold_of_fderiv h₂ hL hL1 hL2
    obtain ⟨Ψ', hex', -, -, -⟩ := Perron.exists_stable_manifold_of_fderiv h₂' hL' hL1' hL2'
    obtain ⟨u', s', ho', hs', hu'⟩ := hex' (s 0) hb
    have ho'' : Cone.ForwardOrbit (adaptedU fieldVec Eplus.toVec RadiusEplus.frame)
        (adaptedS fieldVec Eplus.toVec RadiusEplus.frame)
        (Metric.closedBall (0 : RadiusEplus.E2 × RadiusEplus.E4) ρ) u' s' 0 :=
      ⟨ho'.du, ho'.ds, fun t ht => Metric.closedBall_subset_closedBall hle (ho'.mem t ht)⟩
    have e1 := (hall u s ho hbase).1
    have e2 := (hall u' s' ho'' (by rw [hs']; exact hbase)).1
    refine ⟨u', s', ho', by rw [hs']; exact hb, ?_⟩
    rw [hp, e2, hs', ← e1]

/-- **The base condition at `L⁻` over the box of the first node** (V: `family.py`,
`krawczyk_fam`, `base` and `inside`, the bound `uL` of the unstable coordinate in the frame of the
Lean theorems over the hull `big` of the end node, with the Lean radius `ρ₁`, `ℓ(ρ₁)` rounded up
and `a` rounded down). -/
def BaseBoxL {I : Set ℝ} (F : ComputedInterval I) : Prop :=
  ∀ q ∈ Icc (F.blo 0) (F.bhi 0), ‖(RadiusLminus.frame (q - Lminus.toVec)).1‖
    + CertificateExplicit.ellL F.ρ₁ * F.ρ₁ / RadiusLminus.aL ≤ F.ρ₁

/-- **The base condition at `E⁺` over the box of the last node** (V: as `BaseBoxL`, the bound
`sE` of the stable coordinate). -/
def BaseBoxE {I : Set ℝ} (F : ComputedInterval I) : Prop :=
  ∀ q ∈ Icc (F.blo F.N) (F.bhi F.N), ‖(RadiusEplus.frame (q - Eplus.toVec)).2‖
    + CertificateExplicit.ellE F.ρ₂ * F.ρ₂ / RadiusEplus.bE ≤ F.ρ₂

/-- The parameter of the next interval at which the previous node vector is taken: the family
equation `familyV dvec' (ξ mid') = sval' + σ'` solved for `σ'` (`sig` of `verify_chain.py`). -/
def joinParam {I I' : Set ℝ} (F : ComputedInterval I) (F' : ComputedInterval I') (σ : ℝ) : ℝ :=
  familyV F'.dvec (F.nodes σ F'.mid) - F'.sval

/-- **The reduced join claim** at the parameter `σ` of `F` (all V or L, all checked by the join
test of `verify_chain.py` / `combine_chains.py` and the layout comparison): the same layout, the
previous nodes in the stored boxes `[blo', bhi']` of the next interval, and in its family boxes at
the mapped parameter `joinParam F F' σ`. -/
structure ReducedJoin {I I' : Set ℝ} (F : ComputedInterval I) (F' : ComputedInterval I')
    (σ : ℝ) : Prop where
  layout : SameLayout F F'
  box : (fun j : Fin (F'.N + 1) => F.nodes σ j) ∈ nodeBox F'.N F'.blo F'.bhi
  fbox : FamBox F'.N F'.xh F'.th F'.t2h F'.rad (joinParam F F' σ) (F.nodes σ)

/-- **The join claim from layout, boxes and the family equation.** The previous node vector is a
zero of the system of the next interval at any `σ'` at which it lies in the family boxes and
satisfies the family equation. -/
theorem sys_of_join {I I' : Set ℝ} (F : ComputedInterval I) (F' : ComputedInterval I')
    {σ σ' : ℝ} (hσ : σ ∈ I) (L : SameLayout F F') (hB₁ : BaseBoxL F') (hB₂ : BaseBoxE F')
    (hbox : (fun j : Fin (F'.N + 1) => F.nodes σ j) ∈ nodeBox F'.N F'.blo F'.bhi)
    (hfb : FamBox F'.N F'.xh F'.th F'.t2h F'.rad σ' (F.nodes σ))
    (hfam : familyV F'.dvec (F.nodes σ F'.mid) = F'.sval + σ') :
    F'.sys σ' fun j => F.nodes σ j := by
  obtain ⟨-, -, hL, hE, -⟩ := ComputedInterval.core_nodes F hσ
  have h0 : F.nodes σ 0 ∈ Icc (F'.blo 0) (F'.bhi 0) := by
    have := hbox 0 (mem_univ _)
    simpa using this
  have hN : F.nodes σ F'.N ∈ Icc (F'.blo F'.N) (F'.bhi F'.N) := by
    have := hbox (Fin.last F'.N) (mem_univ _)
    simpa using this
  have hL' : EndL F'.ρ₁ (F.nodes σ 0) :=
    endL_transfer F.hρ₁ F.hR₁ F'.hρ₁ F'.hR₁ hL (hB₁ _ h0)
  have hE' : EndE F'.ρ₂ (F.nodes σ F.N) := by
    have hb := hB₂ _ hN
    rw [L.hN] at hb
    exact endE_transfer F.hρ₂ F.hR₂ F'.hρ₂ F'.hR₂ hE hb
  exact sys_of_core hfb (core_transfer F F' L hσ hL' hE') hfam

/-- **(B) The join claim of `ComputedChain.hjoin` from the reduced join.** -/
theorem sys_of_reducedJoin {I I' : Set ℝ} (F : ComputedInterval I) (F' : ComputedInterval I')
    {σ : ℝ} (hσ : σ ∈ I) (hB₁ : BaseBoxL F') (hB₂ : BaseBoxE F') (h : ReducedJoin F F' σ) :
    F'.sys (joinParam F F' σ) fun j => F.nodes σ j :=
  sys_of_join F F' hσ h.layout hB₁ hB₂ h.box h.fbox (by unfold joinParam; ring)

/-- **The two orbits of a reduced join are equal** (`ComputedInterval.orbit_eq_of_join`). -/
theorem orbit_eq_of_reducedJoin {I I' : Set ℝ} (F : ComputedInterval I)
    (F' : ComputedInterval I') {σ : ℝ} (hσ : σ ∈ I) (hσ' : joinParam F F' σ ∈ I')
    (hB₁ : BaseBoxL F') (hB₂ : BaseBoxE F') (h : ReducedJoin F F' σ) :
    F.toExplicit.orbit σ = F'.toExplicit.orbit (joinParam F F' σ) :=
  ComputedInterval.orbit_eq_of_join F F' hσ hσ' h.box (sys_of_reducedJoin F F' hσ hB₁ hB₂ h)

/-- **The field `hjoin` of `ComputedChain`, in its exact form**, from the reduced joins and the
base conditions over the end boxes. -/
theorem hjoin_of_reduced {K : ℕ} {w : ℕ → ℝ}
    (F : ∀ k, k ≤ K → ComputedInterval (Icc (-w k) (w k)))
    (hB₁ : ∀ k (hk : k ≤ K), BaseBoxL (F k hk)) (hB₂ : ∀ k (hk : k ≤ K), BaseBoxE (F k hk))
    (hred : ∀ k (hk : k < K), ∃ σ ∈ Icc (-w k) (w k),
      joinParam (F k hk.le) (F (k + 1) hk) σ ∈ Icc (-w (k + 1)) (w (k + 1)) ∧
        ReducedJoin (F k hk.le) (F (k + 1) hk) σ) :
    ∀ k (hk : k < K), ∃ σ ∈ Icc (-w k) (w k), ∃ σ' ∈ Icc (-w (k + 1)) (w (k + 1)),
      (fun j : Fin ((F (k + 1) hk).N + 1) => (F k hk.le).nodes σ j) ∈
          nodeBox (F (k + 1) hk).N (F (k + 1) hk).blo (F (k + 1) hk).bhi ∧
        (F (k + 1) hk).sys σ' fun j => (F k hk.le).nodes σ j := by
  intro k hk
  obtain ⟨σ, hσ, hσ', h⟩ := hred k hk
  exact ⟨σ, hσ, _, hσ', h.box,
    sys_of_reducedJoin _ _ hσ (hB₁ (k + 1) hk) (hB₂ (k + 1) hk) h⟩

end

end CollinearScattering.JoinAndPieces
