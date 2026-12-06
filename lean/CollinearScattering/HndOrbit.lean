import CollinearScattering.HndCore

/-!
# The orbit of the hypothesis `hnd` of `FinalInterval`

For `F : FinalCore I` and `σ ∈ I`, a curve `Q` glued from the segment pieces
(the first hypothesis of `hnd`) and a variation `w` along it:

* `dur_nonneg`, `tt_mono`, `tt_add_mem`, `exists_piece_of_mem`: the layout of the times;
* `piece_spec`: the uniform facts on the pieces;
* `Q_node`, `Q_regular`: the node values and the regularity of `Q`;
* `restrict_variation`: a variation restricted to a piece;
* `variation_eq_zero`: a variation vanishing at time `0` vanishes on `[0, tt N]`;
* `field_variation_piece`: the velocity along a piece is a variational solution.
-/

namespace CollinearScattering.HndOrbit

open Set
open scoped NNReal
open CollinearScattering.Reduced CollinearScattering.CertificateChart
  CollinearScattering.BranchInteger CollinearScattering.EndToEnd
  CollinearScattering.EndToEndContinuity CollinearScattering.ComputedCertificate
  CollinearScattering.JoinAndPieces CollinearScattering.FinalCertificate
  CollinearScattering.FlowTaylor

noncomputable section

/-! ## Partial sums of nonnegative durations -/

section sums

variable {d : ℕ → ℝ} {N : ℕ}

lemma psum_mono (hd : ∀ i < N, 0 ≤ d i) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    ∑ k ∈ Finset.range i, d k ≤ ∑ k ∈ Finset.range j, d k :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hij)
    fun k hk _ => hd k (lt_of_lt_of_le (Finset.mem_range.mp hk) hj)

lemma psum_nonneg (hd : ∀ i < N, 0 ≤ d i) {i : ℕ} (hi : i ≤ N) :
    0 ≤ ∑ k ∈ Finset.range i, d k := by
  simpa using psum_mono hd (Nat.zero_le i) hi

lemma psum_add_mem (hd : ∀ i < N, 0 ≤ d i) {i : ℕ} (hi : i < N) {t : ℝ}
    (ht : t ∈ Icc 0 (d i)) :
    ∑ k ∈ Finset.range i, d k + t ∈ Icc 0 (∑ k ∈ Finset.range N, d k) := by
  have h1 := psum_nonneg hd hi.le
  have h2 := psum_mono hd (Nat.succ_le_of_lt hi) le_rfl
  rw [Finset.sum_range_succ] at h2
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

lemma psum_cover (hd : ∀ i < N, 0 ≤ d i) (hN : 0 < N) {t : ℝ}
    (ht : t ∈ Icc 0 (∑ k ∈ Finset.range N, d k)) :
    ∃ i < N, ∃ t' ∈ Icc 0 (d i), t = ∑ k ∈ Finset.range i, d k + t' := by
  induction N with
  | zero => omega
  | succ n ih =>
    have hd' : ∀ i < n, 0 ≤ d i := fun i hi => hd i (by omega)
    by_cases hc : 0 < n ∧ t ≤ ∑ k ∈ Finset.range n, d k
    · obtain ⟨i, hi, t', ht', rfl⟩ := ih hd' hc.1 ⟨ht.1, hc.2⟩
      exact ⟨i, by omega, t', ht', rfl⟩
    · have hle : ∑ k ∈ Finset.range n, d k ≤ t := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; simpa using ht.1
        · exact (not_le.mp fun h' => hc ⟨h, h'⟩).le
      refine ⟨n, by omega, t - ∑ k ∈ Finset.range n, d k, ⟨by linarith, ?_⟩, by ring⟩
      have := ht.2
      rw [Finset.sum_range_succ] at this
      linarith

end sums

/-! ## The pieces of a certified interval -/

variable {I : Set ℝ} (F : FinalCore I) {σ : ℝ}

/-- The duration of segment `i`. -/
abbrev dur (σ : ℝ) (i : ℕ) : ℝ := segDur F.lc F.dR (F.y σ) F.T i

/-- The start time of segment `i`. -/
abbrev tt (σ : ℝ) (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, dur F σ j

/-- The piece of segment `i`. -/
abbrev piece (σ : ℝ) (i : ℕ) : ℝ → Fin 6 → ℝ := segPiece F.lc (F.γR σ) (F.y σ) F.T i

/-- **The uniform facts on a piece**: nonnegative duration, a solution of `fieldVec` on
`[0, dur i]`, from node `i` to node `i + 1`, through regular states. -/
theorem piece_spec (hσ : σ ∈ I) {i : ℕ} (hi : i < F.N) :
    0 ≤ dur F σ i ∧ Glue.SolOn fieldVec (piece F σ i) (Icc 0 (dur F σ i)) ∧
      piece F σ i 0 = F.x σ i ∧ piece F σ i (dur F σ i) = F.x σ (i + 1) ∧
      ∀ t ∈ Icc 0 (dur F σ i), (State.ofVec (piece F σ i t)).Regular := by
  by_cases h : F.lc i = true
  · have hs := lcPiece_spec (F.hLC σ hσ i hi h).1 (F.hG0 σ hσ i hi h) (F.hLp σ hσ i hi h)
    obtain ⟨h0, hsol, he0, he1, hreg, -⟩ := hs
    obtain ⟨hx0, hx1⟩ := F.hxLC σ hσ i hi h
    simp only [dur, piece, segDur, segPiece, if_pos h]
    exact ⟨h0, hsol, he0.trans hx0.symm, he1.trans hx1.symm, hreg⟩
  · have h' : F.lc i = false := by simpa using h
    obtain ⟨h0, hsol, he0, he1⟩ := F.hsegR σ hσ i hi h'
    simp only [dur, piece, segDur, segPiece, if_neg h]
    exact ⟨h0, hsol, he0, he1, F.hregR σ hσ i hi h'⟩

theorem dur_nonneg (hσ : σ ∈ I) : ∀ i < F.N, 0 ≤ dur F σ i :=
  fun _ hi => (piece_spec F hσ hi).1

theorem tt_mono (hσ : σ ∈ I) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ F.N) :
    tt F σ i ≤ tt F σ j :=
  psum_mono (dur_nonneg F hσ) hij hj

theorem tt_add_mem (hσ : σ ∈ I) {i : ℕ} (hi : i < F.N) {t : ℝ} (ht : t ∈ Icc 0 (dur F σ i)) :
    tt F σ i + t ∈ Icc 0 (tt F σ F.N) :=
  psum_add_mem (dur_nonneg F hσ) hi ht

/-- Every time of `[0, tt N]` lies on a piece (for `N = 0` the interval is `{0}` and there is
no piece, hence the hypothesis `0 < N`). -/
theorem exists_piece_of_mem (hσ : σ ∈ I) (hN : 0 < F.N) {t : ℝ}
    (ht : t ∈ Icc 0 (tt F σ F.N)) :
    ∃ i < F.N, ∃ t' ∈ Icc 0 (dur F σ i), t = tt F σ i + t' :=
  psum_cover (dur_nonneg F hσ) hN ht

/-! ## The glued curve -/

variable {Q : ℝ → Fin 6 → ℝ}

/-- The node values of the glued curve. -/
theorem Q_node (hσ : σ ∈ I)
    (hpieces : ∀ i < F.N, ∀ t ∈ Icc 0 (dur F σ i), Q (tt F σ i + t) = piece F σ i t)
    (hN : 0 < F.N) {i : ℕ} (hi : i ≤ F.N) : Q (tt F σ i) = F.x σ i := by
  rcases lt_or_eq_of_le hi with hi | rfl
  · have h0 := (piece_spec F hσ hi).1
    have := hpieces i hi 0 ⟨le_rfl, h0⟩
    rw [add_zero] at this
    rw [this, (piece_spec F hσ hi).2.2.1]
  · obtain ⟨n, hn⟩ : ∃ n, F.N = n + 1 := ⟨F.N - 1, by omega⟩
    have hn' : n < F.N := by omega
    obtain ⟨h0, -, -, he1, -⟩ := piece_spec F hσ hn'
    have := hpieces n hn' (dur F σ n) ⟨h0, le_rfl⟩
    have htt : tt F σ F.N = tt F σ n + dur F σ n := by
      simp only [tt, hn, Finset.sum_range_succ]
    rw [htt, this, he1, ← hn]

/-- The glued curve runs through regular states. -/
theorem Q_regular (hσ : σ ∈ I)
    (hpieces : ∀ i < F.N, ∀ t ∈ Icc 0 (dur F σ i), Q (tt F σ i + t) = piece F σ i t)
    (hN : 0 < F.N) : ∀ t ∈ Icc 0 (tt F σ F.N), (State.ofVec (Q t)).Regular := by
  intro t ht
  obtain ⟨i, hi, t', ht', rfl⟩ := exists_piece_of_mem F hσ hN ht
  rw [hpieces i hi t' ht']
  exact (piece_spec F hσ hi).2.2.2.2 t' ht'

/-! ## Variations -/

variable {w : ℝ → Fin 6 → ℝ}

/-- A variation along the glued curve, restricted to a piece. -/
theorem restrict_variation (hσ : σ ∈ I)
    (hpieces : ∀ i < F.N, ∀ t ∈ Icc 0 (dur F σ i), Q (tt F σ i + t) = piece F σ i t)
    (hw : ∀ t ∈ Icc 0 (tt F σ F.N), HasDerivAt w (fderiv ℝ fieldVec (Q t) (w t)) t)
    {i : ℕ} (hi : i < F.N) :
    ∀ t ∈ Icc 0 (dur F σ i), HasDerivAt (fun r => w (tt F σ i + r))
      (fderiv ℝ fieldVec (piece F σ i t) (w (tt F σ i + t))) t := by
  intro t ht
  have h := hw _ (tt_add_mem F hσ hi ht)
  rw [hpieces i hi t ht] at h
  exact h.comp_const_add (tt F σ i) t

/-- The derivative of the field is bounded along a piece. -/
lemma piece_fderiv_bound (hσ : σ ∈ I) {i : ℕ} (hi : i < F.N) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc 0 (dur F σ i), ‖fderiv ℝ fieldVec (piece F σ i t)‖₊ ≤ K := by
  obtain ⟨-, hsol, -, -, hreg⟩ := piece_spec F hσ hi
  have hpc : ContinuousOn (piece F σ i) (Icc 0 (dur F σ i)) :=
    fun t ht => (hsol t ht).continuousWithinAt
  have hc : ContinuousOn (fun t => fderiv ℝ fieldVec (piece F σ i t)) (Icc 0 (dur F σ i)) :=
    (contDiffOn_two_fieldVec.continuousOn_fderiv_of_isOpen isOpen_regular (by norm_num)).comp
      hpc (fun t ht => hreg t ht)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨C.toNNReal, fun t ht => ?_⟩
  rw [← Real.toNNReal_coe (r := ‖fderiv ℝ fieldVec (piece F σ i t)‖₊)]
  exact Real.toNNReal_le_toNNReal (by simpa using hC t ht)

/-- **Uniqueness**: a variation along the glued curve vanishing at time `0` vanishes on
`[0, tt N]`. -/
theorem variation_eq_zero (hσ : σ ∈ I)
    (hpieces : ∀ i < F.N, ∀ t ∈ Icc 0 (dur F σ i), Q (tt F σ i + t) = piece F σ i t)
    (hw : ∀ t ∈ Icc 0 (tt F σ F.N), HasDerivAt w (fderiv ℝ fieldVec (Q t) (w t)) t)
    (h0 : w 0 = 0) : ∀ t ∈ Icc 0 (tt F σ F.N), w t = 0 := by
  rcases Nat.eq_zero_or_pos F.N with hN | hN
  · intro t ht
    have : tt F σ F.N = 0 := by simp [tt, hN]
    rw [this] at ht
    rw [le_antisymm ht.2 ht.1, h0]
  have hb : ∀ i < F.N, ∃ K : ℝ≥0, ∀ t ∈ Icc 0 (dur F σ i),
      ‖fderiv ℝ fieldVec (piece F σ i t)‖₊ ≤ K := fun i hi => piece_fderiv_bound F hσ hi
  choose! Kf hKf using hb
  set K : ℝ≥0 := ∑ i ∈ Finset.range F.N, Kf i
  have hK : ∀ t ∈ Icc 0 (tt F σ F.N), ‖fderiv ℝ fieldVec (Q t)‖₊ ≤ K := by
    intro t ht
    obtain ⟨i, hi, t', ht', rfl⟩ := exists_piece_of_mem F hσ hN ht
    rw [hpieces i hi t' ht']
    exact (hKf i hi t' ht').trans
      (Finset.single_le_sum (f := Kf) (fun _ _ => zero_le) (Finset.mem_range.mpr hi))
  have hwc : ContinuousOn w (Icc 0 (tt F σ F.N)) :=
    fun t ht => (hw t ht).continuousAt.continuousWithinAt
  have := ODE_solution_unique_of_mem_Icc_right
    (v := fun t z => fderiv ℝ fieldVec (Q t) z) (s := fun _ => univ) (K := K)
    (f := w) (g := fun _ => 0)
    (fun t ht => ((fderiv ℝ fieldVec (Q t)).lipschitz.weaken
      (hK t (Ico_subset_Icc_self ht))).lipschitzOnWith)
    hwc (fun t ht => (hw t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun _ _ => mem_univ _) continuousOn_const
    (fun t _ => by simpa using (hasDerivWithinAt_const t (Ici t) (0 : Fin 6 → ℝ)))
    (fun _ _ => mem_univ _) h0
  exact fun t ht => this ht

/-- The velocity along a piece is a variational solution. -/
theorem field_variation_piece (hσ : σ ∈ I) {i : ℕ} (hi : i < F.N) :
    ∀ t ∈ Icc 0 (dur F σ i), HasDerivWithinAt (fun r => fieldVec (piece F σ i r))
      (fderiv ℝ fieldVec (piece F σ i t) (fieldVec (piece F σ i t))) (Icc 0 (dur F σ i)) t := by
  obtain ⟨-, hsol, -, -, hreg⟩ := piece_spec F hσ hi
  intro t ht
  exact (differentiableAt_fieldVec (hreg t ht)).hasFDerivAt.comp_hasDerivWithinAt t (hsol t ht)

end

end CollinearScattering.HndOrbit
