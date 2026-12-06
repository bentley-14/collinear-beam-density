import Mathlib

/-!
# Gluing solution pieces into an orbit defined for all time

What the boundary-value computation certifies is a finite list of pieces: nodes `x 0, …, x N`,
for each `i` a solution segment of some duration from `x i` to `x (i+1)`, a first node on the
local unstable manifold of one rest point and a last node on the local stable manifold of the
other. This file proves that such pieces fit together:

* `SolOn.glue`: two solutions on adjacent time sets that agree at the common time form one
  solution on the union (the derivative at the junction exists because both one-sided
  derivatives equal the field there).
* `hasPast_of_segments`: an orbit that comes from the rest point `pm` and ends at `x 0`, followed
  by segments through the nodes, is an orbit that comes from `pm` and ends at `x N`, unchanged
  on the part before the first node.
* `exists_connecting_orbit`: followed by an orbit that starts at `x N` and tends to `pp`, it is a
  solution defined for all time that tends to `pm` in the past and to `pp` in the future.

No uniqueness of solutions is used.
-/

namespace CollinearScattering.Glue

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `q` solves `q' = F q` on the set `S`, with derivatives taken within `S`. -/
def SolOn (F : E → E) (q : ℝ → E) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt q (F (q t)) S t

lemma solOn_univ_iff {F : E → E} {q : ℝ → E} :
    SolOn F q univ ↔ ∀ t, HasDerivAt q (F (q t)) t := by
  simp [SolOn, hasDerivWithinAt_univ]

/-- A solution shifted in time is a solution. -/
lemma SolOn.shift {F : E → E} {q : ℝ → E} {S : Set ℝ} (h : SolOn F q S) (c : ℝ) :
    SolOn F (fun t => q (t - c)) ((fun t => t - c) ⁻¹' S) := by
  intro t ht
  have h1 := h (t - c) ht
  have h2 : HasDerivWithinAt (fun t : ℝ => t - c) 1 ((fun t => t - c) ⁻¹' S) t :=
    ((hasDerivAt_id t).sub_const c).hasDerivWithinAt
  have h3 := h1.scomp t h2 (mapsTo_preimage _ _)
  convert h3 using 1
  all_goals try rfl
  simp

/-- **Gluing two solutions at a common time.** -/
theorem SolOn.glue {F : E → E} {q₁ q₂ : ℝ → E} {T : ℝ} {S₂ : Set ℝ}
    (h₁ : SolOn F q₁ (Iic T)) (h₂ : SolOn F q₂ S₂) (hS : S₂ ⊆ Ici T) (hT : T ∈ S₂)
    (heq : q₁ T = q₂ T) :
    SolOn F (fun t => if t ≤ T then q₁ t else q₂ t) (Iic T ∪ S₂) := by
  intro t ht
  show HasDerivWithinAt (fun τ => if τ ≤ T then q₁ τ else q₂ τ)
    (F (if t ≤ T then q₁ t else q₂ t)) (Iic T ∪ S₂) t
  rcases lt_trichotomy t T with hlt | heqt | hgt
  · rw [if_pos hlt.le]
    have h3 : HasDerivAt q₁ (F (q₁ t)) t :=
      (h₁ t (mem_Iic.mpr hlt.le)).hasDerivAt (Iic_mem_nhds hlt)
    have hev : (fun τ => if τ ≤ T then q₁ τ else q₂ τ) =ᶠ[𝓝 t] q₁ := by
      filter_upwards [Iio_mem_nhds hlt] with τ hτ
      exact if_pos (le_of_lt hτ)
    exact (h3.congr_of_eventuallyEq hev).hasDerivWithinAt
  · subst heqt
    rw [if_pos le_rfl]
    have hA : HasDerivWithinAt (fun τ => if τ ≤ t then q₁ τ else q₂ τ) (F (q₁ t)) (Iic t) t :=
      (h₁ t (mem_Iic.mpr le_rfl)).congr (fun τ hτ => if_pos (mem_Iic.mp hτ)) (if_pos le_rfl)
    have hB : HasDerivWithinAt (fun τ => if τ ≤ t then q₁ τ else q₂ τ) (F (q₁ t)) S₂ t := by
      have h4 := h₂ t hT
      rw [← heq] at h4
      refine h4.congr (fun τ hτ => ?_) ?_
      · by_cases hle : τ ≤ t
        · have hτt : τ = t := le_antisymm hle (hS hτ)
          rw [if_pos hle, hτt, heq]
        · rw [if_neg hle]
      · rw [if_pos le_rfl, heq]
    exact hA.union hB
  · have htS : t ∈ S₂ := ht.resolve_left (not_le.mpr hgt)
    rw [if_neg (not_le.mpr hgt)]
    have h4 := h₂ t htS
    have hmem : S₂ ∈ 𝓝[Iic T ∪ S₂] t := by
      rw [mem_nhdsWithin]
      refine ⟨Ioi T, isOpen_Ioi, hgt, ?_⟩
      rintro τ ⟨hτ1, hτ2 | hτ2⟩
      · exact absurd (mem_Iic.mp hτ2) (not_le.mpr hτ1)
      · exact hτ2
    have h5 := h4.mono_of_mem_nhdsWithin hmem
    have hev : (fun τ => if τ ≤ T then q₁ τ else q₂ τ) =ᶠ[𝓝[Iic T ∪ S₂] t] q₂ := by
      have hI : Ioi T ∈ 𝓝[Iic T ∪ S₂] t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt)
      filter_upwards [hI] with τ hτ
      exact if_neg (not_le.mpr hτ)
    exact h5.congr_of_eventuallyEq hev (if_neg (not_le.mpr hgt))

/-- An orbit with a past: a solution on `(-∞, T]` that ends at `x` and comes from `pm`. -/
def HasPast (F : E → E) (pm : E) (q : ℝ → E) (T : ℝ) (x : E) : Prop :=
  SolOn F q (Iic T) ∧ q T = x ∧ Tendsto q atBot (𝓝 pm)

/-- Appending a solution segment of duration `d` that starts where the orbit ends. -/
theorem HasPast.append {F : E → E} {pm : E} {q : ℝ → E} {T : ℝ} {x : E}
    (h : HasPast F pm q T x) {γ : ℝ → E} {d : ℝ} (hd : 0 ≤ d) (hγ : SolOn F γ (Icc 0 d))
    (h0 : γ 0 = x) :
    ∃ q', HasPast F pm q' (T + d) (γ d) ∧ (∀ t ≤ T, q' t = q t) ∧
      ∀ t ∈ Icc 0 d, q' (T + t) = γ t := by
  refine ⟨fun t => if t ≤ T then q t else γ (t - T), ⟨?_, ?_, ?_⟩, fun t ht => if_pos ht, ?_⟩
  · have hshift : SolOn F (fun t => γ (t - T)) (Icc T (T + d)) := by
      have h1 := hγ.shift T
      have e : (fun t => t - T) ⁻¹' Icc 0 d = Icc T (T + d) := by
        ext t
        simp only [mem_preimage, mem_Icc]
        constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
      rwa [e] at h1
    have h4 := h.1.glue hshift Icc_subset_Ici_self (left_mem_Icc.mpr (by linarith))
      (by simp [h.2.1, h0])
    rwa [Iic_union_Icc_eq_Iic (by linarith)] at h4
  · rcases hd.eq_or_lt with hd0 | hd0
    · rw [← hd0, add_zero]
      show (if T ≤ T then q T else γ (T - T)) = γ 0
      rw [if_pos le_rfl, h.2.1, h0]
    · have hnot : ¬ (T + d ≤ T) := by linarith
      show (if T + d ≤ T then q (T + d) else γ (T + d - T)) = γ d
      rw [if_neg hnot, add_sub_cancel_left]
  · refine h.2.2.congr' ?_
    filter_upwards [eventually_le_atBot T] with t ht
    exact (if_pos ht).symm
  · rintro t ⟨ht0, -⟩
    show (if T + t ≤ T then q (T + t) else γ (T + t - T)) = γ t
    rcases ht0.eq_or_lt with ht | ht
    · rw [← ht, add_zero, if_pos le_rfl, h.2.1, h0]
    · have hnot : ¬ (T + t ≤ T) := by linarith
      rw [if_neg hnot, add_sub_cancel_left]

/-- Partial sums of nonnegative durations increase. -/
lemma sum_range_le_of_nonneg {d : ℕ → ℝ} {N : ℕ} (hd : ∀ i < N, 0 ≤ d i) {i : ℕ} (hi : i ≤ N) :
    ∑ j ∈ Finset.range i, d j ≤ ∑ j ∈ Finset.range N, d j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
    (fun j hj _ => hd j (Finset.mem_range.mp hj))

/-- **From the first node to the last through the segments.** The orbit is unchanged before the
first node, and on the `i`-th segment it is the given segment, at the time obtained by adding
the durations. -/
theorem hasPast_of_segments {F : E → E} {pm : E} (x : ℕ → E) (d : ℕ → ℝ) (γ : ℕ → ℝ → E)
    (N : ℕ) {q₀ : ℝ → E} {T₀ : ℝ} (h0 : HasPast F pm q₀ T₀ (x 0))
    (hseg : ∀ i < N, 0 ≤ d i ∧ SolOn F (γ i) (Icc 0 (d i)) ∧ γ i 0 = x i ∧ γ i (d i) = x (i + 1)) :
    ∃ q, HasPast F pm q (T₀ + ∑ j ∈ Finset.range N, d j) (x N) ∧ (∀ t ≤ T₀, q t = q₀ t) ∧
      ∀ i < N, ∀ t ∈ Icc 0 (d i), q (T₀ + ∑ j ∈ Finset.range i, d j + t) = γ i t := by
  induction N with
  | zero =>
    refine ⟨q₀, ?_, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    simpa using h0
  | succ N ih =>
    have hd : ∀ i < N, 0 ≤ d i := fun i hi => (hseg i (Nat.lt_succ_of_lt hi)).1
    obtain ⟨q, hq, hagree, hpieces⟩ := ih (fun i hi => hseg i (Nat.lt_succ_of_lt hi))
    obtain ⟨hdN, hγ, hs, he⟩ := hseg N (Nat.lt_succ_self N)
    obtain ⟨q', hq', hq'q, hq'γ⟩ := hq.append hdN hγ hs
    have hS0 : 0 ≤ ∑ j ∈ Finset.range N, d j :=
      Finset.sum_nonneg fun j hj => hd j (Finset.mem_range.mp hj)
    refine ⟨q', ?_, fun t ht => ?_, fun i hi t ht => ?_⟩
    · rw [Finset.sum_range_succ, ← add_assoc]
      exact he ▸ hq'
    · rw [hq'q t (by linarith), hagree t ht]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · have h1 : ∑ j ∈ Finset.range (i + 1), d j ≤ ∑ j ∈ Finset.range N, d j :=
          sum_range_le_of_nonneg hd (Nat.succ_le_of_lt hlt)
        rw [Finset.sum_range_succ] at h1
        rw [hq'q _ (by linarith [ht.2]), hpieces i hlt t ht]
      · subst heq
        exact hq'γ t ht

/-- **A connecting orbit from its pieces.** An orbit that comes from `pm` and ends at `x`,
followed by an orbit that starts at `x` and tends to `pp`, is a solution for all time that tends
to `pm` in the past and to `pp` in the future. -/
theorem exists_connecting_orbit {F : E → E} {pm pp : E} {q : ℝ → E} {T : ℝ} {x : E}
    (h : HasPast F pm q T x) {η : ℝ → E} (hη : SolOn F η (Ici 0)) (h0 : η 0 = x)
    (hlim : Tendsto η atTop (𝓝 pp)) :
    ∃ Q : ℝ → E, (∀ t, HasDerivAt Q (F (Q t)) t) ∧ Tendsto Q atBot (𝓝 pm) ∧
      Tendsto Q atTop (𝓝 pp) ∧ (∀ t ≤ T, Q t = q t) ∧ ∀ t, T < t → Q t = η (t - T) := by
  refine ⟨fun t => if t ≤ T then q t else η (t - T), ?_, ?_, ?_, fun t ht => if_pos ht,
    fun t ht => if_neg (not_le.mpr ht)⟩
  · have hshift : SolOn F (fun t => η (t - T)) (Ici T) := by
      have h1 := hη.shift T
      have e : (fun t => t - T) ⁻¹' Ici 0 = Ici T := by
        ext t
        simp only [mem_preimage, mem_Ici]
        constructor <;> intro h2 <;> linarith
      rwa [e] at h1
    have h4 := h.1.glue hshift (subset_refl _) (Set.self_mem_Ici) (by simp [h.2.1, h0])
    rw [Iic_union_Ici] at h4
    exact solOn_univ_iff.mp h4
  · refine h.2.2.congr' ?_
    filter_upwards [eventually_le_atBot T] with t ht
    exact (if_pos ht).symm
  · have h5 : Tendsto (fun t => η (t - T)) atTop (𝓝 pp) :=
      hlim.comp (tendsto_atTop_add_const_right _ (-T) tendsto_id)
    refine h5.congr' ?_
    filter_upwards [eventually_gt_atTop T] with t ht
    exact (if_neg (not_le.mpr ht)).symm

end CollinearScattering.Glue
