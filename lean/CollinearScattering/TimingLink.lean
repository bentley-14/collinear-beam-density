/-
The linearization `Nlin` of the second-order model in the longitudinal offsets, and the
identity `∑_k m_k ζ_k (Nlin ζ)_k = timingForm m v ζ` for any number of bodies.
-/
import CollinearScattering.ModelLinear
import CollinearScattering.Timing

namespace CollinearScattering

theorem sg_neg (x : ℝ) : sg (-x) = -sg x := by
  unfold sg; rw [abs_neg]; ring

theorem sg_of_pos {x : ℝ} (hx : 0 < x) : sg x = (x ^ 2)⁻¹ := by
  unfold sg; rw [abs_of_pos hx]; field_simp

/-- One ordered arrangement `(k, j, l)` of a triple, in terms of relative speeds. -/
noncomputable def tg (mk mj ml zk zj zl ukj ujl ukl : ℝ) : ℝ :=
  -mk * zk * (mj / ukj) * ml * sg ukj *
    (sg ujl * ((zl - zj) / ujl - (zj - zk) / ukj) - sg ukl * ((zl - zk) / ukl - (zj - zk) / ukj))

set_option maxHeartbeats 4000000 in
theorem tg_six {u w : ℝ} (hu : 0 < u) (hw : 0 < w) (ma mb mc za zb zc : ℝ) :
    tg ma mb mc za zb zc u w (u + w) + tg ma mc mb za zc zb (u + w) (-w) u
      + tg mb ma mc zb za zc (-u) (u + w) w + tg mb mc ma zb zc za w (-(u + w)) (-u)
      + tg mc ma mb zc za zb (-(u + w)) u (-w) + tg mc mb ma zc zb za (-w) (-u) (-(u + w))
      = -(ma * mb * mc * kappa u w * ((zb - za) / u - (zc - zb) / w) ^ 2) := by
  have huw : 0 < u + w := add_pos hu hw
  have hu' : u ≠ 0 := hu.ne'
  have hw' : w ≠ 0 := hw.ne'
  have huw' : u + w ≠ 0 := huw.ne'
  simp only [tg, sg_neg, sg_of_pos hu, sg_of_pos hw, sg_of_pos huw, kappa, div_neg, neg_div]
  field_simp
  ring

variable {n : ℕ}

theorem triple_split (g : Fin n → Fin n → Fin n → ℝ)
    (hg : ∀ k j l, (k = j ∨ j = l ∨ k = l) → g k j l = 0) (k j l : Fin n) :
    g k j l = (if k < j ∧ j < l then g k j l else 0) + (if k < l ∧ l < j then g k j l else 0)
      + (if j < k ∧ k < l then g k j l else 0) + (if j < l ∧ l < k then g k j l else 0)
      + (if l < k ∧ k < j then g k j l else 0) + (if l < j ∧ j < k then g k j l else 0) := by
  by_cases hd : k = j ∨ j = l ∨ k = l
  · rw [hg k j l hd]; simp
  · push_neg at hd
    obtain ⟨h1, h2, h3⟩ := hd
    rcases lt_or_gt_of_ne h1 with a1 | a1 <;> rcases lt_or_gt_of_ne h2 with a2 | a2 <;>
      rcases lt_or_gt_of_ne h3 with a3 | a3 <;>
      first
        | (exfalso; exact lt_asymm (a1.trans a2) a3)
        | (exfalso; exact lt_asymm (a2.trans a1) a3)
        | simp [a1, a2, a3, (lt_asymm a1), (lt_asymm a2), (lt_asymm a3)]

/-- Regrouping a sum over ordered triples by increasing triples. -/
theorem triple_regroup (g : Fin n → Fin n → Fin n → ℝ)
    (hg : ∀ k j l, (k = j ∨ j = l ∨ k = l) → g k j l = 0) :
    ∑ k, ∑ j, ∑ l, g k j l
      = ∑ a, ∑ b, ∑ c, if a < b ∧ b < c then
          g a b c + g a c b + g b a c + g b c a + g c a b + g c b a else 0 := by
  have hR : ∀ a b c : Fin n, (if a < b ∧ b < c then
        g a b c + g a c b + g b a c + g b c a + g c a b + g c b a else 0)
      = (if a < b ∧ b < c then g a b c else 0) + (if a < b ∧ b < c then g a c b else 0)
        + (if a < b ∧ b < c then g b a c else 0) + (if a < b ∧ b < c then g b c a else 0)
        + (if a < b ∧ b < c then g c a b else 0) + (if a < b ∧ b < c then g c b a else 0) := by
    intro a b c; split_ifs <;> simp
  simp only [hR, Finset.sum_add_distrib]
  have hL : ∑ k, ∑ j, ∑ l, g k j l = ∑ k, ∑ j, ∑ l,
      ((if k < j ∧ j < l then g k j l else 0) + (if k < l ∧ l < j then g k j l else 0)
      + (if j < k ∧ k < l then g k j l else 0) + (if j < l ∧ l < k then g k j l else 0)
      + (if l < k ∧ k < j then g k j l else 0) + (if l < j ∧ j < k then g k j l else 0)) :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => triple_split g hg k j l
  rw [hL]
  simp only [Finset.sum_add_distrib]
  -- match the six sums by renaming the summation variables
  have s2 : ∑ k, ∑ j, ∑ l, (if k < l ∧ l < j then g k j l else 0)
      = ∑ a, ∑ b, ∑ c, (if a < b ∧ b < c then g a c b else 0) :=
    Finset.sum_congr rfl fun k _ => Finset.sum_comm
  have s3 : ∑ k, ∑ j, ∑ l, (if j < k ∧ k < l then g k j l else 0)
      = ∑ a, ∑ b, ∑ c, (if a < b ∧ b < c then g b a c else 0) := Finset.sum_comm
  have s4 : ∑ k, ∑ j, ∑ l, (if j < l ∧ l < k then g k j l else 0)
      = ∑ a, ∑ b, ∑ c, (if a < b ∧ b < c then g c a b else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have s5 : ∑ k, ∑ j, ∑ l, (if l < k ∧ k < j then g k j l else 0)
      = ∑ a, ∑ b, ∑ c, (if a < b ∧ b < c then g b c a else 0) := by
    rw [show ∑ k, ∑ j, ∑ l, (if l < k ∧ k < j then g k j l else 0)
        = ∑ k, ∑ l, ∑ j, (if l < k ∧ k < j then g k j l else 0) from
      Finset.sum_congr rfl fun k _ => Finset.sum_comm]
    exact Finset.sum_comm
  have s6 : ∑ k, ∑ j, ∑ l, (if l < j ∧ j < k then g k j l else 0)
      = ∑ a, ∑ b, ∑ c, (if a < b ∧ b < c then g c b a else 0) := by
    rw [show ∑ k, ∑ j, ∑ l, (if l < j ∧ j < k then g k j l else 0)
        = ∑ k, ∑ l, ∑ j, (if l < j ∧ j < k then g k j l else 0) from
      Finset.sum_congr rfl fun k _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
  rw [s2, s3, s4, s5, s6]
  ring

/-- One term of the linearized model. -/
noncomputable def nTerm (m v ζ : Fin n → ℝ) (k j l : Fin n) : ℝ :=
  if k = j ∨ j = l ∨ k = l then 0 else
    -(m j / (v j - v k)) * m l * sg (v j - v k) *
      (sg (v l - v j) * (sig ζ v j l - sig ζ v k j) - sg (v l - v k) * (sig ζ v k l - sig ζ v k j))

/-- Linearization of the second-order model in the longitudinal offsets, per unit `G² J0`. -/
noncomputable def Nlin (m v ζ : Fin n → ℝ) (k : Fin n) : ℝ := ∑ j, ∑ l, nTerm m v ζ k j l

theorem nTerm_eq_tg (m v ζ : Fin n → ℝ) {k j l : Fin n} (h : ¬(k = j ∨ j = l ∨ k = l)) :
    m k * ζ k * nTerm m v ζ k j l
      = tg (m k) (m j) (m l) (ζ k) (ζ j) (ζ l) (v j - v k) (v l - v j) (v l - v k) := by
  unfold nTerm tg sig
  rw [if_neg h]
  ring

/-- **The timing identity for n bodies.** -/
theorem Nlin_form {m v : Fin n → ℝ} (hv : StrictMono v) (ζ : Fin n → ℝ) :
    ∑ k, m k * ζ k * Nlin m v ζ k = timingForm m v ζ := by
  have h1 : ∑ k, m k * ζ k * Nlin m v ζ k
      = ∑ k, ∑ j, ∑ l, m k * ζ k * nTerm m v ζ k j l := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold Nlin
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
  rw [h1, triple_regroup (fun k j l => m k * ζ k * nTerm m v ζ k j l)
    (fun k j l h => by simp [nTerm, h])]
  unfold timingForm
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold timingTerm
  by_cases h : a < b ∧ b < c
  · rw [if_pos h, if_pos h]
    obtain ⟨hab, hbc⟩ := h
    have hac : a < c := hab.trans hbc
    have d1 : ¬(a = b ∨ b = c ∨ a = c) := by
      push_neg; exact ⟨hab.ne, hbc.ne, hac.ne⟩
    have d2 : ¬(a = c ∨ c = b ∨ a = b) := by
      push_neg; exact ⟨hac.ne, hbc.ne', hab.ne⟩
    have d3 : ¬(b = a ∨ a = c ∨ b = c) := by
      push_neg; exact ⟨hab.ne', hac.ne, hbc.ne⟩
    have d4 : ¬(b = c ∨ c = a ∨ b = a) := by
      push_neg; exact ⟨hbc.ne, hac.ne', hab.ne'⟩
    have d5 : ¬(c = a ∨ a = b ∨ c = b) := by
      push_neg; exact ⟨hac.ne', hab.ne, hbc.ne'⟩
    have d6 : ¬(c = b ∨ b = a ∨ c = a) := by
      push_neg; exact ⟨hbc.ne', hab.ne', hac.ne'⟩
    rw [nTerm_eq_tg m v ζ d1, nTerm_eq_tg m v ζ d2, nTerm_eq_tg m v ζ d3,
      nTerm_eq_tg m v ζ d4, nTerm_eq_tg m v ζ d5, nTerm_eq_tg m v ζ d6]
    have hu : 0 < v b - v a := sub_pos.mpr (hv hab)
    have hw : 0 < v c - v b := sub_pos.mpr (hv hbc)
    have e1 : v c - v a = (v b - v a) + (v c - v b) := by ring
    have e2 : v b - v c = -(v c - v b) := by ring
    have e3 : v a - v b = -(v b - v a) := by ring
    have e4 : v a - v c = -((v b - v a) + (v c - v b)) := by ring
    rw [e1, e2, e3, e4, tg_six hu hw]
    unfold slopeDiff
    ring
  · rw [if_neg h, if_neg h]; simp

end CollinearScattering
