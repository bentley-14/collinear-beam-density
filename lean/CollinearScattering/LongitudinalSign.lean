import CollinearScattering.CollinearSign
import CollinearScattering.GapComparison
import CollinearScattering.FarOffset
import CollinearScattering.BeamFamily
import CollinearScattering.Conservation
import CollinearScattering.Encounter
import CollinearScattering.CollisionOrbitBodies

/-!
# The longitudinal sign change at the Euler ejection point

Three unit masses, `G = 1`, incoming velocities `a i = α i • e` along a unit vector `e`.

* (L1) `reflect_invariant`, `collinear_preserved`: a solution on `t ≤ Θ` of the beam whose
  configuration at time `0` lies on the line `ℝ e` stays on that line, with velocities along it.
  The reflection in the line maps the solution to a solution with the same configuration at
  time `0` and the same incoming velocities (`past_equivariant_all` for `t ≤ 0`), and forward
  uniqueness for the truncated field on the collision free segment `[0, Θ]` does the rest.
  `momentum_half_line`: the centre of mass and the total momentum along `e` vanish.
* (L2) `gap_equations`: the gaps in reversed time `s = -t` solve the system of
  `GapComparison.gap_comparison` with `p₀ = p₁ = 2`, `q₀ = q₁ = 1`; `gaps_pos`: they stay
  positive. `revState_eq_red`: the reduced state of the time reversed motion is
  `CollinearSign.red` of the gaps (`toState` is invariant under a common unit complex factor,
  `toState_mul_unit`).
* (L3) `sign_of_offset`: moving the configuration at time `0` by `ξ • (-e, 2 e, -e)` puts the
  reduced state of the reversed motion at time `Θ` strictly above (for `ξ > 0`) or below (for
  `ξ < 0`) a Lipschitz graph through the reduced state of the base solution, in the last stable
  coordinate of the adapted frame at `E⁺`.
-/

open Filter Topology Set
open scoped RealInnerProductSpace

namespace CollinearScattering.LongitudinalSign

open CollinearScattering CollinearScattering.Reduced CollinearScattering.Reduced.EulerFrame
open CollinearScattering.CollisionAsymptotics CollinearScattering.TransverseJacobi

noncomputable section

/-! ## L1: collinearity is preserved -/

section Collinear

variable {n : ℕ} {G κ R : ℝ} {m : Fin n → ℝ}

/-- The reflection in the line of `e` fixes a beam solution through a configuration on that
line, for all `t ≤ Θ`. -/
theorem reflect_invariant {Q P : ℝ → Fin n → Pt} {a : Fin n → Pt} {e : Pt} {α β : Fin n → ℝ}
    {Θ r Vb : ℝ} (he : ‖e‖ = 1) (hΘ : 0 ≤ Θ) (hr : 0 < r)
    (hq : ∀ t, t ≤ Θ → HasDerivAt Q (P t) t)
    (hp : ∀ t, t ≤ Θ → HasDerivAt P (accel G m (Q t)) t)
    (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 1 ≤ R)
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖Q t j - Q t i‖)
    (hfree : ∀ t ∈ Icc 0 Θ, ∀ i j, i ≠ j → r ≤ ‖Q t j - Q t i‖)
    (hlim : Tendsto P atBot (𝓝 a)) (hvb : ∀ t, t ≤ 0 → ‖P t - a‖ ≤ Vb)
    (hL : 4 * lipK G κ m ≤ R)
    (ha : ∀ i, a i = α i • e) (hq0 : ∀ i, Q 0 i = β i • e) :
    ∀ t, t ≤ Θ → ∀ i, lineReflection e (Q t i) = Q t i ∧ lineReflection e (P t i) = P t i := by
  obtain ⟨L, hLd⟩ : ∃ L, L = lineReflection e := ⟨_, rfl⟩
  rw [← hLd]
  have hLi : ∀ x, ‖L x‖ = ‖x‖ := fun x => by rw [hLd]; exact norm_lineReflection he x
  have hLs : ∀ c : ℝ, L (c • e) = c • e := fun c => by rw [hLd]; exact lineReflection_smul he c
  have hq' : ∀ t, t ≤ 0 → HasDerivAt Q (P t) t := fun t ht => hq t (ht.trans hΘ)
  have hp' : ∀ t, t ≤ 0 → HasDerivAt P (accel G m (Q t)) t := fun t ht => hp t (ht.trans hΘ)
  have hpast := past_equivariant_all (q := Q) (p := P) (q' := Q) (p' := P) (a := a) (Vb := Vb)
    hq' hp' hq' hp' hG hm hκ hR hsep hsep hlim hlim hvb hvb hL L hLi (Equiv.refl _)
    (fun _ => rfl) (fun i => by show L (a i) = a i; rw [ha]; exact hLs _)
    (fun i => by show Q 0 i = L (Q 0 i); rw [hq0]; exact (hLs _).symm)
  have hacc : ∀ x : Fin n → Pt, accel G m (fun j => L (x j)) = fun i => L (accel G m x i) :=
    fun x => funext fun i => accel_symm L hLi (Equiv.refl _) (fun _ => rfl) x i
  have hX : ∀ t ∈ Icc 0 Θ, HasDerivAt (fun s => ((Q s, P s) : PS n))
      (cutField G m r ((Q t, P t) : PS n)) t := by
    intro t ht
    have e1 : cutField G m r ((Q t, P t) : PS n) = (P t, accel G m (Q t)) := by
      show (P t, accelCut G m r (Q t)) = _
      rw [accelCut_eq (hfree t ht)]
    rw [e1]
    exact (hq t ht.2).prodMk (hp t ht.2)
  have hY : ∀ t ∈ Icc 0 Θ,
      HasDerivAt (fun s => (((fun i => L (Q s i)), fun i => L (P s i)) : PS n))
      (cutField G m r (((fun i => L (Q t i)), fun i => L (P t i)) : PS n)) t := by
    intro t ht
    have hsepL : ∀ i j, i ≠ j → r ≤ ‖(fun i => L (Q t i)) j - (fun i => L (Q t i)) i‖ := by
      intro i j hij
      show r ≤ ‖L (Q t j) - L (Q t i)‖
      rw [← map_sub, hLi]
      exact hfree t ht i j hij
    have e1 : cutField G m r (((fun i => L (Q t i)), fun i => L (P t i)) : PS n)
        = ((fun i => L (P t i)), fun i => L (accel G m (Q t) i)) := by
      show ((fun i => L (P t i)), accelCut G m r (fun i => L (Q t i))) = _
      rw [accelCut_eq hsepL, hacc]
    rw [e1]
    refine HasDerivAt.prodMk ?_ ?_
    · exact hasDerivAt_pi.mpr fun i =>
        L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp (hq t ht.2) i)
    · exact hasDerivAt_pi.mpr fun i =>
        L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp (hp t ht.2) i)
  have h0 : ((Q 0, P 0) : PS n) = (((fun i => L (Q 0 i)), fun i => L (P 0 i)) : PS n) := by
    have h := hpast 0 le_rfl
    exact Prod.ext (funext fun i => (h i).1) (funext fun i => (h i).2)
  have hfwd := eq_of_future_of_lipschitz (v := fun _ => cutField G m r) (K := cutK G m r)
    (a := 0) (b := Θ) (cutK_pos hG hm hr).le (fun _ _ x y => cutField_lipschitz hG hm hr x y)
    hX hY h0
  intro t ht i
  rcases le_total t 0 with h | h
  · have h1 := hpast t h i
    exact ⟨h1.1.symm, h1.2.symm⟩
  · have h1 := hfwd t ⟨h, ht⟩
    have e1 := congrArg (fun z : PS n => z.1 i) h1
    have e2 := congrArg (fun z : PS n => z.2 i) h1
    exact ⟨e1.symm, e2.symm⟩

/-- **(L1) Collinearity is preserved.** -/
theorem collinear_preserved {Q P : ℝ → Fin n → Pt} {a : Fin n → Pt} {e : Pt} {α β : Fin n → ℝ}
    {Θ r Vb : ℝ} (he : ‖e‖ = 1) (hΘ : 0 ≤ Θ) (hr : 0 < r)
    (hq : ∀ t, t ≤ Θ → HasDerivAt Q (P t) t)
    (hp : ∀ t, t ≤ Θ → HasDerivAt P (accel G m (Q t)) t)
    (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 1 ≤ R)
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖Q t j - Q t i‖)
    (hfree : ∀ t ∈ Icc 0 Θ, ∀ i j, i ≠ j → r ≤ ‖Q t j - Q t i‖)
    (hlim : Tendsto P atBot (𝓝 a)) (hvb : ∀ t, t ≤ 0 → ‖P t - a‖ ≤ Vb)
    (hL : 4 * lipK G κ m ≤ R)
    (ha : ∀ i, a i = α i • e) (hq0 : ∀ i, Q 0 i = β i • e) :
    ∀ t, t ≤ Θ → ∀ i, Q t i = ⟪e, Q t i⟫ • e ∧ P t i = ⟪e, P t i⟫ • e := by
  intro t ht i
  have h := reflect_invariant he hΘ hr hq hp hG hm hκ hR hsep hfree hlim hvb hL ha hq0 t ht i
  exact ⟨eq_smul_of_lineReflection h.1, eq_smul_of_lineReflection h.2⟩

/-- Conservation of momentum and of the centre of mass along a direction `c`, on a past
half-line. -/
theorem momentum_half_line {Q P : ℝ → Fin n → Pt} {a : Fin n → Pt} {Θ : ℝ} (hΘ : 0 ≤ Θ)
    (hq : ∀ t, t ≤ Θ → HasDerivAt Q (P t) t)
    (hp : ∀ t, t ≤ Θ → HasDerivAt P (accel G m (Q t)) t)
    (hlim : Tendsto P atBot (𝓝 a)) (c : Pt) (ha : ∑ i, m i * ⟪c, a i⟫ = 0)
    (h0 : ∑ i, m i * ⟪c, Q 0 i⟫ = 0) :
    ∀ t, t ≤ Θ → ∑ i, m i * ⟪c, P t i⟫ = 0 ∧ ∑ i, m i * ⟪c, Q t i⟫ = 0 := by
  have hconst : ∀ {f : ℝ → ℝ}, (∀ t, t ≤ Θ → HasDerivAt f 0 t) →
      ∀ s t, s ≤ t → t ≤ Θ → f t = f s := by
    intro f hf s t hst ht
    have h := norm_sub_le_mul_of_deriv_le (f := f) (f' := fun _ => 0) (c := 0) hst
      (fun x hx => hf x (hx.2.trans ht)) (fun x _ => by simp)
    rw [zero_mul] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have hdP : ∀ t, t ≤ Θ → HasDerivAt (fun s => ∑ i, m i * ⟪c, P s i⟫) 0 t := by
    intro t ht
    have h := HasDerivAt.fun_sum (u := Finset.univ) (A := fun i s => m i * ⟪c, P s i⟫)
      (A' := fun i => m i * ⟪c, accel G m (Q t) i⟫)
      (fun i _ => by
        have h1 := ((hasDerivAt_const t c).inner ℝ (hasDerivAt_pi.mp (hp t ht) i)).const_mul
          (m i)
        simpa using h1)
    rw [sum_inner_accel_eq_zero] at h
    exact h
  have hP : ∀ t, t ≤ Θ → ∑ i, m i * ⟪c, P t i⟫ = 0 := by
    intro t ht
    have hT : Tendsto (fun s => ∑ i, m i * ⟪c, P s i⟫) atBot (𝓝 (∑ i, m i * ⟪c, a i⟫)) :=
      tendsto_finsetSum _ fun i _ =>
        (tendsto_const_nhds.inner (tendsto_pi_nhds.1 hlim i)).const_mul (m i)
    have hT2 : Tendsto (fun s => ∑ i, m i * ⟪c, P s i⟫) atBot (𝓝 (∑ i, m i * ⟪c, P t i⟫)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_le_atBot t] with s hs
      exact hconst hdP s t hs ht
    rw [← ha]
    exact tendsto_nhds_unique hT2 hT
  have hdQ : ∀ t, t ≤ Θ → HasDerivAt (fun s => ∑ i, m i * ⟪c, Q s i⟫) 0 t := by
    intro t ht
    have h := HasDerivAt.fun_sum (u := Finset.univ) (A := fun i s => m i * ⟪c, Q s i⟫)
      (A' := fun i => m i * ⟪c, P t i⟫)
      (fun i _ => by
        have h1 := ((hasDerivAt_const t c).inner ℝ (hasDerivAt_pi.mp (hq t ht) i)).const_mul
          (m i)
        simpa using h1)
    rw [hP t ht] at h
    exact h
  intro t ht
  refine ⟨hP t ht, ?_⟩
  rcases le_total t 0 with h | h
  · have e := hconst hdQ t 0 h hΘ
    beta_reduce at e
    linarith
  · have e := hconst hdQ 0 t h ht
    beta_reduce at e
    linarith

end Collinear

/-! ## L2: the gap equations -/

section Gaps

/-- The first gap in reversed time. -/
def gap0 (e : Pt) (Q : ℝ → Fin 3 → Pt) (s : ℝ) : ℝ := ⟪e, Q (-s) 1 - Q (-s) 0⟫

/-- The second gap in reversed time. -/
def gap1 (e : Pt) (Q : ℝ → Fin 3 → Pt) (s : ℝ) : ℝ := ⟪e, Q (-s) 2 - Q (-s) 1⟫

/-- The velocity of the first gap in reversed time. -/
def gvel0 (e : Pt) (P : ℝ → Fin 3 → Pt) (s : ℝ) : ℝ := -⟪e, P (-s) 1 - P (-s) 0⟫

/-- The velocity of the second gap in reversed time. -/
def gvel1 (e : Pt) (P : ℝ → Fin 3 → Pt) (s : ℝ) : ℝ := -⟪e, P (-s) 2 - P (-s) 1⟫

lemma hasDerivAt_inner_left {f : ℝ → Pt} {f' : Pt} {t : ℝ} (e : Pt) (h : HasDerivAt f f' t) :
    HasDerivAt (fun u => ⟪e, f u⟫) ⟪e, f'⟫ t := by
  have h1 := (hasDerivAt_const t e).inner ℝ h
  simpa using h1

lemma hasDerivAt_comp_neg {f : ℝ → ℝ} {f' s : ℝ} (h : HasDerivAt f f' (-s)) :
    HasDerivAt (fun u => f (-u)) (-f') s := by
  have h2 := h.comp s (hasDerivAt_neg s)
  rw [mul_neg_one] at h2
  exact h2

lemma inner_smul_unit {e : Pt} (he : ‖e‖ = 1) (r : ℝ) : ⟪e, r • e⟫ = r := by
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he]
  ring

/-- Newton's accelerations of three unit masses on a line, in terms of the gaps. -/
lemma pairLap_gaps (x : Fin 3 → ℝ) (h0 : 0 < x 1 - x 0) (h1 : 0 < x 2 - x 1) :
    -pairLap 1 (fun _ => 1) x x 1 - -pairLap 1 (fun _ => 1) x x 0
      = gapForce 2 1 (x 1 - x 0) (x 2 - x 1) ∧
    -pairLap 1 (fun _ => 1) x x 2 - -pairLap 1 (fun _ => 1) x x 1
      = gapForce 2 1 (x 2 - x 1) (x 1 - x 0) := by
  obtain ⟨p0, p1, p2⟩ := CollisionOrbitBodies.pairLap_three 1 (fun _ => (1 : ℝ)) x x
  obtain ⟨g, hg⟩ : ∃ g, g = x 1 - x 0 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = x 2 - x 1 := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; exact h0
  have hh0 : 0 < h := by rw [hh]; exact h1
  have hgh : 0 < g + h := by linarith
  have d01 : x 0 - x 1 = -g := by rw [hg]; ring
  have d02 : x 0 - x 2 = -(g + h) := by rw [hg, hh]; ring
  have d10 : x 1 - x 0 = g := hg.symm
  have d12 : x 1 - x 2 = -h := by rw [hh]; ring
  have d20 : x 2 - x 0 = g + h := by rw [hg, hh]; ring
  have d21 : x 2 - x 1 = h := hh.symm
  have f1 : ∀ u : ℝ, u ≠ 0 → u / u ^ 3 = 1 / u ^ 2 := by
    intro u hu
    field_simp
    try ring
  have f2 : ∀ u : ℝ, u ≠ 0 → -u / u ^ 3 = -(1 / u ^ 2) := by
    intro u hu
    rw [neg_div, f1 u hu]
  rw [p0, p1, p2]
  unfold gapForce
  simp only [d01, d02, d10, d12, d20, d21, abs_neg, abs_of_pos hg0, abs_of_pos hh0,
    abs_of_pos hgh, one_mul, f1 g hg0.ne', f1 h hh0.ne', f1 (g + h) hgh.ne', f2 g hg0.ne',
    f2 h hh0.ne', f2 (g + h) hgh.ne']
  constructor
  · ring
  · ring

/-- **(L2) The gap equations.** -/
theorem gap_equations {Q P : ℝ → Fin 3 → Pt} {e : Pt} {Θ : ℝ} (he : ‖e‖ = 1)
    (hq : ∀ t, t ≤ Θ → HasDerivAt Q (P t) t)
    (hp : ∀ t, t ≤ Θ → HasDerivAt P (accel 1 (fun _ => 1) (Q t)) t)
    (hcol : ∀ t, t ≤ Θ → ∀ i, Q t i = ⟪e, Q t i⟫ • e)
    (hpos : ∀ t, t ≤ Θ → 0 < ⟪e, Q t 1 - Q t 0⟫ ∧ 0 < ⟪e, Q t 2 - Q t 1⟫) :
    ∀ s, -Θ ≤ s → HasDerivAt (gap0 e Q) (gvel0 e P s) s ∧
      HasDerivAt (gap1 e Q) (gvel1 e P s) s ∧
      HasDerivAt (gvel0 e P) (gapForce 2 1 (gap0 e Q s) (gap1 e Q s)) s ∧
      HasDerivAt (gvel1 e P) (gapForce 2 1 (gap1 e Q s) (gap0 e Q s)) s := by
  intro s hs
  have ht : -s ≤ Θ := by linarith
  have dQ := fun i => hasDerivAt_pi.mp (hq (-s) ht) i
  have dP := fun i => hasDerivAt_pi.mp (hp (-s) ht) i
  obtain ⟨x, hx⟩ : ∃ x : Fin 3 → ℝ, x = fun i => ⟪e, Q (-s) i⟫ := ⟨_, rfl⟩
  have hQx : Q (-s) = fun k => x k • e := by
    funext k
    rw [hx]
    exact hcol (-s) ht k
  have hacc : ∀ i, ⟪e, accel 1 (fun _ => 1) (Q (-s)) i⟫ = -pairLap 1 (fun _ => 1) x x i := by
    intro i
    rw [hQx, accel_line 1 (fun _ => 1) x he i, inner_smul_unit he]
  have hg0 : gap0 e Q s = x 1 - x 0 := by unfold gap0; rw [inner_sub_right, hx]
  have hg1 : gap1 e Q s = x 2 - x 1 := by unfold gap1; rw [inner_sub_right, hx]
  have hx0 : 0 < x 1 - x 0 := by rw [← hg0]; exact (hpos (-s) ht).1
  have hx1 : 0 < x 2 - x 1 := by rw [← hg1]; exact (hpos (-s) ht).2
  obtain ⟨F0, F1⟩ := pairLap_gaps x hx0 hx1
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hasDerivAt_comp_neg (f := fun t => ⟪e, Q t 1 - Q t 0⟫)
      (hasDerivAt_inner_left e ((dQ 1).sub (dQ 0)))
  · exact hasDerivAt_comp_neg (f := fun t => ⟪e, Q t 2 - Q t 1⟫)
      (hasDerivAt_inner_left e ((dQ 2).sub (dQ 1)))
  · have h := hasDerivAt_comp_neg (f := fun t => -⟪e, P t 1 - P t 0⟫)
      (hasDerivAt_inner_left e ((dP 1).sub (dP 0))).neg
    convert h using 1
    all_goals try rfl
    rw [hg0, hg1, ← F0, inner_sub_right, hacc, hacc]
    ring
  · have h := hasDerivAt_comp_neg (f := fun t => -⟪e, P t 2 - P t 1⟫)
      (hasDerivAt_inner_left e ((dP 2).sub (dP 1))).neg
    convert h using 1
    all_goals try rfl
    rw [hg0, hg1, ← F1, inner_sub_right, hacc, hacc]
    ring

lemma pos_on_Iic {f : ℝ → ℝ} {Θ : ℝ} (hΘ : 0 ≤ Θ) (hc : ∀ t, t ≤ Θ → ContinuousAt f t)
    (hne : ∀ t, t ≤ Θ → f t ≠ 0) (h0 : 0 < f 0) : ∀ t, t ≤ Θ → 0 < f t := by
  intro t ht
  by_contra hneg
  push_neg at hneg
  have hcon : ContinuousOn f (Iic Θ) := fun u hu => (hc u hu).continuousWithinAt
  obtain ⟨u, hu, hfu⟩ := isPreconnected_Iic.intermediate_value (show t ∈ Iic Θ from ht)
    (show (0 : ℝ) ∈ Iic Θ from hΘ) hcon ⟨hneg, h0.le⟩
  exact hne u hu hfu

/-- **(L2) The gaps stay positive.** -/
theorem gaps_pos {Q P : ℝ → Fin 3 → Pt} {e : Pt} {Θ : ℝ} (hΘ : 0 ≤ Θ)
    (hq : ∀ t, t ≤ Θ → HasDerivAt Q (P t) t)
    (hcol : ∀ t, t ≤ Θ → ∀ i, Q t i = ⟪e, Q t i⟫ • e)
    (hne : ∀ t, t ≤ Θ → ∀ i j : Fin 3, i ≠ j → Q t j ≠ Q t i)
    (h0 : 0 < ⟪e, Q 0 1 - Q 0 0⟫) (h1 : 0 < ⟪e, Q 0 2 - Q 0 1⟫) :
    ∀ t, t ≤ Θ → 0 < ⟪e, Q t 1 - Q t 0⟫ ∧ 0 < ⟪e, Q t 2 - Q t 1⟫ := by
  have key : ∀ i j : Fin 3, i ≠ j → 0 < ⟪e, Q 0 j - Q 0 i⟫ →
      ∀ t, t ≤ Θ → 0 < ⟪e, Q t j - Q t i⟫ := by
    intro i j hij hpos
    refine pos_on_Iic (f := fun t => ⟪e, Q t j - Q t i⟫) hΘ (fun t ht => ?_)
      (fun t ht h => ?_) hpos
    · exact (hasDerivAt_inner_left e ((hasDerivAt_pi.mp (hq t ht) j).sub
        (hasDerivAt_pi.mp (hq t ht) i))).continuousAt
    · apply hne t ht i j hij
      have e1 : Q t j - Q t i = ⟪e, Q t j - Q t i⟫ • e := by
        rw [inner_sub_right, sub_smul, ← hcol t ht j, ← hcol t ht i]
      have h' : ⟪e, Q t j - Q t i⟫ = 0 := h
      rw [h', zero_smul] at e1
      exact sub_eq_zero.mp e1
  intro t ht
  exact ⟨key 0 1 (by decide) h0 t ht, key 1 2 (by decide) h1 t ht⟩

/-- `toState` is invariant under a common unit complex factor (a common rotation). -/
lemma toState_mul_unit (Z₁ Z₂ V₁ V₂ w : ℂ) (hw : Complex.normSq w = 1) :
    toState (w * Z₁) (w * Z₂) (w * V₁) (w * V₂) = toState Z₁ Z₂ V₁ V₂ := by
  have hw0 : w ≠ 0 := fun h => by rw [h, map_zero] at hw; exact zero_ne_one hw
  have hi : inertia (w * Z₁) (w * Z₂) = inertia Z₁ Z₂ := by
    unfold inertia
    rw [map_mul, map_mul, hw, one_mul, one_mul]
  have hR : bigR (w * Z₁) (w * Z₂) = bigR Z₁ Z₂ := by unfold bigR size; rw [hi]
  unfold toState
  rw [hR, mul_div_mul_left _ _ hw0, mul_left_comm _ w V₁, mul_div_mul_left _ _ hw0,
    mul_left_comm _ w V₂, mul_div_mul_left _ _ hw0]

/-- The reduced state of the time reversed motion (positions `Q t`, velocities `-P t`). -/
def revState (Q P : ℝ → Fin 3 → Pt) (t : ℝ) : State :=
  toState (jacobiZ₁ Q t) (jacobiZ₂ Q t) (jacobiZ₁ (fun u i => -P u i) t)
    (jacobiZ₂ (fun u i => -P u i) t)

lemma toC_smul_unit (e : Pt) (r : ℝ) : toC (r • e) = toC e * (r : ℂ) := by
  rw [map_smul, Complex.real_smul, mul_comm]

/-- **(L2) The reduced state of the reversed motion is `red` of the gaps.** -/
theorem revState_eq_red {Q P : ℝ → Fin 3 → Pt} {e : Pt} {t : ℝ} (he : ‖e‖ = 1)
    (hQ : ∀ i, Q t i = ⟪e, Q t i⟫ • e) (hP : ∀ i, P t i = ⟪e, P t i⟫ • e)
    (hcm : ⟪e, Q t 0⟫ + ⟪e, Q t 1⟫ + ⟪e, Q t 2⟫ = 0)
    (hmom : ⟪e, P t 0⟫ + ⟪e, P t 1⟫ + ⟪e, P t 2⟫ = 0) :
    revState Q P t
      = CollinearSign.red (gap0 e Q (-t)) (gap1 e Q (-t)) (gvel0 e P (-t)) (gvel1 e P (-t)) := by
  have hg : gap0 e Q (-t) = ⟪e, Q t 1⟫ - ⟪e, Q t 0⟫ ∧ gap1 e Q (-t) = ⟪e, Q t 2⟫ - ⟪e, Q t 1⟫ ∧
      gvel0 e P (-t) = -(⟪e, P t 1⟫ - ⟪e, P t 0⟫) ∧
      gvel1 e P (-t) = -(⟪e, P t 2⟫ - ⟪e, P t 1⟫) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [gap0, gap1, gvel0, gvel1, neg_neg, inner_sub_right]
  obtain ⟨x, hx⟩ : ∃ x : Fin 3 → ℝ, x = fun i => ⟪e, Q t i⟫ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin 3 → ℝ, y = fun i => ⟪e, P t i⟫ := ⟨_, rfl⟩
  have hQx : ∀ i, Q t i = x i • e := fun i => by rw [hx]; exact hQ i
  have hPy : ∀ i, P t i = y i • e := fun i => by rw [hy]; exact hP i
  have hxs : x 0 + x 1 + x 2 = 0 := by rw [hx]; exact hcm
  have hys : y 0 + y 1 + y 2 = 0 := by rw [hy]; exact hmom
  obtain ⟨hg0, hg1, hw0, hw1⟩ := hg
  have e0 : gap0 e Q (-t) = x 1 - x 0 := by rw [hg0, hx]
  have e1 : gap1 e Q (-t) = x 2 - x 1 := by rw [hg1, hx]
  have e2 : gvel0 e P (-t) = -(y 1 - y 0) := by rw [hw0, hy]
  have e3 : gvel1 e P (-t) = -(y 2 - y 1) := by rw [hw1, hy]
  rw [e0, e1, e2, e3]
  have hw : Complex.normSq (toC e) = 1 := by rw [← Complex.sq_norm, abs_toC, he, one_pow]
  have hxC : (x 0 : ℂ) + x 1 + x 2 = 0 := by exact_mod_cast hxs
  have hyC : (y 0 : ℂ) + y 1 + y 2 = 0 := by exact_mod_cast hys
  have z1 : jacobiZ₁ Q t = toC e * ((b0 * (x 1 - x 0 + (x 2 - x 1)) : ℝ) : ℂ) := by
    unfold jacobiZ₁
    rw [hQx 2, hQx 0, toC_smul_unit, toC_smul_unit]
    push_cast
    ring
  have z2 : jacobiZ₂ Q t = toC e * ((a0 / 3 * (x 1 - x 0 - (x 2 - x 1)) : ℝ) : ℂ) := by
    unfold jacobiZ₂
    rw [hQx 1, toC_smul_unit]
    push_cast
    linear_combination ((a0 : ℂ) * toC e / 3) * hxC
  have z3 : jacobiZ₁ (fun u i => -P u i) t
      = toC e * ((b0 * (-(y 1 - y 0) + -(y 2 - y 1)) : ℝ) : ℂ) := by
    show (b0 : ℂ) * (toC (-P t 2) - toC (-P t 0)) = _
    rw [hPy 2, hPy 0, map_neg, map_neg, toC_smul_unit, toC_smul_unit]
    push_cast
    ring
  have z4 : jacobiZ₂ (fun u i => -P u i) t
      = toC e * ((a0 / 3 * (-(y 1 - y 0) - -(y 2 - y 1)) : ℝ) : ℂ) := by
    show (a0 : ℂ) * toC (-P t 1) = _
    rw [hPy 1, map_neg, toC_smul_unit]
    push_cast
    linear_combination (-((a0 : ℂ) * toC e) / 3) * hyC
  unfold revState CollinearSign.red
  rw [z1, z2, z3, z4, toState_mul_unit _ _ _ _ _ hw]

end Gaps

/-! ## L3: the sign theorem -/

section Sign

/-- The longitudinal offset direction: it widens the first gap and narrows the second. -/
def cvec : Fin 3 → ℝ := ![-1, 2, -1]

lemma cvec_0 : cvec 0 = -1 := rfl
lemma cvec_1 : cvec 1 = 2 := rfl
lemma cvec_2 : cvec 2 = -1 := rfl

lemma le_at_of_gt {f : ℝ → ℝ} {S c : ℝ} (hf : ContinuousAt f S) (h : ∀ s, S < s → c ≤ f s) :
    c ≤ f S := by
  have hT : Tendsto f (𝓝[>] S) (𝓝 (f S)) := hf.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hT ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact h s hs

/-- **(L3) The longitudinal sign change.** Two solutions on `t ≤ Θ` of the beam with incoming
velocities `a i = α i • e` (three unit masses, `G = 1`): the base solution `(q, p)` through the
collinear configuration `β • e` and the member `(q', p')` through `β • e + ξ • (cvec • e)` (this
widens the first gap `x₁ - x₀` and narrows the second `x₂ - x₁` by `3 ξ`). Suppose the reduced
states at time `Θ` of the reversed motions are within `coneRadius` of `E⁺`, and the reduced state
of the reversed base solution lies on a graph `s = Φ u` in the adapted coordinates, with the
Lipschitz bound between the two points and `L * (2 * coneK) < 1`. Then the member lies strictly
above the graph in the last stable coordinate for `ξ > 0` and strictly below it for `ξ < 0`,
with the quantitative bounds of `CollinearSign.above_graph`, `CollinearSign.below_graph`; the
difference of the two states has no transverse stable components. -/
theorem sign_of_offset {q p q' p' : ℝ → Fin 3 → Pt} {a : Fin 3 → Pt} {e : Pt}
    {α β : Fin 3 → ℝ} {Θ r κ R Vb ξ L : ℝ} {Φ : E2 → E4}
    (he : ‖e‖ = 1) (hΘ : 0 ≤ Θ) (hr : 0 < r) (hκ : 0 < κ) (hR : 1 ≤ R)
    (hLR : 4 * lipK 1 κ (fun _ : Fin 3 => (1 : ℝ)) ≤ R)
    (hθ : 2 * lipK 1 κ (fun _ : Fin 3 => (1 : ℝ)) / R < 3 / 2)
    (ha : ∀ i, a i = α i • e) (hα : α 0 + α 1 + α 2 = 0) (hβ : β 0 + β 1 + β 2 = 0)
    (hβ₀ : 3 * |ξ| < β 1 - β 0) (hβ₁ : 3 * |ξ| < β 2 - β 1)
    (hq : ∀ t, t ≤ Θ → HasDerivAt q (p t) t ∧ HasDerivAt p (accel 1 (fun _ => 1) (q t)) t)
    (hlim : Tendsto p atBot (𝓝 a))
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hvb : ∀ t, t ≤ 0 → ‖p t - a‖ ≤ Vb)
    (hfree : ∀ t ∈ Icc 0 Θ, ∀ i j, i ≠ j → r ≤ ‖q t j - q t i‖)
    (hq0 : q 0 = fun i => β i • e)
    (hq' : ∀ t, t ≤ Θ → HasDerivAt q' (p' t) t ∧ HasDerivAt p' (accel 1 (fun _ => 1) (q' t)) t)
    (hlim' : Tendsto p' atBot (𝓝 a))
    (hsep' : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q' t j - q' t i‖)
    (hvb' : ∀ t, t ≤ 0 → ‖p' t - a‖ ≤ Vb)
    (hfree' : ∀ t ∈ Icc 0 Θ, ∀ i j, i ≠ j → r ≤ ‖q' t j - q' t i‖)
    (hq0' : q' 0 = fun i => β i • e + ξ • (cvec i • e))
    (hn : ‖(revState q p Θ).toVec - Eplus.toVec‖ ≤ CollinearSign.coneRadius)
    (hn' : ‖(revState q' p' Θ).toVec - Eplus.toVec‖ ≤ CollinearSign.coneRadius)
    (hL : 0 ≤ L) (hLK : L * (2 * CollinearSign.coneK) < 1)
    (hΦ : ‖Φ (frame ((revState q' p' Θ).toVec - Eplus.toVec)).1
        - Φ (frame ((revState q p Θ).toVec - Eplus.toVec)).1‖
      ≤ L * ‖(frame ((revState q' p' Θ).toVec - Eplus.toVec)).1
        - (frame ((revState q p Θ).toVec - Eplus.toVec)).1‖)
    (hgraph : (frame ((revState q p Θ).toVec - Eplus.toVec)).2
      = Φ (frame ((revState q p Θ).toVec - Eplus.toVec)).1) :
    (0 < ξ →
      0 < CollinearSign.sk ((revState q' p' Θ).toVec - (revState q p Θ).toVec) ∧
      (1 - L * (2 * CollinearSign.coneK))
          * CollinearSign.sk ((revState q' p' Θ).toVec - (revState q p Θ).toVec)
        ≤ ((frame ((revState q' p' Θ).toVec - Eplus.toVec)).2
          - Φ (frame ((revState q' p' Θ).toVec - Eplus.toVec)).1) 3 ∧
      0 < ((frame ((revState q' p' Θ).toVec - Eplus.toVec)).2
          - Φ (frame ((revState q' p' Θ).toVec - Eplus.toVec)).1) 3) ∧
    (ξ < 0 →
      0 < CollinearSign.sk ((revState q p Θ).toVec - (revState q' p' Θ).toVec) ∧
      ((frame ((revState q' p' Θ).toVec - Eplus.toVec)).2
          - Φ (frame ((revState q' p' Θ).toVec - Eplus.toVec)).1) 3
        ≤ -((1 - L * (2 * CollinearSign.coneK))
          * CollinearSign.sk ((revState q p Θ).toVec - (revState q' p' Θ).toVec)) ∧
      ((frame ((revState q' p' Θ).toVec - Eplus.toVec)).2
          - Φ (frame ((revState q' p' Θ).toVec - Eplus.toVec)).1) 3 < 0) ∧
    (frame ((revState q' p' Θ).toVec - (revState q p Θ).toVec)).2 0 = 0 ∧
    (frame ((revState q' p' Θ).toVec - (revState q p Θ).toVec)).2 1 = 0 ∧
    (frame ((revState q' p' Θ).toVec - (revState q p Θ).toVec)).2 2 = 0 := by
  have hG : (0 : ℝ) ≤ 1 := zero_le_one
  have hm : ∀ j : Fin 3, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) j := fun _ => zero_le_one
  -- the configurations at time `0`
  have hq0i : ∀ i, q 0 i = β i • e := fun i => by rw [hq0]
  have hq0i' : ∀ i, q' 0 i = (β i + ξ * cvec i) • e := fun i => by
    rw [hq0']
    show β i • e + ξ • (cvec i • e) = (β i + ξ * cvec i) • e
    rw [add_smul, smul_smul]
  -- collinearity
  have hcolb := collinear_preserved (Q := q) (P := p) (a := a) (α := α) (β := β) he hΘ hr
    (fun t ht => (hq t ht).1) (fun t ht => (hq t ht).2) hG hm hκ hR hsep hfree hlim hvb hLR ha
    hq0i
  have hcolm := collinear_preserved (Q := q') (P := p') (a := a) (α := α)
    (β := fun i => β i + ξ * cvec i) he hΘ hr
    (fun t ht => (hq' t ht).1) (fun t ht => (hq' t ht).2) hG hm hκ hR hsep' hfree' hlim' hvb'
    hLR ha hq0i'
  -- momentum and centre of mass
  have hasum : ∑ i, (fun _ => (1 : ℝ)) i * ⟪e, a i⟫ = 0 := by
    simp only [Fin.sum_univ_three, ha, inner_smul_unit he, one_mul]
    linarith
  have hmomb := momentum_half_line (G := 1) (m := fun _ => (1 : ℝ)) hΘ
    (fun t ht => (hq t ht).1) (fun t ht => (hq t ht).2) hlim e hasum
    (by simp only [Fin.sum_univ_three, hq0i, inner_smul_unit he, one_mul]; linarith)
  have hmomm := momentum_half_line (G := 1) (m := fun _ => (1 : ℝ)) hΘ
    (fun t ht => (hq' t ht).1) (fun t ht => (hq' t ht).2) hlim' e hasum
    (by
      simp only [Fin.sum_univ_three, hq0i', inner_smul_unit he, one_mul, cvec_0, cvec_1, cvec_2]
      linarith)
  -- no collisions
  have hne : ∀ {Q : ℝ → Fin 3 → Pt},
      (∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖Q t j - Q t i‖) →
      (∀ t ∈ Icc 0 Θ, ∀ i j, i ≠ j → r ≤ ‖Q t j - Q t i‖) →
      ∀ t, t ≤ Θ → ∀ i j : Fin 3, i ≠ j → Q t j ≠ Q t i := by
    intro Q h1 h2 t ht i j hij heq
    have hz : ‖Q t j - Q t i‖ = 0 := by rw [heq, sub_self, norm_zero]
    rcases le_total t 0 with h | h
    · have h3 := h1 t h i j hij
      have h4 : 0 < κ * (R + |t|) := mul_pos hκ (by linarith [abs_nonneg t])
      linarith
    · have h3 := h2 t ⟨h, ht⟩ i j hij
      linarith
  -- the gaps at time `0`
  have G0 : ⟪e, q 0 1 - q 0 0⟫ = β 1 - β 0 := by
    rw [inner_sub_right, hq0i, hq0i, inner_smul_unit he, inner_smul_unit he]
  have G1 : ⟪e, q 0 2 - q 0 1⟫ = β 2 - β 1 := by
    rw [inner_sub_right, hq0i, hq0i, inner_smul_unit he, inner_smul_unit he]
  have G0' : ⟪e, q' 0 1 - q' 0 0⟫ = (β 1 + ξ * 2) - (β 0 + ξ * -1) := by
    rw [inner_sub_right, hq0i', hq0i', inner_smul_unit he, inner_smul_unit he, cvec_1, cvec_0]
  have G1' : ⟪e, q' 0 2 - q' 0 1⟫ = (β 2 + ξ * -1) - (β 1 + ξ * 2) := by
    rw [inner_sub_right, hq0i', hq0i', inner_smul_unit he, inner_smul_unit he, cvec_2, cvec_1]
  have hξa := neg_abs_le ξ
  have hξb := le_abs_self ξ
  have hcolb' : ∀ t, t ≤ Θ → ∀ i, q t i = ⟪e, q t i⟫ • e := fun t ht i => (hcolb t ht i).1
  have hcolm' : ∀ t, t ≤ Θ → ∀ i, q' t i = ⟪e, q' t i⟫ • e := fun t ht i => (hcolm t ht i).1
  have hposb := gaps_pos hΘ (fun t ht => (hq t ht).1) hcolb' (hne hsep hfree)
    (by rw [G0]; linarith) (by rw [G1]; linarith)
  have hposm := gaps_pos hΘ (fun t ht => (hq' t ht).1) hcolm' (hne hsep' hfree')
    (by rw [G0']; linarith) (by rw [G1']; linarith)
  -- the gap equations
  have hGb := gap_equations he (fun t ht => (hq t ht).1) (fun t ht => (hq t ht).2) hcolb' hposb
  have hGm := gap_equations he (fun t ht => (hq' t ht).1) (fun t ht => (hq' t ht).2) hcolm' hposm
  have hP : ∀ s, -Θ ≤ s → 0 < gap0 e q s ∧ 0 < gap1 e q s ∧ 0 < gap0 e q' s ∧ 0 < gap1 e q' s :=
    fun s hs => ⟨(hposb (-s) (by linarith)).1, (hposb (-s) (by linarith)).2,
      (hposm (-s) (by linarith)).1, (hposm (-s) (by linarith)).2⟩
  -- the reduced states at time `Θ`
  have hred : revState q p Θ
      = CollinearSign.red (gap0 e q (-Θ)) (gap1 e q (-Θ)) (gvel0 e p (-Θ)) (gvel1 e p (-Θ)) := by
    refine revState_eq_red he (hcolb' Θ le_rfl) (fun i => (hcolb Θ le_rfl i).2) ?_ ?_
    · have h := (hmomb Θ le_rfl).2
      simp only [Fin.sum_univ_three, one_mul] at h
      exact h
    · have h := (hmomb Θ le_rfl).1
      simp only [Fin.sum_univ_three, one_mul] at h
      exact h
  have hred' : revState q' p' Θ
      = CollinearSign.red (gap0 e q' (-Θ)) (gap1 e q' (-Θ)) (gvel0 e p' (-Θ))
        (gvel1 e p' (-Θ)) := by
    refine revState_eq_red he (hcolm' Θ le_rfl) (fun i => (hcolm Θ le_rfl i).2) ?_ ?_
    · have h := (hmomm Θ le_rfl).2
      simp only [Fin.sum_univ_three, one_mul] at h
      exact h
    · have h := (hmomm Θ le_rfl).1
      simp only [Fin.sum_univ_three, one_mul] at h
      exact h
  -- the initial offset
  have hc : ∀ i, |cvec i| ≤ 2 := by
    intro i
    fin_cases i
    · show |cvec 0| ≤ 2
      rw [cvec_0]; norm_num
    · show |cvec 1| ≤ 2
      rw [cvec_1]; norm_num
    · show |cvec 2| ≤ 2
      rw [cvec_2]; norm_num
  have hdiff : ‖q 0 - q' 0‖ ≤ 2 * |ξ| := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Pi.sub_apply, hq0i, hq0i', ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
    have e1 : β i - (β i + ξ * cvec i) = -(ξ * cvec i) := by ring
    rw [e1, abs_neg, abs_mul]
    have := mul_le_mul_of_nonneg_left (hc i) (abs_nonneg ξ)
    linarith
  have hne0 : ξ ≠ 0 → q 0 ≠ q' 0 := by
    intro hξ h
    have h1 : ⟪e, q 0 1⟫ = ⟪e, q' 0 1⟫ := by rw [h]
    rw [hq0i, hq0i', inner_smul_unit he, inner_smul_unit he, cvec_1] at h1
    exact hξ (by linarith)
  -- continuity at the end time
  have cg0 : ContinuousAt (fun s => gap0 e q' s - gap0 e q s) (-Θ) :=
    ((hGm (-Θ) le_rfl).1.sub (hGb (-Θ) le_rfl).1).continuousAt
  have cg1 : ContinuousAt (fun s => gap1 e q s - gap1 e q' s) (-Θ) :=
    ((hGb (-Θ) le_rfl).2.1.sub (hGm (-Θ) le_rfl).2.1).continuousAt
  have cv0 : ContinuousAt (fun s => gvel0 e p s - gvel0 e p' s) (-Θ) :=
    ((hGb (-Θ) le_rfl).2.2.1.sub (hGm (-Θ) le_rfl).2.2.1).continuousAt
  have cv1 : ContinuousAt (fun s => gvel1 e p' s - gvel1 e p s) (-Θ) :=
    ((hGm (-Θ) le_rfl).2.2.2.sub (hGb (-Θ) le_rfl).2.2.2).continuousAt
  have cg0' : ContinuousAt (fun s => gap0 e q s - gap0 e q' s) (-Θ) :=
    ((hGb (-Θ) le_rfl).1.sub (hGm (-Θ) le_rfl).1).continuousAt
  have cg1' : ContinuousAt (fun s => gap1 e q' s - gap1 e q s) (-Θ) :=
    ((hGm (-Θ) le_rfl).2.1.sub (hGb (-Θ) le_rfl).2.1).continuousAt
  have cv0' : ContinuousAt (fun s => gvel0 e p' s - gvel0 e p s) (-Θ) :=
    ((hGm (-Θ) le_rfl).2.2.1.sub (hGb (-Θ) le_rfl).2.2.1).continuousAt
  have cv1' : ContinuousAt (fun s => gvel1 e p s - gvel1 e p' s) (-Θ) :=
    ((hGb (-Θ) le_rfl).2.2.2.sub (hGm (-Θ) le_rfl).2.2.2).continuousAt
  obtain ⟨pg0, pg1, pk0, pk1⟩ := hP (-Θ) le_rfl
  rw [hred] at hn hΦ hgraph ⊢
  rw [hred'] at hn' hΦ ⊢
  have hT := CollinearSign.frame_diff_transverse (g₀ := gap0 e q (-Θ)) (g₁ := gap1 e q (-Θ))
    (v₀ := gvel0 e p (-Θ)) (v₁ := gvel1 e p (-Θ)) (k₀ := gap0 e q' (-Θ)) (k₁ := gap1 e q' (-Θ))
    (w₀ := gvel0 e p' (-Θ)) (w₁ := gvel1 e p' (-Θ)) (by linarith) (by linarith)
  refine ⟨fun hξ => ?_, fun hξ => ?_, hT⟩
  · -- `ξ > 0`: the member is ahead in the first gap
    obtain ⟨c₀, c₁, hc₀, hc₁, hl₀, hl₁, hd₀, hd₁⟩ := FarOffset.gap_limits_pos
      (q := q) (p := p) (q' := q') (p' := p') (a := a) (Vb := Vb) (G := 1) (κ := κ) (R := R)
      (m := fun _ => (1 : ℝ))
      (fun t ht => (hq t (ht.trans hΘ)).1) (fun t ht => (hq t (ht.trans hΘ)).2)
      (fun t ht => (hq' t (ht.trans hΘ)).1) (fun t ht => (hq' t (ht.trans hΘ)).2)
      hG hm hκ hR hsep hsep' hlim hlim' hvb hvb' hLR he (θ := 3 / 2) hθ (hne0 hξ.ne')
      (by rw [G0', G0]; linarith [abs_of_pos hξ]) (by rw [G1', G1]; linarith [abs_of_pos hξ])
    have hcmp := GapComparison.gap_comparison (p₀ := 2) (q₀ := 1) (p₁ := 2) (q₁ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (g₀ := gap0 e q) (g₁ := gap1 e q) (v₀ := gvel0 e p) (v₁ := gvel1 e p)
      (k₀ := gap0 e q') (k₁ := gap1 e q') (w₀ := gvel0 e p') (w₁ := gvel1 e p')
      (S := -Θ) (c₀ := c₀) (c₁ := c₁)
      (fun s hs => hGb s hs.le) (fun s hs => hGm s hs.le)
      (fun s hs => hP s hs.le) hc₀ hc₁ hl₀ hl₁ hd₀ hd₁
    have k0 := le_at_of_gt cg0 (fun s hs => (hcmp s hs).1)
    have k1 := le_at_of_gt cg1 (fun s hs => (hcmp s hs).2.1)
    have k2 := le_at_of_gt (c := 0) cv0 (fun s hs => by linarith [(hcmp s hs).2.2.1])
    have k3 := le_at_of_gt (c := 0) cv1 (fun s hs => by linarith [(hcmp s hs).2.2.2])
    beta_reduce at k0 k1 k2 k3
    have h₀ : gap0 e q (-Θ) ≤ gap0 e q' (-Θ) := by linarith
    have h₁ : gap1 e q' (-Θ) ≤ gap1 e q (-Θ) := by linarith
    have hw₀ : gvel0 e p' (-Θ) ≤ gvel0 e p (-Θ) := by linarith
    have hw₁ : gvel1 e p (-Θ) ≤ gvel1 e p' (-Θ) := by linarith
    have hlt : gap0 e q (-Θ) < gap0 e q' (-Θ) := by linarith
    have hcone := CollinearSign.cone pg0 pg1 pk0 pk1 h₀ h₁ hw₀ hw₁ hn hn'
    have hab := CollinearSign.above_graph (Φ := Φ) (L := L) pg0 pg1 pk0 pk1 h₀ h₁ hw₀ hw₁ hn hn'
      hL hΦ hgraph
    exact ⟨hcone.2.2.2 (Or.inl hlt), hab.1, hab.2 hLK (Or.inl hlt)⟩
  · -- `ξ < 0`: the member is behind in the first gap
    obtain ⟨c₀, c₁, hc₀, hc₁, hl₀, hl₁, hd₀, hd₁⟩ := FarOffset.gap_limits_pos
      (q := q') (p := p') (q' := q) (p' := p) (a := a) (Vb := Vb) (G := 1) (κ := κ) (R := R)
      (m := fun _ => (1 : ℝ))
      (fun t ht => (hq' t (ht.trans hΘ)).1) (fun t ht => (hq' t (ht.trans hΘ)).2)
      (fun t ht => (hq t (ht.trans hΘ)).1) (fun t ht => (hq t (ht.trans hΘ)).2)
      hG hm hκ hR hsep' hsep hlim' hlim hvb' hvb hLR he (θ := 3 / 2) hθ
      (fun h => hne0 hξ.ne h.symm)
      (by rw [norm_sub_rev, G0', G0]; linarith [abs_of_neg hξ])
      (by rw [norm_sub_rev, G1', G1]; linarith [abs_of_neg hξ])
    have hcmp := GapComparison.gap_comparison' (p₀ := 2) (q₀ := 1) (p₁ := 2) (q₁ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (g₀ := gap0 e q) (g₁ := gap1 e q) (v₀ := gvel0 e p) (v₁ := gvel1 e p)
      (k₀ := gap0 e q') (k₁ := gap1 e q') (w₀ := gvel0 e p') (w₁ := gvel1 e p')
      (S := -Θ) (c₀ := c₀) (c₁ := c₁)
      (fun s hs => hGb s hs.le) (fun s hs => hGm s hs.le)
      (fun s hs => hP s hs.le) hc₀ hc₁ hl₀ hl₁ hd₀ hd₁
    have k0 := le_at_of_gt cg0' (fun s hs => (hcmp s hs).1)
    have k1 := le_at_of_gt cg1' (fun s hs => (hcmp s hs).2.1)
    have k2 := le_at_of_gt (c := 0) cv0' (fun s hs => by linarith [(hcmp s hs).2.2.1])
    have k3 := le_at_of_gt (c := 0) cv1' (fun s hs => by linarith [(hcmp s hs).2.2.2])
    beta_reduce at k0 k1 k2 k3
    have h₀ : gap0 e q' (-Θ) ≤ gap0 e q (-Θ) := by linarith
    have h₁ : gap1 e q (-Θ) ≤ gap1 e q' (-Θ) := by linarith
    have hw₀ : gvel0 e p (-Θ) ≤ gvel0 e p' (-Θ) := by linarith
    have hw₁ : gvel1 e p' (-Θ) ≤ gvel1 e p (-Θ) := by linarith
    have hlt : gap0 e q' (-Θ) < gap0 e q (-Θ) := by linarith
    have hcone := CollinearSign.cone pk0 pk1 pg0 pg1 h₀ h₁ hw₀ hw₁ hn' hn
    have hbg := CollinearSign.below_graph (Φ := Φ) (L := L) pg0 pg1 pk0 pk1 h₀ h₁ hw₀ hw₁ hn hn'
      hL hΦ hgraph
    exact ⟨hcone.2.2.2 (Or.inl hlt), hbg.1, hbg.2.2 hLK (Or.inl hlt)⟩

/-- The offset direction `d = (-e, 2 e, -e)` has sup norm at most `2`. -/
lemma norm_offset_le {e : Pt} (he : ‖e‖ = 1) (ξ : ℝ) :
    ‖ξ • (fun i => cvec i • e : Fin 3 → Pt)‖ ≤ 2 * |ξ| := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Pi.smul_apply, smul_smul, norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul]
  have hc : |cvec i| ≤ 2 := by
    fin_cases i
    · show |cvec 0| ≤ 2
      rw [cvec_0]; norm_num
    · show |cvec 1| ≤ 2
      rw [cvec_1]; norm_num
    · show |cvec 2| ≤ 2
      rw [cvec_2]; norm_num
  have := mul_le_mul_of_nonneg_left hc (abs_nonneg ξ)
  linarith

/-- **(L3) for two members of a beam family.** `hfam` is, for `G = 1` and unit masses, the
second conclusion of `exists_beam_family` (there `κ'` is `κ / 2` and `Vb` is
`2 * forceConst 1 (κ / 2) (fun _ => 1) / R`). The base member `b₀ = β • e` and the member
`b₀ + ξ • d`, `d = (-e, 2 e, -e)`, `2 |ξ| ≤ δ`, are compared at time `Θ`. -/
theorem sign_of_offset_family {Qf Pf : (Fin 3 → Pt) → ℝ → Fin 3 → Pt} {q p : ℝ → Fin 3 → Pt}
    {a : Fin 3 → Pt} {e : Pt} {α β : Fin 3 → ℝ} {Θ r κ' R Vb ξ L δ C : ℝ} {Φ : E2 → E4}
    (he : ‖e‖ = 1) (hΘ : 0 ≤ Θ) (hr : 0 < r) (hκ : 0 < κ') (hR : 1 ≤ R)
    (hLR : 4 * lipK 1 κ' (fun _ : Fin 3 => (1 : ℝ)) ≤ R)
    (hθ : 2 * lipK 1 κ' (fun _ : Fin 3 => (1 : ℝ)) / R < 3 / 2)
    (ha : ∀ i, a i = α i • e) (hα : α 0 + α 1 + α 2 = 0) (hβ : β 0 + β 1 + β 2 = 0)
    (hβ₀ : 3 * |ξ| < β 1 - β 0) (hβ₁ : 3 * |ξ| < β 2 - β 1) (hξδ : 2 * |ξ| ≤ δ)
    (hfam : ∀ b, ‖b - (fun i => β i • e)‖ ≤ δ →
        Qf b 0 = b ∧
        (∀ t, t ≤ Θ → HasDerivAt (Qf b) (Pf b t) t ∧
          HasDerivAt (Pf b) (accel 1 (fun _ => 1) (Qf b t)) t) ∧
        Tendsto (Pf b) atBot (𝓝 a) ∧
        (∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ' * (R + |t|) ≤ ‖Qf b t j - Qf b t i‖) ∧
        (∀ t, t ≤ 0 → ‖Pf b t - a‖ ≤ Vb) ∧
        (∀ t ∈ Icc 0 Θ, ∀ i j, i ≠ j → r ≤ ‖Qf b t j - Qf b t i‖) ∧
        (∀ t ∈ Icc 0 Θ, ‖Qf b t - q t‖ ≤ C * ‖b - (fun i => β i • e)‖ ∧
          ‖Pf b t - p t‖ ≤ C * ‖b - (fun i => β i • e)‖))
    (hn : ‖(revState (Qf (fun i => β i • e)) (Pf (fun i => β i • e)) Θ).toVec - Eplus.toVec‖
      ≤ CollinearSign.coneRadius)
    (hn' : ‖(revState (Qf ((fun i => β i • e) + ξ • (fun i => cvec i • e)))
        (Pf ((fun i => β i • e) + ξ • (fun i => cvec i • e))) Θ).toVec - Eplus.toVec‖
      ≤ CollinearSign.coneRadius)
    (hL : 0 ≤ L) (hLK : L * (2 * CollinearSign.coneK) < 1)
    (hΦ : ‖Φ (frame ((revState (Qf ((fun i => β i • e) + ξ • (fun i => cvec i • e)))
          (Pf ((fun i => β i • e) + ξ • (fun i => cvec i • e))) Θ).toVec - Eplus.toVec)).1
        - Φ (frame ((revState (Qf (fun i => β i • e)) (Pf (fun i => β i • e)) Θ).toVec
          - Eplus.toVec)).1‖
      ≤ L * ‖(frame ((revState (Qf ((fun i => β i • e) + ξ • (fun i => cvec i • e)))
          (Pf ((fun i => β i • e) + ξ • (fun i => cvec i • e))) Θ).toVec - Eplus.toVec)).1
        - (frame ((revState (Qf (fun i => β i • e)) (Pf (fun i => β i • e)) Θ).toVec
          - Eplus.toVec)).1‖)
    (hgraph : (frame ((revState (Qf (fun i => β i • e)) (Pf (fun i => β i • e)) Θ).toVec
        - Eplus.toVec)).2
      = Φ (frame ((revState (Qf (fun i => β i • e)) (Pf (fun i => β i • e)) Θ).toVec
        - Eplus.toVec)).1) :
    (0 < ξ →
      0 < ((frame ((revState (Qf ((fun i => β i • e) + ξ • (fun i => cvec i • e)))
          (Pf ((fun i => β i • e) + ξ • (fun i => cvec i • e))) Θ).toVec - Eplus.toVec)).2
        - Φ (frame ((revState (Qf ((fun i => β i • e) + ξ • (fun i => cvec i • e)))
          (Pf ((fun i => β i • e) + ξ • (fun i => cvec i • e))) Θ).toVec - Eplus.toVec)).1) 3) ∧
    (ξ < 0 →
      ((frame ((revState (Qf ((fun i => β i • e) + ξ • (fun i => cvec i • e)))
          (Pf ((fun i => β i • e) + ξ • (fun i => cvec i • e))) Θ).toVec - Eplus.toVec)).2
        - Φ (frame ((revState (Qf ((fun i => β i • e) + ξ • (fun i => cvec i • e)))
          (Pf ((fun i => β i • e) + ξ • (fun i => cvec i • e))) Θ).toVec - Eplus.toVec)).1) 3
        < 0) := by
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hξδ
  have hb₀ : ‖(fun i => β i • e) - (fun i => β i • e : Fin 3 → Pt)‖ ≤ δ := by
    rw [sub_self, norm_zero]; exact hδ0
  have hb : ‖((fun i => β i • e) + ξ • (fun i => cvec i • e)) - (fun i => β i • e : Fin 3 → Pt)‖
      ≤ δ := by
    rw [add_sub_cancel_left]
    exact (norm_offset_le he ξ).trans hξδ
  obtain ⟨B0, B1, B2, B3, B4, B5, -⟩ := hfam _ hb₀
  obtain ⟨M0, M1, M2, M3, M4, M5, -⟩ := hfam _ hb
  have hM0 : Qf ((fun i => β i • e) + ξ • (fun i => cvec i • e)) 0
      = fun i => β i • e + ξ • (cvec i • e) := by
    rw [M0]; rfl
  have h := sign_of_offset (Φ := Φ) (L := L) he hΘ hr hκ hR hLR hθ ha hα hβ hβ₀ hβ₁
    B1 B2 B3 B4 B5 B0 M1 M2 M3 M4 M5 hM0 hn hn' hL hLK hΦ hgraph
  exact ⟨fun hξ => (h.1 hξ).2.2, fun hξ => (h.2.1 hξ).2.2⟩

end Sign

end

end CollinearScattering.LongitudinalSign
