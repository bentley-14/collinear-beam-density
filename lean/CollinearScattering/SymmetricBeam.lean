import CollinearScattering.HalfLine
import CollinearScattering.PastEstimates
import CollinearScattering.Symmetry
import CollinearScattering.JacobiForm
import CollinearScattering.SymmetricEntrance
import CollinearScattering.Conservation
import CollinearScattering.AmplitudePhase

/-!
# The beam through a symmetric far configuration

The orbits of the beam (prescribed incoming velocities) are parametrized by their configuration
at a far time (`exists_past_solution`), and the velocity at that time is a function of the
configuration (`past_diff`). This file draws the consequence for symmetries.

* `accel_symm`: a linear isometry of the plane combined with a relabelling of the bodies that
  preserves the masses commutes with Newton's acceleration.
* `past_unique`: two orbits of the beam on the past half-line with the same configuration at
  time zero coincide on the half-line.
* `past_equivariant_all`, `past_equivariant`: if such a symmetry fixes the incoming velocities,
  and two orbits of the beam have configurations at time zero that correspond under it, then
  the orbits correspond at all times `t ≤ 0`.
* `past_symmetric`: in particular, if it fixes the configuration at time zero of an orbit of
  the beam, then it fixes the velocities at time zero.
* `exchange_reduced`: for a beam with antisymmetric incoming velocities and `m 0 = m 2`, the
  orbits through a configuration and through its image under the point reflection with the
  exchange of bodies 0 and 2 have reduced states at time zero that correspond under
  `(ζ, β₁, β₂) ↦ (-ζ, β₁, -β₂)` (`Reduced.State.ex`), and this map commutes with the reduced
  field (`Reduced.State.field_ex`).
* `symmetric_beam_velocity`: three bodies with `m 0 = m 2`, incoming velocities `(-w, 0, w) e`
  and configuration `(-ξ, 0, ξ) e` at time zero: the velocities at time zero are `(-s, 0, s) e`
  for a real `s`. Two symmetries are used, the reflection in the line of `e` and the point
  reflection combined with the exchange of bodies `0` and `2`.
* `symmetric_beam_state`: the reduced state of such a state lies on the symmetric line
  `Reduced.symState`, where the reduced field is the scalar equation solved explicitly in
  `SymmetricEntrance.lean`.

* `past_energy`: twice the energy at time zero of an orbit of the beam on the past half-line is
  the kinetic energy of the incoming velocities.
* `symmetric_beam_reduced`: for three unit masses and `G = 1`, the coordinate `a₀` of the
  reduced state on the symmetric line satisfies `v_E² < a₀²` (positive energy), and its sign is
  that of `v 0 * ξ 0` (negative for bodies that approach each other). So the reduced state or
  its time reversal lies on one of the explicit orbits of `SymmetricEntrance.lean`.

The orbit of a collinear beam that ends in triple collision is constructed, for a general
collinear beam, in `GapCollisionOrbit.lean` (`exists_collision_orbit`).
-/

open Filter Topology Set
open scoped RealInnerProductSpace

namespace CollinearScattering

variable {n : ℕ} {G κ R : ℝ} {m : Fin n → ℝ}

/-- A linear isometry of the plane combined with a relabelling of the bodies that preserves the
masses commutes with Newton's acceleration. -/
theorem accel_symm (L : Pt →L[ℝ] Pt) (hL : ∀ x, ‖L x‖ = ‖x‖) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, m (σ i) = m i) (x : Fin n → Pt) (i : Fin n) :
    accel G m (fun j => L (x (σ j))) i = L (accel G m x (σ i)) := by
  rw [accel_map L hL (fun j => x (σ j)) i]
  congr 1
  unfold accel
  congr 1
  rw [← Equiv.sum_comp σ
    (fun k => if k = σ i then (0 : Pt) else (m k / ‖x k - x (σ i)‖ ^ 3) • (x k - x (σ i)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [σ.injective.eq_iff, hσ j]

/-- The image of an orbit of the beam under a symmetry that fixes the incoming velocities is an
orbit of the beam, with the same constants. -/
theorem past_image {q p : ℝ → Fin n → Pt} {a : Fin n → Pt}
    (hq : ∀ t, t ≤ 0 → HasDerivAt q (p t) t) (hp : ∀ t, t ≤ 0 → HasDerivAt p (accel G m (q t)) t)
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hlim : Tendsto p atBot (𝓝 a)) {Vb : ℝ} (hvb : ∀ t, t ≤ 0 → ‖p t - a‖ ≤ Vb)
    (L : Pt →L[ℝ] Pt) (hLi : ∀ x, ‖L x‖ = ‖x‖) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, m (σ i) = m i) (ha : ∀ i, L (a (σ i)) = a i) :
    (∀ t, t ≤ 0 → HasDerivAt (fun s i => L (q s (σ i))) (fun i => L (p t (σ i))) t) ∧
    (∀ t, t ≤ 0 → HasDerivAt (fun s i => L (p s (σ i)))
      (accel G m (fun i => L (q t (σ i)))) t) ∧
    (∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖L (q t (σ j)) - L (q t (σ i))‖) ∧
    Tendsto (fun s i => L (p s (σ i))) atBot (𝓝 a) ∧
    ∀ t, t ≤ 0 → ‖(fun i => L (p t (σ i))) - a‖ ≤ Vb := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht i j hij => ?_, ?_, fun t ht => ?_⟩
  · exact hasDerivAt_pi.mpr fun i =>
      L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp (hq t ht) (σ i))
  · have e : accel G m (fun i => L (q t (σ i))) = fun i => L (accel G m (q t) (σ i)) :=
      funext fun i => accel_symm L hLi σ hσ (q t) i
    rw [e]
    exact hasDerivAt_pi.mpr fun i =>
      L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp (hp t ht) (σ i))
  · rw [← map_sub, hLi]
    exact hsep t ht (σ i) (σ j) fun h => hij (σ.injective h)
  · refine tendsto_pi_nhds.mpr fun i => ?_
    have h := (L.continuous.tendsto (a (σ i))).comp (tendsto_pi_nhds.mp hlim (σ i))
    rw [ha i] at h
    exact h
  · have hVb0 : 0 ≤ Vb := (norm_nonneg _).trans (hvb 0 le_rfl)
    refine (pi_norm_le_iff_of_nonneg hVb0).mpr fun i => ?_
    show ‖L (p t (σ i)) - a i‖ ≤ Vb
    rw [← ha i, ← map_sub, hLi]
    exact (norm_le_pi_norm (p t - a) (σ i)).trans (hvb t ht)

/-- **Uniqueness of the orbit of the beam through a configuration.** Two orbits of the beam on
the past half-line with the same configuration at time zero coincide on the half-line. (At every
time the velocities are a Lipschitz function of the configurations, `past_diff`; Grönwall's
inequality backwards in time does the rest.) -/
theorem past_unique {q p q' p' : ℝ → Fin n → Pt} {a : Fin n → Pt}
    (hq : ∀ t, t ≤ 0 → HasDerivAt q (p t) t) (hp : ∀ t, t ≤ 0 → HasDerivAt p (accel G m (q t)) t)
    (hq' : ∀ t, t ≤ 0 → HasDerivAt q' (p' t) t)
    (hp' : ∀ t, t ≤ 0 → HasDerivAt p' (accel G m (q' t)) t)
    (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 1 ≤ R)
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hsep' : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q' t j - q' t i‖)
    (hlim : Tendsto p atBot (𝓝 a)) (hlim' : Tendsto p' atBot (𝓝 a)) {Vb : ℝ}
    (hvb : ∀ t, t ≤ 0 → ‖p t - a‖ ≤ Vb) (hvb' : ∀ t, t ≤ 0 → ‖p' t - a‖ ≤ Vb)
    (hL : 4 * lipK G κ m ≤ R) (h0 : q 0 = q' 0) :
    ∀ t, t ≤ 0 → q t = q' t ∧ p t = p' t := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hK := lipK_nonneg (m := m) hG hm hκ
  -- at every time the velocities are a Lipschitz function of the configurations
  have key : ∀ s, s ≤ 0 → ‖p s - p' s‖ ≤ 2 * lipK G κ m * ‖q s - q' s‖ / R := by
    intro s hs
    have hshift : ∀ {f f' : ℝ → Fin n → Pt}, (∀ t, t ≤ 0 → HasDerivAt f (f' t) t) →
        ∀ t, t ≤ 0 → HasDerivAt (fun u => f (u + s)) (f' (t + s)) t :=
      fun h t ht => (h (t + s) (by linarith)).comp_add_const t s
    have habs : ∀ t : ℝ, t ≤ 0 → |t| ≤ |t + s| := by
      intro t ht
      rw [abs_of_nonpos ht, abs_of_nonpos (by linarith : t + s ≤ 0)]
      linarith
    have hsepS : ∀ {f : ℝ → Fin n → Pt},
        (∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖f t j - f t i‖) →
        ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖f (t + s) j - f (t + s) i‖ := by
      intro f h t ht i j hij
      refine le_trans ?_ (h (t + s) (by linarith) i j hij)
      exact mul_le_mul_of_nonneg_left (by linarith [habs t ht]) hκ.le
    have hlimS : ∀ {f : ℝ → Fin n → Pt}, Tendsto f atBot (𝓝 a) →
        Tendsto (fun u => f (u + s)) atBot (𝓝 a) :=
      fun h => h.comp (tendsto_atBot_add_const_right atBot s tendsto_id)
    have h := past_diff (q := fun u => q (u + s)) (p := fun u => p (u + s))
      (q' := fun u => q' (u + s)) (p' := fun u => p' (u + s)) (a := a) (Vb := Vb)
      (hshift hq) (hshift (f' := fun t => accel G m (q t)) hp) (hshift hq')
      (hshift (f' := fun t => accel G m (q' t)) hp') hG hm hκ hR (hsepS hsep) (hsepS hsep')
      (hlimS hlim) (hlimS hlim') (fun t ht => hvb (t + s) (by linarith))
      (fun t ht => hvb' (t + s) (by linarith)) hL
    simpa using h
  set c : ℝ := 2 * lipK G κ m / R with hc
  have hc0 : 0 ≤ c := div_nonneg (mul_nonneg zero_le_two hK) hR0.le
  have hzero : ∀ T, 0 ≤ T → q (-T) - q' (-T) = 0 := by
    intro T hT
    have hf : ∀ u ∈ Icc 0 T, HasDerivAt (fun u => q (-u) - q' (-u))
        (-(p (-u)) - -(p' (-u))) u := by
      intro u hu
      have h1 : HasDerivAt (fun u => q (-u)) (-(p (-u))) u := by
        simpa [Function.comp_def] using
          (hq (-u) (by linarith [hu.1])).scomp u (hasDerivAt_neg u)
      have h2 : HasDerivAt (fun u => q' (-u)) (-(p' (-u))) u := by
        simpa [Function.comp_def] using
          (hq' (-u) (by linarith [hu.1])).scomp u (hasDerivAt_neg u)
      exact h1.sub h2
    have hb : ∀ u ∈ Icc 0 T, ‖-(p (-u)) - -(p' (-u))‖ ≤ c * ‖q (-u) - q' (-u)‖ := by
      intro u hu
      rw [neg_sub_neg, norm_sub_rev]
      have h := key (-u) (by linarith [hu.1])
      have e : 2 * lipK G κ m * ‖q (-u) - q' (-u)‖ / R = c * ‖q (-u) - q' (-u)‖ := by
        rw [hc]; ring
      rwa [e] at h
    have h := (norm_le_exp_integral (η := fun _ => c) continuous_const (fun _ _ => hc0) hf hb
      T ⟨hT, le_rfl⟩).1
    have e0 : q (-(0 : ℝ)) - q' (-(0 : ℝ)) = 0 := by rw [neg_zero, h0, sub_self]
    rw [e0, norm_zero, zero_mul] at h
    exact norm_le_zero_iff.mp h
  intro t ht
  have hqt : q t - q' t = 0 := by
    have h := hzero (-t) (by linarith)
    rwa [neg_neg] at h
  have hpt := key t ht
  rw [hqt, norm_zero, mul_zero, zero_div] at hpt
  exact ⟨sub_eq_zero.mp hqt, sub_eq_zero.mp (norm_le_zero_iff.mp hpt)⟩

/-- **Equivariance of the beam.** Let a symmetry (a linear isometry of the plane combined with a
relabelling that preserves the masses) fix the incoming velocities. If two orbits of the beam on
the past half-line have configurations at time zero that correspond under the symmetry, then the
orbits correspond at all times `t ≤ 0`. -/
theorem past_equivariant_all {q p q' p' : ℝ → Fin n → Pt} {a : Fin n → Pt}
    (hq : ∀ t, t ≤ 0 → HasDerivAt q (p t) t) (hp : ∀ t, t ≤ 0 → HasDerivAt p (accel G m (q t)) t)
    (hq' : ∀ t, t ≤ 0 → HasDerivAt q' (p' t) t)
    (hp' : ∀ t, t ≤ 0 → HasDerivAt p' (accel G m (q' t)) t)
    (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 1 ≤ R)
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hsep' : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q' t j - q' t i‖)
    (hlim : Tendsto p atBot (𝓝 a)) (hlim' : Tendsto p' atBot (𝓝 a)) {Vb : ℝ}
    (hvb : ∀ t, t ≤ 0 → ‖p t - a‖ ≤ Vb) (hvb' : ∀ t, t ≤ 0 → ‖p' t - a‖ ≤ Vb)
    (hL : 4 * lipK G κ m ≤ R)
    (L : Pt →L[ℝ] Pt) (hLi : ∀ x, ‖L x‖ = ‖x‖) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, m (σ i) = m i) (ha : ∀ i, L (a (σ i)) = a i)
    (hq0 : ∀ i, q' 0 i = L (q 0 (σ i))) :
    ∀ t, t ≤ 0 → ∀ i, q' t i = L (q t (σ i)) ∧ p' t i = L (p t (σ i)) := by
  obtain ⟨hqL, hpL, hsepL, hlimL, hvbL⟩ := past_image hq hp hsep hlim hvb L hLi σ hσ ha
  have h := past_unique (q := q') (p := p') (q' := fun s i => L (q s (σ i)))
    (p' := fun s i => L (p s (σ i))) hq' hp' hqL hpL hG hm hκ hR hsep' hsepL hlim' hlimL
    hvb' hvbL hL (funext hq0)
  intro t ht i
  exact ⟨congrFun (h t ht).1 i, congrFun (h t ht).2 i⟩

/-- The statement of `past_equivariant_all` for the velocities at time zero. -/
theorem past_equivariant {q p q' p' : ℝ → Fin n → Pt} {a : Fin n → Pt}
    (hq : ∀ t, t ≤ 0 → HasDerivAt q (p t) t) (hp : ∀ t, t ≤ 0 → HasDerivAt p (accel G m (q t)) t)
    (hq' : ∀ t, t ≤ 0 → HasDerivAt q' (p' t) t)
    (hp' : ∀ t, t ≤ 0 → HasDerivAt p' (accel G m (q' t)) t)
    (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 1 ≤ R)
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hsep' : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q' t j - q' t i‖)
    (hlim : Tendsto p atBot (𝓝 a)) (hlim' : Tendsto p' atBot (𝓝 a)) {Vb : ℝ}
    (hvb : ∀ t, t ≤ 0 → ‖p t - a‖ ≤ Vb) (hvb' : ∀ t, t ≤ 0 → ‖p' t - a‖ ≤ Vb)
    (hL : 4 * lipK G κ m ≤ R)
    (L : Pt →L[ℝ] Pt) (hLi : ∀ x, ‖L x‖ = ‖x‖) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, m (σ i) = m i) (ha : ∀ i, L (a (σ i)) = a i)
    (hq0 : ∀ i, q' 0 i = L (q 0 (σ i))) :
    ∀ i, p' 0 i = L (p 0 (σ i)) := fun i =>
  (past_equivariant_all hq hp hq' hp' hG hm hκ hR hsep hsep' hlim hlim' hvb hvb' hL L hLi σ hσ ha
    hq0 0 le_rfl i).2

/-- **Symmetry of the beam.** An orbit of the beam on the past half-line whose incoming
velocities and whose configuration at time zero are fixed by a symmetry has velocities at time
zero fixed by it. -/
theorem past_symmetric {q p : ℝ → Fin n → Pt} {a : Fin n → Pt}
    (hq : ∀ t, t ≤ 0 → HasDerivAt q (p t) t) (hp : ∀ t, t ≤ 0 → HasDerivAt p (accel G m (q t)) t)
    (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 1 ≤ R)
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hlim : Tendsto p atBot (𝓝 a)) {Vb : ℝ} (hvb : ∀ t, t ≤ 0 → ‖p t - a‖ ≤ Vb)
    (hL : 4 * lipK G κ m ≤ R)
    (L : Pt →L[ℝ] Pt) (hLi : ∀ x, ‖L x‖ = ‖x‖) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, m (σ i) = m i) (ha : ∀ i, L (a (σ i)) = a i)
    (hq0 : ∀ i, L (q 0 (σ i)) = q 0 i) :
    ∀ i, L (p 0 (σ i)) = p 0 i := fun i =>
  (past_equivariant hq hp hq hp hG hm hκ hR hsep hsep hlim hlim hvb hvb hL L hLi σ hσ ha
    (fun i => (hq0 i).symm) i).symm

/-! ## Two symmetries of the plane -/

/-- The reflection in the line spanned by a unit vector `e`. -/
noncomputable def lineReflection (e : Pt) : Pt →L[ℝ] Pt :=
  (2 : ℝ) • (innerSL ℝ e).smulRight e - ContinuousLinearMap.id ℝ Pt

lemma lineReflection_apply (e x : Pt) : lineReflection e x = (2 * ⟪e, x⟫) • e - x := by
  simp [lineReflection, mul_smul]

lemma norm_lineReflection {e : Pt} (he : ‖e‖ = 1) (x : Pt) : ‖lineReflection e x‖ = ‖x‖ := by
  have h : ‖lineReflection e x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [lineReflection_apply, norm_sub_sq_real, norm_smul, real_inner_smul_left, he, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  have h2 := congrArg Real.sqrt h
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h2

lemma lineReflection_smul {e : Pt} (he : ‖e‖ = 1) (c : ℝ) :
    lineReflection e (c • e) = c • e := by
  rw [lineReflection_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
  have h : (2 * (c * 1 ^ 2)) • e = c • e + c • e := by
    rw [← add_smul]
    congr 1
    ring
  rw [h, add_sub_cancel_right]

lemma eq_smul_of_lineReflection {e x : Pt} (h : lineReflection e x = x) : x = ⟪e, x⟫ • e := by
  rw [lineReflection_apply] at h
  have h2 : (2 : ℝ) • (⟪e, x⟫ • e) = (2 : ℝ) • x := by
    rw [smul_smul, two_smul ℝ x]
    exact eq_add_of_sub_eq h
  exact (smul_right_injective Pt (show (2 : ℝ) ≠ 0 by norm_num) h2).symm

/-- The point reflection. -/
noncomputable def negCLM : Pt →L[ℝ] Pt := -ContinuousLinearMap.id ℝ Pt

lemma negCLM_apply (x : Pt) : negCLM x = -x := rfl

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  intro i
  fin_cases i
  exacts [h0, h1, h2]

private lemma eq_zero_of_neg_eq {x : Pt} (h : -x = x) : x = 0 := by
  have h2 : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel x
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **The beam through a symmetric collinear configuration.** Three bodies with `m 0 = m 2`,
incoming velocities `(v 0, 0, -v 0) e` and configuration `(ξ 0, 0, -ξ 0) e` at time zero: the
velocities at time zero are `(-s, 0, s) e` for a real number `s`. -/
theorem symmetric_beam_velocity {m : Fin 3 → ℝ} {q p : ℝ → Fin 3 → Pt} {e : Pt}
    {v ξ : Fin 3 → ℝ}
    (hq : ∀ t, t ≤ 0 → HasDerivAt q (p t) t) (hp : ∀ t, t ≤ 0 → HasDerivAt p (accel G m (q t)) t)
    (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 1 ≤ R)
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hlim : Tendsto p atBot (𝓝 fun i => v i • e)) {Vb : ℝ}
    (hvb : ∀ t, t ≤ 0 → ‖p t - fun i => v i • e‖ ≤ Vb)
    (hL : 4 * lipK G κ m ≤ R) (he : ‖e‖ = 1) (hm02 : m 0 = m 2)
    (hv1 : v 1 = 0) (hv2 : v 2 = -v 0) (hξ1 : ξ 1 = 0) (hξ2 : ξ 2 = -ξ 0)
    (hq0 : q 0 = fun i => ξ i • e) :
    ∃ s : ℝ, p 0 0 = (-s) • e ∧ p 0 1 = 0 ∧ p 0 2 = s • e := by
  -- the reflection in the line
  have hline : ∀ i, lineReflection e (p 0 i) = p 0 i :=
    past_symmetric hq hp hG hm hκ hR hsep hlim hvb hL (lineReflection e) (norm_lineReflection he)
      (Equiv.refl _) (fun _ => rfl) (fun i => lineReflection_smul he (v i))
      (fun i => by rw [hq0]; exact lineReflection_smul he (ξ i))
  -- the point reflection with the exchange of bodies 0 and 2
  have s0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := Equiv.swap_apply_left 0 2
  have s2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := Equiv.swap_apply_right 0 2
  have s1 : Equiv.swap (0 : Fin 3) 2 1 = 1 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hswap : ∀ i, negCLM (p 0 (Equiv.swap (0 : Fin 3) 2 i)) = p 0 i := by
    refine past_symmetric hq hp hG hm hκ hR hsep hlim hvb hL negCLM (fun x => norm_neg x)
      (Equiv.swap 0 2) ?_ ?_ ?_
    · refine forall_fin3 ?_ ?_ ?_
      · rw [s0]; exact hm02.symm
      · rw [s1]
      · rw [s2]; exact hm02
    · refine forall_fin3 ?_ ?_ ?_
      · show negCLM (v (Equiv.swap (0 : Fin 3) 2 0) • e) = v 0 • e
        rw [s0, hv2, negCLM_apply, neg_smul, neg_neg]
      · show negCLM (v (Equiv.swap (0 : Fin 3) 2 1) • e) = v 1 • e
        rw [s1, hv1, negCLM_apply, zero_smul, neg_zero]
      · show negCLM (v (Equiv.swap (0 : Fin 3) 2 2) • e) = v 2 • e
        rw [s2, hv2, negCLM_apply, neg_smul]
    · rw [hq0]
      refine forall_fin3 ?_ ?_ ?_
      · show negCLM (ξ (Equiv.swap (0 : Fin 3) 2 0) • e) = ξ 0 • e
        rw [s0, hξ2, negCLM_apply, neg_smul, neg_neg]
      · show negCLM (ξ (Equiv.swap (0 : Fin 3) 2 1) • e) = ξ 1 • e
        rw [s1, hξ1, negCLM_apply, zero_smul, neg_zero]
      · show negCLM (ξ (Equiv.swap (0 : Fin 3) 2 2) • e) = ξ 2 • e
        rw [s2, hξ2, negCLM_apply, neg_smul]
  have h1 : p 0 1 = 0 := by
    have h := hswap 1
    rw [s1, negCLM_apply] at h
    exact eq_zero_of_neg_eq h
  have h2 : -p 0 0 = p 0 2 := by
    have h := hswap 2
    rwa [s2, negCLM_apply] at h
  have h0 : p 0 0 = ⟪e, p 0 0⟫ • e := eq_smul_of_lineReflection (hline 0)
  refine ⟨-⟪e, p 0 0⟫, ?_, h1, ?_⟩
  · rw [neg_neg]
    exact h0
  · rw [← h2, neg_smul, ← h0]

/-! ## The reduced state -/

open Reduced in
/-- The reduced state of a rectilinear state with the middle body at rest at the centre lies on
the symmetric line, for every direction of the line. -/
theorem toState_symmetric_line {c : ℝ} (hc : c ≠ 0) {w : ℂ} (hw : w ≠ 0) (d : ℝ) :
    toState ((c : ℂ) * w) 0 ((d : ℂ) * w) 0 = symState (bigR ((c : ℂ) * w) 0 * d / c) := by
  have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have h1 : ((bigR ((c : ℂ) * w) 0 : ℂ) * ((d : ℂ) * w) / ((c : ℂ) * w))
      = ((bigR ((c : ℂ) * w) 0 * d / c : ℝ) : ℂ) := by
    push_cast
    rw [div_eq_div_iff (mul_ne_zero hcc hw) hcc]
    ring
  ext
  · simp [toState, symState]
  · simp [toState, symState]
  · show ((bigR ((c : ℂ) * w) 0 : ℂ) * ((d : ℂ) * w) / ((c : ℂ) * w)).re = _
    rw [h1, Complex.ofReal_re]
    rfl
  · show ((bigR ((c : ℂ) * w) 0 : ℂ) * ((d : ℂ) * w) / ((c : ℂ) * w)).im = _
    rw [h1, Complex.ofReal_im]
    rfl
  · simp [toState, symState]
  · simp [toState, symState]

open Reduced in
/-- The Jacobi vectors of a symmetric rectilinear state. -/
lemma jacobi_symmetric {q p : ℝ → Fin 3 → Pt} {e : Pt} {ξ : Fin 3 → ℝ} {s : ℝ}
    (hξ1 : ξ 1 = 0) (hξ2 : ξ 2 = -ξ 0) (hq0 : q 0 = fun i => ξ i • e)
    (h0 : p 0 0 = (-s) • e) (h1 : p 0 1 = 0) (h2 : p 0 2 = s • e) :
    jacobiZ₁ q 0 = ((-(2 * b0 * ξ 0) : ℝ) : ℂ) * toC e ∧ jacobiZ₂ q 0 = 0 ∧
      jacobiZ₁ p 0 = ((2 * b0 * s : ℝ) : ℂ) * toC e ∧ jacobiZ₂ p 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (b0 : ℂ) * (toC (q 0 2) - toC (q 0 0)) = _
    rw [hq0]
    simp only [map_smul, Complex.real_smul, hξ2]
    push_cast
    ring
  · show (a0 : ℂ) * toC (q 0 1) = 0
    rw [hq0]
    simp [hξ1]
  · show (b0 : ℂ) * (toC (p 0 2) - toC (p 0 0)) = _
    rw [h2, h0]
    simp only [map_smul, Complex.real_smul]
    push_cast
    ring
  · show (a0 : ℂ) * toC (p 0 1) = 0
    rw [h1]
    simp

open Reduced in
/-- **The reduced state of the symmetric beam at time zero.** For positions `(ξ 0, 0, -ξ 0) e`
and velocities `(-s, 0, s) e` the reduced state is the point of the symmetric line with
coordinate `R s / (-ξ 0)`, where `R = r^(3/2)`. -/
theorem symmetric_beam_state {q p : ℝ → Fin 3 → Pt} {e : Pt} {ξ : Fin 3 → ℝ} {s : ℝ}
    (he : e ≠ 0) (hξ0 : ξ 0 ≠ 0) (hξ1 : ξ 1 = 0) (hξ2 : ξ 2 = -ξ 0)
    (hq0 : q 0 = fun i => ξ i • e)
    (h0 : p 0 0 = (-s) • e) (h1 : p 0 1 = 0) (h2 : p 0 2 = s • e) :
    toState (jacobiZ₁ q 0) (jacobiZ₂ q 0) (jacobiZ₁ p 0) (jacobiZ₂ p 0) =
      symState (bigR (jacobiZ₁ q 0) 0 * (2 * b0 * s) / (-(2 * b0 * ξ 0))) := by
  obtain ⟨hZ1, hZ2, hV1, hV2⟩ := jacobi_symmetric hξ1 hξ2 hq0 h0 h1 h2
  have hw : toC e ≠ 0 := fun h => he (toC_injective (h.trans (map_zero toC).symm))
  have hc : -(2 * b0 * ξ 0) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero b0_pos.ne') hξ0)
  rw [hZ2, hV2, hV1, hZ1]
  exact toState_symmetric_line hc hw _

/-! ## Energy on the past half-line -/

/-- The derivative of twice the energy vanishes at a time at which Newton's equations hold and
there is no collision. (The proof of `hasDerivAt_energy2`, which is stated for solutions defined
for all time, uses the equations at the one time only.) -/
theorem hasDerivAt_energy2_at {q p : ℝ → Fin n → Pt} {t : ℝ}
    (hq : ∀ i, HasDerivAt (fun s => q s i) (p t i) t)
    (hp : ∀ i, HasDerivAt (fun s => p s i) (accel G m (q t) i) t)
    (hfree : ∀ i j, i ≠ j → q t i ≠ q t j) :
    HasDerivAt (fun s => energy2 G m (q s) (p s)) 0 t := by
  have hK : HasDerivAt (fun s => ∑ i, m i * ‖p s i‖ ^ 2)
      (∑ i, m i * (2 * (inner ℝ (p t i) (accel G m (q t) i) : ℝ))) t :=
    HasDerivAt.fun_sum fun i _ => ((hp i).norm_sq).const_mul (m i)
  have hU : HasDerivAt (fun s => pot2 m (q s))
      (∑ i, ∑ j, (if j = i then 0 else m i * m j *
        (-(inner ℝ (pairKernel (q t j - q t i)) (p t j - p t i) : ℝ)))) t := by
    unfold pot2
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    by_cases h : j = i
    · simp only [if_pos h]; exact hasDerivAt_const t 0
    · simp only [if_neg h]
      have hr : HasDerivAt (fun s => q s j - q s i) (p t j - p t i) t := (hq j).sub (hq i)
      exact (hasDerivAt_inv_norm hr (sub_ne_zero.mpr (hfree j i h))).const_mul (m i * m j)
  have hE := hK.sub (hU.const_mul G)
  have hzero : ∑ i, m i * (2 * (inner ℝ (p t i) (accel G m (q t) i) : ℝ))
      - G * ∑ i, ∑ j, (if j = i then 0 else m i * m j *
        (-(inner ℝ (pairKernel (q t j - q t i)) (p t j - p t i) : ℝ))) = 0 := by
    have h1 : ∑ i, m i * (2 * (inner ℝ (p t i) (accel G m (q t) i) : ℝ))
        - G * ∑ i, ∑ j, (if j = i then 0 else m i * m j *
          (-(inner ℝ (pairKernel (q t j - q t i)) (p t j - p t i) : ℝ)))
        = G * ∑ i, ∑ j, (if j = i then 0 else m i * m j *
          ((inner ℝ (p t i) (pairKernel (q t j - q t i)) : ℝ)
            + (inner ℝ (p t j) (pairKernel (q t j - q t i)) : ℝ))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_accel, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · ring
      · rw [inner_sub_right, real_inner_comm (p t j), real_inner_comm (p t i)]
        ring
    rw [h1, sum_sum_antisymm, mul_zero]
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij, if_neg (Ne.symm hij), ← neg_sub (q t j) (q t i), pairKernel_neg,
        inner_neg_right, inner_neg_right]
      ring
  rw [hzero] at hE
  exact hE

/-- **Energy of the beam.** Twice the energy at time zero of an orbit of the beam on the past
half-line equals the kinetic energy of the incoming velocities. -/
theorem past_energy {q p : ℝ → Fin n → Pt} {a : Fin n → Pt}
    (hq : ∀ t, t ≤ 0 → HasDerivAt q (p t) t) (hp : ∀ t, t ≤ 0 → HasDerivAt p (accel G m (q t)) t)
    (hκ : 0 < κ) (hR : 0 < R)
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hlim : Tendsto p atBot (𝓝 a)) :
    energy2 G m (q 0) (p 0) = ∑ i, m i * ‖a i‖ ^ 2 := by
  set f : ℝ → ℝ := fun s => energy2 G m (q s) (p s) with hf
  have hd : ∀ t, t ≤ 0 → HasDerivAt f 0 t := by
    intro t ht
    refine hasDerivAt_energy2_at (fun i => hasDerivAt_pi.mp (hq t ht) i)
      (fun i => hasDerivAt_pi.mp (hp t ht) i) fun i j hij h => ?_
    have h1 := hsep t ht i j hij
    rw [h, sub_self, norm_zero] at h1
    have h2 : 0 < κ * (R + |t|) := by positivity
    linarith
  have hconst : ∀ t, t ≤ 0 → f t = f 0 := by
    intro t ht
    have hc : ContinuousOn f (Icc t 0) :=
      fun x hx => (hd x hx.2).continuousAt.continuousWithinAt
    exact (constant_of_has_deriv_right_zero hc
      (fun x hx => (hd x hx.2.le).hasDerivWithinAt) 0 (right_mem_Icc.mpr ht)).symm
  have hkin : Tendsto (fun s => ∑ i, m i * ‖p s i‖ ^ 2) atBot (𝓝 (∑ i, m i * ‖a i‖ ^ 2)) :=
    tendsto_finsetSum _ fun i _ => ((((tendsto_pi_nhds.mp hlim) i).norm).pow 2).const_mul (m i)
  have hpot : Tendsto (fun s => pot2 m (q s)) atBot (𝓝 0) := by
    have h := tendsto_pot2_zero (m := m) (q := fun s => q (-|s|)) tendsto_abs_atBot_atTop hκ hR
      (fun s i j hij => by simpa using hsep (-|s|) (neg_nonpos.mpr (abs_nonneg s)) i j hij)
    refine h.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
    rw [abs_of_nonpos hs, neg_neg]
  have hlimf : Tendsto f atBot (𝓝 (∑ i, m i * ‖a i‖ ^ 2 - G * 0)) :=
    hkin.sub (hpot.const_mul G)
  have hev : f =ᶠ[atBot] fun _ => f 0 := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs using hconst s hs
  have h2 := tendsto_nhds_unique (hlimf.congr' hev) tendsto_const_nhds
  have h3 : f 0 = energy2 G m (q 0) (p 0) := rfl
  linarith

/-! ## The coordinate on the symmetric line -/

/-- Twice the energy of a symmetric rectilinear state of three unit masses. -/
lemma energy2_symmetric {e : Pt} (he : ‖e‖ = 1) {ξ : Fin 3 → ℝ} {s : ℝ} (hξ0 : ξ 0 ≠ 0)
    (hξ1 : ξ 1 = 0) (hξ2 : ξ 2 = -ξ 0) {x y : Fin 3 → Pt} (hx : x = fun i => ξ i • e)
    (h0 : y 0 = (-s) • e) (h1 : y 1 = 0) (h2 : y 2 = s • e) :
    energy2 1 (fun _ => 1) x y = 2 * s ^ 2 - 5 / |ξ 0| := by
  have hA : 0 < |ξ 0| := abs_pos.mpr hξ0
  have hd : ∀ i j, ‖x j - x i‖ = |ξ j - ξ i| := by
    intro i j
    rw [hx]
    show ‖ξ j • e - ξ i • e‖ = _
    rw [← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
  have d10 : ‖x 1 - x 0‖ = |ξ 0| := by rw [hd, hξ1, zero_sub, abs_neg]
  have d01 : ‖x 0 - x 1‖ = |ξ 0| := by rw [hd, hξ1, sub_zero]
  have d20 : ‖x 2 - x 0‖ = 2 * |ξ 0| := by
    rw [hd, hξ2, show -ξ 0 - ξ 0 = -(2 * ξ 0) by ring, abs_neg, abs_mul, abs_two]
  have d02 : ‖x 0 - x 2‖ = 2 * |ξ 0| := by
    rw [hd, hξ2, show ξ 0 - -ξ 0 = 2 * ξ 0 by ring, abs_mul, abs_two]
  have d21 : ‖x 2 - x 1‖ = |ξ 0| := by rw [hd, hξ2, hξ1, sub_zero, abs_neg]
  have d12 : ‖x 1 - x 2‖ = |ξ 0| := by rw [hd, hξ1, hξ2, zero_sub, neg_neg]
  have hpot : pot2 (fun _ : Fin 3 => (1 : ℝ)) x = 5 / |ξ 0| := by
    simp [pot2, Fin.sum_univ_three, d10, d01, d20, d02, d21, d12]
    field_simp
    try ring
  have hkin : ∑ i : Fin 3, (1 : ℝ) * ‖y i‖ ^ 2 = 2 * s ^ 2 := by
    rw [Fin.sum_univ_three, h0, h1, h2, norm_smul, norm_smul, he, norm_zero, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_neg, mul_one, sq_abs]
    ring
  unfold energy2
  rw [hkin, hpot, one_mul]

open Reduced in
/-- The energy, in Jacobi vectors, of a rectilinear state with the middle body at rest at the
centre. -/
lemma energy_symmetric_line (c d : ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    energy ((c : ℂ) * w) 0 ((d : ℂ) * w) 0 = d ^ 2 / 2 - (b0 / |c| + 2 / (b0 * |c|)) := by
  have n1 : Complex.normSq ((d : ℂ) * w) = d ^ 2 := by
    rw [map_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, hw]
    ring
  have a1 : ‖(c : ℂ) * w‖ = |c| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hw, mul_one]
  have a2 : ‖(a0 : ℂ) * 0 + b0 * ((c : ℂ) * w)‖ = b0 * |c| := by
    rw [mul_zero, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs, a1, abs_of_pos b0_pos]
  have a3 : ‖(a0 : ℂ) * 0 - b0 * ((c : ℂ) * w)‖ = b0 * |c| := by
    rw [show ((a0 : ℂ) * 0 - b0 * ((c : ℂ) * w)) = -((a0 : ℂ) * 0 + b0 * ((c : ℂ) * w)) by ring,
      norm_neg, a2]
  unfold energy
  rw [n1, a1, a2, a3, map_zero]
  ring

open Reduced in
/-- **The coordinate of the symmetric beam on the symmetric line.** Three unit masses, `G = 1`,
incoming velocities `(v 0, 0, -v 0) e` with `v 0 ≠ 0`, configuration `(ξ 0, 0, -ξ 0) e` at time
zero, velocities within `Vb < |v 0|` of the incoming ones. The reduced state at time zero is the
point `a₀` of the symmetric line, with `v_E² < a₀²`, and `a₀` has the sign of `v 0 * ξ 0`. -/
theorem symmetric_beam_reduced {q p : ℝ → Fin 3 → Pt} {e : Pt} {v ξ : Fin 3 → ℝ}
    (hq : ∀ t, t ≤ 0 → HasDerivAt q (p t) t)
    (hp : ∀ t, t ≤ 0 → HasDerivAt p (accel 1 (fun _ => 1) (q t)) t)
    (hκ : 0 < κ) (hR : 1 ≤ R)
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hlim : Tendsto p atBot (𝓝 fun i => v i • e)) {Vb : ℝ}
    (hvb : ∀ t, t ≤ 0 → ‖p t - fun i => v i • e‖ ≤ Vb)
    (hL : 4 * lipK 1 κ (fun _ : Fin 3 => (1 : ℝ)) ≤ R) (he : ‖e‖ = 1)
    (hv0 : v 0 ≠ 0) (hVb : Vb < |v 0|) (hv1 : v 1 = 0) (hv2 : v 2 = -v 0)
    (hξ0 : ξ 0 ≠ 0) (hξ1 : ξ 1 = 0) (hξ2 : ξ 2 = -ξ 0) (hq0 : q 0 = fun i => ξ i • e) :
    ∃ a₀ : ℝ, toState (jacobiZ₁ q 0) (jacobiZ₂ q 0) (jacobiZ₁ p 0) (jacobiZ₂ p 0) = symState a₀ ∧
      vE ^ 2 < a₀ ^ 2 ∧ 0 < a₀ * (v 0 * ξ 0) := by
  obtain ⟨s, h0, h1, h2⟩ := symmetric_beam_velocity hq hp zero_le_one (fun _ => zero_le_one) hκ hR
    hsep hlim hvb hL he rfl hv1 hv2 hξ1 hξ2 hq0
  have he0 : e ≠ 0 := fun h => by rw [h, norm_zero] at he; exact zero_ne_one he
  have hstate := symmetric_beam_state he0 hξ0 hξ1 hξ2 hq0 h0 h1 h2
  obtain ⟨hZ1, hZ2, hV1, hV2⟩ := jacobi_symmetric hξ1 hξ2 hq0 h0 h1 h2
  have hA : 0 < |ξ 0| := abs_pos.mpr hξ0
  -- the energy is positive
  have hE : energy2 1 (fun _ => 1) (q 0) (p 0) = ∑ i : Fin 3, (1 : ℝ) * ‖v i • e‖ ^ 2 :=
    past_energy hq hp hκ (lt_of_lt_of_le one_pos hR) hsep hlim
  have hE2 : 2 * s ^ 2 - 5 / |ξ 0| = 2 * v 0 ^ 2 := by
    rw [← energy2_symmetric he hξ0 hξ1 hξ2 hq0 h0 h1 h2, hE, Fin.sum_univ_three, hv1, hv2,
      norm_smul, norm_smul, norm_smul, he, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_neg, abs_zero, mul_one, zero_mul, one_mul, one_mul, sq_abs]
    ring
  have hpos : 0 < 2 * s ^ 2 - 5 / |ξ 0| := by
    rw [hE2]
    positivity
  -- the energy relation on the symmetric line
  have hw : ‖toC e‖ = 1 := by rw [abs_toC, he]
  have hw0 : toC e ≠ 0 := fun h => he0 (toC_injective (h.trans (map_zero toC).symm))
  have hc : -(2 * b0 * ξ 0) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero b0_pos.ne') hξ0)
  have hcc : ((-(2 * b0 * ξ 0) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc
  have hZne : jacobiZ₁ q 0 ≠ 0 := by rw [hZ1]; exact mul_ne_zero hcc hw0
  have hb0c : (b0 : ℂ) ≠ 0 := by exact_mod_cast b0_pos.ne'
  have hGA : (a0 : ℂ) * 0 + b0 * jacobiZ₁ q 0 ≠ 0 := by
    rw [mul_zero, zero_add]; exact mul_ne_zero hb0c hZne
  have hGB : (a0 : ℂ) * 0 - b0 * jacobiZ₁ q 0 ≠ 0 := by
    rw [mul_zero, zero_sub]; exact neg_ne_zero.mpr (mul_ne_zero hb0c hZne)
  have hG := toState_G (Z₁ := jacobiZ₁ q 0) (Z₂ := 0) (V₁ := jacobiZ₁ p 0) (V₂ := 0) hZne hGA hGB
  have hen : energy (jacobiZ₁ q 0) 0 (jacobiZ₁ p 0) 0 = (2 * s ^ 2 - 5 / |ξ 0|) / 2 := by
    rw [hZ1, hV1, energy_symmetric_line _ _ hw, abs_neg, abs_mul, abs_mul, abs_two,
      abs_of_pos b0_pos]
    have e1 : (2 * b0 * s) ^ 2 / 2 = s ^ 2 := by
      rw [mul_pow, mul_pow, b0_sq]; ring
    have e2 : b0 / (2 * b0 * |ξ 0|) = 1 / (2 * |ξ 0|) := by
      rw [div_eq_div_iff (mul_pos (mul_pos two_pos b0_pos) hA).ne' (mul_pos two_pos hA).ne']
      ring
    have e3 : 2 / (b0 * (2 * b0 * |ξ 0|)) = 2 / |ξ 0| := by
      rw [show b0 * (2 * b0 * |ξ 0|) = 2 * b0 ^ 2 * |ξ 0| by ring, b0_sq]
      norm_num
    rw [e1, e2, e3]
    field_simp
    try ring
  set a₀ : ℝ := bigR (jacobiZ₁ q 0) 0 * (2 * b0 * s) / (-(2 * b0 * ξ 0)) with ha₀
  rw [hZ2, hV2] at hstate
  rw [hstate, G_symState, symState_N, one_mul, hen] at hG
  have hsize : 0 < size (jacobiZ₁ q 0) 0 := size_pos (0 : ℂ) hZne
  have hbig : 0 < bigR (jacobiZ₁ q 0) 0 := bigR_pos (0 : ℂ) hZne
  have hsq : vE ^ 2 < a₀ ^ 2 := by
    have h3 : 0 < size (jacobiZ₁ q 0) 0 * ((2 * s ^ 2 - 5 / |ξ 0|) / 2) :=
      mul_pos hsize (by linarith)
    rw [vE_sq]
    linarith
  -- the sign
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hpos
    have : 0 < 5 / |ξ 0| := by positivity
    nlinarith
  have hsign : a₀ * (s * ξ 0) < 0 := by
    have e : a₀ * (s * ξ 0) = -(bigR (jacobiZ₁ q 0) 0 * s ^ 2) := by
      rw [ha₀]
      have hb0r : b0 ≠ 0 := b0_pos.ne'
      field_simp
      try ring
    rw [e]
    have : 0 < bigR (jacobiZ₁ q 0) 0 * s ^ 2 := mul_pos hbig (by positivity)
    linarith
  have hsv : s * v 0 < 0 := by
    have h4 : ‖p 0 0 - v 0 • e‖ ≤ Vb :=
      (norm_le_pi_norm (p 0 - fun i => v i • e) 0).trans (hvb 0 le_rfl)
    rw [h0, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs] at h4
    have h5 : |-s - v 0| < |v 0| := lt_of_le_of_lt h4 hVb
    have h6 := sq_lt_sq.mpr h5
    have h7 : (-s - v 0) ^ 2 = s ^ 2 + 2 * (s * v 0) + v 0 ^ 2 := by ring
    rw [h7] at h6
    have hs2 : 0 < s ^ 2 := by positivity
    linarith
  refine ⟨a₀, ?_, hsq, ?_⟩
  · rw [hZ2, hV2]
    exact hstate
  · have hprod : 0 < (a₀ * (s * ξ 0)) * (s * v 0) := mul_pos_of_neg_of_neg hsign hsv
    have e : (a₀ * (s * ξ 0)) * (s * v 0) = (a₀ * (v 0 * ξ 0)) * s ^ 2 := by ring
    rw [e] at hprod
    exact (pos_iff_pos_of_mul_pos hprod).mpr (by positivity)

open Reduced in
lemma symState_rev (a : ℝ) : (symState a).rev = symState (-a) := by
  simp [State.rev, symState]

open Reduced in
/-- **The symmetric beam enters along the explicit orbit.** With the hypotheses of
`symmetric_beam_reduced` and bodies that approach each other (`v 0 * ξ 0 < 0`), the time
reversal of the reduced state at time zero is the point at time `0` of one of the explicit orbits
`Reduced.symOrbitVec u₀`, `0 < u₀ < 1`. These are orbits of the reduced field with positive
energy that tend to the Euler point `E⁺` in the past (`Reduced.hasDerivAt_symOrbit_vec`,
`Reduced.G_symOrbit_pos`, `Reduced.tendsto_symOrbit_vec`). -/
theorem symmetric_beam_on_euler_orbit {q p : ℝ → Fin 3 → Pt} {e : Pt} {v ξ : Fin 3 → ℝ}
    (hq : ∀ t, t ≤ 0 → HasDerivAt q (p t) t)
    (hp : ∀ t, t ≤ 0 → HasDerivAt p (accel 1 (fun _ => 1) (q t)) t)
    (hκ : 0 < κ) (hR : 1 ≤ R)
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hlim : Tendsto p atBot (𝓝 fun i => v i • e)) {Vb : ℝ}
    (hvb : ∀ t, t ≤ 0 → ‖p t - fun i => v i • e‖ ≤ Vb)
    (hL : 4 * lipK 1 κ (fun _ : Fin 3 => (1 : ℝ)) ≤ R) (he : ‖e‖ = 1)
    (hVb : Vb < |v 0|) (hv1 : v 1 = 0) (hv2 : v 2 = -v 0)
    (hξ1 : ξ 1 = 0) (hξ2 : ξ 2 = -ξ 0) (hq0 : q 0 = fun i => ξ i • e)
    (happ : v 0 * ξ 0 < 0) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ u₀ < 1 ∧
      (toState (jacobiZ₁ q 0) (jacobiZ₂ q 0) (jacobiZ₁ p 0) (jacobiZ₂ p 0)).rev.toVec
        = symOrbitVec u₀ 0 := by
  have hv0 : v 0 ≠ 0 := fun h => by rw [h, zero_mul] at happ; exact lt_irrefl _ happ
  have hξ0 : ξ 0 ≠ 0 := fun h => by rw [h, mul_zero] at happ; exact lt_irrefl _ happ
  obtain ⟨a₀, hst, hsq, hsign⟩ := symmetric_beam_reduced hq hp hκ hR hsep hlim hvb hL he hv0 hVb
    hv1 hv2 hξ0 hξ1 hξ2 hq0
  have ha : a₀ < 0 := by
    by_contra h
    push_neg at h
    have h2 := mul_nonpos_of_nonneg_of_nonpos h happ.le
    linarith
  have hv : vE < -a₀ := by
    by_contra h
    push_neg at h
    have h3 := vE_pos
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : (0 : ℝ) ≤ vE - a₀)]
  obtain ⟨u₀, hu0, hu1, hu⟩ := exists_symOrbit_through hv
  refine ⟨u₀, hu0, hu1, ?_⟩
  rw [hst, symState_rev, symOrbitVec, hu]

/-! ## The exchange symmetry in the reduced variables -/

namespace Reduced

/-- The exchange symmetry `(ζ, β₁, β₂) ↦ (-ζ, β₁, -β₂)`: the point reflection composed with the
exchange of bodies 1 and 3. (The mirror symmetry `State.sym` is this map composed with the
reflection in the line.) -/
def State.ex (s : State) : State := ⟨-s.x, -s.y, s.a, s.b, -s.c, -s.d⟩

namespace State

variable (s : State)

@[simp] lemma ex_N : s.ex.N = s.N := by simp [N, ex]
@[simp] lemma ex_P : s.ex.P = s.M := by simp only [P, M, ex]; ring
@[simp] lemma ex_M : s.ex.M = s.P := by simp only [P, M, ex]; ring
@[simp] lemma ex_iP : s.ex.iP = s.iM := by simp [iP, iM]
@[simp] lemma ex_iM : s.ex.iM = s.iP := by simp [iP, iM]
@[simp] lemma ex_rN : s.ex.rN = s.rN := by simp [rN]
@[simp] lemma ex_v : s.ex.v = s.v := by simp only [v, ex_N]; simp only [ex]; ring

/-- The reduced field commutes with the exchange symmetry. -/
theorem field_ex : s.ex.field = s.field.ex := by
  ext
  · simp only [field, ex]; ring
  · simp only [field, ex]; ring
  · simp only [field, ex_N, ex_rN, ex_v, F1r, ex_iP, ex_iM]; simp only [ex]; ring
  · simp only [field, ex_N, ex_rN, ex_v, F1i, ex_iP, ex_iM]; simp only [ex]; ring
  · simp only [field, ex_N, ex_rN, ex_v, F2r, ex_iP, ex_iM]; simp only [ex]; ring
  · simp only [field, ex_N, ex_rN, ex_v, F2i, ex_iP, ex_iM]; simp only [ex]; ring

end State

end Reduced

open Reduced in
/-- Changing the sign of the second Jacobi vector and of its velocity acts on the reduced state
by `(ζ, β₁, β₂) ↦ (-ζ, β₁, -β₂)`. -/
theorem toState_neg (Z₁ Z₂ V₁ V₂ : ℂ) :
    toState Z₁ (-Z₂) V₁ (-V₂) = (toState Z₁ Z₂ V₁ V₂).ex := by
  have hR : bigR Z₁ (-Z₂) = bigR Z₁ Z₂ := by
    simp [bigR, size, inertia]
  have e1 : (-Z₂) / Z₁ = -(Z₂ / Z₁) := neg_div _ _
  have e2 : (bigR Z₁ Z₂ : ℂ) * (-V₂) / Z₁ = -((bigR Z₁ Z₂ : ℂ) * V₂ / Z₁) := by ring
  ext
  · show ((-Z₂) / Z₁).re = -(Z₂ / Z₁).re
    rw [e1, Complex.neg_re]
  · show ((-Z₂) / Z₁).im = -(Z₂ / Z₁).im
    rw [e1, Complex.neg_im]
  · show ((bigR Z₁ (-Z₂) : ℂ) * V₁ / Z₁).re = ((bigR Z₁ Z₂ : ℂ) * V₁ / Z₁).re
    rw [hR]
  · show ((bigR Z₁ (-Z₂) : ℂ) * V₁ / Z₁).im = ((bigR Z₁ Z₂ : ℂ) * V₁ / Z₁).im
    rw [hR]
  · show ((bigR Z₁ (-Z₂) : ℂ) * (-V₂) / Z₁).re = -((bigR Z₁ Z₂ : ℂ) * V₂ / Z₁).re
    rw [hR, e2, Complex.neg_re]
  · show ((bigR Z₁ (-Z₂) : ℂ) * (-V₂) / Z₁).im = -((bigR Z₁ Z₂ : ℂ) * V₂ / Z₁).im
    rw [hR, e2, Complex.neg_im]

open Reduced in
/-- **The exchange symmetry of the symmetric beam.** Three bodies with `m 0 = m 2` and incoming
velocities `(v 0, 0, -v 0) e`. If the configurations at time zero of two orbits of the beam
correspond under the point reflection with the exchange of bodies 0 and 2, their reduced states
at time zero correspond under `(ζ, β₁, β₂) ↦ (-ζ, β₁, -β₂)`. -/
theorem exchange_reduced {m : Fin 3 → ℝ} {q p q' p' : ℝ → Fin 3 → Pt} {e : Pt} {v : Fin 3 → ℝ}
    (hq : ∀ t, t ≤ 0 → HasDerivAt q (p t) t) (hp : ∀ t, t ≤ 0 → HasDerivAt p (accel G m (q t)) t)
    (hq' : ∀ t, t ≤ 0 → HasDerivAt q' (p' t) t)
    (hp' : ∀ t, t ≤ 0 → HasDerivAt p' (accel G m (q' t)) t)
    (hG : 0 ≤ G) (hm : ∀ j, 0 ≤ m j) (hκ : 0 < κ) (hR : 1 ≤ R)
    (hsep : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q t j - q t i‖)
    (hsep' : ∀ t, t ≤ 0 → ∀ i j, i ≠ j → κ * (R + |t|) ≤ ‖q' t j - q' t i‖)
    (hlim : Tendsto p atBot (𝓝 fun i => v i • e))
    (hlim' : Tendsto p' atBot (𝓝 fun i => v i • e)) {Vb : ℝ}
    (hvb : ∀ t, t ≤ 0 → ‖p t - fun i => v i • e‖ ≤ Vb)
    (hvb' : ∀ t, t ≤ 0 → ‖p' t - fun i => v i • e‖ ≤ Vb)
    (hL : 4 * lipK G κ m ≤ R) (hm02 : m 0 = m 2) (hv1 : v 1 = 0) (hv2 : v 2 = -v 0)
    (h0 : q' 0 0 = -q 0 2) (h1 : q' 0 1 = -q 0 1) (h2 : q' 0 2 = -q 0 0) :
    toState (jacobiZ₁ q' 0) (jacobiZ₂ q' 0) (jacobiZ₁ p' 0) (jacobiZ₂ p' 0) =
      (toState (jacobiZ₁ q 0) (jacobiZ₂ q 0) (jacobiZ₁ p 0) (jacobiZ₂ p 0)).ex := by
  have s0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := Equiv.swap_apply_left 0 2
  have s2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := Equiv.swap_apply_right 0 2
  have s1 : Equiv.swap (0 : Fin 3) 2 1 = 1 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hP : ∀ i, p' 0 i = negCLM (p 0 (Equiv.swap (0 : Fin 3) 2 i)) := by
    refine past_equivariant hq hp hq' hp' hG hm hκ hR hsep hsep' hlim hlim' hvb hvb' hL negCLM
      (fun x => norm_neg x) (Equiv.swap 0 2) ?_ ?_ ?_
    · refine forall_fin3 ?_ ?_ ?_
      · rw [s0]; exact hm02.symm
      · rw [s1]
      · rw [s2]; exact hm02
    · refine forall_fin3 ?_ ?_ ?_
      · show negCLM (v (Equiv.swap (0 : Fin 3) 2 0) • e) = v 0 • e
        rw [s0, hv2, negCLM_apply, neg_smul, neg_neg]
      · show negCLM (v (Equiv.swap (0 : Fin 3) 2 1) • e) = v 1 • e
        rw [s1, hv1, negCLM_apply, zero_smul, neg_zero]
      · show negCLM (v (Equiv.swap (0 : Fin 3) 2 2) • e) = v 2 • e
        rw [s2, hv2, negCLM_apply, neg_smul]
    · refine forall_fin3 ?_ ?_ ?_
      · rw [s0, negCLM_apply]; exact h0
      · rw [s1, negCLM_apply]; exact h1
      · rw [s2, negCLM_apply]; exact h2
  have g0 : p' 0 0 = -p 0 2 := by have h := hP 0; rwa [s0, negCLM_apply] at h
  have g1 : p' 0 1 = -p 0 1 := by have h := hP 1; rwa [s1, negCLM_apply] at h
  have g2 : p' 0 2 = -p 0 0 := by have h := hP 2; rwa [s2, negCLM_apply] at h
  have hZ1 : jacobiZ₁ q' 0 = jacobiZ₁ q 0 := by
    show (b0 : ℂ) * (toC (q' 0 2) - toC (q' 0 0)) = (b0 : ℂ) * (toC (q 0 2) - toC (q 0 0))
    rw [h0, h2, map_neg, map_neg]
    ring
  have hZ2 : jacobiZ₂ q' 0 = -jacobiZ₂ q 0 := by
    show (a0 : ℂ) * toC (q' 0 1) = -((a0 : ℂ) * toC (q 0 1))
    rw [h1, map_neg]
    ring
  have hV1 : jacobiZ₁ p' 0 = jacobiZ₁ p 0 := by
    show (b0 : ℂ) * (toC (p' 0 2) - toC (p' 0 0)) = (b0 : ℂ) * (toC (p 0 2) - toC (p 0 0))
    rw [g0, g2, map_neg, map_neg]
    ring
  have hV2 : jacobiZ₂ p' 0 = -jacobiZ₂ p 0 := by
    show (a0 : ℂ) * toC (p' 0 1) = -((a0 : ℂ) * toC (p 0 1))
    rw [g1, map_neg]
    ring
  rw [hZ1, hZ2, hV1, hV2]
  exact toState_neg _ _ _ _

end CollinearScattering
