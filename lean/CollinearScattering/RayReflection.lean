import CollinearScattering.RayAngularMomentum
import CollinearScattering.GlobalGluing

/-!
# E2: a minimizing ray that is collinear at one positive time lies on one line

`FullImage.rayNoSyzygy : FullImage.RayNoSyzygyStatement`.

Proof. Let the configuration at `t₀ > 0` lie on the line `ℓ = ℝ e` (centred, so `ℓ` passes
through the origin), and let `R` be the reflection in `ℓ`. The curve `Γ` equal to `R G` on
`[0, t₀]` and to `G` after `t₀` is absolutely continuous (vendored concatenation), has the same
action as `G` on `[0, t₀ + 1]` (the Lagrangian is invariant under `R`) and the same endpoints
(`R 0 = 0`), so it is a minimizer there. On a subinterval around `t₀` it is collision free, hence
`C²` (vendored `minimizer_contDiffOn_two`); comparing one-sided derivatives at `t₀` gives
`R G'(t₀) = G'(t₀)`. Then `R G` and `G` are two collision-free motions with the same state at
`t₀`, so they agree for all `t > 0` (`GlobalGluing.NewtonOn.eqOn`), and `G` stays on `ℓ`.
-/

open Filter Topology Set MeasureTheory
open scoped ENNReal

namespace CollinearScattering.RayReflection

open CollinearScattering.RayBridge CollinearScattering.FullImage
open CollinearScattering.RayAngularMomentum

local notation "F3" => PiLp 2 (fun _ : Fin 3 => Pt)

/-- Shortcut: instance search for this goes through a long path and times out. -/
local instance : ContinuousSMul ℝ F3 := IsBoundedSMul.continuousSMul

/-! ## The reflection in a line of the plane -/

/-- Reflection in the line `ℝ e`: `z ↦ (2 / ‖e‖²) ⟨e, z⟩ e - z`. -/
noncomputable def reflL (e : Pt) : Pt →L[ℝ] Pt :=
  (2 / ‖e‖ ^ 2) • (innerSL ℝ e).smulRight e - ContinuousLinearMap.id ℝ Pt

lemma reflL_apply (e z : Pt) :
    reflL e z = (2 / ‖e‖ ^ 2) • ((inner ℝ e z : ℝ) • e) - z := by
  simp [reflL]

lemma norm_reflL {e : Pt} (he : e ≠ 0) (z : Pt) : ‖reflL e z‖ = ‖z‖ := by
  have hE : ‖e‖ ^ 2 ≠ 0 := by positivity
  have hE' : e 0 ^ 2 + e 1 ^ 2 ≠ 0 := by rw [← pt_norm_sq]; exact hE
  have h2 : ‖reflL e z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [reflL_apply, pt_norm_sq, pt_norm_sq z]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt_inner, pt_norm_sq e]
    field_simp
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

lemma reflL_of_cross_zero {e z : Pt} (he : e ≠ 0) (hz : (inner ℝ (perp e) z : ℝ) = 0) :
    reflL e z = z := by
  have hE : ‖e‖ ^ 2 ≠ 0 := by positivity
  have hE' : e 0 ^ 2 + e 1 ^ 2 ≠ 0 := by rw [← pt_norm_sq]; exact hE
  rw [pt_inner, perp_zero_apply, perp_one_apply] at hz
  rw [reflL_apply, pt_norm_sq e, pt_inner]
  ext k
  fin_cases k
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
    field_simp
    linear_combination (2 * e 1) * hz
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
    field_simp
    linear_combination (-2 * e 0) * hz

lemma mem_span_of_reflL {e z : Pt} (he : e ≠ 0) (h : reflL e z = z) : z ∈ (ℝ ∙ e) := by
  have hE : ‖e‖ ^ 2 ≠ 0 := by positivity
  rw [reflL_apply] at h
  have h1 := sub_eq_iff_eq_add.1 h
  refine Submodule.mem_span_singleton.2 ⟨(inner ℝ e z : ℝ) / ‖e‖ ^ 2, ?_⟩
  calc ((inner ℝ e z : ℝ) / ‖e‖ ^ 2) • e
      = (1 / 2 : ℝ) • ((2 / ‖e‖ ^ 2) • ((inner ℝ e z : ℝ) • e)) := by
        rw [smul_smul, smul_smul]
        congr 1
        field_simp
    _ = (1 / 2 : ℝ) • (z + z) := by rw [h1]
    _ = z := by
        rw [← two_smul ℝ z, smul_smul]
        norm_num

/-! ## Componentwise isometries of configurations -/

noncomputable def mapLin (L : Pt →L[ℝ] Pt) : F3 →ₗ[ℝ] F3 where
  toFun x := (WithLp.equiv 2 (Fin 3 → Pt)).symm (fun i => L (x i))
  map_add' x y := PiLp.ext fun i => by
    show L ((x + y) i) = L (x i) + L (y i)
    rw [PiLp.add_apply, map_add]
  map_smul' a x := PiLp.ext fun i => by
    show L ((a • x) i) = a • L (x i)
    rw [PiLp.smul_apply, map_smul]

lemma mapLin_apply (L : Pt →L[ℝ] Pt) (x : F3) (i : Fin 3) : mapLin L x i = L (x i) := rfl

lemma norm_mapLin {L : Pt →L[ℝ] Pt} (hL : ∀ z, ‖L z‖ = ‖z‖) (x : F3) :
    ‖mapLin L x‖ = ‖x‖ := by
  rw [PiLp.norm_eq_of_L2 (mapLin L x), PiLp.norm_eq_of_L2 x]
  simp only [mapLin_apply, hL]

noncomputable def mapC (L : Pt →L[ℝ] Pt) (hL : ∀ z, ‖L z‖ = ‖z‖) : F3 →L[ℝ] F3 :=
  (mapLin L).mkContinuous 1 fun x => by rw [norm_mapLin hL, one_mul]

lemma mapC_apply {L : Pt →L[ℝ] Pt} (hL : ∀ z, ‖L z‖ = ‖z‖) (x : F3) (i : Fin 3) :
    mapC L hL x i = L (x i) := rfl

lemma dist_mapC {L : Pt →L[ℝ] Pt} (hL : ∀ z, ‖L z‖ = ‖z‖) (x y : F3) :
    dist (mapC L hL x) (mapC L hL y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact norm_mapLin hL _

lemma ac_mapC {L : Pt →L[ℝ] Pt} (hL : ∀ z, ‖L z‖ = ‖z‖) {G : ℝ → F3} {a b : ℝ}
    (h : AbsolutelyContinuousOnInterval G a b) :
    AbsolutelyContinuousOnInterval (fun t => mapC L hL (G t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, hE⟩ := h ε hε
  exact ⟨δ, hδ, fun E hE1 hE2 => by simpa only [dist_mapC] using hE E hE1 hE2⟩

lemma r_mapC {L : Pt →L[ℝ] Pt} (hL : ∀ z, ‖L z‖ = ‖z‖) (x : F3) (i j : Fin 3) :
    ViscositySolutions.r (mapC L hL x) i j = ViscositySolutions.r x i j := by
  show dist (L (x i)) (L (x j)) = dist (x i) (x j)
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, hL]

lemma wc_mapC {L : Pt →L[ℝ] Pt} (hL : ∀ z, ‖L z‖ = ‖z‖) (x : F3) :
    ViscositySolutions.WithoutCollisions (mapC L hL x) ↔ ViscositySolutions.WithoutCollisions x := by
  simp only [ViscositySolutions.WithoutCollisions, r_mapC]

lemma lagrangian_mapC {L : Pt →L[ℝ] Pt} (hL : ∀ z, ‖L z‖ = ‖z‖) (h : ℝ) (x v : F3) :
    Submission.NBody.lagrangian (E := Pt) (N := 3) (fun _ => (1 : ℝ)) h (mapC L hL x)
        (mapC L hL v) =
      Submission.NBody.lagrangian (E := Pt) (N := 3) (fun _ => (1 : ℝ)) h x v := by
  have hU : ViscositySolutions.U (fun _ => (1 : ℝ)) (mapC L hL x) =
      ViscositySolutions.U (fun _ => (1 : ℝ)) x := by
    simp only [ViscositySolutions.U, r_mapC]
  unfold Submission.NBody.lagrangian
  by_cases hx : ViscositySolutions.WithoutCollisions x
  · rw [if_pos ((wc_mapC hL x).2 hx), if_pos hx]
    simp only [hU, mapC_apply, hL]
  · rw [if_neg (mt (wc_mapC hL x).1 hx), if_neg hx]

/-! ## The line through a collinear centred configuration -/

lemma cross_zero_of_collinear {q : Fin 3 → Pt} (hsum : ∑ i, q i = 0)
    (hcol : ¬ NonCollinear q) (i : Fin 3) :
    (inner ℝ (perp (q 1 - q 0)) (q i) : ℝ) = 0 := by
  unfold NonCollinear at hcol
  rw [not_not] at hcol
  rw [Fin.sum_univ_three] at hsum
  have hs0 : q 0 0 + q 1 0 + q 2 0 = 0 := by
    have := congrArg (fun z : Pt => z 0) hsum
    simpa using this
  have hs1 : q 0 1 + q 1 1 + q 2 1 = 0 := by
    have := congrArg (fun z : Pt => z 1) hsum
    simpa using this
  have h20 : q 2 0 = -q 0 0 - q 1 0 := by linarith
  have h21 : q 2 1 = -q 0 1 - q 1 1 := by linarith
  simp only [pt_inner, perp_zero_apply, perp_one_apply, PiLp.sub_apply] at hcol ⊢
  rw [h20, h21] at hcol
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    linear_combination (-1 / 3 : ℝ) * hcol
  · simp only [Fin.mk_one, Fin.isValue]
    linear_combination (-1 / 3 : ℝ) * hcol
  · simp only [Fin.reduceFinMk, Fin.isValue]
    rw [h20, h21]
    linear_combination (2 / 3 : ℝ) * hcol

/-! ## E2 -/

theorem onLine_of_collinear {b : Fin 3 → Pt} {G : ℝ → F3} (hray : IsMinRay b G) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hcol : ¬ NonCollinear (posOf G t₀)) : OnLine (posOf G) := by
  set q := posOf G t₀ with hqdef
  set e : Pt := q 1 - q 0 with hedef
  have he : e ≠ 0 := sub_ne_zero.2 (hray.ejection.collisionFree t₀ ht₀ 1 0 (by decide))
  have hL : ∀ z, ‖reflL e z‖ = ‖z‖ := norm_reflL he
  set L := reflL e with hLdef
  set R := mapC L hL with hRdef
  have hqfix : ∀ i, L (q i) = q i := fun i =>
    reflL_of_cross_zero he (cross_zero_of_collinear (hray.centred t₀ ht₀) hcol i)
  have hGfix : R (G t₀) = G t₀ := PiLp.ext fun i => hqfix i
  -- regularity of `G` for positive time
  have hdiff : ∀ t > 0, HasDerivAt G (deriv G t) t := fun t ht =>
    ((hray.smooth.differentiableOn (by norm_num)).differentiableAt
      (Ioi_mem_nhds ht)).hasDerivAt
  have hRdiff : ∀ t > 0, HasDerivAt (fun s => R (G s)) (R (deriv G t)) t := fun t ht =>
    R.hasFDerivAt.comp_hasDerivAt t (hdiff t ht)
  have hwc : ∀ t > 0, ViscositySolutions.WithoutCollisions (G t) := fun t ht i j hij =>
    dist_ne_zero.2 (hray.ejection.collisionFree t ht i j hij)
  -- the spliced curve
  set T := t₀ + 1 with hTdef
  set Γ : ℝ → F3 := fun t => if t ≤ t₀ then R (G t) else G t with hΓdef
  obtain ⟨hminT, hacT, hfinT⟩ := hray.minimizing T (by linarith)
  have hacΓ : AbsolutelyContinuousOnInterval Γ 0 T := by
    have h1 : AbsolutelyContinuousOnInterval (fun t => R (G t)) 0 t₀ :=
      ac_mapC hL (hacT.mono (by
        rw [uIcc_of_le ht₀.le, uIcc_of_le (by linarith)]
        exact Icc_subset_Icc le_rfl (by linarith)))
    have h2 : AbsolutelyContinuousOnInterval G t₀ T :=
      hacT.mono (by
        rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
        exact Icc_subset_Icc ht₀.le le_rfl)
    exact Commons.MeasureTheory.Integral.absolutelyContinuousOnInterval_concat ht₀.le
      (by linarith) hGfix h1 h2
  have hΓ0 : Γ 0 = G 0 := by
    simp only [hΓdef, if_pos ht₀.le, hray.start, map_zero]
  have hΓT : Γ T = G T := by
    simp only [hΓdef, if_neg (show ¬ T ≤ t₀ by linarith)]
  have hΓle : ∀ t ≤ t₀, Γ t = R (G t) := fun t ht => if_pos ht
  have hΓgt : ∀ t, t₀ < t → Γ t = G t := fun t ht => if_neg (not_le.2 ht)
  have hΓge : ∀ t, t₀ ≤ t → Γ t = G t := by
    intro t ht
    rcases ht.lt_or_eq with h | h
    · exact hΓgt t h
    · subst h
      rw [hΓle _ le_rfl, hGfix]
  -- equal actions
  have hact : Submission.NBody.actionOn (E := Pt) (N := 3) (fun _ => (1 : ℝ)) (rayEnergy b) Γ 0 T
      = Submission.NBody.actionOn (E := Pt) (N := 3) (fun _ => (1 : ℝ)) (rayEnergy b) G 0 T := by
    rw [Submission.NBody.actionOn_add (E := Pt) (N := 3) (m := fun _ => (1 : ℝ))
        (h := rayEnergy b) Γ ht₀.le (by linarith : t₀ ≤ T),
      Submission.NBody.actionOn_add (E := Pt) (N := 3) (m := fun _ => (1 : ℝ))
        (h := rayEnergy b) G ht₀.le (by linarith : t₀ ≤ T)]
    congr 1
    · unfold Submission.NBody.actionOn
      rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm, setLIntegral_congr Ioo_ae_eq_Ioc.symm]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have hev : Γ =ᶠ[𝓝 t] fun s => R (G s) := by
        filter_upwards [Iio_mem_nhds ht.2] with s hs
        exact hΓle s (le_of_lt hs)
      rw [hev.deriv_eq, (hRdiff t ht.1).deriv, hΓle t ht.2.le]
      exact lagrangian_mapC hL _ _ _
    · unfold Submission.NBody.actionOn
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have hev : Γ =ᶠ[𝓝 t] G := by
        filter_upwards [Ioi_mem_nhds ht.1] with s hs
        exact hΓgt s hs
      rw [hev.deriv_eq, hΓgt t ht.1]
  have hminΓ : Submission.NBody.IsHMinimizer (E := Pt) (N := 3) (fun _ => (1 : ℝ)) (rayEnergy b)
      Γ 0 T := by
    show _ = _
    rw [hact, hΓ0, hΓT]
    exact hminT
  have hfinΓ : Submission.NBody.actionOn (E := Pt) (N := 3) (fun _ => (1 : ℝ)) (rayEnergy b) Γ 0 T
      < ⊤ := by rw [hact]; exact hfinT
  -- minimality and regularity around `t₀`
  set a := t₀ / 2 with hadef
  set c := t₀ + 1 / 2 with hcdef
  have hmin' := Submission.NBody.IsHMinimizer.sub hacΓ hminΓ hfinΓ
    (by linarith : (0 : ℝ) < a) (by linarith : a < c) (by linarith : c < T)
  have hac' : AbsolutelyContinuousOnInterval Γ a c := hacΓ.mono (by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc (by linarith) (by linarith))
  have hnc' : ∀ t ∈ Icc a c, ViscositySolutions.WithoutCollisions (Γ t) := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le (by linarith) ht.1
    by_cases htt : t ≤ t₀
    · rw [hΓle t htt]
      exact (wc_mapC hL _).2 (hwc t htpos)
    · rw [hΓgt t (lt_of_not_ge htt)]
      exact hwc t htpos
  obtain ⟨α, β, -, -, hest⟩ := Submission.NBody.actionPot_le_holder (E := Pt) (N := 3)
    (m := fun _ => (1 : ℝ)) (by norm_num) (fun _ => one_pos) (h := rayEnergy b)
    hray.energy.le
  have hfin' : Submission.NBody.actionPot (E := Pt) (N := 3) (fun _ => (1 : ℝ)) (rayEnergy b)
      (Γ a) (Γ c) < ⊤ := lt_of_le_of_lt (hest _ _) ENNReal.ofReal_lt_top
  have hC2 := Submission.NBody.minimizer_contDiffOn_two (E := Pt) (N := 3)
    (m := fun _ => (1 : ℝ)) (fun _ => one_pos) hray.energy (by linarith : a < c) hac' hnc'
    hmin' hfin'
  have hΓd : HasDerivAt Γ (deriv Γ t₀) t₀ :=
    ((hC2.differentiableOn (by norm_num)).differentiableAt
      (Ioo_mem_nhds (by linarith) (by linarith))).hasDerivAt
  -- one-sided derivatives
  have hleft : deriv Γ t₀ = R (deriv G t₀) := by
    have h1 : HasDerivWithinAt (fun s => R (G s)) (deriv Γ t₀) (Iic t₀) t₀ :=
      hΓd.hasDerivWithinAt.congr (fun t ht => (hΓle t ht).symm) (hΓle t₀ le_rfl).symm
    exact (uniqueDiffWithinAt_Iic t₀).eq_deriv _ h1 (hRdiff t₀ ht₀).hasDerivWithinAt
  have hright : deriv Γ t₀ = deriv G t₀ := by
    have h1 : HasDerivWithinAt G (deriv Γ t₀) (Ici t₀) t₀ :=
      hΓd.hasDerivWithinAt.congr (fun t ht => (hΓge t ht).symm) (hΓge t₀ le_rfl).symm
    exact (uniqueDiffWithinAt_Ici t₀).eq_deriv _ h1 (hdiff t₀ ht₀).hasDerivWithinAt
  have hvfix : R (deriv G t₀) = deriv G t₀ := hleft.symm.trans hright
  -- uniqueness of the motion
  have hN : GlobalGluing.NewtonOn 1 (fun _ => 1) (posOf G) (velOf G) (Ioi 0) := fun t ht =>
    ⟨hray.ejection.collisionFree t ht, hray.ejection.velocity t ht, hray.ejection.newton t ht⟩
  have hLinj : Function.Injective L := by
    intro x y hxy
    have : ‖L (x - y)‖ = 0 := by rw [map_sub, hxy, sub_self, norm_zero]
    rw [hL, norm_eq_zero] at this
    exact sub_eq_zero.1 this
  have hN' : GlobalGluing.NewtonOn 1 (fun _ => 1) (fun t i => L (posOf G t i))
      (fun t i => L (velOf G t i)) (Ioi 0) := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hN t ht
    refine ⟨fun i j hij he => h1 i j hij (hLinj he), fun i => ?_, fun i => ?_⟩
    · exact L.hasFDerivAt.comp_hasDerivAt t (h2 i)
    · have := L.hasFDerivAt.comp_hasDerivAt t (h3 i)
      rw [← accel_map L hL] at this
      exact this
  have heq := GlobalGluing.NewtonOn.eqOn zero_le_one (fun _ => zero_le_one) hN' hN isOpen_Ioi
    isPreconnected_Ioi ht₀ (funext fun i => hqfix i)
    (funext fun i => congrArg (fun v : F3 => v i) hvfix)
  refine ⟨e, he, fun t ht i => mem_span_of_reflL he ?_⟩
  exact congrFun (heq t ht).1 i

end CollinearScattering.RayReflection

namespace CollinearScattering.FullImage

/-- **E2.** If a minimizing ray is collinear at one positive time, it lies on one line. -/
theorem rayNoSyzygy : RayNoSyzygyStatement := by
  intro b G hray ⟨t₀, ht₀, hcol⟩
  exact RayReflection.onLine_of_collinear hray ht₀ hcol

end CollinearScattering.FullImage
